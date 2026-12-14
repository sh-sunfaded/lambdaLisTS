package lists.effect

import lists.ast.*
import lists.diag.*
import scala.collection.immutable.TreeMap
import scala.annotation.tailrec

final case class EffectCallSite(host: String, effect: String, span: Span)
final case class DefnCallSite(callee: String, span: Span)

/** §7 エフェクト検査。 */
object Effects:
  /** 子ノード（式位置）を走査順に列挙する。 */
  private def children(e: Core): Vector[Core] = e match
    case Core.EffectCall(_, _, args, _) => args
    case Core.Lam(_, _, body, _, _)     => Vector(body)
    case Core.App(f, args, _)           => f +: args
    case Core.Let(_, rhs, body, _)      => Vector(rhs, body)
    case Core.If(c, t, el, _)           => Vector(c, t, el)
    case Core.Match(s, arms, _)         => s +: arms.map(_.body)
    case Core.Obj(fields, _)            => fields.map(_._2)
    case Core.Field(o, _, _)            => Vector(o)
    case Core.Do(binds, body, _)        => binds.map(_.expr) :+ body
    case _                              => Vector.empty

  def findEffectCalls(e: Core): Vector[EffectCallSite] = e match
    case Core.EffectCall(host, effect, args, span) =>
      EffectCallSite(host, effect, span) +: args.flatMap(findEffectCalls)
    case other => children(other).flatMap(findEffectCalls)

  def findDefnCalls(e: Core): Vector[DefnCallSite] = e match
    case Core.App(Core.Var(name, _), args, span) =>
      DefnCallSite(name, span) +: (Core.Var(name, span) +: args).flatMap(findDefnCalls)
    case other => children(other).flatMap(findDefnCalls)

  private final case class LocalDef(name: String, pure: Boolean, hasParams: Boolean, body: Core, path: String)

  private def violation(span: Span, message: String, data: ujson.Value, fix: Option[Patch]): Diagnostic =
    Diagnostic(DiagKind.EffectViolation, Severity.Error, span, message, Some(data), fix)

  private def outsideDefn(site: EffectCallSite, path: String): Diagnostic =
    violation(
      site.span,
      s"エフェクト呼び出し '${site.effect}!' は defn! 本体内でのみ可能です（host は defn! の第1引数として渡されます §12.6）",
      ujson.Obj("path" -> path, "effect" -> site.effect),
      None
    )

  /** purity: defn 名 → 純粋かどうか（自モジュール + import 先）。 */
  def checkEffects(defs: Vector[CoreDef], purity: Map[String, Boolean]): Vector[Diagnostic] =
    val locals: Vector[LocalDef] = defs.collect { case d: CoreDef.Defn =>
      LocalDef(d.name, d.pure, d.params.nonEmpty, d.body, d.path)
    }
    val pureMap: Map[String, Boolean] = locals.foldLeft(purity)((m, l) => m.updated(l.name, l.pure))
    val sitesOf: Map[String, Vector[EffectCallSite]] = locals.map(l => l.name -> findEffectCalls(l.body)).toMap
    val callsOf: Map[String, Vector[DefnCallSite]] = locals.map(l => l.name -> findDefnCalls(l.body)).toMap

    @tailrec
    def fixpoint(tainted: Map[String, Boolean]): Map[String, Boolean] =
      val next = locals.foldLeft((tainted, false)) { case ((t, changed), l) =>
        if t.getOrElse(l.name, false) then (t, changed)
        else
          val reaches = sitesOf.getOrElse(l.name, Vector.empty).nonEmpty ||
            callsOf.getOrElse(l.name, Vector.empty).exists { c =>
              pureMap.get(c.callee).contains(false) || t.get(c.callee).contains(true)
            }
          if reaches then (t.updated(l.name, true), true) else (t, changed)
      }
      if next._2 then fixpoint(next._1) else next._1

    val tainted = fixpoint(locals.map(l => l.name -> !l.pure).toMap)

    val perDefn = locals.flatMap { l =>
      val pureViolations: Vector[Diagnostic] =
        if l.pure && tainted.get(l.name).contains(true) then
          val fix = Some(Patch.Replace(l.path, "defn!"))
          val direct = sitesOf.getOrElse(l.name, Vector.empty).map { site =>
            violation(
              site.span,
              s"純粋関数 '${l.name}' の本体でエフェクト '${site.effect}!' を呼んでいます（defn! が必要です §7.4）",
              ujson.Obj("path" -> l.path, "effect" -> site.effect),
              fix
            )
          }
          val viaCalls = callsOf.getOrElse(l.name, Vector.empty).flatMap { c =>
            val impure = pureMap.get(c.callee).contains(false)
            val taint = tainted.get(c.callee).contains(true)
            if impure || taint then
              val msg =
                if impure then s"純粋関数 '${l.name}' が defn! '${c.callee}' を呼び出しています（defn から defn! への呼び出しは禁止です §7.4）"
                else s"純粋関数 '${l.name}' がエフェクトを含む関数 '${c.callee}' を呼び出しています（defn! が必要です §7.2）"
              Vector(violation(c.span, msg, ujson.Obj("path" -> l.path, "callee" -> c.callee), fix))
            else Vector.empty
          }
          direct ++ viaCalls
        else Vector.empty
      val hostMissing: Vector[Diagnostic] =
        if !l.pure then
          val sites = sitesOf.getOrElse(l.name, Vector.empty)
          if sites.nonEmpty && !l.hasParams then
            sites.map { site =>
              violation(
                site.span,
                s"defn! '${l.name}' はエフェクト '${site.effect}!' を呼ぶため第1引数として host を受け取る必要があります（§12.6）",
                ujson.Obj("path" -> l.path, "effect" -> site.effect),
                None
              )
            }
          else Vector.empty
        else Vector.empty
      pureViolations ++ hostMissing
    }
    val outside = defs.flatMap {
      case CoreDef.Prop(_, _, body, _, path) => findEffectCalls(body).map(outsideDefn(_, path))
      case CoreDef.Example(a, e, _, path)    => (findEffectCalls(a) ++ findEffectCalls(e)).map(outsideDefn(_, path))
      case _                                 => Vector.empty
    }
    perDefn ++ outside
