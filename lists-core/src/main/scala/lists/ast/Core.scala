package lists.ast

import lists.diag.Span
import scala.collection.immutable.TreeMap

/** 文字列キーの順序: Unicode コードポイント順（UTF-8 バイト順と一致、§11.6）。 */
object Keys:
  given codePointOrdering: Ordering[String] = new Ordering[String]:
    def compare(a: String, b: String): Int =
      @scala.annotation.tailrec
      def go(i: Int, j: Int): Int =
        if i >= a.length && j >= b.length then 0
        else if i >= a.length then -1
        else if j >= b.length then 1
        else
          val ca = a.codePointAt(i)
          val cb = b.codePointAt(j)
          if ca != cb then Integer.compare(ca, cb)
          else go(i + Character.charCount(ca), j + Character.charCount(cb))
      go(0, 0)

  def emptyMap[V]: TreeMap[String, V] = TreeMap.empty[String, V](using codePointOrdering)
  def mapOf[V](kvs: Iterable[(String, V)]): TreeMap[String, V] = TreeMap.from(kvs)(using codePointOrdering)

import Keys.given

/** 型（§6）。 */
enum Type:
  case Num, Dec, Str, Bool, Nil
  case Lit(value: String)
  case Arr(elem: Type)
  case Union(members: Vector[Type])
  case Obj(fields: TreeMap[String, Type])
  case Res(ok: Type, err: Type)
  case Fn(params: Vector[Type], ret: Type)
  case Var(id: Int)
  case Alias(name: String)

final case class Scheme(vars: Vector[Int], body: Type)

/** 実行時の値（§8）。 */
sealed trait Value
object Value:
  final case class Num(v: Double) extends Value
  final case class Dec(v: BigInt) extends Value
  final case class Str(v: String) extends Value
  final case class Bool(v: Boolean) extends Value
  case object Nil extends Value
  final case class Arr(items: Vector[Value]) extends Value
  final case class Obj(fields: TreeMap[String, Value]) extends Value
  final case class Ok(v: Value) extends Value
  final case class Err(v: Value) extends Value
  final case class Closure(params: Vector[CParam], body: Core, env: TreeMap[String, Value], name: Option[String]) extends Value
  final case class Builtin(name: String) extends Value
  /** モック host のハンドラ（effect 名と既定値）。呼び出しは評価状態の host ログに記録される。 */
  final case class HostMock(effect: String, default: Value) extends Value

final case class CParam(name: String, ty: Type)

/** Core IR（§4-5）。 */
sealed trait Core:
  def span: Span

object Core:
  final case class Lit(value: Value, span: Span) extends Core
  final case class Var(name: String, span: Span) extends Core
  final case class Lam(params: Vector[CParam], ret: Type, body: Core, pure: Boolean, span: Span) extends Core
  final case class App(f: Core, args: Vector[Core], span: Span) extends Core
  final case class Let(name: String, rhs: Core, body: Core, span: Span) extends Core
  final case class If(cond: Core, thenC: Core, elseC: Core, span: Span) extends Core
  final case class Match(scrutinee: Core, arms: Vector[CArm], span: Span) extends Core
  final case class Obj(fields: Vector[(String, Core)], span: Span) extends Core
  final case class Field(obj: Core, name: String, span: Span) extends Core
  final case class EffectCall(host: String, effect: String, args: Vector[Core], span: Span) extends Core
  final case class Do(binds: Vector[CDoBind], body: Core, span: Span) extends Core
  final case class Error(message: String, span: Span) extends Core

final case class CDoBind(name: String, expr: Core)
final case class CArm(pattern: CPat, body: Core)

sealed trait CPat:
  def span: Span
object CPat:
  final case class Wildcard(span: Span) extends CPat
  final case class Var(name: String, span: Span) extends CPat
  final case class Lit(value: Value, span: Span) extends CPat
  final case class Obj(fields: Vector[(String, CPat)], span: Span) extends CPat
  final case class Arr(elements: Vector[CPat], span: Span) extends CPat
  final case class Or(patterns: Vector[CPat], span: Span) extends CPat

/** トップレベル定義（脱糖後）。path は AST パス（§10.2）。 */
sealed trait CoreDef:
  def span: Span

object CoreDef:
  final case class Defn(name: String, params: Vector[CParam], ret: Type, body: Core, pure: Boolean, span: Span, path: String) extends CoreDef
  final case class TypeD(name: String, ty: Type, span: Span, path: String) extends CoreDef
  final case class EffectD(name: String, ty: Type, span: Span, path: String) extends CoreDef
  final case class Prop(name: String, params: Vector[CParam], body: Core, span: Span, path: String) extends CoreDef
  final case class Example(actual: Core, expected: Core, span: Span, path: String) extends CoreDef
  final case class Import(path: String, names: Vector[String], span: Span) extends CoreDef
  final case class Export(names: Vector[String], span: Span) extends CoreDef
  final case class Error(message: String, span: Span, path: String) extends CoreDef
