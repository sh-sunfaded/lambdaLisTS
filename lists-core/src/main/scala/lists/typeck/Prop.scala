package lists.typeck

import lists.ast.*

object Prop:
  /** prop の forall パラメータとして生成可能な型か（関数型・型変数は不可）。 */
  def isGeneratable(t: Type, aliases: Types.AliasEnv): Boolean =
    go(Types.normalizeType(t, aliases), aliases, Set.empty)

  private def go(t: Type, aliases: Types.AliasEnv, seen: Set[String]): Boolean = t match
    case Type.Num | Type.Dec | Type.Str | Type.Bool | Type.Nil | Type.Lit(_) => true
    case Type.Arr(e) => go(e, aliases, seen)
    case Type.Union(ms) => ms.nonEmpty && ms.forall(go(_, aliases, seen))
    case Type.Obj(fs) => fs.valuesIterator.forall(go(_, aliases, seen))
    case Type.Res(o, e) => go(o, aliases, seen) && go(e, aliases, seen)
    case Type.Fn(_, _) | Type.Var(_) => false
    case Type.Alias(n) =>
      !seen.contains(n) && aliases.get(n).exists(d => go(Types.normalizeType(d, aliases), aliases, seen + n))
