package lists.eval

import lists.ast.*
import scala.collection.immutable.TreeMap

/** host DI（§7）: host の型・モック host。 */
object Host:
  enum Mode(val name: String):
    case None extends Mode("none")
    case Mock extends Mode("mock")

  object Mode:
    def parse(s: String): Option[Mode] = s match
      case "none" => Some(Mode.None)
      case "mock" => Some(Mode.Mock)
      case _      => scala.None

  /** host の型 = effect 名 → シグネチャの obj。 */
  def hostType(effects: TreeMap[String, Type]): Type = Type.Obj(effects)

  /** 戻り値型から決まる既定応答（決定的）。生成できない型は None。 */
  def defaultValue(ty: Type, aliases: Types.AliasEnv): Option[Value] =
    Types.normalizeType(ty, aliases) match
      case Type.Nil  => Some(Value.Nil)
      case Type.Num  => Some(Value.Num(0.0))
      case Type.Dec  => Some(Value.Dec(BigInt(0)))
      case Type.Str  => Some(Value.Str(""))
      case Type.Bool => Some(Value.Bool(false))
      case Type.Lit(_) => scala.None
      case Type.Arr(_) => Some(Value.Arr(Vector.empty))
      case Type.Union(ms) =>
        if ms.exists(m => Types.normalizeType(m, aliases) == Type.Nil) then Some(Value.Nil)
        else ms.headOption.flatMap(defaultValue(_, aliases))
      case Type.Obj(fs) =>
        fs.foldLeft(Option(Keys.emptyMap[Value])) {
          case (acc, (k, v)) => acc.flatMap(m => defaultValue(v, aliases).map(d => m.updated(k, d)))
        }.map(Value.Obj(_))
      case Type.Res(_, e) => defaultValue(e, aliases).map(Value.Err(_))
      case _              => scala.None

  /** モック host の obj 値（各 effect のハンドラは呼び出しを記録して既定値を返す）。 */
  def mockObj(effects: TreeMap[String, Type], aliases: Types.AliasEnv): Value =
    val fields = effects.toVector.flatMap { case (name, sig) =>
      Types.normalizeType(sig, aliases) match
        case Type.Fn(_, ret) => defaultValue(ret, aliases).map(d => name -> (Value.HostMock(name, d): Value))
        case _               => scala.None
    }
    Value.Obj(Keys.mapOf(fields))
