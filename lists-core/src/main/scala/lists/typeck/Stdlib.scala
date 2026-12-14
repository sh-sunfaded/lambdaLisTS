package lists.typeck

import lists.ast.*
import scala.collection.immutable.TreeMap

/** §11 標準ライブラリの型スキーム。 */
object Stdlib:
  private def v(id: Int): Type = Type.Var(id)
  private def fn(ps: Vector[Type], r: Type): Type = Type.Fn(ps, r)
  private def arr(t: Type): Type = Type.Arr(t)
  private def res(o: Type, e: Type): Type = Type.Res(o, e)
  private def opt(t: Type): Type = Type.Union(Vector(t, Type.Nil))
  private val num: Type = Type.Num
  private val str: Type = Type.Str
  private val bool: Type = Type.Bool

  val schemes: TreeMap[String, Scheme] =
    def e(name: String, vars: Vector[Int], body: Type): (String, Scheme) = (name, Scheme(vars, body))
    val nn = Vector(num, num)
    Keys.mapOf(Vector(
      e("+", Vector(), fn(nn, num)),
      e("-", Vector(), fn(nn, num)),
      e("*", Vector(), fn(nn, num)),
      e("/", Vector(), fn(nn, num)),
      e("<", Vector(), fn(nn, bool)),
      e(">", Vector(), fn(nn, bool)),
      e("<=", Vector(), fn(nn, bool)),
      e(">=", Vector(), fn(nn, bool)),
      e("=", Vector(1), fn(Vector(v(1), v(1)), bool)),
      e("mod", Vector(), fn(nn, num)),
      e("abs", Vector(), fn(Vector(num), num)),
      e("min", Vector(), fn(nn, num)),
      e("max", Vector(), fn(nn, num)),
      e("not", Vector(), fn(Vector(bool), bool)),
      e("str", Vector(1), fn(Vector(v(1)), str)),
      e("to-dec", Vector(), fn(Vector(num), Type.Dec)),
      e("to-num", Vector(), fn(Vector(Type.Dec), num)),
      e("str-concat", Vector(), fn(Vector(str, str), str)),
      e("str-slice", Vector(), fn(Vector(str, num, num), str)),
      e("len", Vector(), fn(Vector(str), num)),
      e("contains?", Vector(), fn(Vector(str, str), bool)),
      e("split", Vector(), fn(Vector(str, str), arr(str))),
      e("array", Vector(1), fn(Vector(v(1), v(1)), arr(v(1)))),
      e("nth", Vector(1), fn(Vector(arr(v(1)), num), opt(v(1)))),
      e("count", Vector(1), fn(Vector(arr(v(1))), num)),
      e("slice", Vector(1), fn(Vector(arr(v(1)), num, num), arr(v(1)))),
      e("push", Vector(1), fn(Vector(arr(v(1)), v(1)), arr(v(1)))),
      e("concat", Vector(1), fn(Vector(arr(v(1)), arr(v(1))), arr(v(1)))),
      e("map", Vector(1, 2), fn(Vector(arr(v(1)), fn(Vector(v(1)), v(2))), arr(v(2)))),
      e("filter", Vector(1), fn(Vector(arr(v(1)), fn(Vector(v(1)), bool)), arr(v(1)))),
      e("fold-left", Vector(1, 2), fn(Vector(arr(v(1)), v(2), fn(Vector(v(2), v(1)), v(2))), v(2))),
      e("find", Vector(1), fn(Vector(arr(v(1)), fn(Vector(v(1)), bool)), opt(v(1)))),
      e("any?", Vector(1), fn(Vector(arr(v(1)), fn(Vector(v(1)), bool)), bool)),
      e("all?", Vector(1), fn(Vector(arr(v(1)), fn(Vector(v(1)), bool)), bool)),
      e("ok", Vector(1, 2), fn(Vector(v(1)), res(v(1), v(2)))),
      e("err", Vector(1, 2), fn(Vector(v(2)), res(v(1), v(2)))),
      e("bind", Vector(1, 2, 3), fn(Vector(res(v(1), v(2)), fn(Vector(v(1)), res(v(3), v(2)))), res(v(3), v(2)))),
      e("map-result", Vector(1, 2, 3), fn(Vector(res(v(1), v(2)), fn(Vector(v(1)), v(3))), res(v(3), v(2)))),
      e("traverse", Vector(1, 2, 3), fn(Vector(arr(v(1)), fn(Vector(v(1)), res(v(3), v(2)))), res(arr(v(3)), v(2))))
    ))
