package lists.ast

import lists.diag.Span
import lists.lexer.Trivia

/** 構文木（Surface AST、§3）。全ノードに span と先行トリビアを持つ（§1-7）。 */
enum Prim:
  case Number, Dec, Str, Bool, Nil

enum LitValue:
  case Num(v: Double)
  case Dec(text: String)
  case Str(v: String)
  case Bool(v: Boolean)
  case Nil

sealed trait TypeExpr:
  def span: Span
  def trivia: Trivia

object TypeExpr:
  final case class PrimT(name: Prim, trivia: Trivia, span: Span) extends TypeExpr
  final case class Alias(name: String, trivia: Trivia, span: Span) extends TypeExpr
  final case class ArrayT(element: TypeExpr, trivia: Trivia, span: Span) extends TypeExpr
  final case class UnionT(members: Vector[TypeExpr], trivia: Trivia, span: Span) extends TypeExpr
  final case class ObjT(fields: Vector[TypeField], trivia: Trivia, span: Span) extends TypeExpr
  final case class ResultT(ok: TypeExpr, err: TypeExpr, trivia: Trivia, span: Span) extends TypeExpr
  final case class FnT(params: Vector[Param], ret: TypeExpr, trivia: Trivia, span: Span) extends TypeExpr
  final case class ErrorT(message: String, trivia: Trivia, span: Span) extends TypeExpr

sealed trait TypeField:
  def span: Span
  def trivia: Trivia

object TypeField:
  final case class Field(name: String, ty: TypeExpr, trivia: Trivia, span: Span) extends TypeField
  final case class Tag(name: String, value: String, trivia: Trivia, span: Span) extends TypeField

final case class Param(name: String, ty: TypeExpr, trivia: Trivia, span: Span)

sealed trait Pat:
  def span: Span
  def trivia: Trivia

object Pat:
  final case class Wildcard(trivia: Trivia, span: Span) extends Pat
  final case class Var(name: String, trivia: Trivia, span: Span) extends Pat
  final case class Lit(value: LitValue, trivia: Trivia, span: Span) extends Pat
  final case class Obj(fields: Vector[PatField], trivia: Trivia, span: Span) extends Pat
  final case class Array(elements: Vector[Pat], trivia: Trivia, span: Span) extends Pat
  final case class Or(patterns: Vector[Pat], trivia: Trivia, span: Span) extends Pat

final case class PatField(name: String, pattern: Pat, trivia: Trivia, span: Span)

sealed trait Expr:
  def span: Span
  def trivia: Trivia

final case class Bind(name: String, expr: Expr, trivia: Trivia, span: Span)
final case class CondArm(cond: Expr, body: Expr, trivia: Trivia, span: Span)
final case class MatchArm(pattern: Pat, body: Expr, trivia: Trivia, span: Span)
final case class DoBind(name: String, expr: Expr, trivia: Trivia, span: Span)
final case class ObjField(name: String, expr: Expr, trivia: Trivia, span: Span)

object Expr:
  final case class Lit(value: LitValue, trivia: Trivia, span: Span) extends Expr
  final case class Sym(name: String, effect: Boolean, trivia: Trivia, span: Span) extends Expr
  final case class FieldAccess(parts: Vector[String], trivia: Trivia, span: Span) extends Expr
  final case class App(name: String, effect: Boolean, args: Vector[Expr], trivia: Trivia, span: Span) extends Expr
  final case class Let(binds: Vector[Bind], body: Expr, trivia: Trivia, span: Span) extends Expr
  final case class If(cond: Expr, thenE: Expr, elseE: Expr, trivia: Trivia, span: Span) extends Expr
  final case class When(cond: Expr, body: Expr, trivia: Trivia, span: Span) extends Expr
  final case class Cond(arms: Vector[CondArm], elseE: Expr, trivia: Trivia, span: Span) extends Expr
  final case class And(left: Expr, right: Expr, trivia: Trivia, span: Span) extends Expr
  final case class Or(left: Expr, right: Expr, trivia: Trivia, span: Span) extends Expr
  final case class Match(scrutinee: Expr, arms: Vector[MatchArm], trivia: Trivia, span: Span) extends Expr
  final case class Do(binds: Vector[DoBind], body: Expr, trivia: Trivia, span: Span) extends Expr
  final case class Obj(fields: Vector[ObjField], trivia: Trivia, span: Span) extends Expr
  final case class Fn(params: Vector[Param], ret: TypeExpr, body: Expr, trivia: Trivia, span: Span) extends Expr
  final case class Pipe(exprs: Vector[Expr], trivia: Trivia, span: Span) extends Expr
  final case class Error(message: String, trivia: Trivia, span: Span) extends Expr

sealed trait TopForm:
  def span: Span
  def trivia: Trivia

object TopForm:
  final case class Import(path: String, names: Vector[String], trivia: Trivia, span: Span) extends TopForm
  final case class Export(names: Vector[String], trivia: Trivia, span: Span) extends TopForm
  final case class TypeDef(name: String, ty: TypeExpr, trivia: Trivia, span: Span) extends TopForm
  final case class EffectDef(name: String, ty: TypeExpr, trivia: Trivia, span: Span) extends TopForm
  final case class Defn(
      effectful: Boolean,
      name: String,
      params: Vector[Param],
      ret: TypeExpr,
      body: Expr,
      trivia: Trivia,
      span: Span
  ) extends TopForm
  final case class Prop(name: String, params: Vector[Param], body: Expr, trivia: Trivia, span: Span) extends TopForm
  final case class Example(actual: Expr, expected: Expr, trivia: Trivia, span: Span) extends TopForm
  final case class Error(message: String, trivia: Trivia, span: Span) extends TopForm

final case class Program(forms: Vector[TopForm], trailing: Trivia, trivia: Trivia, span: Span)
