package lists.eval

import lists.ast.*
import lists.desugar.Desugar
import lists.lexer.Lexer
import lists.module.{ModuleLoader, ModulePaths}
import lists.parser.Parser

import scala.annotation.tailrec

/** ファイル（とその import）を読み込み、defn をグローバルへ登録する（Rust `load_file` 相当）。 */
object ProgramLoader:
  final case class Loaded(defs: Vector[CoreDef], globals: Interp.Globals, seen: Set[String])

  def loadFile(path: String, loader: ModuleLoader, g: Interp.Globals, seen: Set[String]): Either[EvalError, Loaded] =
    if seen.contains(path) then Right(Loaded(Vector.empty, g, seen))
    else
      loader.read(path) match
        case None => Left(EvalError.Runtime(s"ファイルを読めません: '$path'"))
        case Some(src) =>
          val (program, _) = Parser.parseProgram(Lexer.tokenize(src, path))
          val defs = Desugar.desugar(program).defs
          val imports = defs.collect { case i: CoreDef.Import => i.path }
          @tailrec
          def go(rest: List[String], acc: Loaded): Either[EvalError, Loaded] = rest match
            case Nil => Right(acc)
            case ip :: tl =>
              ModulePaths.resolveImportPath(path, ip, loader.cwd) match
                case None => go(tl, acc)
                case Some(target) =>
                  loadFile(target, loader, acc.globals, acc.seen) match
                    case Left(e)  => Left(e)
                    case Right(l) => go(tl, Loaded(acc.defs, l.globals, l.seen))
          go(imports.toList, Loaded(defs, g, seen + path)).map(l => Loaded(defs, Interp.loadDefs(defs, l.globals), l.seen))
