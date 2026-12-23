#!/usr/bin/env bash
# ステージ7 差分テスト（Lean モデル × Scala インタプリタ）。
# 前提: sbt でビルド済みの lists-core / lists-cli のクラスパスを CP に、Scala 3 コンパイラ jar を SCALAC_CP に入れる。
# 使い方: CP=... SCALAC_CP=... scripts/stage7/run.sh OUTDIR
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-/tmp/stage7}
mkdir -p "$out/classes"
java -cp "$SCALAC_CP" dotty.tools.dotc.Main -classpath "$CP" -d "$out/classes" "$here/CoreDump.scala"
dump() { java -Xss512m -Dstdout.encoding=UTF-8 -Dfile.encoding=UTF-8 -cp "$CP:$out/classes" CoreDump "$@"; }
# 1) リポジトリの fixture
dump "$here"/../../../tests/fixtures/*.ume > "$out/fixtures.jsonl"
dump "$here/depth.ume" > "$out/depth.jsonl"
# 2) 生成プログラム（6,000 例と 20,000 例）
python3 "$here/gen.py" "$out/gen" 60 100 7
python3 "$here/gen.py" "$out/gen2" 200 100 20261223
dump "$out"/gen/*.ume > "$out/gen.jsonl"
dump "$out"/gen2/*.ume > "$out/gen2.jsonl"
cd "$here/../.."
for f in fixtures depth gen gen2; do
  FUEL=3000000 lake env lean --run scripts/stage7/Diff.lean "$out/$f.jsonl" | tail -1
done
