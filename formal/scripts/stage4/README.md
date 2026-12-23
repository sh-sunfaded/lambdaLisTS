# ステージ4 差分テストの手順（クラウド環境で実行した記録）

1. `lake env lean --run scripts/DecDiff.lean > cases.txt`（Lean のモデルから入力と期待値を作る。5,960 件）
2. `DecHarness.java`: Scala の `lists.util.Decimal` を直接呼んで比べる（`javac -cp <lists のクラスパス>`）
3. インタプリタ: 期待値が値の場合は `(example (str (op a b)) => "期待値")` を並べて `lists test`、誤りの場合は 1 件 1 ファイルで `lists test`
4. JS: `(defn cN () : string (str (op a b)))` を並べて `lists compile`、`js-driver.mjs` で全件を呼ぶ
