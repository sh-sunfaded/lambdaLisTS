#!/usr/bin/env bash
# lake build と、sorry / admit / axiom 宣言の検出をまとめて行う。
set -eu
cd "$(dirname "$0")"
lake build
if grep -rnE '\b(sorry|admit)\b|^\s*axiom\s' --include='*.lean' UmeLisp UmeLisp.lean; then
  echo "NG: sorry / admit / axiom が残っています"; exit 1
fi
echo "OK: sorry / admit / axiom なし"
