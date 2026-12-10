#!/usr/bin/env bash
# Fetch the Lean sources of the reference proofs for reading: BlowupZoo at its release commit and the
# sources of its four dependencies at the commits its lake-manifest.json pins. Nothing is built.
# Usage: lean4/fetch-reference.sh   (writes lean4/BlowupZoo, ignored by git)
set -euo pipefail
cd "$(dirname "$0")"
ZOO=5fc473b5a8dddb4a254566e3237068ff90915bd2
fetch() {  # fetch URL REV DIR: one commit, no history
  [ -d "$3/.git" ] && [ "$(git -C "$3" rev-parse HEAD)" = "$2" ] && return
  rm -rf "$3"; mkdir -p "$3"; git -C "$3" init -q; git -C "$3" remote add origin "$1"
  git -C "$3" fetch -q --depth 1 origin "$2"; git -C "$3" checkout -q FETCH_HEAD
}
fetch https://github.com/lean-dojo/BlowupZoo.git "$ZOO" BlowupZoo
python3 - <<'PY' | while read -r name url rev; do fetch "$url" "$rev" "BlowupZoo/.lake/packages/$name"; done
import json
for p in json.load(open("BlowupZoo/lake-manifest.json"))["packages"]:
    if p["name"] in ("LeanPDE", "SymLean", "floatlib", "mathlib"):
        print(p["name"], p["url"], p["rev"])
PY
echo "reference sources in $(pwd)/BlowupZoo (BlowupZoo $(git -C BlowupZoo rev-parse --short HEAD))"
