#!/usr/bin/env bash
# One-time (and after a statement change): make the formal-conjectures checkout see the merged A397445
# modules and this KrawDev library, then build every KrawDev module (sorry'd lemmas are fine).
# Usage: dev/kraw/setup.sh      (needs tools/oma.sh setup done once; OMA_FC overrides the checkout path)
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
export PATH="$HOME/.elan/bin:$PATH"
[ -d "$FC" ] || { echo "no formal-conjectures checkout at $FC: run tools/oma.sh setup first"; exit 1; }
mkdir -p "$FC/OMAReductions" "$FC/OMAStatements"
cp "$ROOT/statements/oeis-a397445.lean" "$FC/OMAStatements/S_oeis_a397445.lean"
cp "$ROOT/reductions/oeis-a397445.R1.lean" "$FC/OMAReductions/R_oeis_a397445_R1.lean"
cp "$ROOT/reductions/oeis-a397445.R1.H1.R1.lean" "$FC/OMAReductions/R_oeis_a397445_R1_H1_R1.lean"
for lib in OMAReductions OMAStatements KrawDev; do
  grep -q "name = \"$lib\"" "$FC/lakefile.toml" || printf '\n[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' "$lib" "$lib" >> "$FC/lakefile.toml"
done
ln -sfn "$ROOT/dev/kraw/KrawDev" "$FC/KrawDev"
cd "$FC" && lake build KrawDev.Main 2>&1 | grep -v "declaration uses .sorry." | tail -20
