#!/usr/bin/env bash
# Check one KrawDev file without rebuilding anything else (safe to run while others work):
#   dev/kraw/check.sh ColumnRegroup
# Prints errors, and the lemmas still using sorry. Imports resolve to the built (possibly sorry'd)
# versions of the other KrawDev modules, so only their *statements* matter.
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
FC="${OMA_FC:-$ROOT/.oma/formal-conjectures}"
export PATH="$HOME/.elan/bin:$PATH"
F="$ROOT/dev/kraw/KrawDev/$1.lean"
cd "$FC" && timeout ${OMA_TIMEOUT:-1800} lake env lean "$F"; rc=$?
echo "exit $rc"
