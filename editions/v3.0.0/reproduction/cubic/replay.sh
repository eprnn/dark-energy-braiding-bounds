#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/cubic-proof.XXXXXXXX")
python_bin=${PYTHON:-python3}
if [[ "$python_bin" == */* ]]; then
  python_bin="$(cd -- "$(dirname -- "$python_bin")" && pwd)/$(basename -- "$python_bin")"
fi
lean_bin="$(cd -- "$here" && "${LEAN:-lean}" --print-prefix)/bin/lean"
version=$("$lean_bin" --version)
[[ "$version" == *'version 4.24.0,'* && "$version" == *797c613eb9b6d4ec95db23e3e00af9ac6657f24b* ]]
export LC_ALL=C LEAN_NUM_THREADS=1
if [[ -n "${LEAN_PATH:-}" ]]; then
  dependency_path=$LEAN_PATH
else
  dependency_path=$(cd -- "$here" && "${LAKE:-lake}" env printenv LEAN_PATH)
fi
if [[ -z "$dependency_path" ]]; then
  printf '%s\n' 'A built Mathlib library path is required.' >&2
  exit 1
fi
export LEAN_PATH="$work:$dependency_path"
modules=(LocalEnthalpy FableCorollary PositiveCanonical CubicCorollaries SignedSpeed NonnegativeEnergy)
for module in "${modules[@]}"; do cp -- "$here/$module.lean" "$work/"; done
cd -- "$work"
lean_run() { "$lean_bin" -j1 --trust=0 -DwarningAsError=true "$@"; }
printf '%s\n' "$version"
for module in "${modules[@]}"; do
  lean_run -o "$module.olean" "$module.lean"
  printf '%s\n' "Compiled $module.lean"
done
{
  for module in "${modules[@]}"; do printf 'import %s\n' "$module"; done
  for module in "${modules[@]}"; do
    awk -v prefix="$module" '/^theorem / {print "#print axioms " prefix "." $2}' "$module.lean"
  done
} > AxiomProbe.lean
lean_run AxiomProbe.lean > axioms.txt
"$python_bin" -B -W error - axioms.txt "${modules[@]}" <<'PY'
from pathlib import Path
import re
import sys

log, *modules = sys.argv[1:]
expected = {module + '.' + name for module in modules
            for name in re.findall(r'^theorem (\w+)', Path(module + '.lean').read_text(), re.M)}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
pattern = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
seen = set()
for row in Path(log).read_text().splitlines():
    match = pattern.fullmatch(row)
    if match is None:
        raise SystemExit(f'Invalid axiom report: {row}')
    name, axioms = match.groups()
    if name in seen or not set(axioms.split(', ') if axioms else []) <= allowed:
        raise SystemExit(f'Unexpected axiom report: {row}')
    seen.add(name)
    print(row)
if not expected or expected != seen:
    raise SystemExit(f'Theorem audit mismatch: {expected ^ seen}')
print(f'Audited {len(seen)} public theorems from a fresh import.')
PY
"$python_bin" -B -W error "$here/local_crossing.py" > local_crossing.json
cmp -- "$here/local_crossing.json" local_crossing.json
printf '%s\n' 'Three exact local examples reproduced byte-for-byte.'
