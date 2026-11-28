#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 ]]; then
  printf 'Usage: bash formal/replay.sh /path/to/pinned-mathlib [lean-executable]\n' >&2
  exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(cd -- "$1" && pwd)
lean=$(command -v "${2:-lean}")
lean=$(cd -- "$(dirname -- "$lean")" && pwd)/$(basename -- "$lean")
work=$(mktemp -d)
trap 'rm -r -- "${work:?}"' EXIT
export LEAN_NUM_THREADS=1 LC_ALL=C
run() { "$lean" -j1 --trust=0 -DwarningAsError=true "$@"; }
version=$(run --version)
[[ "$version" == *'version 4.24.0,'* && "$version" == *797c613eb9b6d4ec95db23e3e00af9ac6657f24b* ]]
(
  cd -- "$mathlib"
  printf '%s  %s\n' \
    42779d67b81608af8a12aa4328d2ab47ca201925b3b2bd68369587b5340bb434 lean-toolchain \
    d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8 lake-manifest.json |
    sha256sum --strict -c -
)
prebuilt="$mathlib/.lake/build/lib/lean"
deps=(
  Mathlib/Analysis/Calculus/LocalExtr/Basic
  Mathlib/Topology/ExtendFrom
  Mathlib/Topology/Order/ExtendFrom
  Mathlib/Topology/Order/Rolle
  Mathlib/Analysis/Calculus/LocalExtr/Rolle
  Mathlib/Analysis/Calculus/Deriv/MeanValue
)
test -d "$prebuilt/Mathlib"
paths=("$work" "$prebuilt")
overlay=
if [[ ! -f "$prebuilt/${deps[-1]}.olean" ]]; then
  overlay="$work/deps"
  mkdir -p -- "$overlay/Mathlib"
  cp -rs -- "$prebuilt/Mathlib/." "$overlay/Mathlib"
  paths=("$work" "$overlay" "$prebuilt")
fi
for library in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$library" ]]; then paths+=("$library"); fi
done
export LEAN_PATH="$(IFS=:; printf '%s' "${paths[*]}")"
if [[ -n "$overlay" ]]; then
  for module in "${deps[@]}"; do
    if [[ ! -f "$overlay/$module.olean" ]]; then
      mkdir -p -- "$(dirname -- "$overlay/$module.olean")"
      run --root="$mathlib" -o "$overlay/$module.olean" "$mathlib/$module.lean"
    fi
  done
fi
modules=(CardPProof QPhase QControl QHistory CardQProof)
for module in "${modules[@]}"; do cp -- "$here/$module.lean" "$work/"; done
cd -- "$work"
for module in "${modules[@]}"; do
  run -o "$module.olean" "$module.lean"
  printf 'Compiled %s\n' "$module"
done
{
  for module in "${modules[@]:1}"; do printf 'import %s\n' "$module"; done
  for module in "${modules[@]:1}"; do
    awk -v ns="$module" '/^(theorem|lemma) / {print "#print axioms " ns "." $2}' "$module.lean"
  done
} > AxiomProbe.lean
run AxiomProbe.lean > AXIOMS.log
python3 -B - <<'PY'
from pathlib import Path
import re
modules = {"QPhase", "QControl", "QHistory", "CardQProof"}
names = {
    module+"."+name
    for module in modules
    for name in re.findall(r"^(?:theorem|lemma) (\w+)",Path(module+".lean").read_text(),re.M)
}
seen = set()
for line in Path("AXIOMS.log").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
    assert m is not None,line
    name,axioms=m.groups()
    assert name not in seen and set(axioms.split(", ") if axioms else []) <= {"propext","Classical.choice","Quot.sound"},line
    seen.add(name)
assert len(seen) == 45 and seen == names, seen ^ names
print("Audited 45 Q theorems through a fresh import at trust zero.")
PY
