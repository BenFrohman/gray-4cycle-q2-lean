#!/usr/bin/env bash
# Independent kernel (lean4lean) stage. Expects: project built, L4L = path to an
# unmodified lean4lean binary built from the pinned commit, L4L_SRC = its checkout.
set -o pipefail
mkdir -p cert-out
LOG=cert-out/lean4lean.txt
: > "$LOG"
{
  echo "stage: Independent kernel (lean4lean)"
  echo "commit: $(git rev-parse HEAD)"
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "lean4lean commit: $(git -C "$L4L_SRC" rev-parse HEAD) (unmodified)"
  echo "lean4lean lean-toolchain: $(cat "$L4L_SRC/lean-toolchain")"
  echo "lean4lean binary sha256: $(sha256sum "$L4L" | cut -d' ' -f1)"
} | tee -a "$LOG"
if [ "$(tr -d '[:space:]' < "$L4L_SRC/lean-toolchain")" != "$(tr -d '[:space:]' < lean-toolchain)" ]; then
  echo "FAIL: lean4lean toolchain does not match the project toolchain" | tee -a "$LOG"; exit 1
fi
if [ -n "$(git -C "$L4L_SRC" status --porcelain --untracked-files=no)" ]; then
  echo "FAIL: lean4lean checkout has local modifications" | tee -a "$LOG"; exit 1
fi

python3 - <<'PY' > cert-out/lean4lean-source-modules.txt
import pathlib
root = pathlib.Path(".").resolve()
mods = []
for p in root.rglob("*.lean"):
    rel = p.relative_to(root)
    if any(part.startswith(".") for part in rel.parts) or rel.name == "lakefile.lean":
        continue
    mods.append(".".join(rel.with_suffix("").parts))
print("\n".join(sorted(mods)))
PY
while read -r m; do
  [ -n "$m" ] || continue
  lake build "$m" >/dev/null || { echo "FAIL: lake build $m" | tee -a "$LOG"; exit 1; }
done < cert-out/lean4lean-source-modules.txt

# 1. Per-module replay: lean4lean re-checks every declaration of each project module.
while read -r m; do
  [ -n "$m" ] || continue
  echo "=== lean4lean -v $m ===" | tee -a "$LOG"
  lake env "$L4L" -v "$m" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ]; then echo "FAIL: lean4lean rejected or failed on $m (exit $rc)" | tee -a "$LOG"; exit 1; fi
done < cert-out/lean4lean-source-modules.txt

# 2. Fresh replay: lean4lean re-checks the module and every import (Lean core included)
#    from an empty environment. Pick a minimal set of modules whose import closure
#    covers every project module. --fresh needs a name that matches exactly one module.
python3 - <<'PY' > cert-out/lean4lean-fresh-roots.txt
import pathlib, re, subprocess
root = pathlib.Path(".").resolve()
src = {}
for p in root.rglob("*.lean"):
    rel = p.relative_to(root)
    if any(part.startswith(".") for part in rel.parts) or rel.name == "lakefile.lean":
        continue
    src[".".join(rel.with_suffix("").parts)] = p
def deps(m):
    out = subprocess.run(["lake", "env", "lean", "--deps", str(src[m])], capture_output=True, text=True, check=True).stdout
    return {x.group(1).replace("/", ".") for x in (re.search(r"\.lake/build/lib/lean/(.+)\.olean$", l) for l in out.split()) if x}
direct = {m: deps(m) & set(src) for m in src}
def closure(m):
    seen, st = {m}, [m]
    while st:
        for d in direct.get(st.pop(), ()):
            if d not in seen:
                seen.add(d); st.append(d)
    return seen
# a name is usable with --fresh only if it is not a prefix of another project module
usable = [m for m in src if not any(o != m and o.startswith(m) for o in src)]
chosen, covered = [], set()
while set(src) - covered:
    best = max(usable, key=lambda m: len(closure(m) - covered), default=None)
    if best is None or not (closure(best) - covered):
        break
    chosen.append(best); covered |= closure(best)
print("\n".join(chosen))
PY
while read -r m; do
  [ -n "$m" ] || continue
  echo "=== lean4lean -v --fresh $m ===" | tee -a "$LOG"
  lake env "$L4L" -v --fresh "$m" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
  if [ "$rc" -ne 0 ]; then echo "FAIL: lean4lean --fresh rejected or failed on $m (exit $rc)" | tee -a "$LOG"; exit 1; fi
done < cert-out/lean4lean-fresh-roots.txt

if grep -Eq 'lean4lean found a problem|uncaught exception' "$LOG"; then
  echo "FAIL: lean4lean reported a problem" | tee -a "$LOG"; exit 1
fi
python3 scripts/lean4lean_coverage.py . "$LOG" | tee cert-out/lean4lean-coverage.txt
