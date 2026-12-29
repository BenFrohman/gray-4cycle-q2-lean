#!/usr/bin/env python3
"""lean4lean coverage gate.

Fails (exit 1) unless every Lean source module in the repo was checked by
lean4lean, both on its own (per-module replay) and from scratch together with
all of its imports (--fresh replay of a module that imports it, directly or
transitively). Reads the combined lean4lean log, whose lines look like
"replaying <Module>" and "replaying <Module> with --fresh".

usage: lean4lean_coverage.py <repo_root> <lean4lean_log> [--exclude-dir DIR ...]
"""
import pathlib, re, subprocess, sys

def source_modules(root, excludes):
    root = pathlib.Path(root).resolve()
    mods = {}
    for p in root.rglob("*.lean"):
        rel = p.relative_to(root)
        parts = rel.parts
        if any(part.startswith(".") for part in parts):
            continue
        if parts[0] in excludes or rel.name in ("lakefile.lean",):
            continue
        mods[".".join(rel.with_suffix("").parts)] = p
    return mods

def deps(path):
    out = subprocess.run(["lake", "env", "lean", "--deps", str(path)],
                         capture_output=True, text=True, check=True).stdout
    res = set()
    for line in out.split():
        m = re.search(r"\.lake/build/lib/lean/(.+)\.olean$", line)
        if m:
            res.add(m.group(1).replace("/", "."))
    return res

def main(argv):
    if len(argv) < 3:
        print(__doc__); return 2
    root, log = pathlib.Path(argv[1]).resolve(), argv[2]
    excludes = {argv[i + 1] for i, a in enumerate(argv) if a == "--exclude-dir" and i + 1 < len(argv)}
    src = source_modules(root, excludes)
    txt = pathlib.Path(log).read_text(errors="replace")
    own = set(re.findall(r"^replaying (\S+)$", txt, re.M))
    fresh = set(re.findall(r"^replaying (\S+) with --fresh$", txt, re.M))
    # direct project imports of each fresh-checked module, from the compiled dependencies
    closure = set()
    for m in fresh:
        if m not in src:
            continue
        closure.add(m)
        stack = [m]
        while stack:
            cur = stack.pop()
            if cur not in src:
                continue
            for d in deps(src[cur]):
                if d in src and d not in closure:
                    closure.add(d); stack.append(d)
    problems = []
    if re.search(r"lean4lean found a problem|uncaught exception", txt):
        problems.append("lean4lean reported a problem (see log)")
    missing_own = sorted(set(src) - own)
    missing_fresh = sorted(set(src) - closure)
    print(f"source modules: {len(src)}  replayed by lean4lean: {len(set(src) & own)}  "
          f"covered by lean4lean --fresh: {len(set(src) & closure)}")
    print("fresh roots: " + (", ".join(sorted(fresh)) if fresh else "(none)"))
    for m in missing_own:
        problems.append(f"module NOT replayed by lean4lean: {m}")
    for m in missing_fresh:
        problems.append(f"module NOT covered by any lean4lean --fresh replay: {m}")
    if problems:
        print("FAIL: lean4lean coverage")
        for p in problems:
            print("  -", p)
        return 1
    print("PASS: every source module was checked by lean4lean, "
          "including a --fresh replay of it and all its imports")
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv))
