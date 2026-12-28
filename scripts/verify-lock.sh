#!/usr/bin/env bash
# Author: Benjamin Stanley Frohman
# SPDX-License-Identifier: Apache-2.0
#
# Truth Gate for gray-4cycle-q2-lean.
# Exit 0 = pass. Exit 1 = reject.
set -uo pipefail
cd "$(dirname "$0")/.."

fail() { echo "TRUTH GATE: REJECT $1"; exit 1; }
pass() { echo "[PASS] $1"; }

echo "== Truth Gate: gray-4cycle-q2-lean"

[ -f Semantics.lean ] || fail missing-semantics
[ -f truth-gate.lock.json ] || fail missing-lock
[ -f paper/main.tex ] || fail missing-paper
[ -f VerifyAxioms.lean ] || fail missing-verify-axioms

echo "== forbidden proof terms"
if grep -RInE --include='*.lean' '\b(sorry|admit|native_decide)\b' . --exclude-dir=.lake; then
  fail "sorry, admit, or native_decide present"
fi
pass "zero sorry, zero admit, zero native_decide"

echo "== wording hygiene"
BAN="$(printf '%s|%s|%s' 'appro''ved' 'pend''ing' 'await''ing')"
if grep -RIniE --exclude-dir=.lake --exclude-dir=.git "$BAN" .; then
  fail "disallowed wording present"
fi
pass "wording hygiene clean"

echo "== paper_claim independence and correspondence shape"
python3 - <<'PY' || exit 1
import hashlib, json, re, sys

def die(m):
    print("TRUTH GATE: REJECT " + m)
    sys.exit(1)

sem = open("Semantics.lean", encoding="utf-8").read()
lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
paper = open("paper/main.tex", encoding="utf-8").read()
paper_sha = hashlib.sha256(paper.encode()).hexdigest()

m = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S)
if not m:
    die("missing-paper-transcription-region")
region = m.group(1)
code = re.sub(r"/-.*?-/", "", region, flags=re.S)
code = re.sub(r"--[^\n]*", "", code)
if re.search(r"\bformal_claim\b", code):
    die("alias: paper transcription mentions formal_claim")
if "def paper_claim" not in region:
    die("missing-paper_claim")
print("[PASS] paper_claim is independent of formal_claim")

cm = re.search(r"theorem intended_correspondence\s*:\s*formal_claim\s*↔\s*paper_claim\s*:=\s*(.*?)(?=\n/--|\ntheorem |\nend )", sem, re.S)
if not cm:
    die("missing-intended_correspondence")
body = cm.group(1)
if re.search(r"\b(Iff\.rfl|rfl)\b", body):
    die("correspondence proved by Iff.rfl or rfl")
print("[PASS] intended_correspondence is not Iff.rfl or rfl")

if "paper/main.tex" not in region:
    die("paper path missing from paper_claim doc comment")
if paper_sha not in sem:
    die("paper sha256 missing from Semantics.lean")
if lock.get("paper", {}).get("sha256") != paper_sha:
    die("lock paper sha256 mismatch")
print("[PASS] paper SHA-256 matches Semantics.lean and truth-gate.lock.json: " + paper_sha)

# verbatim quote: the Main Theorem body must occur in the doc comment
qm = re.search(r"\\label\{thm:main\}\n(.*?)\\end\{theorem\}", paper, re.S)
if not qm:
    die("main theorem not found in paper")
quote = qm.group(1).strip()
doc = region
for para in [p.strip() for p in quote.split("\n\n") if p.strip()]:
    if para not in doc:
        die("quote paragraph missing from paper_claim doc comment: " + para[:80])
print("[PASS] verbatim Main Theorem quote is present in the paper_claim doc comment")

status = lock.get("lock", {}).get("status")
if status != "locked":
    die("lock status is not locked")
print("[PASS] truth-gate.lock.json status is locked")

def norm(s):
    return hashlib.sha256(re.sub(r"\s+", " ", s).strip().encode()).hexdigest()

fm = re.search(r"def formal_claim : Prop :=(.*?)(?=\ntheorem formal_claim_proved)", sem, re.S)
pm = re.search(r"def paper_claim : Prop :=(.*?)(?=\n-- END PAPER TRANSCRIPTION)", sem, re.S)
if not fm or not pm:
    die("missing claim definitions")
if lock.get("formalClaimSha256") != norm(fm.group(1)):
    die("formal_claim hash mismatch")
if lock.get("paperClaimSha256") != norm(pm.group(1)):
    die("paper_claim hash mismatch")
print("[PASS] locked statement hashes match")
PY

echo "== lake build"
lake build Gray4Cycle Semantics VerifyAxioms || fail "lake build failed"
pass "lake build"

echo "== axiom audit"
AXLOG=$(mktemp /tmp/gray-axioms.XXXXXX)
lake env lean VerifyAxioms.lean > "$AXLOG" 2>&1 || { cat "$AXLOG"; fail "VerifyAxioms failed"; }
cat "$AXLOG"
if grep -E "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|axiom " "$AXLOG" | grep -v "depends on axioms"; then
  fail "nonstandard axiom"
fi
python3 - "$AXLOG" <<'PY' || exit 1
import re, sys
text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [l for l in text.splitlines() if "depends on axioms" in l or "does not depend on any axioms" in l]
if len(lines) < 20:
    print("TRUTH GATE: REJECT too few axiom reports:", len(lines))
    sys.exit(1)
bad = []
for l in lines:
    m = re.search(r"depends on axioms: \[(.*)\]", l)
    if not m:
        continue
    axs = [a.strip() for a in m.group(1).split(",") if a.strip()]
    if any(a not in allowed for a in axs):
        bad.append(l)
if bad:
    print("TRUTH GATE: REJECT nonstandard axioms")
    print("\n".join(bad))
    sys.exit(1)
if "intended_correspondence" not in text:
    print("TRUTH GATE: REJECT intended_correspondence not audited")
    sys.exit(1)
print("[PASS] axiom whitelist on %d declarations" % len(lines))
PY

echo "== kernel replay"
if command -v leanchecker >/dev/null 2>&1 || [ -x "$(dirname "$(lake env which lean)")/leanchecker" ]; then
  CHECKER=$(lake env which leanchecker 2>/dev/null || true)
  if [ -z "$CHECKER" ]; then
    CHECKER="$(dirname "$(lake env which lean)")/leanchecker"
  fi
  for mod in Gray4Cycle Gray4Cycle.Hypercube Gray4Cycle.KleinV4 Gray4Cycle.Parity Gray4Cycle.DiscreteCurl Gray4Cycle.TannerLDPC Semantics VerifyAxioms; do
    if lake env leanchecker "$mod" >/tmp/gray-leanchecker.out 2>&1; then
      echo "[PASS] leanchecker $mod"
    else
      cat /tmp/gray-leanchecker.out
      fail "leanchecker $mod"
    fi
  done
else
  echo "[INFO] leanchecker not available"
fi

echo "TRUTH GATE: PASS"
