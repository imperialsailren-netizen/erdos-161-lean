#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Module headers, line caps, and anti-cheat scan ==="
python3 - <<'PY'
import pathlib, re, sys

root = pathlib.Path(".")
all_lean = [root / "Challenge.lean", root / "Solution.lean", root / "Erdos161.lean"] + sorted((root / "Erdos161").glob("*.lean"))
proof_lean = [root / "Solution.lean", root / "Erdos161.lean"] + sorted((root / "Erdos161").glob("*.lean"))

banned_lean = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\baxiom\b", "axiom"),
    (r"\bopaque\b", "opaque"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"@\[extern\b", "@[extern"),
    (r"\bunsafe\b", "unsafe"),
    (r"Lean\.ofReduceBool", "Lean.ofReduceBool"),
    (r"Lean\.trustCompiler", "Lean.trustCompiler"),
]
internal_raw = ["MathReward", "Erdos161Spec", "Plan node", "homelab", "harness", "SmokeTest"]

def strip_lean(src: str) -> str:
    out, i, n, depth, in_str = [], 0, len(src), 0, False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-": depth += 1; i += 2
            elif src[i:i+2] == "-/": depth -= 1; i += 2
            else:
                if src[i] == "\n": out.append("\n")
                i += 1
            continue
        if in_str:
            if src[i] == "\\" and i + 1 < n: i += 2; continue
            if src[i] == '"': in_str = False
            i += 1; continue
        if src[i] == '"': in_str = True; i += 1; continue
        if src[i:i+2] == "/-": depth = 1; i += 2; continue
        if src[i:i+2] == "--":
            while i < n and src[i] != "\n": i += 1
            continue
        out.append(src[i]); i += 1
    return "".join(out)

for f in all_lean:
    raw = f.read_text(encoding="utf-8")
    lines = raw.count("\n") + int(bool(raw) and not raw.endswith("\n"))
    if not raw.startswith("module\n") and not raw.startswith("module\r\n"):
        print(f"FAIL: missing module header on line 1 of {f}", file=sys.stderr)
        sys.exit(1)
    if lines > 10_000:
        print(f"FAIL: {f} exceeds 10,000 lines ({lines})", file=sys.stderr)
        sys.exit(1)
    for tok in internal_raw:
        if tok in raw:
            print(f"FAIL: internal token {tok!r} found in {f}", file=sys.stderr)
            sys.exit(1)

chal_text = (root / "Challenge.lean").read_text(encoding="utf-8")
chal_lines = chal_text.count("\n") + int(bool(chal_text) and not chal_text.endswith("\n"))
chal_bytes = len(chal_text.encode("utf-8"))
if chal_lines > 1000 or chal_bytes > 100 * 1024:
    print(f"FAIL: Challenge.lean exceeds limits ({chal_lines} lines, {chal_bytes} bytes)", file=sys.stderr)
    sys.exit(1)
for line in chal_text.splitlines():
    if re.match(r"^(?:public\s+)?import\s+", line):
        mod = re.sub(r"^(?:public\s+)?import\s+", "", line).strip()
        if not mod.startswith("Mathlib."):
            print(f"FAIL: Challenge.lean has non-Mathlib submodule import {mod!r}", file=sys.stderr)
            sys.exit(1)

for f in proof_lean:
    cleaned = strip_lean(f.read_text(encoding="utf-8"))
    for pat, label in banned_lean:
        if re.search(pat, cleaned):
            print(f"FAIL: banned Lean token {label!r} found in {f}", file=sys.stderr)
            sys.exit(1)

print(f"STATIC_SCAN_OK: {len(all_lean)} module files clean ({len(proof_lean)} proof files zero-sorry)")
PY

echo "=== 2. Build libraries Erdos161, Challenge, Solution ==="
lake build Erdos161 Challenge Solution

echo "=== 3. Type & axiom audit on all 8 Solution theorems ==="
CHECK_OUT="$(lake env lean --stdin <<'LEOF'
import Erdos161.Spec
import Solution

example : Erdos161.Spec.TargetStmtUpperBound := @Erdos161.upper_bound
example : Erdos161.Spec.TargetStmtT3 := @Erdos161.t3_unconditional
example : Erdos161.Spec.TargetStmtCFS08LowerBound := @Erdos161.cfs08_lower_bound
example : Erdos161.Spec.TargetStmtT4Window := @Erdos161.t4_window
example : Erdos161.Spec.TargetStmtAllTWindow := @Erdos161.all_t_window
example : (∀ d : ℕ, 2 ≤ d → Erdos161.Spec.HypergraphNikiforovAt 2 d) := @Erdos161.nikiforov_graphs
example : (∀ t : ℕ, 2 ≤ t → Erdos161.Spec.HypergraphNikiforovAt t t) := @Erdos161.erdos_1964_diagonal
example : (Erdos161.Spec.HypergraphNikiforovConjecture → Erdos161.Spec.TargetStmt) :=
  @Erdos161.of_hypergraph_nikiforov

#print axioms Erdos161.upper_bound
#print axioms Erdos161.t3_unconditional
#print axioms Erdos161.cfs08_lower_bound
#print axioms Erdos161.t4_window
#print axioms Erdos161.all_t_window
#print axioms Erdos161.nikiforov_graphs
#print axioms Erdos161.erdos_1964_diagonal
#print axioms Erdos161.of_hypergraph_nikiforov
LEOF
)"
echo "$CHECK_OUT"

python3 - "$CHECK_OUT" <<'PY'
import re, sys

out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
theorems = [
    "Erdos161.upper_bound",
    "Erdos161.t3_unconditional",
    "Erdos161.cfs08_lower_bound",
    "Erdos161.t4_window",
    "Erdos161.all_t_window",
    "Erdos161.nikiforov_graphs",
    "Erdos161.erdos_1964_diagonal",
    "Erdos161.of_hypergraph_nikiforov",
]
if re.search(r"uses 'sorry'|sorryAx", out, re.I):
    print("FAIL: sorry/sorryAx detected in verification output", file=sys.stderr)
    sys.exit(1)
for thm in theorems:
    m_none = re.search(re.escape(thm) + r"\s+does not depend on any axioms", out)
    m_some = re.search(re.escape(thm) + r"['\s]+depends on axioms:\s*\[([^\]]+)\]", out)
    if not m_none and not m_some:
        print(f"FAIL: missing #print axioms output for {thm}", file=sys.stderr)
        sys.exit(1)
    if m_some:
        axioms = [a.strip() for a in m_some.group(1).split(",") if a.strip()]
        bad = [a for a in axioms if a not in allowed]
        if bad:
            print(f"FAIL: disallowed axioms in {thm}: {bad}", file=sys.stderr)
            sys.exit(1)
        print(f"AXIOMS_OK ({thm}): {axioms}")
    else:
        print(f"AXIOMS_OK ({thm}): []")
PY

echo "=== 4. Check Erdos161 root bundle export ==="
lake env lean --stdin <<'LEOF'
import Erdos161
example : Erdos161.Spec.TargetStmtNikiforovReduction := @Erdos161.nikiforov_reduction
#print axioms Erdos161.nikiforov_reduction
LEOF

echo "ALL_VERIFIED_OK"
