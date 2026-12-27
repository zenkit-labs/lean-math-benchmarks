#!/usr/bin/env bash
# Reproducible Tier-S+ verifier for zenkit-labs/lean-math-benchmarks
# Usage:
#   ./scripts/verify_all.sh <board_dir> <lean_workspace_dir> [toolchain_filter]
# Example:
#   ./scripts/verify_all.sh imo-leanproofbench /path/to/imo_lpb_v4270_workspace
#   ./scripts/verify_all.sh fate-m /path/to/FATE-Eval/lean_workspace/v4160
#   ./scripts/verify_all.sh fate-x /path/to/FATE-Eval/lean_workspace/v4160 v4.16.0
#   ./scripts/verify_all.sh fate-x /path/to/FATE-Eval/lean_workspace/v4190 v4.19.0
#   ./scripts/verify_all.sh combibench /path/to/CombiBench/lean
set -euo pipefail

if [ "$#" -lt 2 ]; then
  echo "Usage: $0 <board_dir> <lean_workspace_dir> [toolchain_filter]" >&2
  exit 2
fi

BOARD_DIR="$(cd "$1" && pwd)"
WS_DIR="$(cd "$2" && pwd)"
TC_FILTER="${3:-}"
MANIFEST="$BOARD_DIR/MANIFEST.json"

ulimit -n 65536 2>/dev/null || ulimit -n 10240 2>/dev/null || true

python3 - "$BOARD_DIR" "$WS_DIR" "$MANIFEST" "$TC_FILTER" << 'PY'
import json, subprocess, sys
from pathlib import Path

board_dir = Path(sys.argv[1])
ws_dir = Path(sys.argv[2])
manifest = json.loads(Path(sys.argv[3]).read_text())
tc_filter = sys.argv[4]

proofs = [p for p in manifest["proofs"] if not tc_filter or p["toolchain"] == tc_filter]
bugs = [b for b in manifest.get("bug_disproofs", []) if not tc_filter or b["toolchain"] == tc_filter]

print(f"Verifying {len(proofs)} proofs + {len(bugs)} bug disproofs in {board_dir.name} using {ws_dir} ...")
fails = 0
for item in proofs:
    f = board_dir / item["file"]
    r = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=str(ws_dir), capture_output=True, text=True)
    errs = [ln for ln in r.stdout.splitlines() if '"severity":"error"' in ln or '"severity": "error"' in ln]
    sorries = [ln for ln in r.stdout.splitlines() if "declaration uses 'sorry'" in ln]
    if r.returncode != 0 or errs or sorries:
        fails += 1
        print(f"  [FAIL] {item['problem_id']}: rc={r.returncode} errs={len(errs)} sorries={len(sorries)}")
for item in bugs:
    f = board_dir / item["file"]
    r = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=str(ws_dir), capture_output=True, text=True)
    errs = [ln for ln in r.stdout.splitlines() if '"severity":"error"' in ln or '"severity": "error"' in ln]
    sorries = [ln for ln in r.stdout.splitlines() if "declaration uses 'sorry'" in ln]
    if r.returncode != 0 or errs or sorries:
        fails += 1
        print(f"  [FAIL BUG] {item['uid']}: rc={r.returncode} errs={len(errs)} sorries={len(sorries)}")

print(f"DONE: {len(proofs)} proofs + {len(bugs)} bug disproofs checked, failures={fails}")
sys.exit(1 if fails else 0)
PY
