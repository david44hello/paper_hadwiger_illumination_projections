#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 - <<'PY'
import json
import pathlib
import re

targets = json.loads(pathlib.Path("comparator.json").read_text())["theorem_names"]
checks = pathlib.Path("PrintAxioms.lean").read_text()
if len(set(targets)) != len(targets) or not targets:
    raise SystemExit("The target list is empty or contains duplicates")
for pattern in (r"^#print axioms (\S+)$", r"^#check @(\S+)$"):
    if re.findall(pattern, checks, re.M) != targets:
        raise SystemExit("The axiom inventory and comparison disagree")
for path in pathlib.Path(".").glob("**/*.lean"):
    if ".lake" in path.parts or path == pathlib.Path("Challenge.lean"):
        continue
    if re.search(r"\b(sorry|admit|unsafe|native_decide|implemented_by|extern|csimp|debug\.skipKernelTC)\b|^\s*((private|public|protected|noncomputable)\s+)*axiom\s", path.read_text(), re.M):
        raise SystemExit(f"Unexpected proof token in {path}")
print(f"Found {len(targets)} distinct targets")
PY
lake build Projection
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean PrintAxioms.lean | tee "$log"
python3 - "$log" <<'PY'
import json
import pathlib
import re
import sys

targets = json.loads(pathlib.Path("comparator.json").read_text())["theorem_names"]
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", pathlib.Path(sys.argv[1]).read_text(), re.S)
if [name for name, _ in reports] != targets:
    raise SystemExit("Missing or out-of-order axiom report")
for name, dependencies in reports:
    if set(map(str.strip, dependencies.split(","))) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom list for {name}")
print(f"All {len(targets)} declarations checked")
PY
