#!/bin/sh
# Theorem 2 stage B, all phases, sequential, single core, resumable. Status: sh run_thm2_all.sh status
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}   # set PYTHON to an interpreter with ortools
if [ "$1" = status ]; then "$PY" thm2_check.py status; "$PY" thm2_split.py status; exit 0; fi
set -e
echo "phase 1: split + dlx on the four-star cases 59..738"; "$PY" thm2_split.py run 59 738
echo "phase 2: CP-SAT on whole cases (resumes)"; "$PY" thm2_check.py run
echo "phase 3: split + dlx on the three-star cases CP-SAT left unknown"
for i in $("$PY" -c "
import json,glob
print(' '.join(str(r['case']) for r in map(lambda f: json.load(open(f)), sorted(glob.glob('progress-thm2/case-*.json'))) if r['k']==3 and r['verdict']!='infeasible'))"); do
  "$PY" thm2_split.py run $i $i
done
echo "all phases done"
