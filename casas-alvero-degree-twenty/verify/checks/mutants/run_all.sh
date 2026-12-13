#!/bin/sh
# Rerun every mutation suite with the archived runner, one at a time.
# Usage (from this folder): sh run_all.sh ; status: cat progress.txt
# A fresh run by default: an existing progress.txt is moved to prev_logs/ first, so every suite runs.
# RESUME=1 sh run_all.sh resumes an interrupted run: a suite recorded with exit=0 is skipped; a failed one runs again.
# Exit status: 0 only if every suite exited 0. The archived results of the last complete run are in prev_logs/.
cd "$(dirname "$0")" || { echo "FAILED: cannot enter the suite folder"; exit 1; }
if [ "${RESUME:-0}" = 1 ]; then
  touch progress.txt || { echo "FAILED: cannot open progress.txt"; exit 1; }
else
  if [ -e progress.txt ]; then
    mkdir -p prev_logs && mv progress.txt "prev_logs/progress_$(date +%Y%m%d_%H%M%S).txt" \
      || { echo "FAILED: cannot archive the old progress.txt; nothing run"; exit 1; }
  fi
  : > progress.txt || { echo "FAILED: cannot create progress.txt"; exit 1; }
fi
for t in check*.toml; do
  s=${t%.toml}
  [ "${RESUME:-0}" = 1 ] && grep -q "^$s exit=0 " progress.txt && continue
  start=$(date +%s)
  timeout 7200 python3 -I mutate.py "$t" > "$s.log" 2>&1; rc=$?
  echo "$s exit=$rc $(( $(date +%s) - start ))s $(tail -1 "$s.log")" >> progress.txt
done
n=$(ls check*.toml | wc -l | tr -d ' ')
ok=$(for t in check*.toml; do grep -q "^${t%.toml} exit=0 " progress.txt && echo x; done | wc -l | tr -d ' ')
if [ "$ok" = "$n" ]; then echo "ALL-DONE: $ok of $n suites exit 0" | tee -a progress.txt; exit 0; fi
echo "FAILED: only $ok of $n suites exit 0" | tee -a progress.txt; exit 1
