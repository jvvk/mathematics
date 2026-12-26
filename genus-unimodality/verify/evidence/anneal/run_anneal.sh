#!/bin/bash
# six bounded searches, 150 s each; all exit on their own (timeout is a second guard)
cd "$(dirname "$0")"; rm -f anneal.jsonl
for cfg in "1 1.5 60" "2 3 80" "3 6 120" "4 12 200" "5 1e9 150" "6 0.8 60"; do
  nice timeout 200 python3 anneal.py $cfg 150 > anneal.$(echo $cfg | cut -d' ' -f1).log 2>&1 &
done
wait
cat anneal.*.log
