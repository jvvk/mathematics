#!/bin/bash
cd "$(dirname "$0")"; rm -f anneal2.jsonl
for s in 11 12 13 14 15 16; do nice timeout 260 python3 anneal2.py $s 210 > anneal2.$s.log 2>&1 & done
wait; cat anneal2.*.log
