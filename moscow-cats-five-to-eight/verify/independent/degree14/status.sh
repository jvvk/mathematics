#!/bin/bash
cd "$(dirname "$0")"
for d in 11 12 13 14; do n=$(ls parts/${d}_*.done 2>/dev/null | wc -l); s=$(cat parts/${d}_*.surv 2>/dev/null | wc -l); echo "d=$d units $n/37 survivors_so_far $s"; done
[ -f parts/ALLDONE ] && echo ALLDONE
