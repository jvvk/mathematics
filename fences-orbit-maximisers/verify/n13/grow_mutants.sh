#!/bin/zsh
# each mutant of grow.cpp must change the class count at n=9, T=5000 (true value 2196, exhaustive) 
B=$(brew --prefix nauty); W=$(mktemp -d); fail=0
run(){ clang++ -O2 -std=c++17 -I$B/include $1 -o $W/$2 $B/lib/libnauty.a 2>/dev/null || { echo "$2 COMPILE FAIL"; fail=1; return }; gentreeg -p -q 9 | $W/$2 9 5000 2 2>/dev/null | sed -n 's/^TOTAL //p'; }
[[ $(run grow.cpp control) == 2196 ]] && echo "control 2196 ok" || { echo "control FAILED"; fail=1 }
mut(){ sed "$2" grow.cpp > $W/$1.cpp; cmp -s grow.cpp $W/$1.cpp && { echo "$1 NOT APPLIED"; fail=1; return }; r=$(run $W/$1.cpp $1); [[ $r != 2196 && -n $r ]] && echo "$1 rejected ($r)" || { echo "$1 SURVIVED ($r)"; fail=1 }; }
mut one_orientation 's/unsigned o=j&((1u<<(n-1))-1);/unsigned o=0;/'
mut no_growth 's/fr.swap(nw);/fr.clear();/'
mut no_down_check 's/||(d\[x\]&~d\[y\]))continue/)continue/'
mut no_up_check 's/ok=false; if(!ok)continue;/ok=true;/'
mut strict_threshold 's/if(ext(q)>=T)/if(ext(q)>=T+T\/20)/'
mut no_closure 's/if(d\[v\]>>k&1)d\[v\]|=d\[k\];/;/'
mut canon_off 's/P q=canon(d,A);/P q=d;canon(d,A);/'
rm -rf $W; [[ $fail == 0 ]] && echo "ALL REJECTED" || { echo FAILED; exit 1 }
