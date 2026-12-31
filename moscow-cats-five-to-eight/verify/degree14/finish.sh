#!/bin/bash
set -euo pipefail
python3 last.py
python3 verifyweights.py
python3 top.py
python3 fourier.py a10 a11 a12 a13 a14 a15 a16 a17 a19 > fourier.log
clang++ -std=c++17 -O3 subenergy.cpp -o subenergy
clang++ -std=c++17 -O3 crt.cpp -o crt
(
 ./subenergy 5 10 < direct10
 ./subenergy 11 11 < direct11
 ./crt < direct12
 ./subenergy 13 13 < direct13
 ./subenergy 7 14 < direct14
 ./subenergy 5 15 < direct15
 ./subenergy 8 16 < direct16
 ./subenergy 17 17 < direct17
 ./subenergy 19 19 < direct19
) > direct.log
python3 - <<'PY'
from collections import Counter
m=Counter()
for row in open("fourier.log"):
    k,_,status,_=row.split(" ",3)
    if status=='False':m[int(k)]+=1
for row in open("direct.log"):
    _,p,k,T,E,status=row.split()
    assert status=="excluded" and int(E)>(int(k)-1)*int(T)
    m[int(k)]-=1
assert all(v==0 for v in m.values())
print("All remaining modular cases excluded")
PY
