import itertools as it
def feasible(T):
    H=sorted(set(sum(T,())))
    types=list(it.product(T,repeat=len(H)))
    for X in types:
        for Y in types:
            if all(not ((i==c and j==b) or (i==d and j==a))
                   for i,(a,b) in zip(H,X) for j,(c,d) in zip(H,Y)):
                return X,Y
total_distinctfail=0
for k in range(1,5):
    for r in (1,2,3):
        tested=failed=distinctfail=0
        for T in it.combinations(list(it.product(range(k),repeat=2)),r):
            if set(sum(T,()))!=set(range(k)): continue
            tested+=1
            if not feasible(T):
                failed+=1
                if all(len(set(t))>=2 for t in zip(*T)):
                    distinctfail+=1
                    if distinctfail<=2: print('exception',T)
        total_distinctfail+=distinctfail
        if tested:print(k,r,tested,failed,distinctfail)
# Expected: no failure among type sets whose starts are not all equal and whose ends are not all equal.
import sys
if total_distinctfail!=0:
    print("FAIL: a type set with distinct starts and ends has no valid choice", file=sys.stderr)
    sys.exit(1)
