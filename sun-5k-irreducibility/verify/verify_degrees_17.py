"""Exact modular proof for degrees 1 through 17 (Theorem 1.3 and Section 4 of the paper).
Python 3.9+ and python-flint. No network access or external data files.
"""
from flint import nmod_poly
from math import isqrt, prod
from collections import defaultdict

# Values of k, including k=0 for a complete block.
PAIRS = {11: [0],
 13: [0],
 19: [0],
 43: [0, 4],
 71: [0],
 113: [0],
 139: [0],
 167: [0, 2, 14],
 173: [0, 3, 4, 5],
 191: [0],
 227: [0],
 269: [0],
 331: [0, 5, 6],
 353: [0],
 373: [0, 22],
 379: [0, 24, 26],
 433: [0],
 449: [0],
 479: [0, 12],
 491: [0, 12],
 563: [0, 6, 9],
 587: [0, 2, 5, 6, 8, 35],
 593: [0],
 617: [0],
 641: [0, 12],
 673: [0],
 691: [0],
 719: [0],
 769: [0, 13],
 809: [0, 5],
 823: [0],
 827: [0, 3],
 853: [0],
 929: [0],
 1021: [0],
 1039: [0],
 1069: [0, 15],
 1087: [0],
 1151: [0],
 1171: [0],
 1201: [0],
 1277: [0],
 1279: [0],
 1301: [0],
 1321: [0],
 1399: [0],
 1409: [0],
 1423: [0],
 1511: [0],
 1549: [0],
 1553: [0],
 1559: [0],
 1609: [0, 12, 15],
 1663: [0],
 1669: [0],
 1709: [0],
 1741: [0],
 1753: [0],
 1789: [0, 30],
 1861: [0, 13],
 1871: [0, 34],
 1949: [0, 4, 6, 24],
 2081: [0, 10],
 2087: [0, 3, 257],
 2111: [0],
 2129: [0],
 2153: [0],
 2213: [0],
 2251: [0, 5],
 2267: [0],
 2293: [0, 3],
 2309: [0],
 2341: [0],
 2351: [0],
 2371: [0],
 2377: [0],
 2521: [0],
 2557: [0],
 2593: [0],
 2693: [0],
 2711: [0],
 2753: [0],
 2767: [0],
 2851: [0],
 2897: [0],
 2939: [0],
 2999: [0],
 3019: [0, 123],
 3023: [0],
 3089: [0, 18],
 3163: [0],
 3343: [0, 9, 138],
 3457: [0],
 3533: [0, 2, 32, 38],
 3539: [0],
 3607: [0],
 3701: [0, 5],
 3739: [0],
 3797: [0, 6, 18],
 3803: [0],
 4073: [0, 14],
 4079: [0],
 4133: [0],
 4273: [0, 10, 13],
 4583: [0],
 4603: [0, 6],
 4621: [0],
 4649: [0, 5],
 4733: [0, 6],
 4751: [0, 3],
 4909: [0, 46],
 4943: [0, 46],
 4993: [51],
 5003: [61],
 5081: [0, 60],
 5189: [0, 3],
 5387: [0],
 5477: [0, 39],
 5483: [0, 24, 41],
 5623: [0, 54],
 5651: [0, 23],
 5743: [0],
 6883: [0, 39],
 6991: [0],
 7039: [0, 24],
 7561: [0],
 7583: [0],
 8263: [0],
 8467: [0],
 8573: [0],
 8609: [0, 15],
 8731: [0],
 8803: [0],
 9029: [0],
 9239: [12],
 9257: [12, 15, 19],
 9277: [0, 18],
 9281: [19, 20],
 9497: [12],
 9587: [11],
 9743: [0, 17],
 9803: [18],
 9851: [14],
 9929: [15, 17],
 9967: [17],
 10177: [12, 19, 29],
 10369: [12, 26],
 10463: [11, 13],
 10531: [14, 22],
 10567: [12, 22],
 11251: [0, 9],
 11261: [0],
 11279: [14],
 11299: [9, 36],
 11681: [0, 7, 15, 25],
 11777: [0, 11],
 11827: [0],
 11831: [0],
 11887: [0, 20, 24],
 11927: [0, 10, 12, 13, 18, 19],
 11953: [12],
 12157: [18],
 14737: [0],
 14797: [0, 6, 10],
 19559: [0],
 19583: [0],
 24919: [0],
 25127: [0],
 25153: [0],
 25247: [0],
 25339: [0],
 26993: [0],
 28429: [18],
 28541: [19],
 30113: [9],
 30389: [0],
 30893: [3],
 31379: [0],
 32251: [0],
 32363: [0],
 32369: [0],
 32491: [0],
 36209: [0]}
START = 10**6 + 1
MAX_D = 17

def require(claim, detail):
    if not claim:
        raise ArithmeticError(detail)

def sums_for(f, p):
    # Bits are all sums <=17 of the irreducible degrees, with unlimited copies.
    x = nmod_poly([0,1],p)
    bits = 1
    window = (1 << (MAX_D+1))-1
    for j in range(1,min(MAX_D,f.degree())+1):
        if bits & (1 << j):
            continue
        if f.gcd(x.pow_mod(p**j, f)-x).degree():
            # As j was not reachable, no proper divisor of j was present.
            for _ in range(MAX_D//j):
                bits |= bits << j
            bits &= window
    return bits

def modular_tests():
    missing = {}
    for p,values in PAIRS.items():
        m = p//5
        require(p>5 and all(p%i for i in range(2,isqrt(p)+1)),p)
        require(values==sorted(set(values)) and values[0]>=0 and values[-1]<m,(p,values))
        # Direct factorial table. Each index is strictly below p.
        fac=[1]
        for i in range(1,5*m+1):
            fac.append(fac[-1]*i%p)
        a=[fac[5*i]*pow(fac[i],-5,p)%p for i in range(m+1)]
        base=sums_for(nmod_poly(a,p),p)
        for k in values:
            aux=sums_for(nmod_poly(a[:k+1],p),p)
            result=0
            for j in range(MAX_D+1):
                if aux & (1<<j):
                    result |= base<<j
            missing[p,k]={d for d in range(1,MAX_D+1) if not result & (1<<d)}
    return missing

def verify_intervals(missing,d):
    end=10**max(46,4*d+2)
    events=defaultdict(list)
    events[START]=[]
    events[end]=[]
    for (p,k),excluded in missing.items():
        if d not in excluded:
            continue
        m=p//5
        q=p
        while True:
            first=k*q+m*((q-1)//(p-1))
            last=(k+1)*q-1
            if first>=end:
                break
            if last>=START:
                events[max(first,START)].append(p)
                events[min(last+1,end)].append(-p)
            q*=p
    active=set()
    points=sorted(events)
    minimum=None
    require(points[0]==START and points[-1]==end,'endpoints')
    for left,right in zip(points,points[1:]):
        for key in sorted(events[left]):
            if key<0:
                active.remove(-key)
            else:
                require(key not in active,('repeated prime',key,left))
                active.add(key)
        value=prod(active)
        require(value>3125**d,('uncovered',left,right,d,value))
        if minimum is None or value<minimum[0]:
            minimum=(value,left,right)
    require(3125**d*6*d*200<end,('large N',d))
    v,a,b=minimum
    print(f'd={d}: {len(points)-1} intervals. Minimum product {v} on [{a},{b}), threshold {3125**d}.', flush=True)

def main():
    missing=modular_tests()
    print(len(PAIRS),'distinct primes;',len(missing),'pairs. Max prime',max(PAIRS),flush=True)
    for d in range(1,MAX_D+1):
        verify_intervals(missing,d)
    print('All modular interval and large-index inequalities passed.')

if __name__=='__main__':
    main()
