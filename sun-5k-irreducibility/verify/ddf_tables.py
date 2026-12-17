"""Independent table of small factor degrees of H_p = P_m mod p (m = p//5) and of P_k mod p for k < KMAX.

For each prime 7 <= p <= PMAX writes one JSON line to ddf_tables.jsonl:
  {"p": p, "H": [degrees j<=17 of irreducible factors of H_p], "P": {k: [...]} }
Method: coefficients by the ratio recurrence, squarefree part f/gcd(f,f'), then standard
distinct-degree factorisation with Frobenius iteration. Resumable: primes already in the file are skipped.
Usage: python3 ddf_tables.py [PMAX] [KMAX]     status: python3 ddf_tables.py --status
"""
import json, sys, os, time
from flint import nmod_poly

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ddf_tables.jsonl")
DMAX = 17

def primes_upto(n: int) -> list[int]:
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def coeffs(p: int, m: int) -> list[int]:
    a = [1]
    for j in range(1, m + 1):
        num = 1
        for i in range(5):
            num = num * (5*j - i) % p
        a.append(a[-1] * num * pow(j, -5, p) % p)
    return a

def small_degrees(f: nmod_poly, p: int) -> list[int]:
    """Degrees j <= DMAX of irreducible factors of f over F_p (deg f < p, so f' != 0)."""
    if f.degree() < 1: return []
    g = f / f.gcd(f.derivative())          # squarefree: multiplicities < p since deg f < p
    x = nmod_poly([0, 1], p)
    X = x
    out = []
    for j in range(1, DMAX + 1):
        if g.degree() < j: break
        X = X.pow_mod(p, g)                 # X = x^(p^j) mod g
        h = g.gcd(X - x)
        if h.degree() > 0:
            assert h.degree() % j == 0
            out.append(j)
            g = g / h
            X = X % g if g.degree() > 0 else X
    return out

def done_primes() -> set[int]:
    if not os.path.exists(OUT): return set()
    return {json.loads(l)["p"] for l in open(OUT) if l.strip()}

def main() -> None:
    if "--status" in sys.argv:
        d = done_primes(); print(len(d), "primes done, max", max(d) if d else None); return
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    done = done_primes()
    todo = [p for p in primes_upto(pmax) if p >= 7 and p not in done]
    t0 = time.time()
    with open(OUT, "a") as fh:
        for n, p in enumerate(todo, 1):
            m = p // 5
            a = coeffs(p, m)
            assert all(c % p for c in a)          # 5j < p: no coefficient vanishes
            rec = {"p": p, "H": small_degrees(nmod_poly(a, p), p),
                   "P": {k: small_degrees(nmod_poly(a[:k+1], p), p) for k in range(1, min(m, kmax + 1))}}
            fh.write(json.dumps(rec) + "\n"); fh.flush()
            if n % 200 == 0:
                print(f"{n}/{len(todo)} p={p} {time.time()-t0:.0f}s", flush=True)
    print("done", len(todo), f"{time.time()-t0:.0f}s")

if __name__ == "__main__":
    main()
