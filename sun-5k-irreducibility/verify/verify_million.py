"""Theorem 1.2, range III (Propositions 5.3 and 5.4, Lemma 5.5 of the paper).
Requires python-flint and the companion file verify_prime_intervals.py.
All prime lists are fixed. Arithmetic used in the proof is exact.
"""
from flint import nmod_poly
from verify_prime_intervals import prime, factor_degrees

LOW, HIGH = 140237, 1000000
PASSES = (
[
    13049, 14051, 13063, 12323, 12437, 14341, 12263, 12517, 12647, 12619,
    13411, 13721, 12479, 13093, 13229, 13469, 13259, 14011, 13829, 14249,
    12601, 14387, 14221, 12281, 13633, 13613, 14083, 12553, 12539, 13399,
    13151, 12391, 14071, 12049, 12953, 13669, 13159, 13757, 13421, 13967,
],
[
    7039, 7109, 6961, 6397, 6803, 6569, 6473, 6977, 6703, 6337,
    6991, 6491, 6869, 6301, 7057, 6761, 6563, 6899, 6997, 6733,
    7001, 6827, 6691, 6599, 6361, 6959, 6329, 7127, 6949, 6967,
    6971, 6719, 6449, 6553, 6841, 6577, 6763, 7027, 6353, 6607,
    6883, 6917, 6829, 6983, 6427, 6791, 6673, 7019, 6481, 6833,
],
[
    3547, 4217, 4157, 4259, 3733, 4001, 4093, 4051, 4567, 4211,
    4337, 4127, 4159, 3527, 4013, 4391, 3557, 3923, 4261, 4409,
    4133, 3739, 3779, 3931, 4357, 3581, 4297, 4493, 3727, 4231,
    4507, 4271, 4549, 4441, 3631, 4057, 4021, 3947, 3673, 4457,
    3677, 4483, 4079, 4373, 3889, 3989, 3643, 4153, 4339, 3671,
],
)
TESTS = [
    8039, 7757, 7121, 10141, 7789, 10601, 9511, 7879, 9587, 7331,
    9839, 7573, 9349, 6869, 10369, 11299, 7817, 10433, 11699, 8597,
    11257, 7207, 9319, 7673, 7103, 11483, 11353, 10067, 7393, 7309,
    9613, 8803, 6967, 9619, 9697, 9419, 8563, 10723, 9833, 10883,
    6977, 8627, 8431, 8447, 8219, 8623, 9521, 10247, 8179, 9767,
    7577, 10903, 7901, 10181, 9973, 9311, 10667, 7919, 10169, 7841,
    7523, 9601, 9931, 9377, 8821, 8581, 11093, 9949, 10939, 9403,
    10691, 9907, 7039, 10259, 7927, 7937, 7643, 7681, 9733, 7963,
    8849, 8089, 10357, 8837, 8329, 8069,
]


def blocks(p):
    """t = N-kp, with p < 5t and 5t+4 < 2p."""
    for k in range(LOW//p, HIGH//p + 1):
        start = max(LOW, k*p + p//5 + 1)
        end = min(HIGH, k*p + (2*p-5)//5)
        if start <= end:
            yield k, start, end


def check_prime(p, cap):
    if not (prime(p) and cap+4 < p < LOW and 5*HIGH < p*p):
        raise ArithmeticError((p, cap))


def reduce_bound():
    # The first bound follows from Proposition 5.3 of the paper.
    cap = 12000
    for group in PASSES:
        covered = bytearray(HIGH-LOW+1)
        upper = 0
        for p in group:
            check_prime(p, cap)
            for k, start, end in blocks(p):
                upper = max(upper, end-k*p+4*k)
                covered[start-LOW:end-LOW+1] = bytes([1])*(end-start+1)
        if not all(covered) or upper >= cap:
            raise ArithmeticError('Incomplete degree bound')
        cap = upper
        print('Degree bound', cap, 'with', len(group), 'primes', flush=True)
    return cap


def block_data(p):
    # Direct factorial valuations and unit parts through the second block.
    # This computes V from a_(p+r) independently of the harmonic-sum formula.
    M = p*p
    last = (2*p)//5
    a = [1]
    exponent, unit = 0, 1
    for n in range(1, p+last+1):
        for j in range(5*n-4, 5*n+1):
            if j % p == 0:
                exponent += 1
                j //= p
            unit = unit*j % M
        u = n
        if u % p == 0:
            exponent -= 5
            u //= p
        if exponent < 0:
            raise ArithmeticError(n)
        unit = unit*pow(u, -5, M) % M
        a.append(unit*pow(p, exponent, M) % M)
    inv = pow(120, -1, M)
    v = [(a[p+r]*inv - a[r]) % M for r in range(last+1)]
    if any(x % p for x in v):
        raise ArithmeticError('Incorrect block relation')
    return a[:last+1], nmod_poly(a[:last+1], p), nmod_poly([x//p for x in v], p)


def initial_remainder(p, k, data):
    """Return Q mod p, C_m, the tail multiplier and x inverse mod Q."""
    a, U, V = data
    m = p//5
    M = p*p
    if not 1 <= k <= m or not a[k] % p:
        raise ArithmeticError((p, k))
    Q2 = nmod_poly(a[:k+1], M)
    X2 = nmod_poly([0, 1], M)
    xp = X2.pow_mod(p, Q2)
    remainder = Q2.compose_mod(xp, Q2)
    if any(int(z) % p for z in remainder.coeffs()):
        raise ArithmeticError('Frobenius remainder')
    quotient = nmod_poly([int(z)//p for z in remainder.coeffs()], p)
    Q = nmod_poly(a[:k+1], p)
    X = nmod_poly([0, 1], p)
    derivative = (X*Q.derivative()).pow_mod(p, Q)
    all_terms = ((U % Q)*quotient + (V % Q)*derivative) % Q
    delta = a[k]*(5*k+1) % p
    tail = nmod_poly([0] + [v//p for v in a[m+1:]], p)
    inv = -Q.right_shift(1)
    C = (all_terms*inv.pow_mod(k*p+m, Q) - delta*tail) % Q
    return Q, C, delta, inv


def verify():
    cap = reduce_bound()
    # Bit d denotes that the smaller factor could still have degree d.
    candidates = [(1 << (cap+1))-2] * (HIGH-LOW+1)
    remaining = len(candidates)
    for p in TESTS:
        check_prime(p, cap)
        m = p//5
        degrees = factor_degrees(p, m)
        mask = 1  # empty subset
        for r in degrees:
            mask |= mask << r
        data = block_data(p)
        for k, start, end in blocks(p):
            if not any(candidates[start-LOW:end-LOW+1]):
                continue
            Q, C, delta, inv = initial_remainder(p, k, data)
            for t in range(m+1, end-k*p+1):
                pos = k*p+t-LOW
                term = delta*(data[0][t]//p) % p
                C = C.right_shift(1) + int(C[0])*inv + term
                if pos < 0 or not candidates[pos]:
                    continue
                old = candidates[pos]
                new = old & (mask | (mask << (t-m)))
                if new != old and C.gcd(Q).degree() == 0:
                    candidates[pos] = new
                    if not new:
                        remaining -= 1
        print(p, 'remaining indices', remaining, flush=True)
        if not remaining:
            break
    if remaining or any(candidates):
        raise ArithmeticError('Verification incomplete')
    print('All indices', LOW, 'through', HIGH, 'passed.')


if __name__ == '__main__':
    verify()
