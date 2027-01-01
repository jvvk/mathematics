"""Claude: exact identities behind bridge_lower.lower_box (bridge.md mode 19, both t late), over generic symbols.
engine2 conventions: an element at local angle phi with mass m and normal weight w has vector m w n_phi,
n_v = (sin v, cos v), e_v = (cos v, -sin v). Down mass p + c j + s J (rotations 0, pi + t, pi/2 + t), split Z = sin I
left, the rest right. Left elements: p0 c n_t, J n_e, xi1N int_F^B n_v, xicN (1/c) int_b^d n_v, j s n_{pi/2},
down (0, -Z). Right: j n_t, p0 s p n_e, xicQ int_G^H n_v (G = pi - t - d, H = pi - t - b), xi1Q c int n_v over
[pi - t - B, pi - t - F], J c n_{pi/2}, xicP (s/c) int over [pi + e - d, pi + e - b], xi1P s int over
[pi + e - B, pi + e - F], down (0, -(p + c j + s J - Z)).
Checked:
  L1 S_L(j) = e_I (j = cos I/s, Z = sin I);  L2 S_L(b) = e_B (chord, (1) with c);  L3 S_L(v) = e_v on [F, B];
  L4 S_L(J) = e_A (J = 2z, F - A = 2 asin z);  L5 S_L(p0) = top = e_A + p c n_t (|top| = 1 is an equation);
  R0 each xi band's right pair c n_{pi-t-v} + s n_{pi+e-v} = (sin v, -cos v);
  R1 S_R(G) = e_G modulo the two G equations;  R2 S_R(v) = e_v on [G, H], so S_R = e_H after xicQ;
  R3 S_R(p0) = e_C (p = 2 sin(G - e)/s, C = 2e - G);  R4 S_R(full) = (top0, -top1) modulo the G equations.
  Lemma C (xicN): |S_L(v)|^2 is convex on [b, d] when c + (d - b)^2/2 <= 1 (f'' = (2/c)(1/c - S.e_v),
  S.e_v = cos(I - v) + (1 - cos(d - v))/c <= 1 + (d - b)^2/(2c)), so |S_L| <= 1 there (both ends unit)."""

import json

import sympy as sp

t, v, F, B, b, d, I, G, J, p, j, Z, ph, a, nxs, nys = sp.symbols(
    "t v F B b d I G J p j Z ph a nx ny", real=True
)
s, c = sp.sin(t), sp.cos(t)
q = s * c
e = sp.pi / 2 - t
nv = lambda w: (sp.sin(w), sp.cos(w))
ev = lambda w: (sp.cos(w), -sp.sin(w))
add = lambda *vs: (sum(x[0] for x in vs), sum(x[1] for x in vs))
mul = lambda k_, w: (k_ * w[0], k_ * w[1])
integ = lambda lo, hi: (
    sp.cos(lo) - sp.cos(hi),
    sp.sin(hi) - sp.sin(lo),
)  # int_lo^hi n_v dv


def z2(vec):
    return all(sp.simplify(sp.expand_trig(sp.expand(x))) == 0 for x in vec)


def sub(u_, w_):
    return (u_[0] - w_[0], u_[1] - w_[1])


def run():
    out = {}
    # L1
    out["L1 S_L(j) = e_I"] = z2(
        sub(add(mul(sp.cos(I) / s * s, nv(sp.pi / 2)), (0, -sp.sin(I))), ev(I))
    )
    # L2: dl = asin(sin(ph)/c) - ph, d = I - dl, b = d - 2 ph, B = b - dl; sin(dl + ph) = sin(ph)/c
    dl = sp.asin(sp.sin(ph) / c) - ph
    dd, bb = I - dl, I - dl - 2 * ph
    BB = bb - dl
    SLb = add(ev(I), mul(1 / c, integ(bb, dd)))
    out["L2 S_L(b) = e_B (chord)"] = z2(sub(SLb, ev(BB)))
    # L3
    out["L3 S_L(v) = e_v on [F, B]"] = z2(sub(add(ev(B), integ(v, B)), ev(v)))
    # L4: A = e - a, F = e + a, J = 2 sin a
    A_, F_ = e - a, e + a
    out["L4 S_L(J) = e_A"] = z2(sub(add(ev(F_), mul(2 * sp.sin(a), nv(e))), ev(A_)))
    # L5
    top = (sp.cos(A_) + q * p, c * c * p - sp.sin(A_))
    out["L5 S_L(p0) = top"] = z2(sub(add(ev(A_), mul(p * c, nv(t))), top))
    # R0
    pair = add(mul(c, nv(sp.pi - t - v)), mul(s, nv(sp.pi + e - v)))
    out["R0 band pair = (sin v, -cos v)"] = z2(sub(pair, (sp.sin(v), -sp.cos(v))))
    # R1: bands after p0 on the right integrate the pair against the xi density: (nx, -ny); J c horizontal; down
    # -(p + c j + s J - Z); the G equations: cos G = c J + nx, sin G = p + s J + c j - Z + ny
    SRG = add((nxs, -nys), mul(J * c, nv(sp.pi / 2)), (0, -(p + c * j + s * J - Z)))
    eqx = sp.cos(G) - c * J - nxs
    eqy = sp.sin(G) - (p + s * J + c * j - Z + nys)
    r1 = sub(SRG, ev(G))
    out["R1 S_R(G) = e_G mod the G equations"] = z2((r1[0] + eqx, r1[1] - eqy))
    # R2: xicQ has unit net density on [G, H] (weight c, density 1/c), from S(G) = e_G
    out["R2 S_R(v) = e_v on [G, H]"] = z2(sub(sub(ev(G), integ(G, v)), ev(v)))
    # R3
    pp = 2 * sp.sin(G - e) / s
    out["R3 S_R(p0) = e_C"] = z2(sub(add(mul(pp * s, nv(e)), ev(G)), ev(2 * e - G)))
    # R4: S_R(full) = j n_t + e_C with p from R3; left full = top with e_A = e_I + (nx, ny) + J n_e (L1-L4 chain)
    # and j = cos I / s; difference from (top0, -top1) is (eqx, eqy) up to sign
    jj = sp.cos(I) / s
    eA = add(ev(I), (nxs, nys), mul(J, nv(e)))
    topL = add(eA, mul(pp * c, nv(t)))
    SRf = add(mul(jj, nv(t)), add(mul(pp * s, nv(e)), ev(G)))
    r4 = sub(SRf, (topL[0], -topL[1]))
    Zs = sp.sin(I)
    eqx4 = sp.cos(G) - c * J - nxs
    eqy4 = sp.sin(G) - (pp + s * J + c * jj - Zs + nys)
    out["R4 S_R(full) = mirror of top mod the G equations"] = z2(
        (r4[0] - eqx4, r4[1] + eqy4)
    )
    # Lemma C: S(v) = e_I + (1/c) int_v^d n_w dw; f = |S|^2, f'' = (2/c)(1/c - S.e_v)
    Sv = add(ev(I), mul(1 / c, integ(v, d)))
    f = Sv[0] ** 2 + Sv[1] ** 2
    Sev = Sv[0] * ev(v)[0] + Sv[1] * ev(v)[1]
    out["C f'' = (2/c)(1/c - S.e_v)"] = (
        sp.simplify(sp.expand_trig(sp.diff(f, v, 2) - 2 / c * (1 / c - Sev))) == 0
    )
    out["C S.e_v = cos(I - v) + (1 - cos(d - v))/c"] = (
        sp.simplify(sp.expand_trig(Sev - (sp.cos(I - v) + (1 - sp.cos(d - v)) / c)))
        == 0
    )
    # controls: a wrong chord factor (s for c) and a wrong p (factor 1/c) must fail
    SLb_bad = add(ev(I), mul(1 / s, integ(bb, dd)))
    out["control chord with 1/s rejected"] = not z2(sub(SLb_bad, ev(BB)))
    out["control p/c in R3 rejected"] = not z2(
        sub(add(mul(pp / c * s, nv(e)), ev(G)), ev(2 * e - G))
    )
    return out


if __name__ == "__main__":
    res = run()
    for kk, vv in res.items():
        print(kk, vv, flush=True)
    res["ALL"] = all(res.values())
    json.dump(res, open("bridge_lower_sym.json", "w"), indent=1)
    print("ALL", res["ALL"])
