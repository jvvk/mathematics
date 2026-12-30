"""Generate LeanProofs/Lindelof/HexD.lean from Claude's pseudo-division chain. Every identity is checked in sympy first."""
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import sympy as s, pickle, re
x,y,t,l,z=s.symbols('x y t l z')
d=pickle.load(open(os.path.join(HERE,'chain.pkl'),'rb'))
tl=pickle.load(open(os.path.join(HERE,'tail.pkl'),'rb'))
sos=pickle.load(open(os.path.join(HERE,'sos.pkl'),'rb'))
def L(e):
    st=s.sstr(s.expand(e) if not isinstance(e,str) else e, order='lex')
    st=st.replace('**','^')
    return '('+st+')'
def Lf(e): # keep factored structure
    return '('+s.sstr(e).replace('**','^')+')'
FAC={x:'x', y:'y', y+1:'(y + 1)', 2*y-1:'(2*y - 1)', t+5:'(t + 5)', t+y:'(t + y)', t-1:'(t - 1)'}
def facstr(f):
    for g,sv in FAC.items():
        if s.expand(f-g)==0: return sv,1
        if s.expand(f+g)==0: return sv,-1
    raise ValueError(f)
ND=d['ND']; st=d['steps']
Bn,Pn,Tn,Y2n=[ND[k][0] for k in ('B','P','T','Y2')]
out=[]
w=out.append
w("""import Mathlib

/-!
# Lindelöf's question 113, hexahedral type 3³4²5: the algebraic core

Coordinates (after the forced mirror symmetry): sphere centre `O = (0,0,1)`, pentagon in `Z = 0` with vertices
`V = (v,0,0)`, `U± = (tv, ±a, 0)`, `W± = (-yv, ±la, 0)`, and the two off-base vertices `M = (mv, 0, h)`,
`N = (nv, 0, k)`, with `x = v²`. Tangency of the three triangles at their centroids gives the formulas
`hh, mm, kk, nn` below and `a² = (1-t)h`. The hypotheses `hB, hP, hT, hY` are the pentagon centroid condition and
three conditions on the quadrilateral `U+ W+ N M`: `N` lies on the plane through `U+, W+, M`, that plane is at
distance one from `O`, and the `Y` coordinate of the quadrilateral's centroid is the `Y` coordinate of the
tangency point. The domain `x > 0`, `y > 1/2`, `-y < t < 1`, `t > -5` comes from convexity and the base centroid.

`typeD_degenerate` shows these conditions force `h = k` and `m = n`, that is `M = N`: no convex hexahedron of
type 3³4²5 touches a sphere at the centroids of all its faces.

The elimination was computed by Claude (pseudo-division in `l`, then in `x`, then a Bezout certificate in `t`); the
certificates are checked here by `linear_combination`. The derivation of the hypotheses from the geometry is in
the paper.
-/

namespace LeanProofs.Lindelof.HexD

noncomputable section

/-- Height of `M`. -/
def hh (x t : ℝ) : ℝ := (5 + t) * x / (1 + x)
/-- `X` coordinate of `M`, divided by `v`. -/
def mm (x t : ℝ) : ℝ := hh x t / x - 1 - t
/-- Height of `N`. -/
def kk (x y : ℝ) : ℝ := 6 * y ^ 2 * x / (1 + y ^ 2 * x)
/-- `X` coordinate of `N`, divided by `v`. -/
def nn (x y : ℝ) : ℝ := 2 * y - kk x y / (x * y)
/-- `Z` coefficient of the quadrilateral plane `pX/v + qY/a + rZ = D`. -/
def rr (x y t l : ℝ) : ℝ := ((t * l + y) - (l - 1) * mm x t) / hh x t
/-- Projected double areas (divided by `v`) of the triangles `U+ W+ N` and `U+ N M` in the `XZ` plane. -/
def A1 (x y t : ℝ) : ℝ := (t + y) * kk x y
def A2 (x y t : ℝ) : ℝ := (t - nn x y) * hh x t + (mm x t - t) * kk x y

""")
# f5, f12 positivity
c,fl=s.factor_list(d['R0'])
assert c==6
f5=[f for f,e in fl if s.degree(f,y)==5][0]; f12=[f for f,e in fl if s.degree(f,y)==12][0]
qd=4*y**2-2*y-1
f5z=s.expand(f5.subs(y,z+s.Rational(1,2)))
assert all(co>0 for co in s.Poly(f5z,z).all_coeffs())
w(f"theorem f5_pos (y : ℝ) (hy : 1 / 2 < y) : 0 < {L(f5)} := by\n  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 < z ∧ y = z + 1 / 2 := ⟨y - 1 / 2, by linarith, by ring⟩\n  have e : {L(f5).replace('y','(z + 1 / 2)')} = {L(f5z)} := by ring\n  rw [e]; positivity\n\n")
T0,T1=sos['T0'],sos['T1']
s0=' + '.join(f"{Lf(dd)} * {Lf(lin)} ^ 2" for dd,lin in T0)
s1=' + '.join(f"{Lf(dd)} * {Lf(lin)} ^ 2" for dd,lin in T1)
f12z=s.expand(f12.subs(y,z+s.Rational(1,2)))
assert s.expand(1000+sum(dd*lin**2 for dd,lin in T0)+z*sum(dd*lin**2 for dd,lin in T1)-f12z)==0
w(f"theorem f12_pos (y : ℝ) (hy : 1 / 2 < y) : 0 < {L(f12)} := by\n  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 < z ∧ y = z + 1 / 2 := ⟨y - 1 / 2, by linarith, by ring⟩\n  have e : {L(f12).replace('y','(z + 1 / 2)')} = 1000 + ({s0}) + z * ({s1}) := by ring\n  rw [e]\n  have h0 : 0 ≤ {s0} := by positivity\n  have h1 : 0 ≤ {s1} := by positivity\n  nlinarith [mul_nonneg hz.le h1]\n\n")
# core theorem
w("""set_option maxHeartbeats 8000000 in\nset_option maxRecDepth 200000 in
/-- Polynomial form: the four conditions force `h = k` and `m = n` (numerators). -/
theorem core (x y t l : ℝ) (hx : 0 < x) (hy : 1 / 2 < y) (ht1 : t < 1) (hty : 0 < t + y) (ht5 : 0 < t + 5)
""")
w(f"    (hB : {L(Bn)} = 0)\n    (hP : {L(Pn)} = 0)\n    (hT : {L(Tn)} = 0)\n    (hY : {L(Y2n)} = 0) :\n")
Nhk=s.expand((5+t)*(1+y*y*x)-6*y*y*(1+x))
hh=(5+t)*x/(1+x); mm=hh/x-1-t; kk=6*y*y*x/(1+y*y*x); nn=2*y-kk/(x*y)
Nmn,Dmn=s.fraction(s.factor(s.together(mm-nn))); Nmn=s.expand(Nmn)
assert s.simplify(mm-nn-Nmn/Dmn)==0
w(f"    {L(Nhk)} = 0 ∧ {L(Nmn)} = 0 := by\n")
w("""  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := by intro h; linarith
  have hy1 : y + 1 ≠ 0 := by intro h; linarith
  have h2y : 2 * y - 1 ≠ 0 := by intro h; linarith
  have ht1' : t - 1 ≠ 0 := by intro h; linarith
  have ht5' : t + 5 ≠ 0 := by intro h; linarith
  have hty' : t + y ≠ 0 := by intro h; linarith
""")
hyp={'B':'hB','P':'hP','T':'hT','Y2':'hY'}
names={'F':('P','B'),'G':('T','B'),'I':('Y2','B'),'J':('F','G'),'L':('I','G')}
hname={'F':'hF','G':'hG','I':'hI','J':'hJ','L':'hL','P':'hP','T':'hT','Y2':'hY','B':'hB'}
for nm in ['F','G','I','J','L']:
    S=st[nm]; a_,b_=names[nm]
    parts=[]; sign=1
    for f,e in S['drop']:
        sv,sg=facstr(f); parts.append(f"{sv} ^ {e}"); sign*=sg**e
    cc=S['c']*sign
    # check: c*prod(drop)*F == R
    prodf=s.Integer(1)
    for f,e in S['drop']: prodf*=f**e
    assert s.expand(S['c']*prodf*S['F']-S['R'])==0
    pre=' * '.join([f"({cc} : ℝ)"]+parts)
    HN={'x':'hx0','y':'hy0','(y + 1)':'hy1','(2*y - 1)':'h2y','(t + 5)':"ht5'",'(t + y)':"hty'",'(t - 1)':"ht1'"}
    term=f"(by norm_num : ({cc} : ℝ) ≠ 0)"
    for f,e in S['drop']:
        sv,_=facstr(f); term=f"(mul_ne_zero {term} (pow_ne_zero _ {HN[sv]}))"

    w(f"  have {hname[nm]} : {L(S['F'])} = 0 := by\n")
    w(f"    have h0 : ({pre}) * {L(S['F'])} = 0 := by\n      linear_combination ({L(S['lc'])}) ^ {S['d']} * {hname[a_]} - {L(S['Q'])} * {hname[b_]}\n")
    w(f"    have hne : ({pre}) ≠ 0 := {term}\n")
    w(f"    exact (mul_eq_zero.1 h0).resolve_left hne\n")
U,V,R0=d['U'],d['V'],d['R0']
J,Lp,G=d['J'],d['L'],d['G']
assert s.expand(U*J+V*Lp-R0)==0
rest=6*y**2*(2*y-1)**7*(y+1)**14*f5**2*f12**2
assert s.expand(rest*qd**2-R0)==0
w(f"  have hqd : {L(qd)} = 0 := by\n")
w(f"    have h0 : (6 * y ^ 2 * (2 * y - 1) ^ 7 * (y + 1) ^ 14 * {L(f5)} ^ 2 * {L(f12)} ^ 2) * {L(qd)} ^ 2 = 0 := by\n      linear_combination {L(U)} * hJ + {L(V)} * hL\n")
w(f"    have h5 := (f5_pos y hy).ne'\n    have h12 := (f12_pos y hy).ne'\n")
w(f"    have hne : (6 * y ^ 2 * (2 * y - 1) ^ 7 * (y + 1) ^ 14 * {L(f5)} ^ 2 * {L(f12)} ^ 2) ≠ 0 :=\n      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hy0)) (pow_ne_zero _ h2y)) (pow_ne_zero _ hy1)) (pow_ne_zero _ h5)) (pow_ne_zero _ h12)\n")
w(f"    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 h0).resolve_left hne)\n")
a_,b_,gg,gam=tl['a'],tl['b'],tl['gg'],tl['gam']
lin=t-y+s.Rational(1,2)
assert s.expand(gg-lin)==0 and s.expand(a_*J+b_*Lp-gam*qd-lin)==0
w(f"  have hlin : t - y + 1 / 2 = 0 := by\n    linear_combination {L(a_)} * hJ + {L(b_)} * hL - {L(gam)} * hqd\n")
g1,g0=tl['g1'],tl['g0']
assert s.expand(g1*x+g0-G)==0
sub=lambda e: s.expand(e.subs(t,y-s.Rational(1,2)))
def red(e):
    """e(y,t) = B1*lin + C*qd + r(y) with r of degree <= 1 in y"""
    e1=sub(e); B1=s.cancel((s.expand(e)-e1)/lin); B1=s.expand(B1)
    C,r=s.div(e1,qd,y); return B1,s.expand(C),s.expand(r)
B1,C1,g1r=red(g1)
conj=s.expand(g1r.subs(y,s.Rational(1,2)-y)); Cp,nr=s.div(s.expand(g1r*conj),qd,y)
assert nr.is_number and nr!=0
assert s.expand(conj*g1-conj*B1*lin-(conj*C1+Cp)*qd-nr)==0
w(f"  have hg1 : {L(g1)} ≠ 0 := by\n    intro hg\n    have : ({nr} : ℝ) = 0 := by\n      linear_combination {L(conj)} * hg - {L(conj*B1)} * hlin - {L(conj*C1+Cp)} * hqd\n    norm_num at this\n")
def cert(E,label):
    Q,R=s.pdiv(E,G,x); dd=s.degree(E,x)-s.degree(G,x)+1
    assert s.expand(g1**dd*E-Q*G-R)==0
    B2,C2,r=red(R); assert r==0
    w(f"  have {label} : {L(E)} = 0 := by\n    have h0 : ({L(g1)}) ^ {dd} * {L(E)} = 0 := by\n      linear_combination {L(Q)} * hG + {L(B2)} * hlin + {L(C2)} * hqd\n    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hg1)\n")
cert(Nhk,'hhk'); cert(Nmn,'hmn')
w("  exact ⟨hhk, hmn⟩\n\n")
# wrapper
w("""set_option maxHeartbeats 2000000 in\nset_option maxRecDepth 200000 in
/-- **Type 3³4²5 is impossible.** The centroid-tangency conditions force `M = N`. -/
theorem typeD_degenerate (x y t l : ℝ) (hx : 0 < x) (hy : 1 / 2 < y) (ht1 : t < 1) (hty : 0 < t + y)
    (ht5 : 0 < t + 5)
    (hB : (1 - t) * (1 + 2 * t) + (t + y) * (2 * t - y + l * (t - 2 * y)) = 0)
    (hP : (l - 1) * nn x y + rr x y t l * kk x y - (t * l + y) = 0)
    (hT : (l - 1) ^ 2 / x + (t + y) ^ 2 / ((1 - t) * hh x t) + 2 * rr x y t l * (t * l + y) - (t * l + y) ^ 2 = 0)
    (hY : (A1 x y t * (1 + l) + A2 x y t) * (1 - t) * hh x t * ((t * l + y) - rr x y t l)
        - 3 * (A1 x y t + A2 x y t) * (t + y) = 0) :
    hh x t = kk x y ∧ mm x t = nn x y := by
  have hx0 : x ≠ 0 := hx.ne'
  have hy0 : y ≠ 0 := by intro h; linarith
  have h1x : 1 + x ≠ 0 := by intro h; linarith
  have hyx : 1 + y ^ 2 * x ≠ 0 := by positivity
  have ht5' : 5 + t ≠ 0 := by intro h; linarith
  have h1t : 1 - t ≠ 0 := by intro h; linarith
""")
LHS={'P':"((l - 1) * nn x y + rr x y t l * kk x y - (t * l + y))",
 'T':"((l - 1) ^ 2 / x + (t + y) ^ 2 / ((1 - t) * hh x t) + 2 * rr x y t l * (t * l + y) - (t * l + y) ^ 2)",
 'Y2':"((A1 x y t * (1 + l) + A2 x y t) * (1 - t) * hh x t * ((t * l + y) - rr x y t l) - 3 * (A1 x y t + A2 x y t) * (t + y))"}
for key,hn in [('B','hB'),('P','hP'),('T','hT'),('Y2','hY')]:
    N_,D_=ND[key]
    w(f"  have {hn}n : {L(N_)} = 0 := by\n")
    if key=='B':
        w("    linear_combination hB\n")
    else:
        w(f"    have e : {L(N_)} = {Lf(D_)} * {LHS[key]} := by\n      simp only [hh, mm, kk, nn, rr, A1, A2]\n      field_simp\n      ring\n    rw [e, {hn}, mul_zero]\n")
w("""  obtain ⟨hk, hm⟩ := core x y t l hx hy ht1 hty ht5 hBn hPn hTn hYn
  constructor
  · simp only [hh, kk]
    rw [div_eq_div_iff h1x hyx]
""")
w(f"    linear_combination x * hk\n")
w(f"  · have e : mm x t - nn x y = {L(Nmn)} / {Lf(Dmn)} := by\n      simp only [mm, nn, hh, kk]\n      field_simp\n      ring\n")
w("    rw [hm, zero_div] at e\n    linarith\n\nend\n\nend LeanProofs.Lindelof.HexD\n")
txt=''.join(out)
open(os.path.join(HERE,'HexD.lean'),'w').write(txt)
print('lines',txt.count('\n'),'chars',len(txt))
