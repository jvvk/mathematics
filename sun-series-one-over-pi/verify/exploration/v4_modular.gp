\\ V4/V5: independent PARI check: eta quotients, Schwarzian identity, modular equations (polys copied from Codex output),
\\ diagonal roots, Y''. Own construction of all q-series.
default(parisize, 2000000000);
read("../phis.gp");
Np = 1300;
pe(d, N) = subst(eta(q + O(q^(N\d + 2))), q, q^d) + O(q^N);   \\ prod (1-q^{dn})
R30(N) = { my(P = pe(3,N)*pe(5,N)*pe(6,N)*pe(10,N)/(pe(1,N)*pe(2,N)*pe(15,N)*pe(30,N)));
  2 + P/q + q/P; }    \\ E30 = q^-1 * P
R10(N) = { my(P = (pe(1,N)*pe(2,N)/(pe(5,N)*pe(10,N)))^2);  \\ E10 = q^((2+4-10-20)/24)=q^-1 * P
  6 + P/q + 25*q/P; }
D(f) = q*deriv(f, q);
H30(X) = X*(X-8)*(X-4)*(X-3)*(X+1);
N30(X) = X^8-22*X^7+225*X^6-1292*X^5+4436*X^4-8304*X^3+5124*X^2+2016*X+6912;
H10(X) = X*(X-16)*(X+4);
N10(X) = X^4-16*X^3+224*X^2+976*X+3840;
schw(R, H, Nn) = { my(d1=D(R), d2=D(d1), d3=D(d2)); H(R)^2*(2*d1*d3-3*d2^2) + Nn(R)*d1^4; }
r30 = R30(260); r10 = R10(260);
print("R30 = ", truncate(r30 + O(q^6)));
print("R10 = ", truncate(r10 + O(q^6)));
e30 = schw(r30, H30, N30); e10 = schw(r10, H10, N10);
print("Schwarzian level30: E == 0 up to q^", valuation(e30, q), "  (precision ", serprec(e30,q), "), bound 8*72/12+8*12 = ", 8*72/12+8*12);
print("Schwarzian level10: E == 0 up to q^", valuation(e10, q), "  (precision ", serprec(e10,q), "), bound 8*18/12+4*8 = ", 8*18/12+4*8);
\\ modular equations: Phi(R(q), R(q^n))
chk(P, R, n, bound, name) = { my(Rn = subst(R, q, q^n), v = substvec(P, [X, Y], [R, Rn]));
  print(name, ": Phi(R(q),R(q^", n, ")) valuation >= ", valuation(v, q), " (series precision ", serprec(v,q), "), pole bound ", bound);
  print("   symmetric: ", P == substvec(P, [X,Y],[Y,X]), "  diagonal factors: ", factor(subst(P, Y, X))[,1]~); }
r30b = R30(Np); r10b = R10(Np);
chk(P30_2, r30b, 2, 16*4*2, "L30 n=2");
chk(P30_7, r30b, 7, 16*8*8, "L30 n=7");
chk(P30_5, r30b, 5, 16*10*5, "L30 n=5");
chk(P10_5, r10b, 5, 8*10*5, "L10 n=5");
\\ Y'' at diagonal roots: Y'' = -(Pxx - 2Pxy + Pyy)/Py at X=Y=r
ypp(P, r) = { my(Px=deriv(P,X), Py=deriv(P,Y)); my(e(f)=subst(subst(f,X,r),Y,r));
  [e(Px), e(Py), -(e(deriv(Px,X)) - 2*e(deriv(Px,Y)) + e(deriv(Py,Y)))/e(Py)]; }
print("case4 r=9: ", ypp(P30_2, 9));
print("case3 r=-6: ", ypp(P30_7, -6));
print("case1 r=10+2sqrt10: ", ypp(P30_5, 10+2*sqrt(10)), "  expect y''=(223r-3270)/1620 = ", (223*(10+2*sqrt(10))-3270)/1620);
rr = real(polroots(X^3-88*X^2-112*X-256)); rr = vecmax(rr);
print("case2 r=", rr, ": ", ypp(P10_5, rr), "  expect ", (831*rr^2-73432*rr-64144)/143360);
