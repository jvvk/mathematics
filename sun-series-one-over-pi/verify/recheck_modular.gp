\\ Independent recheck (own eta products; shares no code with modular.gp) of Lemmas 4.2 and 5.2, the Y'' values (cases 3, 4 exactly,
\\ cases 1, 2 numerically to 25 digits) and the root counts of Lemma 5.3.
\\ The polynomials Phi are read from modular.out (via phis.gp) and tested here. Any failure calls error().
default(parisize, 2000000000);
read("phis.gp");
pe(d, N) = subst(eta(q + O(q^(N\d + 2))), q, q^d) + O(q^N);
R30(N) = { my(P = pe(3,N)*pe(5,N)*pe(6,N)*pe(10,N)/(pe(1,N)*pe(2,N)*pe(15,N)*pe(30,N))); 2 + P/q + q/P; }
R10(N) = { my(P = (pe(1,N)*pe(2,N)/(pe(5,N)*pe(10,N)))^2); 6 + P/q + 25*q/P; }
D(f) = q*deriv(f, q);
H30(X) = X*(X-8)*(X-4)*(X-3)*(X+1);
N30(X) = X^8-22*X^7+225*X^6-1292*X^5+4436*X^4-8304*X^3+5124*X^2+2016*X+6912;
H10(X) = X*(X-16)*(X+4);
N10(X) = X^4-16*X^3+224*X^2+976*X+3840;
schw(R, H, Nn) = { my(d1=D(R), d2=D(d1), d3=D(d2)); H(R)^2*(2*d1*d3-3*d2^2) + Nn(R)*d1^4; }
need(c, msg) = if(!c, error(msg));
e30 = schw(R30(260), H30, N30); need(valuation(e30,q) > 8*72/12+8*12, "Schwarzian 30");
e10 = schw(R10(260), H10, N10); need(valuation(e10,q) > 8*18/12+4*8, "Schwarzian 10");
print("PASS Schwarzian: level 30 zero to q^", valuation(e30,q), " > 144; level 10 zero to q^", valuation(e10,q), " > 44");
chk(P, R, n, bound, name) = { my(v = substvec(P, [X, Y], [R, subst(R, q, q^n)]));
  need(valuation(v, q) > bound, name); need(P == substvec(P, [X,Y],[Y,X]), name);
  print("PASS ", name, ": zero to q^", valuation(v,q), " > ", bound); }
r30 = R30(1300); r10 = R10(1300);
chk(P30_2, r30, 2, 128, "Phi(30,2)");
chk(P30_7, r30, 7, 1024, "Phi(30,7)");
chk(P30_5, r30, 5, 800, "Phi(30,5)");
chk(P10_5, r10, 5, 400, "Phi(10,5)");
ypp(P, r) = { my(Px=deriv(P,X), Py=deriv(P,Y), e(f)=subst(subst(f,X,r),Y,r));
  need(abs(e(Px)-e(Py)) <= 1e-20*abs(e(Py)), "Phi_X = Phi_Y"); -(e(deriv(Px,X)) - 2*e(deriv(Px,Y)) + e(deriv(Py,Y)))/e(Py); }
need(subst(subst(P30_2,X,9),Y,9) == 0 && ypp(P30_2, 9) == 56/45, "Y'' case 4");
need(subst(subst(P30_7,X,-6),Y,-6) == 0 && ypp(P30_7, -6) == -122/315, "Y'' case 3");
r1 = 10+2*sqrt(10); need(abs(ypp(P30_5, r1) - (223*r1-3270)/1620) < 1e-30, "Y'' case 1");
r2 = vecmax(real(polroots(X^3-88*X^2-112*X-256))); need(abs(ypp(P10_5, r2) - (831*r2^2-73432*r2-64144)/143360) < 1e-25, "Y'' case 2");
need(subst(P30_5, Y, X) % (X^2-20*X+60) == 0 && subst(P10_5, Y, X) % (X^3-88*X^2-112*X-256) == 0, "diagonal roots");
print("PASS Y'' at the four diagonal roots");
\\ Lemma 5.3, exact root isolation with polrootsreal: the diagonal Phi(X,X) has exactly one distinct real root in
\\ each range, and it is the listed value. PARI uses Uspensky's method here and in polsturm, so this repeats the count
\\ of modular.gp in separate code, not by a different algorithm.
cnt(P, a, b) = { my(f = subst(P, Y, X)); f = f/gcd(f, deriv(f, X)); #polrootsreal(f, [a, b]); }
need(cnt(P30_5, 12, +oo) == 1 && #polrootsreal(X^2-20*X+60, [12, +oo]) == 1, "roots case 1");
need(cnt(P10_5, 80, +oo) == 1 && #polrootsreal(X^3-88*X^2-112*X-256, [80, +oo]) == 1, "roots case 2");
need(cnt(P30_7, -oo, -4) == 1 && subst(subst(P30_7,X,-6),Y,-6) == 0, "roots case 3");
need(cnt(P30_2, 4, +oo) == 1 && subst(subst(P30_2,X,9),Y,9) == 0, "roots case 4");
print("PASS one real root of each diagonal in the ranges R>12, R>80, R<-4, R>4");
print("ALL MODULAR CHECKS PASSED");
print("GP_SCRIPT_COMPLETE");
