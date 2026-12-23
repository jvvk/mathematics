\\ certificate.gp: PARI/GP checks for "Exactly k Heron triangles with the same perimeter and area".
\\ Success: the last line printed is ALL CHECKS PASSED (exit status 0). Run with sh check.sh.
default(parisizemax, 4*10^9);
default(parisize, 512*10^6);
default(realprecision, 80);

fail(s) = error(Str("FAIL: ", s));
hh(q) = log(max(abs(numerator(q)), denominator(q)));
\\ exact rational bounds for logarithms: for rational u >= 0, expLo(u) <= e^u <= expHi(u)
expLo(u) = {my(s = 1, t = 1); for (k = 1, 80, t *= u/k; s += t); s};
expHi(u) = expLo(u) + u^81/81! * 3^ceil(u);
logLo(a) = {my(l = floor(log(a)*10^12 - 1)/10^12); if (expHi(l) >= a, fail(Str("log lower bound for ", a))); l};
logHi(a) = {my(h = ceil(log(a)*10^12 + 1)/10^12); if (expLo(h) <= a, fail(Str("log upper bound for ", a))); h};
\\ Silverman's bounds (Math. Comp. 55 (1990), Thm 1.1) with his constants 0.973 and 1.07, doubled for h(x) and
\\ PARI's normalisation of the canonical height; upper bounds in rational arithmetic; b2 = 0 here.
\\ (Bremner's sharper 1.922 in Cremona, Prop. 3.5.1, footnote 3, is not needed.)
mubound(e) = {if (e.b2 != 0, fail("b2 != 0")); (logHi(abs(e.disc)) + logHi(max(1, abs(e.j))))/6};
cupbound(e) = logHi(max(abs(numerator(e.j)), denominator(e.j)))/12 + mubound(e) + 1946/1000;
clowbound(e) = mubound(e) + 214/100;
\\ certified canonical height interval from the bit length of h(x(N P)): (b-1) log 2 <= h < b log 2
hint(e, P, N) = {my(f = ellmul(e, P, N)[1], b = #binary(max(abs(numerator(f)), denominator(f))), l2 = logLo(2), L2 = logHi(2));
  [((b - 1)*l2 - cupbound(e))/N^2, (b*L2 + clowbound(e))/N^2]};
\\ H(P, A): integer triangles with perimeter P and area A, via tangent lengths x <= y <= z, x + y + z = S = P/2,
\\ xyz = A^2/S (integers, since S is an integer when A is rational and P even)
Hcount(P, A) = {my(S = P/2, Q = A^2/S, c = 0, y, z, d);
  if (P % 2 || denominator(Q) != 1, return(0));
  fordiv(Q, x, if (3*x > S, break); my(r = S - x, p = Q/x); d = r^2 - 4*p;
    if (d >= 0 && issquare(d), y = (r - sqrtint(d))/2; if (y >= x && denominator(y) == 1, c++)));
  c};

main() =
{
  my(E, G, T, F, X, Y, Ep, Gp, ch, ph, xm, e2, s, D, h, hp, cupp, clowp, K, pts, H, known, j);
  \\ Lemma 1: the cubic C: 36xyz = (x+y+z)^3 and the map to E: Y^2 = X^3 - 9X + 9
  F = 36*'x*'y*'z - ('x + 'y + 'z)^3; s = 'x + 'y + 'z;
  X = 3 - s/'z; Y = 3*('x - 'y)/'z;
  \\ z^3 (Y^2 - X^3 + 9X - 9) is a polynomial; it must be a constant multiple of F (F is monic in x up to sign)
  h = simplify('z^3*(Y^2 - (X^3 - 9*X + 9)));
  if (type(h) != "t_POL" || divrem(h, F, 'x)[2] != 0 || poldegree(divrem(h, F, 'x)[1], 'x) != 0, fail(Str("map to E: ", h)));
  E = ellinit([0, 0, 0, -9, 9]);
  if (ellglobalred(E)[1] != 324 || ellglobalred(E)[2] != [1, 0, 0, 0], fail("conductor or minimality of E"));
  T = [3, -3]; G = [-3, 3];
  if (!ellisoncurve(E, G) || !ellisoncurve(E, T) || ellorder(E, T) != 3, fail("G, T"));
  \\ images: (3:2:1) -> (-3, 3), T = (1:0:-1) -> (3, -3), (0:1:-1) -> (3, 3)
  my(img(v) = [3 - vecsum(v)/v[3], 3*(v[1] - v[2])/v[3]]);
  if (img([3, 2, 1]) != G || img([1, 0, -1]) != T || img([0, 1, -1]) != [3, 3], fail("images of points"));
  \\ Lemma 2: torsion, rank, G not in 2E(Q), Zagier search
  if (elltors(E)[1] != 3, fail("torsion"));
  if (ellrank(E)[1..2] != [1, 1], fail("rank bounds"));
  if (ellisdivisible(E, G, 2), fail("G is in 2E(Q)"));
  h = hint(E, G, 256);
  if (h[1] <= 3875/10^4 || h[2] >= 3878/10^4, fail(Str("height of G ", h*1.)));
  K = h[2] + cupbound(E);
  H = 450; if (expHi(K) > H, fail("search bound 450 too small"));
  pts = List();
  for (d = 1, H, for (a = -H, H, if (gcd(a, d) != 1, next); my(t = a/d, v = t^3 - 9*t + 9);
    if (v >= 0 && issquare(v), listput(pts, t))));
  known = Set(concat(vector(9, k, my(R = ellmul(E, G, k - 5)); [if (R == [0], oo, R[1]), elladd(E, R, T)[1], elladd(E, R, ellmul(E, T, 2))[1]])));
  if (#setminus(Set(Vec(pts)), known), fail(Str("point outside <G,T>: ", setminus(Set(Vec(pts)), known))));
  if (Set(Vec(pts)) != Set([-3, 0, 1, 3, 7, 15, 9/4, -8/9, -51/25, 57/49]), fail(Str("search list ", Vec(pts))));
  \\ Lemma 3: three real roots; G positive; T on the identity component (order 3)
  if (#polrootsreal('X^3 - 9*'X + 9) != 3, fail("real components"));
  \\ Lemma 5: the 3-isogeny with kernel <T> and the formula x'(phi R) = 3 - 36 e2 / s^2
  [Ep, ph] = ellisogeny(E, T, 0); Ep = ellinit(Ep); Ep = ellminimalmodel(Ep, &ch);
  if (Ep[1..5] != [0, 0, 0, -189, -999] || ellglobalred(Ep)[1] != 324 || elltors(Ep)[1] != 1, fail("E'"));
  xm = (subst(ph[1], 'x, 'X)/subst(ph[3], 'x, 'X)^2 - ch[2])/ch[1]^2;
  if (xm != 3 + ('X - 3) + 36*('X - 2)/('X - 3)^2, fail(Str("Velu x: ", xm)));
  Gp = ellchangepoint(ellisogenyapply(ph, G), ch);
  if (Gp != [-8, 1], fail(Str("G' = ", Gp)));
  e2 = 'x*'y + 'y*'z + 'z*'x;
  \\ s^2 z^3 (x'(phi) - 3 + 36 e2/s^2) is a polynomial divisible by F
  h = simplify(s^2*'z^3*(subst(xm, 'X, X) - (3 - 36*e2/s^2)));
  if (type(h) != "t_POL" || divrem(h, F, 'x)[2] != 0, fail(Str("x'(phi) = 3 - 36 e2/s^2: ", h)));
  \\ Lemmas 4 and 5 on the points: mG positive iff m odd; least perimeter = 12 D_m; D_m = |s|/6
  D = vector(41, n, sqrtint(denominator(ellmul(Ep, Gp, n)[1])));
  for (m = 1, 41, my(R = ellmul(E, G, m), v, pos, P, sides);
    \\ back to the cubic: s/z = 3 - X, (x - y)/z = Y/3, z = 1
    v = [(3 - R[1] - 1 + R[2]/3)/2, (3 - R[1] - 1 - R[2]/3)/2, 1]; v = v/content(v);
    if (v[1] < 0 || v[2] < 0 || v[3] < 0, v = -v);
    pos = (v[1] > 0 && v[2] > 0 && v[3] > 0);
    if (pos != (m % 2), fail(Str("positivity at m = ", m)));
    if (pos,
      if (vecsum(v) % 6, fail("6 does not divide s"));
      sides = vector(3, i, (vecsum(v) - v[i])/(2*vecsum(v)));
      P = lcm(apply(denominator, sides));
      if (P != 12*D[m] || vecsum(v) != 6*D[m], fail(Str("least perimeter at m = ", m)))));
  \\ Lemma 6: strong divisibility (sanity range) and the apparition index of 2
  for (m = 1, 40, for (n = 1, 40, if (gcd(D[m], D[n]) != D[gcd(m, n)], fail(Str("strong divisibility ", m, " ", n)))));
  if (D[1] != 1 || D[2] != 2, fail("D_1, D_2"));
  \\ Lemma 7: growth constants on E'
  hp = hint(Ep, Gp, 256); cupp = cupbound(Ep); clowp = clowbound(Ep);
  if (hp[1] <= 11627/10^4 || hp[2] >= 11630/10^4, fail(Str("height of G' ", hp*1.)));
  if (cupp >= 7635/1000 || clowp >= 6697/1000, fail("constants on E'"));
  my(c = cupp + clowp + 2*logHi(3));
  if (c >= 16528/1000 || 16528/1000/hp[1] >= 143/10, fail("growth threshold"));
  if (!(D[1] < D[3]), fail("D_1 < D_3"));
  \\ Theorem and corollary, by direct count
  for (n = 1, 9, if (n % 2, my(c = Hcount(12*D[n], 6*D[n]^2)); if (c != numdiv(n), fail(Str("H(12 D_", n, ") = ", c)))));
  for (j = 0, 8, if (Hcount(12*2^j, 6*4^j) != 1, fail(Str("H(12*2^", j, ") != 1"))));
  print("ALL CHECKS PASSED");
}

iferr(main(), err, print("FAIL: ", errname(err), ": ", err); quit(1));
quit(0);
