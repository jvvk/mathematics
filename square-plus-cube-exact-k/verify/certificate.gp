\\ certificate.gp: PARI/GP checks for "Integers that are a square plus a cube in exactly k ways".
\\ Success: the last line printed is ALL CHECKS PASSED (exit status 0). Run with sh check.sh.
default(parisizemax, 4*10^9);
default(parisize, 512*10^6);
default(realprecision, 120);

fail(s) = error(Str("FAIL: ", s));
\\ exact rational bounds for logarithms: for rational u >= 0, expLo(u) <= e^u <= expHi(u)
expLo(u) = {my(s = 1, t = 1); for (k = 1, 80, t *= u/k; s += t); s};
expHi(u) = expLo(u) + u^81/81! * 3^ceil(u);
logLo(a) = {my(l = floor(log(a)*10^12 - 1)/10^12); if (expHi(l) >= a, fail(Str("log lower bound for ", a))); l};
logHi(a) = {my(h = ceil(log(a)*10^12 + 1)/10^12); if (expLo(h) <= a, fail(Str("log upper bound for ", a))); h};
\\ Silverman's bounds (Math. Comp. 55 (1990), Thm 1.1) with his constants 0.973 and 1.07, doubled for h(x) and
\\ PARI's normalisation of the canonical height; b2 = 0 and j = 0 here.
mubound(e) = {if (e.b2 != 0, fail("b2 != 0")); (logHi(abs(e.disc)) + logHi(max(1, abs(e.j))))/6};
cupbound(e) = logHi(max(abs(numerator(e.j)), denominator(e.j)))/12 + mubound(e) + 1946/1000;
clowbound(e) = mubound(e) + 214/100;
\\ certified canonical height interval from the bit length of h(x(N P)): (b-1) log 2 <= h < b log 2
hint(e, P, N) = {my(f = ellmul(e, P, N)[1], b = #binary(max(abs(numerator(f)), denominator(f))), l2 = logLo(2), L2 = logHi(2));
  [((b - 1)*l2 - cupbound(e))/N^2, (b*L2 + clowbound(e))/N^2]};
\\ r(N): number of (x, y), x, y >= 1, with x^2 + y^3 = N
rcount(N) = {my(c = 0); for (y = 1, sqrtnint(N - 1, 3), if (issquare(N - y^3), c++)); c};

main() =
{
  my(E, P, M, X, D, neg, h, K, H, pts, th, w, c, sumc);
  E = ellinit([0, 0, 0, 0, 2]); P = [-1, 1];
  \\ the curve: minimal, conductor 1728, discriminant -1728, j = 0
  if (ellglobalred(E)[1] != 1728 || ellglobalred(E)[2] != [1, 0, 0, 0] || E.disc != -1728 || E.j != 0, fail("curve data"));
  if (elltors(E)[1] != 1, fail("torsion"));
  if (ellrank(E)[1..2] != [1, 1], fail("rank bounds"));
  if (!ellisoncurve(E, P), fail("P"));
  \\ Lemma 2: the generator. Height interval, search bound, search.
  h = hint(E, P, 4096);
  if (h[1] <= 7545/10^4 || h[2] >= 7546/10^4, fail(Str("height of P ", h*1.)));
  K = h[2] + cupbound(E);
  H = 60; if (expHi(K) > H, fail("search bound 60 too small"));
  pts = List();
  for (d = 1, sqrtint(H), for (a = -H, H, if (gcd(a, d) != 1, next); my(t = a/d^2, v = t^3 + 2);
    if (v >= 0 && issquare(v), listput(pts, t))));
  if (Set(Vec(pts)) != Set([-1, 17/4]), fail(Str("search list ", Vec(pts))));
  if (ellmul(E, P, 2)[1] != 17/4, fail("x(2P)"));
  \\ multiples, denominators D_m and the set A = {m : x(mP) < 0}, m <= M
  M = 60;
  X = vector(M, m, ellmul(E, P, m)[1]);
  D = vector(M, m, my(q = denominator(X[m])); if (!issquare(q), fail(Str("denominator not a square at ", m))); sqrtint(q));
  neg = vector(M, m, X[m] < 0);
  if (D[1] != 1 || D[2] != 2 || D[3] != 21 || D[6] != 553350, fail("D_1, D_2, D_3, D_6"));
  \\ Lemma 3: strong divisibility for m, n <= M
  for (m = 1, M, for (n = 1, M, if (gcd(D[m], D[n]) != D[gcd(m, n)], fail(Str("strong divisibility ", m, " ", n)))));
  \\ Lemma 4: growth constants. c_up + c_low + log(2)/3 < 6.81 and 6.81 / hhat(P) < 9.03
  c = cupbound(E) + clowbound(E) + logHi(2)/3;
  if (c >= 681/100 || 681/100/h[1] >= 903/100, fail("growth threshold"));
  \\ the arc: x(mP) < 0 iff {m theta} in (1/3, 2/3), m <= M, and the points of order 3 at angles 1/3, 2/3 have x = 0
  w = E.omega[1]; th = real(ellpointtoz(E, P))/w; th -= floor(th);
  for (m = 1, M, my(f = frac(m*th)); if ((f > 1/3 && f < 2/3) != neg[m], fail(Str("arc at m = ", m))));
  if (abs(ellztopoint(E, w/3)[1]) > 10^-50 || abs(ellztopoint(E, 2*w/3)[1]) > 10^-50, fail("3-torsion at x = 0"));
  if (abs(ellztopoint(E, w/2)[1] + 2^(1/3)) > 10^-50, fail("2-torsion at 1/2"));
  \\ Theorem, first formula, by brute force: r(2 d^6) = #{m in A : D_m | d} for d <= 200. Truncation at m <= M:
  \\ by the height inequality of Lemma 4, m in A and m >= 5 give 2 log D_m >= 25 hhat(P) - c_low - log(2)/3 > 2 log 200
  for (m = 2, M, if (D[m] <= D[m - 1], fail("D not increasing on 1..M")));
  if (25*h[1] - clowbound(E) - logHi(2)/3 <= 2*logHi(200), fail("truncation bound for d <= 200"));
  for (d = 1, 200, my(f = sum(m = 1, M, neg[m] && d % D[m] == 0)); if (rcount(2*d^6) != f, fail(Str("r(2 d^6) at d = ", d))));
  \\ second formula by brute force for n <= 5
  for (n = 1, 5, if (rcount(2*D[n]^6) != sumdiv(n, m, neg[m]), fail(Str("r(2 D_n^6) at n = ", n))));
  \\ n = 6: the two representations of 2 D_6^6, from P and 6P
  my(N6 = 2*D[6]^6, reps = [[169433679720375000, 306196222500], [228355009922164103, 174016613231]]);
  for (i = 1, 2, if (reps[i][1]^2 + reps[i][2]^3 != N6, fail("representation of 2 D_6^6")));
  if (sumdiv(6, m, neg[m]) != 2, fail("count at n = 6"));
  \\ the construction n = 3^(k-1) p: ternary digits of {p theta} and the exact count, k <= 4
  my(tern(t, L) = my(v = vector(L)); for (i = 1, L, t *= 3; v[i] = floor(t); t -= v[i]); v, cnt(n) = sumdiv(n, e, ellmul(E, P, e)[1] < 0));
  if (tern(th, 1) != [1], fail("first ternary digit of theta"));
  my(ex = [[1, 5], [2, 5], [3, 17], [4, 47]]);
  for (i = 1, #ex, my(k = ex[i][1], p = ex[i][2], n = 3^(k - 1)*p, cc = sum(j = 1, k, tern(th, k)[j] == 1), dg = tern(frac(p*th), k));
    if (cc + sum(j = 1, k, dg[j] == 1) != k, fail(Str("digit count k = ", k)));
    if (cnt(n) != k, fail(Str("exact count at n = ", n))));
  print("curve 1728a1, generator, height, strong divisibility (m, n <= 60), growth constants, arc = middle third,");
  print("brute force r(2 d^6) for d <= 200 and n <= 5, examples n = 6, 5, 15, 153, 1269 (k = 1..4)");
  print("ALL CHECKS PASSED");
}
iferr(main(), err, print("FAIL: ", errname(err), ": ", err); quit(1));
quit(0);
