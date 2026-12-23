\\ certificate120.gp: checks for Theorem 3 (120-degree triangles) of the equal-area paper, v2.
\\ Success: the last line printed is ALL CHECKS PASSED (and exit status 0).
default(parisizemax, 4*10^9);
default(realprecision, 80);

fail(s) = error(Str("FAIL: ", s));
hh(q) = log(max(abs(numerator(q)), denominator(q)));
T120(K) = {my(c = 0, b); fordiv(K, a, if(a*a > K, break); b = K/a; if(issquare(a^2 + a*b + b^2), c++)); c};

main() =
{
  my(E, Em, P, Pm, Q, T, xs, ints, D, prim, small, N, hN, cup, clow, mu, hlo, hhi, F, G, R, CL, f, rho, et, w, e, r);
  \\ the curve y^2 = x(x+5)(x-15) and its minimal model
  E = ellinit([0, -10, 0, -75, 0]);
  if (ellglobalred(E)[1] != 1200, fail("conductor"));
  if (ellglobalred(E)[2] != [1, 3, 0, 0], fail("minimal model is the shift x -> x + 3"));
  Em = ellinit([0, -1, 0, -108, -288]);
  if (ellglobalred(Em)[2] != [1, 0, 0, 0], fail("model [0,-1,0,-108,-288] not minimal"));
  if (elltors(E)[2] != [2, 2], fail("torsion"));
  if (ellrank(E)[1..2] != [1, 1], fail("rank bounds"));
  P = [-1, 8]; Pm = [-4, 8];
  if (!ellisoncurve(E, P) || !ellisoncurve(Em, Pm), fail("P"));
  if (ellsaturation(E, [P], 1000) != [P], fail("saturation"));
  Q = ellmul(E, P, 2);
  if (Q != [361/16, 4389/64], fail("Q = 2P"));
  \\ Q is the triangle (5/2, 8, 19/2): x = (c/2)^2, x+5 = ((a+b)/2)^2, x-15 = ((b-a)/2)^2
  if (Q[1] != (19/4)^2 || Q[1] + 5 != (21/4)^2 || Q[1] - 15 != (11/4)^2, fail("triangle of Q"));
  \\ Lemma 2': x(P - T) for the four 2-torsion T, none a square
  T = [[0], [0, 0], [-5, 0], [15, 0]];
  xs = vector(4, i, ellsub(E, P, T[i])[1]);
  if (xs != [-1, 75, 20, -15/4], fail(Str("x(P-T) = ", xs)));
  if (#select(t -> issquare(t), xs), fail("some x(P-T) is a square"));
  ints = select(t -> issquare(t^3 - 10*t^2 - 75*t), [-5..0]);
  if (ints != [-5, -1, 0], fail(Str("integral x in [-5,0]: ", ints)));
  \\ denominators D_m of x(mQ): even, and primitive divisors for 2 <= m <= 60
  D = vector(60, m, my(d = denominator(ellmul(E, Q, m)[1])); if (!issquare(d), fail("denominator not a square")); sqrtint(d));
  if (D[1] != 4, fail("D_1"));
  if (#select(d -> d % 2, D), fail("some D_m odd"));
  prim = vector(60, m, my(r = D[m]); for (j = 1, m - 1, my(g = gcd(r, D[j])); while (g > 1, r /= g; g = gcd(r, D[j]))); r);
  for (m = 2, 60, if (prim[m] == 1, fail(Str("no primitive divisor at m = ", m))));
  small = [3, 13, 61, 5];
  if (#select(q -> !isprime(q), small), fail("a named prime is not prime"));
  for (m = 2, 5, if (prim[m] % small[m-1] || D[m-1] % small[m-1] == 0, fail(Str("named primitive prime at m = ", m))));
  \\ index lemma: the primitive part of D_m divides D_n exactly when m | n
  for (m = 2, 30, for (n = 1, 60, if ((gcd(prim[m], D[n]) > 1) != (n % m == 0), fail(Str("index lemma ", m, " ", n)))));
  \\ Lemma 5': height constants (Cremona, Prop. 3.5.1), on the minimal model
  if (Em.disc != 36000000 || Em.j != 35152/9 || Em.b2 != -4, fail("Delta, j, b2"));
  mu = (log(abs(Em.disc)) + log(max(1, abs(Em.j))))/6 + log(max(1, abs(Em.b2/12))) + log(2);
  cup = hh(Em.j)/12 + mu + 1.922; clow = mu + 2.14;
  if (cup > 7.7657 || clow > 7.1114, fail("height constants"));
  \\ certified canonical height from the naive height of N P'
  N = 1024; hN = hh(ellmul(Em, Pm, N)[1]);
  hlo = (hN - cup)/N^2; hhi = (hN + clow)/N^2;
  if (hlo < 1.4969 || hhi > 1.4971, fail(Str("height interval ", [hlo, hhi])));
  if (abs(ellheight(Em, Pm) - (hlo + hhi)/2) > hhi - hlo, fail("ellheight outside interval"));
  \\ doubling and resultant
  F = x^4 - Em.b4*x^2 - 2*Em.b6*x - Em.b8; G = 4*x^3 + Em.b2*x^2 + 2*Em.b4*x + Em.b6;
  if (G != 4*(x + 3)*(x + 8)*(x - 12), fail("G"));
  R = polresultant(F, G);
  if (R != 2^16 * 3^4 * 5^12, fail(Str("resultant ", R)));
  for (m = 1, 8, my(X = ellmul(Em, Pm, m)[1], Y = ellmul(Em, Pm, 2*m)[1]);
    if (subst(F, x, X)/subst(G, x, X) != Y, fail("duplication")));
  CL = 3*clow - log(4) + 3*log(13) + log(abs(R));
  \\ the inequality excludes 6 <= m <= 10^4 (with the lower end of the height interval on the left,
  \\ the upper end on the right) and m = 2..5 are not excluded
  for (m = 2, 10^4,
    f = factor(2*m)[, 1]; rho = sum(i = 1, #f, 1/f[i]^2); et = 2*sum(i = 1, #f, log(f[i])); w = #f;
    my(ex = 3*m^2*hlo - CL > et + 4*m^2*rho*hhi + w*cup);
    if (m >= 6 && !ex, fail(Str("m = ", m, " not excluded")));
    if (m <= 5 && ex, fail(Str("m = ", m, " unexpectedly excluded"))));
  \\ tail: rho <= 0.452293 for every n, and the bound for m >= 8
  if (sum(i = 1, primepi(20000), 1./prime(i)^2) + 1/20000 > 0.452293, fail("rho bound"));
  if ((3 - 4*0.452293)*hlo <= 1.78, fail("leading coefficient"));
  if (1.78*64 <= 62.5 + (2 + 7.77*1.443)*log(16), fail("tail at m = 8"));
  \\ Theorem 3 for n <= 5, by divisor pairs
  for (n = 1, 5, e = D[n]/2; r = T120(20*e^2);
    if (r != numdiv(n), fail(Str("T120(20 e_", n, "^2) = ", r))));
  \\ k = 1 family and k = 0 on primes
  for (rr = 1, 6, if (T120(20*4^rr) != 1, fail("T120(20*4^r)")));
  forprime (p = 2, 1000, if (T120(p) != 0, fail("prime K")));
  print("ALL CHECKS PASSED");
}

iferr(main(), err, print("FAIL: ", errname(err), ": ", err); quit(1));
quit(0);
