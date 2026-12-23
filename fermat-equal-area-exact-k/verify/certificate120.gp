\\ certificate120.gp: checks for Theorem 3 (120-degree triangles) of the equal-area paper, v2.
\\ Success: the last line printed is ALL CHECKS PASSED (and exit status 0).
default(parisizemax, 4*10^9);
default(parisize, 512*10^6);
default(realprecision, 80);

fail(s) = error(Str("FAIL: ", s));
hh(q) = log(max(abs(numerator(q)), denominator(q)));
\\ exact rational bounds for logarithms: for rational u >= 0, expLo(u) <= e^u <= expHi(u)
expLo(u) = {my(s = 1, t = 1); for (k = 1, 80, t *= u/k; s += t); s};
expHi(u) = expLo(u) + u^81/81! * 3^ceil(u);
\\ rational lo < log(a) < hi, certified by expHi(lo) < a < expLo(hi)
logLo(a) = {my(l = floor(log(a)*10^12 - 1)/10^12); if (expHi(l) >= a, fail(Str("log lower bound for ", a))); l};
logHi(a) = {my(h = ceil(log(a)*10^12 + 1)/10^12); if (expLo(h) <= a, fail(Str("log upper bound for ", a))); h};
T120(K) = {my(c = 0, b); fordiv(K, a, if(a*a > K, break); b = K/a; if(issquare(a^2 + a*b + b^2), c++)); c};

main() =
{
  my(E, Em, P, Pm, Q, T, xs, ints, D, prim, small, N, cup, clow, hlo, hhi, F, G, R, CL, f, rho, et, w, e, r);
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
  for (m = 2, 30, for (n = 1, 60, my(g = gcd(prim[m], D[n]));
    if ((n % m == 0 && g != prim[m]) || (n % m && g != 1), fail(Str("index lemma ", m, " ", n)))));
  \\ Lemma 6(c): height constants (Cremona, Prop. 3.5.1) on the minimal model, in exact rational arithmetic.
  \\ Delta = 2^8 3^2 5^6, j = 2^4 13^3 / 3^2, |b2/12| < 1, so mu = 3 log 2 + log 5 + (1/2) log 13.
  if (Em.disc != 2^8 * 3^2 * 5^6 || Em.j != 2^4 * 13^3 / 3^2 || Em.b2 != -4, fail("Delta, j, b2"));
  if (abs(Em.b2/12) >= 1, fail("log+ |b2/12| is not 0"));
  my(l2 = logLo(2), L2 = logHi(2), L3 = logHi(3), l3 = logLo(3), L5 = logHi(5), L13 = logHi(13), l13 = logLo(13), b, muHi);
  muHi = 3*L2 + L5 + L13/2;
  if (abs(muHi - 4.971354) > 10^-5, fail("mu"));
  cup = (4*L2 + 3*L13)/12 + muHi + 1922/1000; clow = muHi + 214/100;
  if (cup >= 77657/10^4 || clow >= 71114/10^4, fail("height constants"));
  \\ certified canonical height from the bit length b of max(|A|, B), x(N P'') = A/B: (b-1) log 2 <= h(A/B) < b log 2
  N = 1024; f = ellmul(Em, Pm, N)[1]; b = #binary(max(abs(numerator(f)), denominator(f)));
  hlo = ((b - 1)*l2 - cup)/N^2; hhi = (b*L2 + clow)/N^2;
  if (hlo <= 14969/10^4 || hhi >= 14971/10^4, fail(Str("height interval ", [hlo, hhi]*1.)));
  if (abs(ellheight(Em, Pm) - (hlo + hhi)/2) > hhi - hlo, fail("ellheight outside interval"));
  \\ doubling and resultant
  F = x^4 - Em.b4*x^2 - 2*Em.b6*x - Em.b8; G = 4*x^3 + Em.b2*x^2 + 2*Em.b4*x + Em.b6;
  if (F != x^4 + 216*x^2 + 2304*x + 10512, fail("F"));
  if (G != 4*(x + 3)*(x + 8)*(x - 12), fail("G"));
  R = polresultant(F, G);
  if (R != 2^16 * 3^4 * 5^12, fail(Str("resultant ", R)));
  for (m = 1, 8, my(X = ellmul(Em, Pm, m)[1], Y = ellmul(Em, Pm, 2*m)[1]);
    if (subst(F, x, X)/subst(G, x, X) != Y, fail("duplication")));
  \\ 3 c_low + C = 3 c_low + 3 log 13 - log 4 + log Res < 62.45, the constant displayed in Lemma 6(e)
  CL = 3*clow + 3*L13 - 2*l2 + (16*L2 + 4*L3 + 12*L5);
  if (CL >= 6245/100, fail(Str("3 c_low + C = ", CL*1.)));
  \\ Lemma 6(f): the displayed inequality fails for 6 <= m <= 10^4, for every height in the interval
  \\ (m^2 (3 - 4 rho) h is increasing in h, so the lower end is the hardest to exclude; the displayed 1.4969 < hlo is used).
  \\ For 2 <= m <= 5 the same bounds do not exclude m: those cases use the named primes.
  my(lp = Map());
  for (m = 2, 10^4,
    f = factor(2*m)[, 1]; rho = sum(i = 1, #f, 1/f[i]^2); w = #f;
    et = 2*sum(i = 1, #f, my(v); if (!mapisdefined(lp, f[i], &v), v = logHi(f[i]); mapput(lp, f[i], v)); v);
    my(ex = m^2*(3 - 4*rho)*14969/10^4 - 6245/100 > et + w*cup);
    if (m >= 6 && !ex, fail(Str("m = ", m, " not excluded")));
    if (m <= 5 && ex, fail(Str("m = ", m, " unexpectedly excluded"))));
  \\ tail: rho(n) < 0.452293 for every n (primes below 20000 exactly, the rest below sum_{k > 20000} 1/k^2 < 1/20000),
  \\ then (3 - 4 rho) h > 1.78, 1/log 2 < 1.443, c_up < 7.77 and the bound at m = 8
  if (sum(i = 1, primepi(20000), 1/prime(i)^2) + 1/20000 >= 452293/10^6, fail("rho bound"));
  if ((3 - 4*452293/10^6)*14969/10^4 <= 178/100, fail("leading coefficient"));
  if (1/l2 >= 1443/1000 || cup >= 777/100, fail("1/log 2 or c_up"));
  if (178/100*64 <= 6245/100 + (2 + 777/100*1443/1000)*4*L2, fail("tail at m = 8"));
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
