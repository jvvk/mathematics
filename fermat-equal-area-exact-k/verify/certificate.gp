\\ certificate.gp: PARI/GP certificate for "Areas shared by exactly k Pythagorean triangles".
\\ Run: gp -q certificate.gp   Success: the last line printed is ALL CHECKS PASSED (exit 0). A failed check prints FAIL and exits 1;
\\ a parse error can exit 0 without the sentinel, so always check the last line.
default(parisizemax, 2*10^9);

main() =
{
  my(E, rk, P, Q, T2, xs, ints, NMAX = 60, D, R, R2, c, w, g, prim, e, bad);
  \\ 1. E: y^2 = x^3 - 36x is minimal, conductor 576, torsion Z/2 x Z/2, rank exactly 1.
  E = ellinit([0,0,0,-36,0]);
  if(ellglobalred(E)[1] != 576 || ellglobalred(E)[2] != [1,0,0,0], error("not minimal or wrong conductor"));
  if(elltors(E)[2] != [2,2], error("torsion"));
  rk = ellrank(E); if(rk[1] != 1 || rk[2] != 1, error("rank bounds"));
  print("E: minimal, conductor 576, torsion Z/2 x Z/2, rank bounds [1,1]");
  \\ 2. Generator. P - T is not a double: x(P - T) for T in E[2] is never a rational square.
  P = [-3,9]; T2 = [[0], [0,0], [6,0], [-6,0]];
  xs = vector(4, i, ellsub(E, P, T2[i])[1]);
  if(xs != [-3,12,-2,18], error(Str("x(P - T) = ", xs)));
  if(#select(t -> issquare(t), xs), error("some x(P - T) is a square"));
  \\    integral points with -6 <= x <= 0 (the bounded real component): x in {-6,-3,-2,0} only.
  ints = select(x -> issquare(x^3 - 36*x), [-6..0]);
  if(ints != [-6,-3,-2,0], error(Str("integral x on the bounded component: ", ints)));
  if(elladd(E, P, [6,0]) != [-2,-8], error("P + (6,0) != (-2,-8)"));
  print("x(P - T) = ", xs, " (no squares); integral x in [-6,0]: ", ints, "; P + (6,0) = (-2,-8)");
  \\ 3. Q = 2P and its multiples: x(mQ) = A_m / D_m^2, D_m even, x(mQ) = x(2mP).
  Q = ellmul(E, P, 2); if(Q != [25/4, -35/8], error("Q"));
  D = vector(NMAX); R = [0];
  for(m = 1, NMAX,
    R = elladd(E, R, Q); R2 = ellmul(E, P, 2*m);
    if(R2[1] != R[1], error(Str("x(mQ) != x(2mP) at m = ", m)));
    if(!issquare(denominator(R[1]), &c), error(Str("denominator not a square at m = ", m)));
    D[m] = c; if(c % 2, error(Str("D_m odd at m = ", m))));
  print("D_1..D_5 = ", D[1..5], "; every D_m (m <= ", NMAX, ") is even");
  \\ 4. Primitive divisors for 2 <= m <= NMAX; the explicit primes 5, 3, 1151, 13 for m = 2..5.
  prim = vector(NMAX);
  for(m = 2, NMAX,
    w = D[m]; for(i = 1, m-1, g = gcd(w, D[i]); while(g > 1, w /= g; g = gcd(w, D[i])));
    if(w == 1, error(Str("no primitive divisor at m = ", m))); prim[m] = w);
  my(small = [5,3,1151,13]);
  if(#select(q -> !isprime(q), small), error("a named prime is not prime"));
  for(m = 2, 5, if(prim[m] % small[m-1] || #select(i -> D[i] % small[m-1] == 0, [1..m-1]), error(Str("explicit prime at m = ", m))));
  print("every D_m, 2 <= m <= ", NMAX, ", has a primitive divisor; 5, 3, 1151, 13 are primitive for m = 2..5");
  \\ 5. Index lemma, checked: the primitive part of D_m divides D_n exactly when m | n (m <= 30, n <= 60).
  for(m = 2, 30, for(n = 1, NMAX,
    g = gcd(prim[m], D[n]);
    if((n % m == 0 && g != prim[m]) || (n % m && g != 1), error(Str("index lemma at m = ", m, ", n = ", n)))));
  \\ 6. e_m | e_n  <=>  m | n for m, n <= 40, with e = D/2.
  e = D/2; bad = 0;
  for(m = 1, 40, for(n = 1, 40, if((e[n] % e[m] == 0) != (n % m == 0), bad++)));
  if(bad, error(Str(bad, " failures of e_m | e_n <=> m | n")));
  print("primitive parts divide D_n iff m | n (m <= 30, n <= ", NMAX, "); e_m | e_n iff m | n (m, n <= 40)");
  print("e_1..e_5 = ", e[1..5]);
  print("N_1..N_3 = 6 e_1^2, 6 e_2^2, 6 e_4^2 = ", [6*e[1]^2, 6*e[2]^2, 6*e[4]^2]);
  if([6*e[1]^2, 6*e[2]^2] != [6, 29400], error("N_1, N_2"));
  print("ALL CHECKS PASSED");
}

iferr(main(), err, print("FAIL: ", errname(err), ": ", err); quit(1));
quit(0);
