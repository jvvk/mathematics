\\ certificate.gp: PARI/GP certificate for "Integers that are sums of two positive cubes in exactly k ways".
\\ Run: gp -q certificate.gp   Success: the last line printed is ALL CHECKS PASSED (exit 0). A failed check prints FAIL and exits 1;
\\ a parse error can exit 0 without the sentinel, so always check the last line.
default(parisizemax, 4*10^9);

\\ [U:V:W] = [y+2 : 1-y : x] sends a point of E: y^2+y = x^3-1 to C: U^3+V^3 = 9W^3, as a primitive triple with W >= 0.
toC(R) = if(R == [0], [1,-1,0], my(c = [R[2]+2, 1-R[2], R[1]]); c = c*denominator(c); c = c/content(c); if(c[3] < 0, c = -c); c);

\\ Number of unordered pairs x <= y of positive integers with x^3 + y^3 = N.
\\ s = x+y divides N and N < s^3 <= 4N; then t = y-x satisfies 3t^2 = 4N/s - s^2 and t = s mod 2, t < s.
\\ Divisors s are found meet-in-the-middle: s = a*b with a, b running over divisors of two complementary parts of N.
reps(N) =
{
  my(F = factor(N), m = #F~, h, A, B, lo, hi, c = 0, s, t2, t, i0, i1);
  h = m \ 2;
  A = divisors(factorback(F[1..h, ]));
  B = vecsort(divisors(factorback(F[h+1..m, ])));
  lo = sqrtnint(N, 3); hi = sqrtnint(4*N, 3);
  for(i = 1, #A,
    i0 = bsearch_gt(B, lo \ A[i]); i1 = bsearch_gt(B, hi \ A[i]) - 1;
    for(j = i0, i1,
      s = A[i]*B[j];
      if(s^3 > N && s^3 <= 4*N,
        t2 = 4*(N/s) - s^2;
        if(t2 % 3 == 0 && issquare(t2/3, &t) && (s - t) % 2 == 0 && t < s, c++))));
  c;
}
\\ least index i with B[i] > x (B sorted), or #B+1
bsearch_gt(B, x) = { my(l = 1, r = #B + 1, mid); while(l < r, mid = (l + r) \ 2; if(B[mid] > x, r = mid, l = mid + 1)); l; }

\\ Version 2: number of pairs x > y >= 1 with x^3 - y^3 = N, via e = x - y | N, e^3 < N, (6y+3e)^2 = 12N/e - 3e^2.
dreps(N) =
{
  my(c = 0, m, D, s);
  fordiv(N, e,
    if(e^3 >= N, break);
    m = N/e; D = 12*m - 3*e^2;
    if(D > 0 && issquare(D, &s) && (s - 3*e) % 6 == 0 && s > 3*e, c++));
  c;
}

main() =
{
  my(NMAX = 60, KMAX = 3, E, rk, G, W, pos, mixed, R, c, back, w, g, D, cnt);
  \\ 1. E is Cremona 243a1; rank 1, trivial torsion, (1,0) saturated.
  E = ellinit([0,0,1,0,-1]);
  if(ellglobalred(E)[1] != 243, error("conductor"));
  if(elltors(E)[1] != 1, error("torsion not trivial"));
  rk = ellrank(E); if(rk[1] != 1 || rk[2] != 1, error("rank bounds"));
  G = [1,0]; if(!ellisoncurve(E, G), error("generator not on E"));
  if(ellsaturation(E, [G], 1000) != [G], error("saturation"));
  print("E: conductor 243, torsion trivial, rank bounds [1,1], (1,0) saturated at primes <= 1000");
  \\ 2. Multiples nP on C, the inverse map, negation = swap, positivity.
  if(toC(G) != [2,1,1], error("P = (2,1) is not the image of the generator"));
  W = vector(NMAX); pos = List(); mixed = List(); R = [0];
  for(n = 1, NMAX,
    R = elladd(E, R, G); c = toC(R);
    if(c[1]^3 + c[2]^3 != 9*c[3]^3, error(Str("point ", n, " not on C")));
    back = [3*c[3], c[1]-2*c[2], c[1]+c[2]];
    if(back[3] == 0 || [back[1]/back[3], back[2]/back[3]] != R, error(Str("inverse map at ", n)));
    if(toC(ellneg(E, R)) != [c[2], c[1], c[3]], error(Str("negation is not the swap at ", n)));
    W[n] = c[3]; if(c[1] > 0 && c[2] > 0, listput(pos, n)); if(c[1]*c[2] < 0, listput(mixed, n)));
  pos = Vec(pos); mixed = Vec(mixed);
  print("W_1..W_8 = ", W[1..8]);
  print("positive indices n <= ", NMAX, ": ", pos);
  if(pos[1..4] != [1,6,8,13], error("positive indices"));
  if(pos != [1,6,8,13,15,18,20,22,25,27,29,32,34,39,41,46,48,53,55,60], error("positive indices differ from the Table 1 caption"));
  if(W[6] != 348671682660 || W[6] % 7 || W[6] % 438, error("W_6"));
  \\ 3. Primitive divisors (Everest-Ingram-Stevens, Thm 1.2), for 2 <= n <= NMAX.
  for(n = 2, NMAX,
    w = W[n]; for(i = 1, n-1, g = gcd(w, W[i]); while(g > 1, w /= g; g = gcd(w, W[i])));
    if(w == 1, error(Str("no primitive divisor at n = ", n)));
    if(n > 3 && w % 3 == 0, error(Str("primitive part divisible by 3 at n = ", n))));
  print("every W_n, 2 <= n <= ", NMAX, ", has a primitive prime divisor, and none is 3 for n > 3");
  \\ 4. r(9 D_k^3) = r(9 (3 D_k)^3) = k for k <= KMAX; and a census check of reps() for N <= 10^5.
  for(N = 1, 10^5, cnt = 0; for(x = 1, sqrtnint(N\2, 3), if(ispower(N - x^3, 3), cnt++)); if(cnt != reps(N), error(Str("reps() disagrees with brute force at N = ", N))));
  print("reps() agrees with brute force for N <= 10^5");
  for(k = 1, KMAX,
    D = lcm(vector(k, j, W[pos[j]]));
    if(D != [1, 348671682660, 30365509796406018615818250790620][k], error(Str("D_", k, " differs from the paper")));
    cnt = reps(9*D^3); print("k = ", k, ": D_k = ", D, ", r(9 D_k^3) = ", cnt);
    if(cnt != k, error(Str("count at k = ", k)));
    if(reps(9*(3*D)^3) != k, error(Str("count at 3 D_k, k = ", k))));
  print("r(9 (3 D_k)^3) = k also holds for k <= ", KMAX);
  \\ 5. Version 2, differences: mixed indices, dreps() against brute force, r-(9 D'_k^3) = r-(9 (3 D'_k)^3) = k.
  print("mixed indices n <= ", NMAX, ": ", mixed);
  if(mixed[1..6] != [2,3,4,5,7,9], error("mixed indices"));
  if(mixed[1..10] != [2,3,4,5,7,9,10,11,12,14], error("mixed indices differ from Section 6"));
  if(vecsort(concat(pos, mixed)) != vector(NMAX, i, i), error("a multiple is neither positive nor mixed"));
  for(N = 1, 10^5, cnt = 0; for(y = 1, sqrtint(N\3), if(ispower(N + y^3, 3), cnt++)); if(cnt != dreps(N), error(Str("dreps() disagrees with brute force at N = ", N))));
  print("dreps() agrees with brute force for N <= 10^5");
  for(k = 1, KMAX + 1,
    D = lcm(vector(k, j, W[mixed[j]]));
    if(D != [7, 3066, 39591258, 2099269404447222][k], error(Str("D'_", k, " differs from the paper")));
    cnt = dreps(9*D^3); print("k = ", k, ": D'_k = ", D, ", r-(9 D'_k^3) = ", cnt);
    if(cnt != k, error(Str("difference count at k = ", k)));
    if(dreps(9*(3*D)^3) != k, error(Str("difference count at 3 D'_k, k = ", k))));
  print("r-(9 (3 D'_k)^3) = k also holds for k <= ", KMAX + 1);
  print("ALL CHECKS PASSED");
}

iferr(main(), e, print("FAIL: ", errname(e), ": ", e); quit(1));
quit(0);
