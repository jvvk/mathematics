\\ Independent recheck (shares no code with certificate.py). Run: gp -q --default parisizemax=2G recheck.gp
\\ Primitive solutions of n*sigma(n) = m*sigma(m) with m < n <= 1.5e6: expect 38 (n <= 1e6) and 46,
\\ with largest ratio 189875/119700.
\\ Record pair: factorisations, equality, ratio, 201600 divisors of the gcd, and no common divisor d > 1
\\ keeps a solution. Prints PASS and exits 0 only if every check holds; a mathematical mismatch prints FAIL and exits 1;
\\ a GP error prints ERROR and exits 2.
prim(x, y) = { my(g = gcd(x, y)); fordiv(g, d, if(d > 1 && (x/d)*sigma(x/d) == (y/d)*sigma(y/d), return(0))); 1 };
main() =
{
  my(N = 1500000, v, cnt1 = 0, cnt = 0, maxr = 0, bad = 0, i, j, x, y, X, Y, g);
  v = vecsort(vector(N, n, [n*sigma(n), n]), 1);
  i = 1;
  while(i <= N,
    j = i; while(j < N && v[j+1][1] == v[i][1], j++);
    for(a = i, j, for(b = a+1, j,
      x = min(v[a][2], v[b][2]); y = max(v[a][2], v[b][2]);
      if(prim(x, y), cnt++; maxr = max(maxr, y/x); if(y <= 10^6, cnt1++))));
    i = j + 1);
  if(cnt1 != 38 || cnt != 46, print("FAIL counts ", cnt1, " ", cnt); bad = 1);
  if(maxr != 189875/119700, print("FAIL max ratio ", maxr); bad = 1);
  X = [2,21;3,5;5,4;7,1;11,2;13,2;17,7;19,2;23,6;29,4;31,1;37,2;41,4;43,2;47,2;53,3;61,3;79,2;97,1;113,1;131,1;157,1;349,1;523,1;547,1;1723,1;5581,1;7793,1;889453,1;25646167,1;88009573,1];
  Y = [17,6;23,5;29,6;37,1;41,5;43,3;53,4;61,5;71,1;79,1;89,1;127,1;137,1;229,1;281,1;431,1;433,1;631,1;683,1;1861,1;2791,1;10847,1;13999,1;41761,1;579281,1;732541,1;830279,1;5336717,1];
  x = factorback(X); y = factorback(Y);
  if(factor(x) != X || factor(y) != Y, print("FAIL factorisations"); bad = 1);
  if(x*sigma(x) != y*sigma(y), print("FAIL record equality"); bad = 1);
  if(floor(10^12*y/x) != 2362366614037, print("FAIL record ratio"); bad = 1);
  g = gcd(x, y);
  if(numdiv(g) != 201600, print("FAIL divisor count ", numdiv(g)); bad = 1);
  if(!prim(x, y), print("FAIL record not primitive"); bad = 1);
  print("counts ", cnt1, " ", cnt, "; max ratio ", maxr);
  bad;
}
r = iferr(main(), E, print("ERROR gp: ", E); 2);
if(r == 2, quit(2));
if(r, print("FAILED"); quit(1), print("PASS"); quit(0));
