\\ Claim: y = k^2+(k+1)^2 and y^2 = m^2+(m+1)^2 only for y = 1, 5.
\\ Reduction (Section 2 of the paper): u = 2k+1, 1 + W sqrt2 = (1+sqrt2)(a+b sqrt2)^2 with W = y, so
\\ a^2+4ab+2b^2 = 1 and u^2 = a^2+2b^2; then a+b sqrt(-2) = +-(p+q sqrt(-2))^2 gives Thue F_s(p,q) = 1.
fail(msg) = print("FAIL: ", msg); quit(1);
{iferr(\\ any PARI error becomes a FAIL line and exit 1
ys = [];
for (s = 0, 1,
  sg = (-1)^s;
  \\ F_s(p,q) = (a^2+4ab+2b^2) with a = p^2-2q^2, b = sg*2pq
  Fh = (x^2-2)^2 + 4*(x^2-2)*(sg*2*x) + 2*(2*x)^2;
  if (!polisirreducible(Fh), fail("reducible"));
  S = thue(thueinit(Fh, 1), 1);          \\ flag 1: unconditional
  print("form ", s, ": ", Fh, "  solutions ", S);
  foreach (S, v, p = v[1]; q = v[2];
    a = p^2 - 2*q^2; b = sg*2*p*q; u = p^2 + 2*q^2;
    if (a^2 + 4*a*b + 2*b^2 != 1, fail("back-substitution"));
    W = a^2 + 2*a*b + 2*b^2; y = (u^2 + 1)/2;
    if (W != y, fail("W != y"));
    if (!issquare(2*y^2 - 1), fail("y^2 not sum of consecutive squares"));
    ys = setunion(ys, [y])));
print("all y: ", ys);
if (ys != [1, 5], fail("solution set"));
\\ independent brute force
for (k = 0, 10^6, y = k^2 + (k+1)^2; if (issquare(2*y^2 - 1) && !setsearch([1,5], y), fail(y)));
print("brute force k <= 1e6: only y = 1, 5");
print("PASS");
, E, print("FAIL error: ", E); quit(1));
}
quit(0);
