\\ quartic W^2 = f(T), root T = -19; T = -19 + 1/X gives (W X^2)^2 = g(X), g cubic.
f(T) = 7215*(T+19)*(5*T+18)*(50-3*T)*(19*T-60);
g = 7215*(5-77*x)*(107*x-3)*(19-421*x);
if(subst(f(T),T,-19+1/x)*x^4 - g != 0, error("transform"));
k = polcoef(g,3); c2 = polcoef(g,2); c1 = polcoef(g,1); c0 = polcoef(g,0);
E = ellinit([0, c2, 0, k*c1, k^2*c0]);           \\ y'^2 = x'^3 + c2 x'^2 + k c1 x' + k^2 c0, x' = k X, y' = k Y
m0 = 55129906250269197309115; n0 = 3552340753025002787691;
w0 = 1750729549625150227918999841558425242540553711950;
T0 = m0/n0; W0 = w0/n0^2; X0 = 1/(T0+19); Y0 = W0*X0^2;
Pt = [k*X0, k*Y0]; print("on curve: ", ellisoncurve(E, Pt));
M = ellminimalmodel(E, &ch); Q = ellchangepoint(Pt, ch);
print("conductor ", ellglobalred(M)[1], "  torsion ", elltors(M)[1..2]);
print("canonical height of seed ", ellheight(M, Q));
r = ellrank(M); print("rank bounds ", r[1..2]);
if(!ellisoncurve(E, Pt), print("FAILED: seed not on curve"); quit(1));
h = ellheight(M, Q);
if(ellorder(M, Q) != 0 || h < 48.660 || h > 48.661, print("FAILED: seed order/height"); quit(1));
print("order.gp: OK");
