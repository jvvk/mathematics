\\ Section 1: at r = 60/343 (the ray of P = 98, A = 420) the curve E_c has rank 1 and the three triangles lie on it.
fail(msg) = print("FAILED: ", msg); quit(1);
r = 60/343; c = r^2; E = ellinit([0, 1, 0, -72*c, -64*c - 432*c^2]); M = ellminimalmodel(E);
rk = ellrank(M); if(rk[1..2] != [1, 1], fail("rank"));
s = 49; T = [[25,12,12],[9,20,20],[15,10,24]];
for(i = 1, 3, [x, y, z] = T[i]; if(!ellisoncurve(E, [-4*(x*y+y*z+z*x)/s^2, 4*(x-y)*(y-z)*(z-x)/s^3]), fail("point")));
if(98^2*r/4 != 420, fail("area"));
print("ec_ray98.gp: OK");
