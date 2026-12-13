"""Check 19 Part B3 (Claude, 2026-12-13): only y17 has valuation s = 1/10; slots 8, 10, 12, 18 at inner minimum b > s.
Inner reduced form h(z) = a + 144 x8 z + 60 z^2 (top term negligible since 12b > 1 + 2b).
 b < 2s: pivot p = first slot attaining b (x_p = 1, earlier 0), others 0 or roots of h, Bx = 0, Lx = 0.
 b > 2s: E = 18 y17^2 + (higher), impossible (no ideal needed).
 b = 2s: scale q^2 (x17 = 1), no pivot: Bx + 16 = 0, Lx + 18 = 0, labels 0 or roots of h, not all zero.
Then compare with the 5-adic requirements (y18 != y8, y10, y17; y8, y10 nonzero) and simplicity of h at shared labels."""
import subprocess
from itertools import product
slots = [8, 10, 12, 18]
B = {8: 10, 10: 14, 12: 4, 18: 10}; L = {8: 18, 10: 11, 12: 7, 18: 2}
h = lambda w: f"(a + 144*x8*{w} + 60*{w}^2)"
lines = ['LIB "primdec.lib";', "ring R = 19, (t8, t10, t12, t18, x8, x10, x12, x18, a), dp;", "ideal I; list C; int i;"]
def block(tag, eqs):
    return [f"I = {', '.join(eqs)};", "I = std(I);",
            f'if (I[1] == 1) {{ print("{tag}: EMPTY"); }} else {{ C = minAssGTZ(I); print("{tag}: " + string(size(C)) + " components"); for (i = 1; i <= size(C); i++) {{ print(std(C[i])); }} }}']
Bs, Ls = "+".join(f"{B[k]}*x{k}" for k in slots), "+".join(f"{L[k]}*x{k}" for k in slots)
for pi, p in enumerate(slots):
    rest = slots[pi + 1:]
    for nz in product((0, 1), repeat=len(rest)):
        on = dict(zip(rest, nz))
        eqs = [f"x{p} - 1", f"t{p}"] + [f"x{k}" for k in slots[:pi]] + [f"t{k}" for k in slots[:pi]] + [Bs, Ls]
        for k in rest:
            eqs += [h(f"x{k}"), f"x{k}*t{k} - 1"] if on[k] else [f"x{k}", f"t{k}"]
        eqs.append(h(f"x{p}"))
        lines += block(f"b<2s pivot {p} nonzero {[k for k in rest if on[k]]}", eqs)
for nz in product((0, 1), repeat=4):
    if not any(nz): continue
    on = dict(zip(slots, nz)); eqs = [Bs + " + 16", Ls + " + 18"]
    for k in slots:
        eqs += [h(f"x{k}"), f"x{k}*t{k} - 1"] if on[k] else [f"x{k}", f"t{k}"]
    lines += block(f"b=2s nonzero {[k for k in slots if on[k]]}", eqs)
lines.append("quit;")
open("s19b3.sing", "w").write("\n".join(lines))
out = subprocess.run(["Singular", "-q", "s19b3.sing"], capture_output=True, text=True, timeout=3000)
print(out.stdout); print(out.stderr[-400:])
