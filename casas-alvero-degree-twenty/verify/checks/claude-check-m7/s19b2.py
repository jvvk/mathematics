"""Check 19 Part B2 (s = 1/10, so Bx = 0), labels (Claude, 2026-12-13). Pivot p = first of 8, 10, 12, 18 attaining s
(x_p = 1, earlier ones 0); other slots 0 or roots of H(z) = a + 144 x8 z + 60 z^2 - (a + 144 x8 + 60) z^12 (q is a root);
Bx = 0 and Lx = 0. All solutions over GF(19)-bar via Singular (minAssGTZ, then each component's points)."""
import subprocess
from itertools import product
slots = [8, 10, 12, 18]
B = {8: 10, 10: 14, 12: 4, 18: 10}; L = {8: 18, 10: 11, 12: 7, 18: 2}
H = lambda w: f"(a + 144*x8*{w} + 60*{w}^2 - (a + 144*x8 + 60)*{w}^12)"
lines = ['LIB "primdec.lib";', "ring R = 19, (t10, t12, t18, x8, x10, x12, x18, a), dp;", "ideal I; list C; int i;"]
for pi, p in enumerate(slots):
    rest = slots[pi + 1:]
    for nz in product((0, 1), repeat=len(rest)):
        eqs = [f"x{p} - 1"] + [f"x{k}" for k in slots[:pi]]
        eqs += ["+".join(f"{B[k]}*x{k}" for k in slots), "+".join(f"{L[k]}*x{k}" for k in slots)]
        for k, on in zip(rest, nz):
            eqs += [H(f"x{k}"), f"x{k}*t{k} - 1"] if on else [f"x{k}"]
        for k in (10, 12, 18):
            if k not in rest or not dict(zip(rest, nz))[k]: eqs.append(f"t{k}")
        tag = f"pivot {p} nonzero {[k for k, on in zip(rest, nz) if on]}"
        lines += [f"I = {', '.join(eqs)};", "I = std(I);",
                  f'if (I[1] == 1) {{ print("{tag}: EMPTY"); }} else {{ C = minAssGTZ(I); print("{tag}: " + string(size(C)) + " components, vdim " + string(vdim(I))); for (i = 1; i <= size(C); i++) {{ print(std(C[i])); }} }}']
lines.append("quit;")
open("s19b2.sing", "w").write("\n".join(lines))
out = subprocess.run(["Singular", "-q", "s19b2.sing"], capture_output=True, text=True, timeout=3000)
print(out.stdout); print(out.stderr[-500:])
