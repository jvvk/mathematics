"""Each entry plants one wrong constant or formula; the program must then exit nonzero."""
import subprocess, sys, tempfile, shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
V = Path(__file__).parent
M = [("star.py","T=1+2*a","T=1+3*a"),("star.py","(5*t*t+t)**3)","(6*t*t+t)**3)"),("star.py","N=X*(X*X-T*I)**2","N=X*(X*X-I)**2"),
 ("check5.py","(3*(t+2))**3","(2*(t+2))**3"),("check5.py","h=1+2*v","h=1+3*v"),
 ("chord_fixed.py","Jn = B*(k*B + (5-k)*l)","Jn = 3*B*(k*B + (5-k)*l)"),("chord_fixed.py","range(1, 4)","range(1, 5)"),
 ("four.py","x*(x**2-x+1)**5","x*(x**2-x+2)**5"),
 ("sharp.py","F('3.96')","F('3.86')"),("sharp.py","1-r**3-3*t*r**2","1-r**3-6*t*r**2"),
 ("cone_grid.py","F('1.237'))","F('1.137'))"),("cone_grid.py","F('13.49')","F('14.49')"),("cone_links.py","F('2.25')*(1+x)**5","F('1.25')*(1+x)**5"),("cone_links.py","27*v*v*u","60*v*v*u"),
 ("check_bounds.py","'8.192'","'8.1'"),("check_bounds.py","'2.83')","'2.8')"),
 ("thin.py","2*r**3)**2","F('2.1')*r**3)**2"),("thin.py","'.107'","'.106'"),("thin.py","2*d*j","3*d*j"),("thin.py","F(5,12)*r**2","F(6,12)*r**2"),
 ("unequal.py","y=-q**2*(1+T*x)","y=-q**2*(1+2*T*x)"),("grid_limits.py","F('9.35')","F('8.35')"),("grid_limits.py","F('.751')","F('.95')"),("cone_projection.py","R=4*b*z+(L-3*z)*y","R=8*b*z+(L-3*z)*y"),("cone_projection.py","D=4*(L*y+2*b*z)*(L*y+b*z)","D=2*(L*y+2*b*z)*(L*y+b*z)")]
def run(m):
    f, a, b = m
    if a is None: return f"{f}: NO MUTANT YET"
    with tempfile.TemporaryDirectory() as d:
        shutil.copytree(V, d, dirs_exist_ok=True); p = Path(d)/f; s = p.read_text()
        if a not in s: return f"{f}: ANCHOR MISSING {a}"
        p.write_text(s.replace(a, b, 1))
        try: r = subprocess.run([sys.executable, f], cwd=d, capture_output=True, timeout=100).returncode
        except subprocess.TimeoutExpired: return f"{f}: TIMEOUT {a}"
        return f"{f}: {'rejected' if r else 'SURVIVED'} [{a} -> {b}]"
with ThreadPoolExecutor(4) as e: print("\n".join(e.map(run, M)))
