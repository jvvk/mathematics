"""Recheck every project module in a fresh directory with the pinned dependencies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, re, subprocess as sp

os.chdir(Path(__file__).resolve().parent)
sources = sorted(Path("LeanProofs").rglob("*.lean")) + [Path("LeanProofs.lean"), Path("CheckClaims.lean")]
modules = {str(p.with_suffix("")).replace(os.sep, "."): p for p in sources}
done = set()
def check(name):
    if name in done:
        return
    p = modules[name]
    src = p.read_text()
    if re.search(r"\b(sorry|admit|native_decide|unsafe|axiom|implemented_by)\b", src):
        raise SystemExit(f"Audit stopped in {p}")
    for imp in re.findall(r"^import (LeanProofs[.\w]*)", src, flags=re.M):
        check(imp)
    obj = Path(tmp) / p.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    print("Checking", p, flush=True)
    cmd = ["lean","-DrelaxedAutoImplicit=false","-DmaxSynthPendingDepth=3","-o",str(obj),str(p)]
    result = sp.run(cmd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    if result.returncode:
        raise SystemExit(result.stdout)
    if name == "CheckClaims":
        reports = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", result.stdout))
        expected = re.findall(r"^#print axioms (\S+)", src, flags=re.M)
        if len(expected) != 36 or set(expected) != set(reports):
            raise SystemExit("Incomplete axiom report\n"+result.stdout)
        for theorem, axioms in reports.items():
            if set(a.strip() for a in axioms.split(",")) - {"Classical.choice","Quot.sound","propext"}:
                raise SystemExit(f"Unexpected axioms for {theorem}: {axioms}")
        Path("axiom-validation.txt").write_text(result.stdout)
        print(len(reports), "declarations checked against the standard axiom list")
    elif name != "LeanProofs.ProductTrajectory.Report" and result.stdout.strip():
        print(result.stdout)
    done.add(name)

print(sp.check_output(["lean","--version"], text=True).strip())
with TemporaryDirectory() as tmp:
    deps = os.getenv("MATHLIB_LEAN_PATH") or sp.check_output(["lake","env","printenv","LEAN_PATH"], text=True).strip()
    env = dict(os.environ, LEAN_PATH=tmp+os.pathsep+deps)
    for mod in modules:
        check(mod)
print(len(done), "files compiled successfully")
