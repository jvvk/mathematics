"""Run a cover verifier (default independent/verify_cover.py) on the decompressed faces.txt.gz; used by the mutants."""
import gzip, os, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
ver = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "independent", "verify_cover.py")
with tempfile.TemporaryDirectory() as tmp:
    log = os.path.join(tmp, "faces.txt")
    open(log, "w").write(gzip.open(os.path.join(HERE, "faces.txt.gz"), "rt").read())
    sys.exit(subprocess.run([sys.executable, ver, log]).returncode)
