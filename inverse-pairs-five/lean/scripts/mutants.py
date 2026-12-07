#!/usr/bin/env python3
"""Mutation tests for LeanProofs/InversePairs (inverse pairs, MSE 5146740): every wrong
variant must FAIL to check.

A mutant counts as caught only when Lean exits with status 1 reporting a genuine (non-timeout) error
inside the mutated file; the first such error is printed. A mutant whose only failure is a timeout (wall
clock or heartbeats), a crash, or an import or build failure is reported as a harness problem and makes
the run fail, so "N mutants, 0 problems" means N genuine rejections.

Each mutant copies one file to InversePairs/Mut.lean with a single textual change and compiles it
with `lake env lean` (single process, background QoS). Unmutated copies must pass (baseline).
"""
import os
import pathlib
import signal
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
D = ROOT / "LeanProofs" / "InversePairs"
MUT = D / "Mut.lean"

MUTANTS = [
    ("orthogonality sums to p - 1", "Rect.lean",
     "ψ p (u * b) = if b = 0 then (p : ℂ) else 0 := by",
     "ψ p (u * b) = if b = 0 then (p : ℂ) - 1 else 0 := by"),
    ("K(0,0) = p", "Rect.lean",
     "lemma K_zero_zero : K p 0 0 = p - 1 := by", "lemma K_zero_zero : K p 0 0 = p := by"),
    ("main term |I||J|/(p - 1)", "Rect.lean",
     "    (N p I J : ℂ) = (#I * #J : ℂ) / p + (1 / (p : ℂ) ^ 2) *",
     "    (N p I J : ℂ) = (#I * #J : ℂ) / (p - 1) + (1 / (p : ℂ) ^ 2) *"),
    ("sine bound with p/4", "Rect.lean",
     "    1 / |Real.sin (Real.pi * k / p)| ≤ (p / 2) * (1 / (k : ℝ) + 1 / ((p : ℝ) - k)) := by",
     "    1 / |Real.sin (Real.pi * k / p)| ≤ (p / 4) * (1 / (k : ℝ) + 1 / ((p : ℝ) - k)) := by"),
    ("divisor bound with eps = 0 allowed", "Div.lean",
     "theorem divisor_bound (ε : ℝ) (hε : 0 < ε) :", "theorem divisor_bound (ε : ℝ) (hε : 0 ≤ ε) :"),
    ("products 1 + kp from k = 2", "Bound.lean",
     "    R p m ≤ ∑ k ∈ Icc 1 (m / p), #(1 + k * p).divisors := by",
     "    R p m ≤ ∑ k ∈ Icc 2 (m / p), #(1 + k * p).divisors := by"),
    ("layer-cake boundary term with the wrong sign", "Bound.lean",
     "      - w ((p - 1) ^ 2 + 1) / p := by", "      + w ((p - 1) ^ 2 + 1) / p := by"),
    ("sum of 1/sqrt a at least 2 sqrt p", "Sums.lean",
     "    2 * (Real.sqrt p - 1) ≤ ∑ a ∈ Ico 1 p, w a ∧",
     "    2 * Real.sqrt p ≤ ∑ a ∈ Ico 1 p, w a ∧"),
    ("full grid within 1/sqrt p of 4", "Sums.lean",
     "|(∑ a ∈ Ico 1 p, w a) ^ 2 / p - 4| ≤ 8 / Real.sqrt p := by",
     "|(∑ a ∈ Ico 1 p, w a) ^ 2 / p - 4| ≤ 1 / Real.sqrt p := by"),
    ("Weil's bound with constant 1", "Weil.lean",
     "theorem weilBound : WeilBound p := by",
     "theorem weilBound : ∀ u v : ZMod p, u ≠ 0 → v ≠ 0 → ‖K p u v‖ ≤ Real.sqrt p := by"),
    ("Weil's bound at u = v = 0", "Weil.lean",
     "theorem weilBound : WeilBound p := by\n  intro u v hu _",
     "theorem weilBound : ∀ u v : ZMod p, ‖K p u v‖ ≤ 2 * Real.sqrt p := by\n  intro u v"),
    ("limit 4", "Limit.lean",
     "      have : Fact p.1.Prime := ⟨p.2⟩; S p.1) atTop (𝓝 5) := by",
     "      have : Fact p.1.Prime := ⟨p.2⟩; S p.1) atTop (𝓝 4) := by"),
]


def check(text: str) -> str:
    """Compile Mut.lean. Returns "ok" (checks, no sorry), "rejected: <first error>" (Lean exits with
    status 1 reporting an elaboration error in Mut.lean itself), or "infra: ..." for a timeout, a crash,
    an import/build failure, or a failure outside Mut.lean.
    Only "rejected" counts as a mutant caught; "infra" is a harness problem."""
    MUT.write_text(text)
    p = subprocess.Popen(["taskpolicy", "-c", "background", "lake", "env", "lean", str(MUT)], cwd=ROOT,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         start_new_session=True)
    try:
        out, err = p.communicate(timeout=1200)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)  # lake's lean child too
        p.communicate()
        return "infra: timed out after 1200 s"
    text = out + "\n" + err
    is_timeout = lambda l: "heartbeats" in l or "timeout" in l
    errors = [l for l in out.splitlines() if "Mut.lean:" in l and ": error:" in l]
    real = [l for l in errors if not is_timeout(l)]
    timeouts = [l for l in text.splitlines() if is_timeout(l)]
    infra_marks = ("unknown module", "object file", "does not exist", "failed to read", "No such file",
                   "unknown package", "could not resolve", "out of memory", "Stack overflow",
                   "segmentation fault", "PANIC", "INTERNAL PANIC")
    if any(m in text for m in infra_marks):
        return "infra: " + next(l for l in text.splitlines() if any(m in l for m in infra_marks))[:300]
    if real:
        if p.returncode != 1:  # Lean reports elaboration errors with exit status 1; anything else is a crash
            return f"infra: exit {p.returncode} after a diagnostic: {real[0][:200]}"
        # A genuine error is the rejection; a heartbeat timeout elsewhere in the file is only noted.
        note = f" (also {len(timeouts)} heartbeat timeout(s) later in the file)" if timeouts else ""
        return "rejected: " + real[0].split(": error:", 1)[1].strip()[:160] + note
    if timeouts:  # timeouts alone never count as a rejection
        return "infra: Lean heartbeat timeout only: " + timeouts[0][:200]
    if p.returncode == 0 and "sorry" not in text and "error" not in text:
        return "ok"
    return f"infra: exit {p.returncode}, no error in Mut.lean: {text.strip()[:300]}"


def main() -> int:
    bad = 0
    sel = [m for m in MUTANTS if not sys.argv[1:] or any(a in m[1] for a in sys.argv[1:])]
    try:
        for f in sorted({m[1] for m in sel}):
            r = check((D / f).read_text())
            print(f"baseline {'ok' if r == 'ok' else 'FAILS (' + r + ')'}: {f}", flush=True)
            bad += r != "ok"
        for name, f, old, new in sel:
            src = (D / f).read_text()
            if src.count(old) != 1:
                print(f"MUTATION DID NOT APPLY: {name}", flush=True)
                bad += 1
                continue
            r = check(src.replace(old, new))
            if r.startswith("rejected"):
                print(f"rejected: {name}\n    {r}", flush=True)
            elif r == "ok":
                print(f"MUTANT SURVIVED: {name}", flush=True)
                bad += 1
            else:
                print(f"HARNESS PROBLEM ({r}): {name}", flush=True)
                bad += 1
    finally:
        MUT.unlink(missing_ok=True)
    print(f"{len(sel)} mutants, {bad} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
