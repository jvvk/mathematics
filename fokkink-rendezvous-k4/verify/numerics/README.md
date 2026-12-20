Floating-point experiments behind Table 2 (not proofs). Copied from the 17 Dec 2026 scratchpad.
prepC.py exports Du's matrix (needs ../../coupling/global_check.py paths and the compiled joint.so);
stqp.py local search on the simplex; ceil.py stopping-plan cutting-plane LP (QCH env var sets raw charges
18q1,14q2,11q3,9q4 in millionths; args: rounds, refine depth, tag, [law files]).
Logs: qA (q1=3.375), qB (q2-4=3.41), qC (all 3.41), qD (q2-4=3.33), refined_r1 (one-level refinement).
fw.py / asc.py: per-row and joint plane re-optimisation (abandoned; best joint gain 0.0016156 on [0.215,1]).
Du-charge base run (ceiling <= 3.53337, best plan 3.52701, 12 rounds) was printed to the console only; rerun: python3 ceil.py 12 0 base.
