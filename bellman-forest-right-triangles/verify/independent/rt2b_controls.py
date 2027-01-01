"""Negative controls for rt2b_lower / rt2b_lower_slope: each wrong variant must fail."""
from mpmath import mpf
import engine2 as E
import rt2b_lower as LM, rt2b_lower_slope as LS
orig_check = E.check
def run(mod, k0, k1, patch):
    E.check = patch
    try: return mod.lower_box(mpf(k0), mpf(k1))
    finally: E.check = orig_check
def no_late(lst, W, Lhi, early_from=None, late_upto=None, **kw): return orig_check(lst, W, Lhi, early_from=early_from, late_upto=None, **kw)
def no_early(lst, W, Lhi, early_from=None, late_upto=None, **kw): return orig_check(lst, W, Lhi, early_from=None, late_upto=late_upto, **kw)
def longer(lst, W, Lhi, **kw): return orig_check(lst, W, Lhi*1.0001, **kw) if W.mid() != 1 else orig_check(lst, W*0.9999, Lhi, **kw)
allok = True
for mod, k0, k1 in ((LM, '0.55', '0.55005'), (LM, '0.62', '0.62005'), (LS, '0.48', '0.48005')):
    res = (mod.lower_box(mpf(k0), mpf(k1)), run(mod, k0, k1, no_late), run(mod, k0, k1, no_early), run(mod, k0, k1, longer))
    # the controls are the two dropped rules (each must fail); the 0.01% longer claim is informational only: the
    # tight intervals are skipped there (the hand argument of both.md, its identities checked in rt2b_identities), so the rest keeps a margin above 0.01%
    allok = allok and res[0] == 'ok' and res[1] != 'ok' and res[2] != 'ok'
    print(mod.__name__, k0, 'control', mod.lower_box(mpf(k0), mpf(k1)), '| no late rule:', run(mod, k0, k1, no_late),
          '| no early rule:', run(mod, k0, k1, no_early), '| claim 0.01% longer:', run(mod, k0, k1, longer))
print('ALL', allok)
raise SystemExit(0 if allok else 1)
