from pathlib import Path
p=Path('reproduce.py')
s=p.read_text().replace(" passed('7, frontier is indices 2 and 13')",""" import verify2,verify13
 with open('last2.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify2.run()
 passed('7, index 2 at prime 17')
 with open('last13.log','w',buffering=1) as f,contextlib.redirect_stdout(f):
  verify13.run()
 passed('7, index 13 at prime 17')
 passed('7, 18 -> 0. Every multiplicity is at most 6 in a nontrivial example.')""")
p.write_text(s)
