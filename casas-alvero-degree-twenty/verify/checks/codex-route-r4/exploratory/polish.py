from pathlib import Path
p=Path('NOTE_CORE.md')
s=p.read_text().replace('the product of the eleven smallest valuations','the sum of the eleven smallest valuations').replace('The scripts named below are in `round3/` except','The scripts for §§1–7 are in `round3/` except')
a=s.index('Thus $d>1/4$')
b=s.index('For index 3, if',a)
s=s[:a]+r"""Thus $d>1/4$ excludes such slots. For $d<1/4$ the linear condition at scale $q$ applies even if these slots are outer.

At $d=1/4$ in index 4 an outer 12 gives $v(b_{12})=2t$ since 13 is inner and $b_{14}$ a unit. Then $v(qb_{12})=1/2$ strictly dominates the terms at 11, 13, 14 and the top. Otherwise put $a=x_{12},b=x_{13}$. The term at order $3d$ divided by $B_{14}$ must vanish. Its coefficient by (1) is
$15-14b+112ab-56a^2$.
On the roots of $zh$ only $(1,1)$ works. This forces $y_{12}=y_{13}=q$, incompatible with the low equalities at 5 (`safeguards.boundary`).

"""+s[b:]
p.write_text(s)
p=Path('reproduce.py')
s=p.read_text().replace('  verify11(V)','  import safeguards\n  safeguards.boundary(V)\n  verify11(V)').replace('  check12()','  safeguards.extra()\n  check12()')
p.write_text(s)
