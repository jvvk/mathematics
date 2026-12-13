from pathlib import Path
p=Path('NOTE_CORE.md')
s=p.read_text().replace('at most seven.','at most six.').replace('The first three levels prove the theorem. Subsequent checks concern the frontier.', 'Sections 8–9 finish multiplicity seven, using the additional scripts alongside the driver. The logs collect the intermediate results.').replace('This finishes multiplicity eight and proves the theorem.','This finishes multiplicity eight.').replace('## Appendix. Partial exclusions at multiplicity seven','## 8. Multiplicity seven').replace('Use the same notation and ordering. The following gives necessary conditions only for the remaining sets. The index hereafter is in the list of 18 remaining after Check 15, **not** the list for eight.',"""The index hereafter is in the following list of 18 remaining after Check 15. The first column numbers these sets in order.

|index|$J$|checks|
|---|---|---|
|0,1|10 11 / 10 12|16|
|2|14 17 18|23–25|
|3,4|11 13 16 18 / 11 14 15 16|20–22|
|5|7 8 10 16 17|18|
|6,7|10 11 12 16 18 / 10 11 13 17 18|16|
|8,9|10 12 13 16 17 / 10 12 13 17 18|16|
|10|11 12 15 16 17|20–22|
|11|11 14 16 17 18|17|
|12|12 13 14 17 18|23–25|
|13|12 13 15 16 17|26–27|
|14|13 14 15 17 18|17|
|15,16|10 11 12 13 16 17 / 10 11 13 14 16 18|16|
|17|7 9 11 13 14 15 16|19|""")
s=s.replace('At 2 the reduction','Since the leading nonzero term is at $m$, both $b_m$ and $y_m$ are nonzero. At 2 the reduction').replace('hence $B=0,C=1$ by the root 1','hence $B=0,C=1$ by the root 1').replace('In the first six rows $r=10$.','In the first six rows $r=10$. At 5 any zero label forces an exact zero since all ten roots reducing to zero are already accounted for.').replace('In this table a string of consecutive indices is written as an interval.','').replace('Here $y','Here $y')
s=s.replace('The low ideals in `arithmetic8.scaled`','The low ideals constructed from `arithmetic8.scaled`')
s=s.replace('If $d=t$, then $x_{11}=x_{15}$.','If $d=t$, then $x_{11}=x_{15}$.')
s=s.replace('All lists of subsets are ordered','All indexed lists of subsets are ordered')
s=s.replace('The script checks omission bounds, solves through at most degree six in the ratios, and rejects every call.', 'The script checks omission bounds, solves through at most degree six in the ratios, and rejects every call.')
s=s.replace('The only further free slot 17','The remaining free slot 17')
s=s.replace('For every root of $H$ at 17 (meaning the label of slot 17)', 'For every root of $H$ assigned to slot 17')
s=s.replace('A single index at the least gap','A single index at the least gap')
s=s.replace('since 209 has valuation one','since 209 has valuation one')
s=s.replace('The reduced series have these factors by (1) and the above cancellations.', 'The reduced series have these factors by (1) and the above cancellations.')
p.write_text(s)
