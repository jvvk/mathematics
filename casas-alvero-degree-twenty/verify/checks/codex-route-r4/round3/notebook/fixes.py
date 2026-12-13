from pathlib import Path
s=Path('round2/PROOF10.md').read_text().replace('Six contain both','Five contain both').replace('The other six','The other seven').replace('## The five cases containing','## The six cases containing')
s=s.replace('before','before')
s=s.replace('|11,13,16,18|AD','|10,11,12,13,16,17|B|−2309450|18,0,3,16,14,2|14:8|\n|11,13,16,18|AD')
s=s.replace('In the fifth, 14 is alone','In the sixth, row B forces 18 to vanish (its original weight was 7), and 14 is alone at \\(2t\\) below 16. In the fifth, 14 is alone')
Path('PROOF10.md').write_text(s)
s=Path('round2/PROOF9.md').read_text().replace('If \\(d>t\\), at a witness','If \\(d<t\\), at a witness').replace('Thus \\(d\\le t\\).','Indeed \\(10d<1+(r-9)d\\). Thus \\(d\\ge t\\).').replace('if \\(d<t\\), a unit otherwise','if \\(d>t\\), a unit otherwise')
s=s.replace('## 1.','**Correction to round 2.** Section 2 reverses the earlier erroneous comparisons of \\(d\\) with \\(t\\). The homogeneous tests themselves are unchanged.\n\n## 1.')
Path('PROOF9.md').write_text(s)
