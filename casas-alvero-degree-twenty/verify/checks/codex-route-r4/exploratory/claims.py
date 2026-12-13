from pathlib import Path
f=Path('reproduce.py')
s=f.read_text()
claims=[
'centroid counts and labels at 5',
'low homogeneous ideals for multiplicity 8',
'multiplicity 10 and above, 12 -> 7 -> 0',
'multiplicity 9, linear restrictions',
'multiplicity 9, homogeneous exclusions and first two endpoints',
'multiplicity 9, endpoints 11 and 12, 50 -> 14 -> 0',
'multiplicity 8, first 54 exclusions',
'multiplicity 8, eleven intermediate sets',
'multiplicity 8, small centroid at 17',
'multiplicity 8, unit centroid at 17',
'multiplicity 8, row starting at 12 at prime 17',
'multiplicity 8, deep comparison at 17',
'multiplicity 8, corrected six-root calculation and exceptional tuples',
'multiplicity 8, deep comparison at 19, 119 -> 72 -> 0',
'multiplicity 7, 226 -> 153 -> 18',
'eight sets starting at 10',
'indices 11 and 14 at prime 17',
'index 5, one smaller root',
'index 17, two smaller roots',
'three sets starting at 11, pivot 7 and nonzero top',
'three sets starting at 11, homogeneous branch',
'three sets starting at 11, pivot 9',
'indices 2 and 12, rows starting below 12',
'indices 2 and 12, common row and repeated labels',
'indices 2 and 12, deep lifts',
'index 13, unit patterns at 17',
'index 13, low ratios and final ramified lift']
groups=[[3],[4,5,6],[2,*range(7,15)],[1,15],[17,18,19],[16],[20,21,22],[],[23,24,25],[26,27]]
assert sorted(sum(groups,[]))==list(range(1,28))
lines=[l for l in s.splitlines() if l.startswith(' passed(')]
assert len(lines)==11
for line,seq in zip(lines,groups):
 if not seq:continue
 s=s.replace(line,'\n'.join(f" passed('Check {i}, {claims[i-1]}')" for i in seq))
s=s.replace('import contextlib,sys,runpy,os','import contextlib,sys,runpy')
s=s.replace(" assert len(a['S'])==47319 and len(a['js'])==153",""" assert len(a['S'])==47319 and len(a['js'])==153
 assert a['Counter'](r for J,r in a['js'])=={7:74,8:46,9:13,10:11,11:4,12:3,13:1,14:1}
 assert '19 226 after 5 153' in Path('check7.log').read_text()""")
compile(s,'reproduce.py','exec')
Path('exploratory/driver.txt').write_text(s)
