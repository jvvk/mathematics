from pathlib import Path
p=Path('check7.py');s=p.read_text()
s=s.replace('from initial import *','from initial import *\n'+Path('depth7.py').read_text().split('for J in [')[0])
s=s.replace("  if d==19-r:return ('precision',Y)","""  if d==19-r:
   if all(a==0 or a==1 for a in Y.values()) and r==7:
    assert exact(J,Y)==1
    print('exact gcd 1',J,Y,flush=True)
    return
   return ('precision',Y)""")
p.write_text(s)
