from pathlib import Path
p=Path('check7.py');s=p.read_text()
a=s.index('   Z=Z.copy()');b=s.index('  # At degree d',a)
s=s[:a]+"""   target_d=d
   Z={i:P([a]) for i,a in Y.items()}
   for d in range(2,target_d+1):
"""+'\n'.join(' '+l for l in s[a:b].splitlines()[1:])+'\n'+s[b:]
p.write_text(s)
