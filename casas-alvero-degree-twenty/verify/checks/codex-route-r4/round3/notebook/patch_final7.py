from pathlib import Path
p=Path('p17m7.py');s=p.read_text().split("if __name__")[0]
s=s.replace('from extra7 import small',Path('extra7.py').read_text().split('def h(')[0]).replace('   print("upper",d,E[()]//17%17);return','   assert d>20 and E[()]%289\n   return').replace('   assert sum(c*sign[m[0]] for m,c in A.items() if wt(m)==d)%17\n   return','').replace('   if ev(Y)==0:print("higher",d,Y,sign)','   assert ev(Y)!=0').replace('  if not any(a!=0 for a in Y.values()):pass','')
s+=Path('sm7.py').read_text().split('def calc(Y):')[1].split('for t in [F.zero()')[0].join(['def calc(Y):',''])
p.write_text(s)
