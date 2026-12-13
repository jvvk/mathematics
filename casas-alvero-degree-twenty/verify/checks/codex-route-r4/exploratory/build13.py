from pathlib import Path
p=Path('j13top.py')
s=p.read_text().split('  R=')[0]
s=s.replace(' for y in product',' from projective import ex\n n=0\n for y in product').replace('  assert y[0]!=0','  n+=1\n  assert y[0]!=0')
s+="""
  assert len(a)<=2 and all(b!=0 for b in a)
  if len(a)==2:assert a[0]**10!=a[1]**10
  ids=sorted(set(y)-{0,1})
  ex(Js[13],[ids.index(i)+1 if i>1 else i-1 for i in y]+[-1])
 assert n==20
"""
p.write_text(s)
s=Path('dd13.py').read_text().replace('   print(\'jac\',cols)','   if w==9:continue\n   assert v[3][0]==14 if w==0 else v[3][0]==0')
s=s.replace("     print('solution',ii,a,[(sum(c*b for c,b in zip(l,a))-k) for l,k in zip(mat,g)])","     assert any(sum(c*b for c,b in zip(l,a))!=k for l,k in zip(mat,g))").replace("    else:print('deficient')","    else:raise AssertionError")
Path('dd13.py').write_text(s)
s=Path('ram13.py').read_text().replace("     print(k,sub,a,[r.truncate(4) for r in eqn(a)])","     assert sub==(0,1,2) and a[2][1]==0 and a[2][2] in (10,11) and eqn(a)[3][2]!=0").replace("    else:print('def')","    else:raise AssertionError")
Path('ram13.py').write_text(s)
