from pathlib import Path
p=Path('lift2.py')
s=p.read_text().replace('trace=True','trace=False').replace(' if trace:print(\'row\',I,Y,dbl,new)',""" assert r!=8 or not new
 assert not dbl or dbl==[1]
 print('lift',I,Y,new)""")
s=s[:s.index('   if l+1>=')]+"""   assert 2*(l+1)<17-r and e[l+1]!=0
"""
p.write_text(s)
s=Path('try2.py').read_text().replace("   print('top',I,d,w,Y,B)","""   assert r==7 and w==10
   print('top',I,d,w,Y,B)
   if I==[7,13,14,15,16]:
    assert Y=={12:0,11:0,9:0,10:1} and d==2 and a==10
    assert B=={(8,8,10,10,10):11,(8,)*5:4,(7,):7}
    assert all((11*z*z+4*z**5)**2*40+7*7*2!=0 for z in R)
   elif I==[7,11,12,14,15,16]:
    assert Y=={13:0,9:0,10:1,8:0} and B=={(12,):5,(7,):12} and d
   else:
    assert I in ([7,10,11,12,14,15,16],[7,8,10,14,16],[7,8,9,10,12,14,16],[7,8,9,10,11,12,14,16])
    assert Y=={j:0 for j in range(7,17) if j not in I}""")
s=s[:s.index("if __name__")]+"""def run():
 import all2,ex2
 T=list(table(Js[2]))
 assert len(T)==34 and [t for t in T if min(t[0])>=10]==[([12,13,14,16],6,13)]
 for I,d,a in T:
  if min(I)<12:
   assert a
   search(I,d,a)
 ex2.test2()
 all2.run()
if __name__=='__main__':run()
"""
Path('verify2.py').write_text(s)
p=Path('q30.py')
p.write_text(p.read_text().replace('print(y,int(q),int(z))','assert y==[1,-7,-2,-2,-2] and int(q)==4 and int(z)==10'))
p=Path('ex2.py')
s=p.read_text().replace("test2()\n","").replace("  print('sing',k,[z.truncate(3) for z in a], [z//17%17 for z in eval2(-6,0)])","""  assert k==6 and B==14
  assert [z.truncate(3) for z in a]==[13*x**2,2*x**2] and [z//17%17 for z in eval2(-6,0)]==[4,7]
  assert [z[1] for z in eval2(-6+x,0)]==[15,15]
  assert (3-11*8)%17==0 and pow(-6*pow(8,-1,17),8,17)==16
  break
 else:raise AssertionError""")
s=s[:s.index(" print('D'")]+""" assert D==5 and all((-5*D-6*14*s)%17 for s in (1,-1))
 E=Epoly(17,[12,13,14,16],[12,13,16])
 assert {m:c%17 for m,c in E.items() if c%17 and any(k in (12,13,16) for k in m) and len(m)<=3}=={(13,13,15):9,(13,13):5,(12,13,13):4,(12,12,12):10,(11,13,13):3}
 assert not any(len(m)==1 and m[0] in (12,13,16) and c for m,c in E.items())
"""
p.write_text(s)
