def sub(p,a,b):
 s=open(p).read();assert a in s
 open(p,'w').write(s.replace(a,b))
sub('proj4.py',' print(J,y,singular(s,90))'," assert singular(s,90)=='17160'")
sub('proj4.py',"B=(B-t{k}) div (z-x{k});","poly W{k}=B-t{k};B=W{k} div (z-x{k});if(W{k}!=B*(z-x{k})){{ERROR(\"division\");}}")
sub('depth17.py',' if not det:return',' assert int(det)!=0')
sub('depth17.py',' for j in [0,30]:\n  if not q:continue',' for j in [0]:\n  if int(q)==0:continue')
sub('depth17.py',"   print(y,l,j,int(q),int(z))","   assert y==[1,1,-2,-2,-2] and int(q)==12 and int(z)==1")
p='depth17.py';open(p+'.new','w').write(open(p).read().split('for y in patterns17():')[0])
sub('quad17.py'," print('sol',sol)"," assert sol[2]!=0")
sub('quad17.py',"  print('test',z,val(form([1,u,2*u,2*u,u]),z))","  assert z!=0 and val(form([1,u,2*u,2*u,u]),z)!=0")
sub('quad17.py',"  print(q,z,val(form([0,0,0,1,-3]),z)%17)","  assert q==12 and (j,z) in ((0,0),(30,1))")
sub('quad17.py','orb17();late()','')
sub('lower17.py',"  print(w,(w**3-u**3)%17)","  assert w and (w**3-u**3)%17\n  assert (r,v)==(182,4417)\n  hits+=1\n assert hits==1")
sub('lower17.py',' for r0,v0',' hits=0\n for r0,v0')
sub('lower17.py','\nlower(Js[12])','')
sub('ee17.py','  if l[3]==l[5]:continue','  if l[3]==l[5] or y[-1] not in dbl:continue')
sub('ee17.py',"   print(l,'D',sol[-1],'delta',dif[l[4]]-dif[l[5]])","""   if d==0:assert sol[-1]!=0
   if l[4]!=l[5]:assert dif[l[4]]!=dif[l[5]]
   elif y[2]==y[4]:
    assert d==16 and y[1]==y[2] and dif[l[3]]!=dif[l[4]]
   print(l,sol[-1],dif[l[4]]-dif[l[5]])""")
sub('ee17.py',"  except Exception:print('singular',l)","  except Exception:raise")
