from evaluate import *
for A in sys.argv[1:]:
 print('angle',A,flush=True)
 o=Evaluation(Param(Q(A)*arb.pi()/180),1)
 try:o.run()
 except Exception as e:
  print(type(e),e)
  for v,b,x in o.roots[:6]:print(v,[a.label() for a in b],show(x))
