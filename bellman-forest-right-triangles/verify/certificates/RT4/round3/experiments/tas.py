from reflect import *
for m,ii in [(0,[278]),(1,[279,283,286]),(2,[287,305,340,347]),(3,[348,350,352]),(4,[377,380,390,400,405]),(6,[407,416,440,465,468]),(7,[468.1,468.2,468.21])]:
 for i in ii:
    try:print(i,m,assess(I(round(i*S/1000)),m))
    except Exception as e:
        import traceback
        print(i,m,traceback.extract_tb(e.__traceback__)[-1].lineno,e)
