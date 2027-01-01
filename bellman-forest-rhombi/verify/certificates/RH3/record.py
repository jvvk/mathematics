from poly import opt,D
from full import fix
from round2.experiments.extra import fixed
for j in [8.05,8.03,8.028,8.026,8.025,8.023,8,7.5,7,6.7,6.68,6.5,6.4,6,5.5]:
    t,x,y,f=opt(j*D)
    print(j,'poly',*[round(w,10) for w in (f,t/D,y/D-x/D-2*j)],'both',round(fix(j*D)[3],10),end=' ')
    if j>=8:
        v,d,w,e,h,g=fixed(j)
        print('arc',round(g,10),'arc angle',round(h-e,8))
    else:print()
