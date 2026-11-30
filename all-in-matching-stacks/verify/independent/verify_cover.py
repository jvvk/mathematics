import bisect, collections, math, sys, time
from fractions import Fraction as Q
start=time.monotonic()
LOW=Q(1,16384); HIGH=Q(32)
def fail(s): raise AssertionError(s)
def check(ok,s):
    if not ok: fail(s)
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def inside(p):return 0<p[0]<1 and LOW<p[1]<HIGH
def closed(p):return 0<=p[0]<=1 and LOW<=p[1]<=HIGH
def homog(p):
    w=math.lcm(p[0].denominator,p[1].denominator)
    return p[0].numerator*(w//p[0].denominator),p[1].numerator*(w//p[1].denominator),w
def linekey(a,b):
    x,y,w=homog(a);X,Y,W=homog(b)
    A=y*W-w*Y; B=w*X-x*W; C=x*Y-y*X
    g=math.gcd(math.gcd(A,B),C);check(g!=0,'zero length edge')
    A//=g;B//=g;C//=g
    if A<0 or A==0 and B<0:A=-A;B=-B;C=-C
    return A,B,C
# Each line holds events [polygon incidence, oriented incidence, one-face incidence, rectangle incidence].
lines={}; segments=set(); pverts=set(); endpoints=set(); points=collections.Counter(); dims=collections.Counter(); area=Q(0)
def add_edge(a,b,kind):
    key=linekey(a,b);axis=0 if key[1] else 1
    t,u=a[axis],b[axis];sgn=1 if t<u else -1
    if t>u:t,u=u,t
    ev=lines.setdefault(key,{})
    for value,mult in ((t,1),(u,-1)):
        v=ev.setdefault(value,[0,0,0,0,0,0])
        if kind=='polygon':v[0]+=mult;v[1]+=mult*sgn
        elif kind=='face':
            v[2]+=mult
            v[4 if mult==1 else 5]+=1
        else:v[3]+=mult*sgn
    if kind=='polygon':segments.add(tuple(sorted((a,b))))
with open(sys.argv[1] if len(sys.argv)>1 else 'faces.txt') as src:
    for row,s in enumerate(src,1):
        d,raw,n,m=s.strip().split(';');d=int(d);n=int(n);m=Q(m)
        vs=[tuple(map(Q,v.split(','))) for v in raw.split()]
        check(d in (0,1,2) and n>=0 and m>0,f'invalid metadata row {row}')
        check(all(closed(p) for p in vs),f'out of rectangle row {row}')
        dims[d]+=1
        if d==0:
            check(len(vs)==1 and inside(vs[0]),f'invalid point row {row}');points[vs[0]]+=1
        elif d==1:
            check(len(vs)==2 and vs[0]!=vs[1],f'invalid segment row {row}')
            endpoints.update(vs);add_edge(*vs,'face')
        else:
            check(len(vs)>=3 and len(set(vs))==len(vs),f'invalid polygon row {row}')
            twice=sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(vs,vs[1:]+vs[:1]))
            check(twice!=0,f'zero area row {row}')
            if twice<0:vs.reverse();twice=-twice
            for a,b in zip(vs,vs[1:]+vs[:1]):
                check(all(cross(a,b,c)>=0 for c in vs),f'nonconvex/crossing polygon row {row}')
                add_edge(a,b,'polygon')
            pverts.update(vs);area+=twice/2
check(endpoints<=pverts,'1-face endpoint absent from polygon vertices')
check(set(points)<=pverts,'0-face absent from polygon vertices')
check(all(v==1 for v in points.values()),'duplicate point faces')
check(area==HIGH-LOW,'wrong total polygon area')
rect=[(Q(0),LOW),(Q(1),LOW),(Q(1),HIGH),(Q(0),HIGH)]
for a,b in zip(rect,rect[1:]+rect[:1]):add_edge(a,b,'rectangle')
print('PARSED',dict(dims),'polygon_vertices',len(pverts),'distinct_segments',len(segments),'lines',len(lines),'area',str(area),'seconds',round(time.monotonic()-start,3),flush=True)
# Insert every polygon vertex that lies in the interior of any polygon edge (including T-junctions).
ordered=sorted(pverts);xs=[p[0] for p in ordered];hs=[homog(p) for p in ordered]
vertical=collections.defaultdict(list)
for p in ordered:vertical[p[0]].append(p)
for values in vertical.values():values.sort(key=lambda p:p[1])
candidates=0;insertions=0
for a,b in segments:
    key=linekey(a,b);A,B,C=key;ev=lines[key]
    if B:
        lo=bisect.bisect_left(xs,a[0]);hi=bisect.bisect_right(xs,b[0]);candidates+=hi-lo
        for k in range(lo,hi):
            x,z,w=hs[k]
            if A*x+B*z+C*w==0:
                t=ordered[k][0]
                if t not in ev:ev[t]=[0,0,0,0,0,0];insertions+=1
    else:
        values=vertical[a[0]];zs=[p[1] for p in values]
        for p in values[bisect.bisect_left(zs,a[1]):bisect.bisect_right(zs,b[1])]:
            if p[1] not in ev:ev[p[1]]=[0,0,0,0,0,0];insertions+=1
print('SPLIT candidates',candidates,'insertions',insertions,'seconds',round(time.monotonic()-start,3),flush=True)
# Verify exact line chains and the open-interval / point decomposition.
atoms=0;internal_atoms=0;boundary_atoms=0;all_graph_vertices=set();vertex_segment_coverage=collections.Counter()
for (A,B,C),ev in lines.items():
    ts=sorted(ev);state=[0,0,0,0]
    def point(t):return (t,(-C-A*t)/B) if B else (Q(-C,A),t)
    for k,t in enumerate(ts):
        p=point(t)
        # Subtract segments ending here; segments starting here are also open and do not cover t.
        vertex_segment_coverage[p]+=state[2]-ev[t][5]
        all_graph_vertices.add(p)
        state=[a+b for a,b in zip(state,ev[t][:4])]
        if k+1==len(ts):check(state==[0,0,0,0],f'unclosed line {A,B,C}');break
        u=ts[k+1];mid=point((t+u)/2)
        if state[0]==0:
            check(state==[0,0,0,0],f'extraneous line coverage {A,B,C,t,u,state}');continue
        atoms+=1
        check(state[1]==state[3],f'boundary cancellation failed {A,B,C,t,u,state}')
        if inside(mid):
            internal_atoms+=1;check(state[0]==2 and state[2]==1 and state[3]==0,f'internal atom failed {A,B,C,t,u,state}')
        else:
            boundary_atoms+=1;check(state[0]==1 and state[2]==0 and abs(state[3])==1,f'boundary atom failed {A,B,C,t,u,state}')
# Every graph breakpoint is a polygon vertex: no hidden endpoints have entered.
check(all_graph_vertices==pverts,'graph endpoint / polygon vertex sets differ')
for p in pverts:
    check(points[p]+vertex_segment_coverage[p]==int(inside(p)),f'vertex coverage failed {p}: points={points[p]}, open_segments={vertex_segment_coverage[p]}')
print('COVER PASS faces',sum(dims.values()),'atoms',atoms,'internal_atoms',internal_atoms,'boundary_atoms',boundary_atoms,'point_faces',len(points),'area',str(area),'seconds',round(time.monotonic()-start,3),flush=True)
