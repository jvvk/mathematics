# Dyadic cells, fixed point arithmetic. z lies in a square of half-width h/H
# centered at (x+iy)/H. Only upper half disk. |z| <= 4/5.
H=2**36
def test(x,y,h):
    global cnt
    if 250000*(max(abs(x)-h,0)**2+max(y-h,0)**2)>159201*H*H: return
    u,v,b=H,0,0
    m=0
    # N>=17. 1-(4/5)^17 > 977/1000
    c=977*H//9000
    for i in range(50):
        a=(u*x-v*y)//H
        d=(u*y+v*x)//H
        e=(4*b+4)//5+((abs(u)+abs(v))*2*h+H-1)//H+2
        m+=max(0,min(c,u-a+b+e))
        u,v,b=a,d,e
        if m>=9*c: break
    if m+10*((H*4**50+5**50-1)//5**50)<9*c:
        cnt+=1
        return
    assert h>1,(x/H,y/H)
    for i in [-h//2,h//2]:
        for j in [-h//2,h//2]:
            test(x+i,y+j,h//2)
cnt=0
test(H//2,H//2,H//2)
test(-H//2,H//2,H//2)
print(cnt)
