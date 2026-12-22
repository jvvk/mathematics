def coeff(p,mu,N):
    a=[1]+[0]*N
    for j in range(1,N+1):
        if j%p==0: continue
        if j%mu:
            for i in range(N,j-1,-1):
                a[i]+=a[i-j]
        for i in range(j,N+1):
            a[i]+=a[i-j]
    return a

if __name__=='__main__':
    expected={7:[0,1,2,2],13:[0,1,2,5]}
    for p,mu in [(7,4),(13,2)]:
        a=coeff(p,mu,9000)
        print(p,a[:12])
        for k in range(4):
            b=a[4*p**k-1::4*p**k]
            m=0
            while all(x%p==0 for x in b):
                m+=1
                b=[x//p for x in b]
            print(k,len(b),m,[x%p for x in b[:16]])
            if m!=expected[p][k]: raise SystemExit(f'FAIL p={p} k={k}: valuation {m}')
