from fourier import weights
count=0
margin=10**24
for line in open('integrals.txt'):
    n,h,j,k,f,l,r=map(int,line.split())
    a,b=weights(n,h,j%2==0,f)[j,k]
    if a==b:
        assert a==0 and j*k%2 and f==0 and l<=0<=r
    else:
        margin=min(margin,l-a*10**9,b*10**9-r)
        assert margin>0
    count+=1
print('weights checked',count,'minimum nontrivial margin in 1e-27 units',margin)
