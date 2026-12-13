"""Exact finite controls. Run with python3 -B -u prior/low.py obstruction.py."""
from math import comb

def hasse(f,k,x):
    return sum(comb(i,k)*f[i]*x**(i-k) for i in range(k,len(f)))

def test12():
    # Distinct labels before reduction. Z is double. Three additional simple
    # unmarked roots fill the capacities left after reduction.
    word='ZATZTCDEBF'+'T'
    assert len(word)==11 and len(set(word))==8
    units={2:'AET',3:'ABC',5:'F',7:'D',11:'T'}
    right={2:4,3:3,5:2,7:5,11:1}
    for p,marks in units.items():
        y=[None]+[int(label in marks) for label in word]
        f=[0]*12+[1]
        for k in range(11,0,-1):
            f[k]=-hasse(f,k,y[k])
        assert all(hasse(f,k,y[k])==0 for k in range(1,12))
        assert all(hasse(f,0,x)%p==0 for x in y[1:])
        # Exact normalized coefficients by downward recursion, independently
        b=[0]*12+[1]
        for k in range(11,0,-1):
            b[k]=-sum(comb(12-k,i-k)*b[i]*y[k]**(i-k) for i in range(k+1,13))
        assert all(f[k]==comb(12,k)*b[k] for k in range(13))
        j=12-right[p]
        assert all((a-(i==12)+(i==j))%p==0 for i,a in enumerate(f))
        assert (1+sum(f[:-1]))%(p*p if p in (2,3,11) else p)==0
        if p==2: assert sum(f)%8==0
        occupied=len(marks)+('Z' in marks)
        if p==7:
            # At slot 6 change 0 to a fifth root other than 1.
            # This preserves H_6=0 identically and affects no other
            # ordinary coefficient mod 7 in the recursion.
            assert all(f[i]*comb(i,6)%7==0 for i in range(6,13))
            assert word[5]=='C' and word.count('C')==1
            occupied+=1
        if p in (5,7): assert len(marks)==1 and 12%p==right[p]
        assert occupied<=right[p] and 9-occupied<=j
        print('p',p,'orders assigned 1',[k for k in range(1,12) if y[k]],
              'f(1)',sum(f),'free zero/nonzero',j-9+occupied,right[p]-occupied,
              'coefficients ascending',f)

def examples():
    for p in [2,3,5,7,11,13,17,19]:
        # X^p-X has no common zero with H_1; X^(p+1)-X^p does.
        f=[0,-1]+[0]*(p-2)+[1]
        assert hasse(f,1,0)%p==p-1 and all(i*f[i]%p==0 for i in range(2,p+1))
        g=[0]*p+[-1,1]
        for k in range(1,p+1):
            x=int(k==p)
            assert hasse(g,0,x)%p==hasse(g,k,x)%p==0
        assert (hasse(g,p,1)//p)%p==1
    print('Hasse controls at the eight primes through 19 OK')
    # For n=j+r with p dividing j and 0<r<p, X^n-X^j is CA mod p.
    # Here are all degrees 3..80 and p<n with p not dividing n.
    cases=0
    for n in range(3,81):
        for p in range(2,n):
            if any(p%i==0 for i in range(2,p)) or not n%p: continue
            # use j = n minus the last nonzero base-p digit contribution at units
            r=n%p
            j=n-r
            assert comb(n,j)%p==1
            f=[0]*j+[-1]+[0]*(r-1)+[1]
            for k in range(1,n):
                assert hasse(f,k,int(k==j))%p==0
            cases+=1
    print('two-term controls (p<n, p does not divide n)',cases)

if __name__=='__main__':
    test12()
    examples()
