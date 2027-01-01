def tree(w):
    S=set()
    x=0
    for j in range(w):
        n=w//2+j%2
        for i in range(x,x+n):
            S.add((i,j))
        x+=n-w*int(j>=w//2)-int(j<w//2)
    return S
def triples(w):
    T=tree(w)
    R={(i%w,j):(i,j) for i,j in T}
    for i in range(w):
        for j in range(w):
            if (i,j) in R:continue
            L=[]
            for a,b in [(i+1,j),(i,j+1),(i-1,j+1),(i-1,j),(i,j-1),(i+1,j-1)]:
                if (a%w,b%w) in R:
                    x,y=R[a%w,b%w]
                    L.append(((a-x)//w,(b-y)//w))
            if len(L)==3:print((i,j),L)
if __name__=='__main__':
    for w in range(3,20,2):
        print(w,sorted(tree(w)) if w<=5 else '')
        triples(w)
