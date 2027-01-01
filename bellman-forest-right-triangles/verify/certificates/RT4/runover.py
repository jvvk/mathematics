from verifyover import *
rows=[(1,1,3527468,3604718),(1,0,3604718,3613042),(1,2,3613042,3631569),(-1,2,3715040,3731029),(-1,0,3731029,3754944),(-1,1,3754944,3802561)]
if __name__=='__main__':
 for s,m,l,h in rows:
    print(s,m,l+1,h,cover(lambda k:test(k,s,m),(l+1)*10**8,h*10**8,10000),flush=True)
