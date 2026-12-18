
import sys, json, time, os, pickle
from multiprocessing import Pool
exec(open('bb5.py').read())
def job(args):
    n,k,j,lim=args
    st=steps(n,k); N=st[j][1]+1; H=st[j+1][0]
    t=time.time()
    try:
        order,stats,found,tree=search5(n,k,N,H,lim)
        res={'n':n,'k':k,'j':j,'N':N,'H':str(H),'stats':stats,'found':bool(found),'time':round(time.time()-t,1),'status':'done'}
        if not found:
            pickle.dump({'n':n,'k':k,'N':N,'H':H,'tree':tree},open(f'certs/cert_{n}_{k}_{j}.pkl','wb'))
    except TimeoutError:
        res={'n':n,'k':k,'j':j,'N':N,'H':str(H),'status':'timeout','time':round(time.time()-t,1)}
    with open(f'certs/r5_{n}_{k}_{j}.json','w') as f: json.dump(res,f)
    return res
if __name__=='__main__':
    os.makedirs('certs',exist_ok=True)
    pairs=[]
    for p in sys.argv[1].split(','):
        if ':' in p: pairs.append(tuple(map(int,p.split(':'))))
        else:
            n=int(p); pairs+= [(n,k) for k in range(2,n)]
    lim=int(sys.argv[2])
    jobs=[]
    for n,k in pairs:
        st=steps(n,k)
        for j in range(len(st)-1):
            H=st[j+1][0]; N=st[j][1]+1
            if H==2 and N==comb(n-1,k-1)+1 and n in (2*k,2*k+1): continue  # EKR
            if not os.path.exists(f'certs/r5_{n}_{k}_{j}.json'): jobs.append((n,k,j,lim))
    jobs.sort(key=lambda x: x[0])
    with Pool(int(sys.argv[3]) if len(sys.argv)>3 else 9) as p:
        for r in p.imap_unordered(job,jobs):
            print(r,flush=True)
