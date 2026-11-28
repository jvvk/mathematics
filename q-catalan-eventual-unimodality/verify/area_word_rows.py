"""Exact Dyck-area rows by carry-free packed integer transfer.
No floating-point arithmetic is used for any mathematical check or statistic.
Run: python3 area_word_rows.py 400 --out rows400   (about 6 minutes; writes rows400/summary.jsonl)
Rows are checked individually; state can be saved with --state-every. The packed rows themselves (about 1.2 GB
for n <= 400) are written only with --keep-rows. The stored certificate output is area_word_rows.jsonl.
(Release copy of the program that produced the paper's rows, verify_exact.py; only the --keep-rows switch and
this docstring are new.)
"""
import argparse, hashlib, json, math, os, pickle, time, zlib
import sys
if sys.flags.optimize:
    sys.exit("run without -O: the checks are assertions")
sys.path.insert(0, str(__import__('pathlib').Path(__file__).parent))  # rows.py, also under python3 -I
from pathlib import Path
from fractions import Fraction


def analyse(b):
    N = len(b)-1
    peak = max(b)
    modes = [j for j,v in enumerate(b) if v == peak]
    m = modes[0]
    unimodal = all(b[j] <= b[j+1] for j in range(m)) and all(b[j] >= b[j+1] for j in range(m,N))
    failures_k = [N-j for j in range(1,N) if b[j]*b[j] < b[j-1]*b[j+1]]
    # Minimum positive relative climb; comparisons use Fraction, never floats.
    gaps = [(Fraction(b[j+1]-b[j],b[j]),j) for j in range(m) if b[j+1]>b[j]]
    gap,j = min(gaps) if gaps else (None,None)
    curvature = []
    for t in range(max(1,m-2),min(N,m+3)):
        curvature.append([t,str(Fraction(b[t]*b[t]-b[t-1]*b[t+1],b[t]*b[t]))])
    return dict(N=N,modes_b=modes,unimodal=unimodal,lc_fail_k=sorted(failures_k),
                lc_star=all(k<26 for k in failures_k),
                min_positive_relative_climb=[j,str(gap)] if gap is not None else None,
                near_mode_lc_relative=curvature)


def run(args):
    out=Path(args.out); out.mkdir(exist_ok=True)
    width=(2*args.nmax+7)//8 # Catalan <= 4^n < 256^width for n>0
    bits=8*width
    state=[1]; start=0
    if args.resume:
        with open(args.resume,'rb') as f: saved=pickle.load(f)
        assert saved['width']==width
        state=saved['state']; start=saved['n']
    began=time.monotonic()
    summary=open(out/'summary.jsonl','a' if args.resume else 'w')
    for n in range(start+1,args.nmax+1):
        if n==1:
            state=[1]
        else:
            # F_{n,h}(q)=q^h sum_{t>=h-1} F_{n-1,t}(q).
            # Iterate from high h down; update in place to limit memory.
            state.append(0)
            acc=0
            for h in range(n-1,0,-1):
                acc+=state[h-1]
                state[h]=acc << (bits*h)
            state[0]=acc
        packed=sum(state)
        N=n*(n-1)//2
        raw=packed.to_bytes((N+1)*width,'little')
        b=[int.from_bytes(raw[t:t+width],'little') for t in range(0,len(raw),width)]
        catalan=math.comb(2*n,n)//(n+1)
        assert sum(b)==catalan,(n,'Catalan')
        assert b[0]==b[-1]==1
        if n<=16:
            from rows import row
            assert b==row(n)[::-1],(n,'independent staircase DP')
        result=analyse(b)
        result.update(n=n,width_bytes=width,sha256=hashlib.sha256(raw).hexdigest(),catalan=str(catalan))
        assert result['unimodal'],(n,'UNIMODALITY COUNTEREXAMPLE')
        # Do not assume LC*: retain any counterexamples in output.
        if args.keep_rows:
            target=out/f'row_{n:04d}.bin.z'
            temp=target.with_suffix('.tmp')
            temp.write_bytes(zlib.compress(raw,1)); temp.replace(target)
        summary.write(json.dumps(result,separators=(',',':'))+'\n'); summary.flush()
        if n<=8 or n%10==0 or n==args.nmax:
            print(json.dumps(dict(n=n,modes_b=result['modes_b'],unimodal=result['unimodal'],lc_star=result['lc_star'],lc_fail_k=result['lc_fail_k'],elapsed_seconds=round(time.monotonic()-began,2))),flush=True)
        if args.state_every and (n%args.state_every==0 or n==args.nmax):
            tmp=out/'state.tmp'
            with open(tmp,'wb') as f: pickle.dump(dict(n=n,width=width,state=state),f,protocol=5)
            tmp.replace(out/'state.pkl')
    summary.close()
    (out/'metadata.json').write_text(json.dumps(dict(nmax=args.nmax,width_bytes=width,algorithm='area-word suffix transfer, base 256**width, exact integers',independent_check_through=16),indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('nmax',type=int); p.add_argument('--out',default='exact300'); p.add_argument('--state-every',type=int,default=0); p.add_argument('--resume'); p.add_argument('--keep-rows',action='store_true')
    run(p.parse_args())
