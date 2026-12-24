from pathlib import Path
import sys,time,subprocess
def unit(folder,tag,args,idx,total):
    start=time.monotonic()
    file=folder/tag
    if not file.exists():
        tmp=folder/(tag+'.tmp')
        with open(tmp,'w') as out:subprocess.run(args,stdout=out,check=True)
        tmp.rename(file)
    with open(folder/'progress.log','a') as log:
        line=f'{idx}/{total} {tag} {time.monotonic()-start:.2f}s'
        print(line,file=log);print(line,flush=True)
if __name__=='__main__':
    folder=Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    target,G,M,nthreads=map(int,sys.argv[2:])
    q=(2**64*10**6)//target
    meta=folder/'params'
    params=f'{target} {q} {G}\n'
    if meta.exists():assert meta.read_text()==params
    else:meta.write_text(params)
    for i in range(1,M+1):
        for direction in [1,2]:
            unit(folder,f't{i}-{direction}',['./triple',*map(str,(i,10*i+20,G,nthreads,q,direction))],2*i-2+direction,2*M)
