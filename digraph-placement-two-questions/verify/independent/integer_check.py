from functools import cache
for n in range(1,6):
 pairs=[(u,v) for u in range(n) for v in range(n) if u!=v]
 count=0;maximum=0
 for bits in range(1<<len(pairs)):
  N=[1<<v for v in range(n)]
  for i,(u,v) in enumerate(pairs):
   if bits>>i&1:N[u]|=1<<v
  strong=True
  for v in range(n):
   seen=1<<v
   for _ in range(n):
    for w in range(n):
     if seen>>w&1:seen|=N[w]
   if seen!=(1<<n)-1:strong=False;break
  if not strong:continue
  @cache
  def run(mask):return max((1+run(mask&~N[v]) for v in range(n) if mask>>v&1),default=0)
  length=run((1<<n)-1);count+=1;maximum=max(maximum,length)
 print(f'all_blue n={n} strongly_connected_digraphs={count} maximum_Left_run={maximum}',flush=True)
 assert n<2 or maximum==n-1, (n, maximum)
