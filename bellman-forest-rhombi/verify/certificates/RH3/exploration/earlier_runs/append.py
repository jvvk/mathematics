p='REPORT.md'
s=open(p).read()
s=s.replace('### Interpolation test',r'''**Bands 6 through 11.** Here are the additional finite tests for the extension in §7. Use the same predictor $c$, $L=c-A+i$, $U=c+j$ and the following numbers.

|band|program|$i$|$j$|$k$|$\tau$|$m$|
|---|---|---:|---:|---:|---:|---:|
|6|deep.py|.12|.8|.8|0| |
|7|nextband.py|.04|.97|.9|.38| |
|8|eighth.py|.55|.6|.55|.25|1|
|9|ninth.py|.55|.6|.5|0|1.3|
|10|tenth.py|.55|.6|.54|−.12|1.3|
|11|eleventh.py|.47|.475|.54| |1.65|

If a bad angle occurs in $[L,U]$, use a triple at a boundary point $t$ there. As above, use T up to $c-k$. Otherwise $c-k\le t\le U$ is called a local contact. If all of $[L,U]$ is good, in bands 6 and 7 use F as before. In bands 8 through 11, if all of $[c-A-m,L]$ is good as well use F with $c-A-m,U$. Otherwise take a boundary $l$ in $[c-A-m,L]$, which exists since $L$ is good, giving row L with $l-A,l,U$.

All pairs containing F, L or T use interpolation. In bands 6 through 10 an opposite local contact uses N, D or W exactly as above, with the new table. In band 11 it uses the discretization below.

For two local contacts, the bounds in the extension table in §7 follow by subtracting the predictor error. Specifically the errors in degrees for the selected center are bounded by $.005,.005,.008,.011,.012,.022$ in order (band 9 uses $.011$, which also follows from the base root test as checked in the code). If both base searches succeed apply the extension directly. If a search fails, on that side the triple center $t$ gives row G with $t-A-H,t,t+A$ by shifting the bad interval. In bands 6 through 8 the opposite side uses its full triple (row H). In bands 9 and 10 it uses N, D or W, changing $\tau$ in band 10 only to $-.45$ for this test. These pairs all use interpolation.

In band 11 discretize an opposite local contact whenever needed for a finite test. For $j=0,\ldots,9$ in order try the direction $t-2A-.18j$. At the first good one use row $j$ with directions
$$
 t-2A-.18j,\quad t-A-.18\max(j-1,0),\quad t,\quad t+A.
$$
The second is good by the triple for $j=0$ and by shifting the preceding failed test otherwise. If all fail, row G is available by shifting the last one. This also covers GG. The finite tests with a G side apply for its whole local contact range, independently of how G was obtained.

### Interpolation test''')
s=s.replace('5&.89668637+.002588622u',r'5\text{ through }11&c_0+.002588622u').replace('These are positive and at most',r'In order from 5 through 11 the constants $c_0$ are $.89668637,.8966862,.8966860,.8966859,.8966855,.8966860,.8966857$. The targets are positive and at most')
s=s.replace('against $1/P(p)$ throughout.',r'against $1/P(p)$ throughout. For the remaining bands we check against $1/P(f)$, sufficient since $W(p_W)\le P(f)$ wherever the wider branch is used.')
s=s.replace('in bands 4 and 5 are concave','in bands 4 through 11 are concave')
i=s.index('    python3 -B verify.py')
j=s.index('The code adapts',i)
s=s[:i]+'''    sh check.sh

This runs verify.py, complete.py, switch.py and farther.py for the analytic inequalities, then finite.py and the additional band programs named in §8. The same stems with .txt are the outputs. The finite programs read the integer certificates in weights/. Their output is the pair and band, number of local boxes, number of interpolation boxes, and number of distinct corners read. From band 4 onward the local cases are handled separately before the finite tests. Optional `--generate` on finite programs replaces certificates using SciPy and NumPy. It is unnecessary for verification. '''+s[j:]
s=s.replace(r'a $.01^\circ$ test radius and $.005^\circ$ inner radius',r'a $.025^\circ$ test radius and $(1/60)^\circ$ inner radius').replace(r'The $.008^\circ$ box',r'The $.019^\circ$ box')
s=s.replace('* For clarity on the arc root',r'''* In switch.py the same argument for $W_t=0$ uses the predictor for $p_W$, slope magnitude below one, and $.01^\circ$ radius on $.0001^\circ$ parameter intervals. It also checks the derivative of $W_t(a,f)$, namely $W_{at}+W_{tt} f'$, strictly positive throughout and the bracket signs at $a_-$. Between $p_W$ and $f$ it checks $W_{tt}>0$ and $h'(t)>0$ on five equal subdivisions. Since $h(f)=0$, for $a<a_-$ we have $p_W>f$, $h(p_W)>0$ and $W(p_W)<W(f)=P(f)$. Equality holds at the switch, while for $a>a_-$ the stationary widening is negative. These checks prove the remaining branch and sign claims.
* For clarity on the arc root''')
s=s.replace('on all relevant parameter intervals.',r'on all relevant parameter intervals. Below $6.4^\circ$ farther.py checks $P_t(a,f)<0$ directly. It checks both local constructions over the entire $.0001^\circ$ cell containing $a_-$, using each only on its proper side.')
i=s.index('## 10. Remaining work')
s=s[:i]+r'''The check in switch.txt at $5.9^\circ$ gives $p_W/D=30.25811030495$ within $4\cdot10^{-12}$ and $h(p_W)/D=.1523136068974$ within $5\cdot10^{-14}$. The resulting normalized length is $2.235228716798$ within $5\cdot10^{-13}$.

## 10. Remaining work

The proof leaves $0<a<5.9^\circ$ open. The endpoint at $5.9^\circ$ is a certificate cutoff. I found no inconsistency with the earlier work in the parts checked. In particular the loss of feasibility of the old arc expression was real, but it happens after a different path has won as $a$ decreases.

The initial weight constraint $s\le2\sin(x-\theta)$ in §7 becomes restrictive as $t$ moves right and $h$ approaches zero. The center of the optimal widening moves away from that part of the contact range. Reducing the range of the local calculation forces the finite tests to work closer to equality. I would next adapt the band 11 discretization to cover the part with large $t$ and small $h$ separately, and vary the initial direction $x$ with the two contacts. For much smaller angles I would try several successive tangent intersections and a corresponding sequence of prefix constraints. I have neither a proof of such a general pattern nor a classification of the remaining transitions.
'''
open(p,'w').write(s)
