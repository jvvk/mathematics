p='REPORT.md'
s=open(p).read().replace('[6.4^','[5.9^',1)
s=s.replace('The two switches in §2 are now proved. I conjecture that the branch with two full gaps continues somewhat farther down. I do not conjecture its validity all the way to zero.',r'''I subsequently varied the spacing between two full gaps (widen.py). That gave another switch. At $5.9^\circ$ this saved about $0.00000202$ in width units. All three switches in §2 are now proved. I conjecture the new wider-spacing branch continues somewhat farther down. I do not conjecture its validity all the way to zero.''')
s=s.replace(r'On $6.4\le A\le6.683$',r'On $5.9\le A\le6.683$').replace('within $.008^','within $.019^')
s=s.replace('* On $7.96',r'''* On $5.9\le A\le6$, define
$$
 h(t)=t-2a-\arccos(1/(2X)),\qquad
 J_h(t)=u_{t-(a+h)/2}/\cos((a+h)/2),\quad
 W(t)=|J_{h(t)}(t)-Q|+|T(t)-J_{h(t)}(t)|.
$$
Let $p_W$ solve $W'(p_W)=0$ within $.01^\circ$ of $30.219296-.647(A-5.96)$.
* On $7.96''')
s=s.replace('Define $a_0$',"Define $a_-$ by $W'(f)=0$, $a_0$")
s=s.replace('6.68235328^',r'5.96231165^\circ<a_-<5.96231166^\circ,\qquad 6.68235328^',1)
s=s.replace(r'P(f)&6.4^\circ\le a\le a_0',r'''W(p_W)&5.9^\circ\le a\le a_-,\\
 P(f)&a_-\le a\le a_0''')
s=s.replace('At $a_0$ the same',r'At $a_-$ the gaps begin to move farther apart as $a$ decreases. At $a_0$ the same')
s=s.replace('For the arc set',r'''On the $W$ branch use the polygon with $J$ replaced by $J_{h(t)}$ at $t=p_W$. Here $h(t)\ge0$ by §9. Its base covers through $t-2a-h(t)$, its corner covers $[t-a-h(t),t]$ and the top covers $[t+a,b]$. This time the gaps are separated by $a+h(t)$ and the same argument applies. In particular the contact widening is feasible.

For the arc set''')
s=s.replace('## 7. Local bound with both gaps full','## 7. Local bound with both gaps full, first range')
s=s.replace('## 8. Exhaustion',r'''### Extension of the local proof to $5.9^\circ\le a\le6.4^\circ$

The next table specifies the checks in farther.py. Values of $t-v$ and caps $H$ are given in degrees. Use $v=f,h_0=0$ on the $P(f)$ branch and $v=p_W,h_0=h(v)$ on the $W$ branch. Use $x,y_0$ from the two link directions for $J_{h_0}(v)$ and put $y=y_0+\beta(t-v)$.

|band|$A$|$t-v$|$H$|$\beta$|$\sigma$|
|---|---|---|---:|---:|---:|
|6|6.3 to 6.4|$[-.805,.805]$|1.30|.46|0|
|7|6.2 to 6.3|$[-.905,.975]$|1.51|.46|0|
|8|6.1 to 6.2|$[-.558,.608]$|1.58|.46|0|
|9|6 to 6.1|$[-.511,.611]$|1.62|.68|0|
|10|5.96 to 6|$[-.552,.612]$|1.62|.68|.07|
|11|5.9 to 5.96|$[-.562,.497]$|1.62|.68|.07|

The missing-atom case is now handled by additional finite tests in §8. Thus for each side we can find $0\le h\le H$ by searching left from $t-2a$ as above, giving good directions $\theta=t-2a-h$ and $z=t-a-h$. Set
$$
 g(t,h)=G_P(t,x,y,x;t-a-h),\qquad c(t,t',h)=C(t,t',t-2a-h).
$$
At $h=h_0$ the comparison function is the sum of $g(t,h_0)+R_0 c(t,t',h_0)$ and its exchanged version. Here $R_0$ is minus $g_t(v,h_0)$ divided by the derivative of $c(t,t,h_0)$ at $v$. This agrees with the old definition when $h_0=0$. The checks give positive numerator and denominator. The same symmetry argument proves stationarity and the same quadratic test bounds the gain from varying the two contacts. In detail, if the checked lower bound on $g''/2+R_0(A+B)-R_0|C_*|$ is $s_0\ge0$, the gain is at least
$$
 s_0\big((t-v)^2+(t'-v)^2\big)
$$
by integrating the directional second derivative twice along a segment. At the center the comparison sum is twice the desired half-length because $c(v,v,h_0)=0$ and both links have the chosen directions.

Now use the actual $h$ obtained on each side and change its base weight to $s=R_0-\sigma(h-h_0)$. This makes its contribution
$$
 U(t,t',h)=g(t,h)+(R_0-\sigma(h-h_0))c(t,t',h).
$$
The feasibility checks use the whole range of $\theta$ and the bounds $R_0+\sigma(h_0-H)\le s\le R_0+\sigma h_0$. In particular the upper test for $m$ now subtracts the contributions of **both** base atoms, using the minimum weight, since neither is missing. The prefix proof is otherwise unchanged.

For bands 6 through 8 we still have $U_h>0$ throughout by the test on $\lambda$. For band 9 we may lose a little. Here $h_0=0$ and the code verifies $s_0=.105$ is allowed. The derivative $g_h=\lambda$ increases with $h$ since its positive numerator is independent of $h$ and its denominator decreases. At $h=0$ a possible shortfall in $U_h$ is bounded by the positive part of
$$
 R_0 C_\theta(t,t',t-2a)-\inf_{0\le j\le H}\lambda(t,j).
$$
Whenever this bound can be positive, the code checks $R_0 C_{\theta\theta}\ge k>0$ on the interval and the squared shortfall is less than $2k\cdot .105(t-v)^2$. Completing the square in the resulting quadratic lower bound on $U$ shows that the loss is at most $.105(t-v)^2$. Adding the exchanged bound proves the claim.

For bands 10 and 11 write $L(t,t')=U_h(t,t',h_0)$. At the center $L(v,v)\ge0$, with equality whenever $h_0>0$. To see this, vary $t$ on the diagonal with $h=h(t)$ as in §2. Then $c(t,t,h(t))=0$ identically. At $v$ the derivative of $g(t,h(t))$ is $W'(v)$ since the dot products with the link directions are stationary in those directions there. The derivative holding $h$ fixed of $U(t,t,h_0)$ is zero at $v$. Consequently
$$
 W'(v)=L(v,v) h'(v).
$$
Section 9 gives $h'(v)>0$ and the needed sign of $W'(v)$.

The band 10 and 11 checks give $s_0=.12$ and
$$
 |L_t|<.070,\quad |L_{t'}|<.045,\qquad
 U_{hh}/2\ge (R_0+\sigma(h_0-H)) C_{\theta\theta}/2+\sigma C_\theta\ge k,
 \qquad 4\cdot .12 k>.115^2.
$$
Here $C_{\theta\theta}>0$ directly from its formula (also checked), and $g_{hh}\ge0$ as above. Take $k$ as a common lower bound. For $d=(t-v,t'-v)$, the vector of changes of the two $L$ terms has Euclidean norm at most $.115|d|$, by applying the triangle inequality to $.070$ times the vector of absolute increments plus $.045$ times its exchange. Put $e=(h-h_0,h'-h_0)$ for the two widenings, where the prime on $h'$ here denotes the other side. The center linear term is nonnegative by the sign just proved and $h,h'\ge0$. The total gain is thus at least $.12|d|^2-.115|d||e|+k|e|^2\ge0$. This finishes the local proof.

## 8. Exhaustion''')
open(p,'w').write(s)
