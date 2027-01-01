# How many energy moments must vanish?

**Sharp decay thresholds for conserved tensors on timelike lines**

Consider a symmetric conserved stress tensor in four-dimensional Minkowski spacetime. Suppose all observers in a small open set of velocities measure nonnegative total energy on every parallel line. How far does this sign condition force cancellation in the higher time moments of the same readings?

The answer depends strongly on the support. Suppose, for example, that the integral of the absolute stress over $R\le |t|\le2R$ stays bounded as $R$ grows. Under a linear outer bound on the support and a stability condition on the velocities, the moments of orders **zero through two** vanish. In a shell of fixed width around the light cone, the guaranteed range becomes **zero through six**. Both limits are exact. With only one velocity, even zeroth-order cancellation can fail in the first problem.

We give the complete table for real decay exponents. A smooth shell realizes the first nonzero moment **on every timelike line at once**, with its value independent of the intercept. On null lines many moments of every component vanish as well. This gives a concrete limitation on replacing compact support in momentum light ray tomography by fast polynomial decay.

## 1. Observations, support and mass

Work in one Cartesian frame with metric $-dt^2+|dx|^2$. Let $S$ be a real symmetric $C^1$ covariant tensor satisfying

$$
-\partial_t S_{0j}+\sum_{i=1}^{3}\partial_i S_{ij}=0
\qquad (0\le j\le3).
\tag{1}
$$

For $|v|<1$ put $Y=(1,v)$ and let $b\in\mathbb R^3$ denote the intercept at time zero. Define

$$
f_v(t,b)=S(t,b+tv)(Y,Y),\qquad
F_n(v,b)=\int_{\mathbb R} t^n f_v(t,b)\,dt,\quad n=0,1,\ldots .
\tag{2}
$$

We only use these integrals where absolute convergence is established. Replacing $Y$ by the unit four-velocity and $dt$ by proper time multiplies $F_0$ by the positive factor $(1-|v|^2)^{-1/2}$. Thus $F_0\ge0$ is the averaged weak energy condition on that line. A change of time origin adds lower moments to a given moment, so the first nonzero order is unaffected.

The following support restrictions apply wherever $S(t,x)\ne0$.

* A **linear outer bound** means $|x|\le c|t|+L$ for some $c,L\ge0$. There is no upper restriction on $c$.
* A **fixed-width shell** means $\big||x|-|t|\big|\le L$ for some $L\ge0$.

A timelike velocity $v$ is *stable* if for some $\rho>0$ and $N\ge1$,

$$
|w-v|<\rho,\quad |t|\ge N
\quad\Longrightarrow\quad S(t,tw)=0 .
\tag{3}
$$

Stability is open. For velocities close enough to $v$, the restriction of the tensor to a line with intercept $b$ vanishes for $|t|>C_v(1+|b|)$, by substituting $w=v'+b/t$ in (3). All moments in (2) therefore exist at stable velocities, with locally uniform compact support in time. In the fixed-width class every timelike velocity is stable.

There are two observation rules.

1. For an **open set of velocities**, conclusions are asserted for every $v$ in
   $$
   P=\{v:v\text{ is stable}\}\cap
       \operatorname{int}\{v:F_0(v,b)\ge0\text{ for every }b\}.
   $$
   Equivalently one can take the interior relative to the open stable set.
2. For **one velocity**, $v$ is stable and $F_0(v,b)\ge0$ for every $b$. We draw conclusions at this velocity alone.

Measure the absolute stress by

$$
m(t)=\int_{\mathbb R^3}\sum_{\mu,\nu=0}^3 |S_{\mu\nu}(t,x)|\,dx,\qquad
W_R(A)=\int_{R\le |t|\le AR}m(t)\,dt .
$$

This quantity uses the absolute values of components in the chosen coordinates. Both support conditions make $m(t)$ finite and continuous. It need not be monotone. For $\sigma\in\mathbb R$ consider

$$
\begin{aligned}
B_\sigma&:\quad \forall A>1,\quad R^\sigma W_R(A)=O_A(1),\\
V_\sigma&:\quad \forall A>1,\quad
      \liminf_{R\to\infty}R^\sigma W_R(A)=0.
\end{aligned}
\tag{4}
$$

For $B_0$ it suffices to check $A=2$, as in the opening example. Any fixed ratio is covered by finitely many consecutive dyadic intervals, each with a uniform bound once $R$ is large. The radii witnessing $V_\sigma$ may depend on $A$. Two other conditions use the extended nonnegative number

$$
\mathcal L_\sigma=
\lim_{T\to\infty}
\inf_{\substack{l\ge0\\r-l\ge T}}
\frac{1}{r-l}
\int_{e^l\le |t|\le e^r}|t|^\sigma m(t)\,dt .
\tag{5}
$$

We consider separately $\mathcal L_\sigma<\infty$ and $\mathcal L_\sigma=0$. The numerator uses physical time $dt$ and the denominator uses logarithmic length. Finiteness requires a bounded average on some arbitrarily long intervals in logarithmic time. Those intervals can be far apart.

## 2. Classification

**Theorem 1.** Fix $\sigma\in\mathbb R$ and a nonnegative integer $n$. Each cell gives necessary and sufficient conditions for the universal conclusion

$$
F_0(v,b)=F_1(v,b)=\cdots=F_n(v,b)=0
\quad\text{for all tested velocities and all intercepts}.
\tag{6}
$$

Choose either hypothesis in a column separately. The support constants may depend on the tensor.

| Support and observation rule | $B_\sigma$ or $\mathcal L_\sigma<\infty$ | $V_\sigma$ or $\mathcal L_\sigma=0$ |
|---|---|---|
| Linear, open set | $\sigma\ge0,\quad n\le\lceil\sigma\rceil+2$ | $\sigma\ge0,\quad n\le\lfloor\sigma\rfloor+3$ |
| Fixed width, open set | $\sigma>-1,\quad n\le2\lceil\sigma\rceil+6$ | $\sigma\ge-1,\quad n\le2\lfloor\sigma\rfloor+8$ |
| Linear, one velocity | $\sigma>0,\quad n=0$ | $\sigma\ge0,\quad n=0$ |
| Fixed width, one velocity | $\sigma>-1,\quad n=0$ | $\sigma\ge-1,\quad n=0$ |

In particular if the condition on $\sigma$ fails, even $F_0$ can be strictly positive somewhere. With one velocity, a compactly supported example already prevents a conclusion for $F_1$. With an open set, the benefit of the shell comes from an identity between a conserved time coordinate and an ellipsoidal norm of the intercept.

**Theorem 2 (one-sided support).** Assume a linear outer bound, $P\ne\varnothing$ and $S(t,x)=0$ for every sufficiently negative $t$ and every $x$. Under any one of the four mass conditions at exponent $\sigma$, the universal conclusion $S=0$ holds exactly for $\sigma\ge0$. For every $\sigma<0$ there is a smooth example with all four mass conditions and $F_0(v,b)>0$ for all $b$ throughout an open ball of velocities about zero. Its outer speed is at most $1/2$.

The main declarations are `Gravity.QEI.Graded.classification`, `Gravity.QEI.Graded.probe`, `Gravity.QEI.Graded.future_iff` and `Gravity.QEI.Graded.positive_front`. The open-set conclusions concern the scalar contraction in (2). Some examples below have the stronger cancellation of individual components.

### 2.1. Comparing the mass hypotheses

We will use

$$
B_\sigma\ \Longrightarrow\ \mathcal L_\sigma<\infty,\qquad
V_\sigma\ \Longleftrightarrow\ \mathcal L_\sigma=0,\qquad
\mathcal L_\sigma<\infty\ \Longrightarrow\ V_\gamma
\quad(\gamma<\sigma).
\tag{7}
$$

On a fixed-ratio interval the ratio $|t|^\sigma/R^\sigma$ lies between $A^{-|\sigma|}$ and $A^{|\sigma|}$. Summing adjacent intervals of fixed logarithmic length gives the first implication. On the other hand, inside the latter half of a long interval of bounded average one can pack disjoint windows of any prescribed logarithmic length. At least one costs at most a constant times the average, the constant depending only on the chosen length. Its left endpoint tends to infinity. This gives the last implication and the forward passage from zero average to $V_\sigma$. Conversely, for a desired length $d>0$ in (5), take $A=e^d$ in $V_\sigma$ and make the error smaller than any prescribed multiple of $d e^{-|\sigma|d}$.

Weights are used only to compare positive integrals. Multiplying $S$ by a time weight would in general destroy (1). See `Gravity.QEI.Graded.Bound.long`, `Gravity.QEI.Graded.Long.tiny` and `Gravity.QEI.Graded.free_iff`.

## 3. Conservation and the first missing moment

For a fixed timelike $v$, put $\delta=1-|v|^2$. Write $e_n$ and $K_{n,i}$ for the moments along the same line of $S_{0Y}$ and $S_{iY}$ respectively, where the subscript $Y$ denotes contraction in one slot. Set $D_n=K_n+v e_n$. At stable velocities,

$$
\begin{aligned}
F_n&=e_n+v\cdot K_n,\\
\operatorname{div}_bD_n&=-n e_{n-1},\\
\nabla_vF_n&=\nabla_bF_{n+1}+2K_n .
\end{aligned}
\tag{8}
$$

At $n=0$ the divergence is zero. Indeed (1) converts the divergence to a total derivative along the line. Differentiating (2) in $v$ produces one higher power of $t$ and two variations of $Y$. Local uniform compactness justifies these operations with $C^1$ regularity. The last identity is a form of the standard momentum ray transform identity. [Krishnan, Manna, Sahoo and Sharafutdinov, equation (3.2)](https://arxiv.org/pdf/1808.00768#page=6)

### 3.1. Using the sign

Choose a smooth nonnegative cutoff $\chi$ on space, equal to one on the unit ball and zero outside the ball of radius two. Integrating the divergence equations in (8) gives

$$
\int\chi(b/r)F_0(v,b)\,db
=\int\nabla_b[\chi(b/r)]\cdot
  \big[\delta D_1-(b\cdot v)D_0\big]\,db.
\tag{9}
$$

Take $r=C_0R$ with $C_0$ large enough. The linear outer bound and the support of the derivative force $|t|\ge R$ in the right-hand integral. Stability gives $|t|\le AR$ for a fixed $A>1$. The derivative contributes $O(1/r)$, cancelling the factor of $t$ or $b$. Changing variables back to $x=b+tv$ bounds the right-hand side in absolute value by $C_v W_R(A)$.

If $V_0$ holds, nonnegativity and continuity imply $F_0(v,\cdot)=0$ even for one tested velocity. If $\mathcal L_0<\infty$, the packing argument of Section 2.1 only bounds $W_R(A)$ along a sequence. We still obtain $F_0(v,\cdot)\in L^1(\mathbb R^3)$ by Fatou. This concerns the integral **after** cancellation in time. We have no spacetime $L^1$ assumption. See `Gravity.QEI.Border.bounded_integrable`.

### 3.2. An ellipsoidal mean

Suppose now that $F_0,\ldots,F_{n-1}$ vanish at every intercept throughout an open set of stable velocities, with $n\ge1$. From (8),

$$
D_{n-1}=-\tfrac12(I-vv^\top)\nabla_bF_n,\qquad
\operatorname{div}_b D_{n-1}=0 .
$$

For $n\ge2$ the second equation uses $K_{n-2}=e_{n-2}=0$, also from (8). This is where the open set is needed.

Put $\omega(z)=\delta|z|^2+(v\cdot z)^2$. If $H$ is smooth and supported in $[1,2]$, then for every centre $a$ and $r>0$,

$$
\int H'(\omega(z))F_n(v,a+rz)\,dz
= F_n(v,a)\int H'(\omega(z))\,dz .
\tag{10}
$$

Differentiate the left side in $r$ and use $(I-vv^\top)\nabla\omega=2\delta z$ to integrate against the divergence-free field. The derivative is zero. Letting $r$ decrease to zero gives (10). The same proof works when $H$ increases smoothly from zero to one on $[1,2]$ and is constant elsewhere, by using $H-1$ in the integration by parts. The right-hand mass is then positive.

With this last choice and $r=C_0 R$ sufficiently large relative to $R$, the nonzero terms again come from $R\le |t|\le AR$. The substitution $b=a+rz$ now contributes the three-dimensional volume factor, giving

$$
R^3 |F_n(v,a)|\le C_{n,v,a} R^n W_R(A).
\tag{11}
$$

All constants may depend on the fixed support and stability data. Under $V_d$ with integer $d\ge0$, (9) followed by induction in (11) gives vanishing through $d+3$. If $F_0$ already vanishes, $B_d$ suffices through $d+2$. See `Gravity.QEI.Both.price`, `Gravity.QEI.Both.tested` and `Gravity.QEI.Both.finite_order`.

## 4. The logarithmic endpoint for a linear outer bound

We show that $\mathcal L_0<\infty$ forces $F_0=0$ on $P$. The difficulty is that the right side of (9) may stay of order one. Varying the velocity will rule out a nonzero limiting flux. A single velocity really can retain it, as shown in Section 8.

### 4.1. A common limit for nearby velocities

Fix $v\in P$. For any prescribed $K\ge2$ choose intervals $[l,r]$ with $l\to\infty$, $d=r-l\to\infty$ and

$$
\begin{aligned}
\int_{e^{l-K}\le|t|\le e^{r+K}}m(t)\,dt&=O_K(d),\\
\int_{|\log|t|-l|\le K}m(t)\,dt+
\int_{|\log|t|-r|\le K}m(t)\,dt&=O_K(1).
\end{aligned}
\tag{12}
$$

To do so, divide a long interval from (5) into eight equal pieces. In the second and eighth pieces pack intervals of length $2K$ and in each piece choose one with bounded cost. Their centres give $l,r$. See `Gravity.QEI.Border.Budget.panels`.

Let $\gamma=\sqrt{1-|v|^2}$ and $P_v=\gamma I+vv^\top/(1+\gamma)$. Set

$$
\begin{gathered}
A=t-v\cdot x,\qquad B=P_v x-tv,\qquad
E_0=(1,v),\quad E_i=(v_i,P_v e_i),\\
Y_h=E_0+\sum_i h_i E_i=\lambda_h(1,v_h),\qquad
\lambda_h=1+v\cdot h,\quad v_h=(v+P_v h)/\lambda_h .
\end{gathered}
$$

Then $B-hA$ is constant along $Y_h$, since $P_vv=v$ and $P_v^2=\gamma^2 I+vv^\top$. Keep integrating in the original coordinates. We never need the support condition to persist under changes of inertial frame.

Write $m_*=\sum_{\mu,\nu}|S_{\mu\nu}(t,x)|$. At nonzero points with sufficiently large $|t|$ the pairs $z=x/t$, $H=S(t,x)/m_*$ lie in a fixed compact space $X$, using the linear bound, $|z-v|\ge\rho$, symmetry and $|H_{\mu\nu}|\le1$. On this space write

$$
a=1-v\cdot z,\qquad b=P_v(z-v),\qquad y_h=b-ah .
$$

Here $b$ is an auxiliary vector. We use $\xi$ for line intercepts in this section. Since $|b|$ is bounded away from zero, we can fix $K$ before (12) so that for all $h$ in an open ball about zero,

$$
\lambda_h>0,\quad v_h\in P,\qquad
e^{1-K}\le |y_h|\le e^{K-1}\quad\text{on }X .
\tag{13}
$$

Let $\theta$ be a smooth nondecreasing step from zero to one on $[0,1]$. For $q>0$ define

$$
J(q)=\theta(r-\tfrac12\log q)-\theta(l-\tfrac12\log q),\qquad
C(q)=\int_{l-\frac12\log q}^{r-\frac12\log q}\theta(s)\,ds .
$$

Extend $J,C$ by $0,d$ at zero. Thus $0\le J\le1$, $0\le C\le d$ and $2qC'=-J$. The cutoff $J(t^2)$ is one between logarithmic times $l$ and $r-1$ and vanishes outside $[l-1,r]$.

Take a common bounded linear functional $W$ on $C(X)$ obtained as a weak limit of

$$
g\longmapsto \frac1d \int J(t^2)m_*\,g(x/t,H)\,dt\,dx.
$$

Zero-stress points contribute zero. Existence follows from compactness and (12), and the formal proof uses a single ultrafilter limit. In every such limit $J(t^2)$ can be replaced by $J(|B-hA|^2)$. By (13) discrepancies at large times lie in the two end regions of (12). Bounded times give no contribution eventually. This exchange holds with the same $W$ for all $h$. See `Gravity.QEI.Border.Lab.Guard.Sweep.exchange`.

### 4.2. Three identities

In expressions inside $W$ put $T_{\mu\nu}=H(E_\mu,E_\nu)$, $T_{iY}=H(E_i,Y_h)$ and $T_{YY}=H(Y_h,Y_h)$. For every continuous $\phi$ on punctured space invariant under all nonzero real dilations,

$$
W\big(T_{YY}\phi(y_h)\big)=0 .
\tag{14}
$$

Indeed after the cutoff exchange both weights are constant in time on $x=\xi+t v_h$. Integration in $t$ gives $\lambda_h^2 F_0(v_h,\xi)$ times a bounded weight. Section 3.1 makes the integral over $\xi$ finite and the division by $d$ sends it to zero.

For $n\ge0$ and a smooth kernel satisfying $f(ty)=t^{-n}f(y)$ for real $t\ne0$, conservation gives

$$
W\left(a^{n+1}\sum_i T_{i\nu}\partial_i f(b)\right)
=(n+1)W\left(a^n T_{0\nu}f(b)\right).
\tag{15}
$$

Test (1) contracted with $E_\nu$ against $J(t^2)A^{n+1} f(B)$. Raising the indices of $dA,dB_i$ gives $-E_0,E_i$. The derivative hitting $J$ is controlled by the bounded factor $2t^2J'(t^2)$ supported at the ends. That contribution vanishes by (12). The remaining powers of $t$ cancel by homogeneity. Where the kernel would be singular at $B=0$, either the time cutoff or the tensor vanishes on a neighbourhood, by stability.

Finally let $\ell(y)=\log |y|^2$. The flux we need to recover is

$$
W\left(a\sum_i T_{i0}\partial_i\ell(b)\right)
=-2\int_{\mathbb R^3}F_0(v,\xi)\,d\xi .
\tag{16}
$$

Test the $E_0$ column against $A C(|B|^2)$. The product with the tensor has compact support by (13). Differentiating $A$ gives $-C(|B|^2)S(E_0,E_0)$, and differentiating $C$ gives the logarithmic derivative on the left with factor $-J(|B|^2)A/2$. In the first integral $B=P_v\xi$ along the line. Since $C(|P_v\xi|^2)/d$ tends to one and is bounded by one, dominated convergence applies to $F_0(v,\cdot)$. In the second integral use the cutoff exchange. This proves (16). The three steps appear in `Gravity.QEI.Border.Lab.Guard.Sweep.angular`, `Gravity.QEI.Border.Lab.Guard.Sweep.flow` and `Gravity.QEI.Border.Lab.Guard.Sweep.recover`.

### 4.3. From angular tests to a logarithm

The logarithm itself is outside (14). Define $M(h)=W(T_{YY}\ell(y_h))$. Its local third differences vanish.

To see this, fix a small step $w\ne0$ and points $h_j=h_0+jw$ within the ball, for four consecutive integers including zero. Choose $w_k\ne0$. At each point we can replace $\ell(y)$ by

$$
R_{w,\varepsilon}(y)=
\log\max\{|w_k y-y_k w|^2,\varepsilon |y|^2\}
$$

because the difference is an angular test in (14). The vector $w_k y_{h_j}-(y_{h_j})_k w$ is independent of $j$. Replacing every logarithm by $R_{w,\varepsilon}(y_{h_0})$ would leave only a quadratic dependence on $j$ through $T_{YY}$. The error in each replacement is bounded by $|\ell(y_{h_j})-\ell(y_{h_0})|$, uniformly bounded by (13), and for small $\varepsilon$ is confined near $y_{h_0}$ parallel to $w$.

If a third difference were nonzero, nearby steps would give the same strict sign with a common lower bound in magnitude. Choose arbitrarily many pairwise nonparallel steps in this neighbourhood with the same $k$th coordinate. For each such finite choice the limiting exceptional sets on $X$ are pairwise disjoint since $y_{h_0}\ne0$. Compactness gives a single sufficiently small $\varepsilon$ making the error supports disjoint for this finite collection. The sum of the errors is then uniformly bounded in supremum norm, contradicting the lower bound growing with the number of steps after applying $W$. This proves the claim. The mixed third differences vanish too, by polarization of the third derivative, since (13) permits differentiation under $W$. The formal proof uses finite grid identities. See `Gravity.QEI.Border.Frame.angular_log` and `Gravity.QEI.Border.Pure.van`.

### 4.4. Recovering the flux

Use $\Delta$ and $\partial_i$ for derivatives in the kernel variable. For integers $s\ge0$ define

$$
\begin{aligned}
P_s(f)(h)=W\Big(&T_{YY}a^s\Delta^2 f(y_h)
-2s a^{s-1}\sum_i T_{iY}\partial_i\Delta f(y_h)\\
&+s(s-1)a^{s-2}\sum_{i,j}T_{ij}\partial_i\partial_j f(y_h)\Big),
\end{aligned}
$$

omitting zero-coefficient terms before evaluating powers. The product rule and symmetry give

$$
-\sum_i \partial_{h_i}P_s(\partial_i f)=P_{s+1}(\Delta f).
\tag{17}
$$

Consider any $k$th coordinate derivative of $|y|^{2m}(A_0+B_0\ell(y))$ with $m$ integral and $B_0=0$ if $m<0$. When $2m-k=4-s$, $P_s(f)$ has vanishing local mixed differences of order $\max(3-s,0)$, where order zero means the function vanishes.

Indeed at $s=0$, $\Delta^2 f$ is a dilation-invariant function plus a constant multiple of $\ell$. The constant comes from taking $2m$ derivatives of the polynomial $|y|^{2m}$ in the logarithmic scaling term. Apply (14) and Section 4.3. For the induction, in three dimensions

$$
\Delta[|y|^p(A_0+B_0\ell)]
=|y|^{p-2}\big[p(p+1)(A_0+B_0\ell)+(4p+2)B_0\big].
$$

For even $p=2m+2$ one can solve for a preimage of the required form, using $\Delta\ell=2|y|^{-2}$ when $p=0$. Coordinate derivatives commute with $\Delta$. Applying (17) to the preimage lowers the order of vanishing differences by one until the function itself is zero. See `Gravity.QEI.Border.Frame.shift` and `Gravity.QEI.Border.Frame.carry`.

Set $A_s=W(T_{00}(a/|b|)^s)$. For even $s\ge6$ use $P_s(|y|^{4-s})(0)=0$ and eliminate the spatial derivatives in the last two terms by (15), first with $\Delta f$, then with $\partial_j f$ and $f$. This gives

$$
\begin{aligned}
0={}&(s-4)(s-5)(s-2)(s-3)A_s\\
 &-2s(s-1)(s-4)(s-5)A_{s-2}\\
 &+s(s-1)(s-2)(s-3)A_{s-4}.
\end{aligned}
\tag{18}
$$

It follows that $A_{2n}/[(2n)(2n-1)]$ is affine in $n\ge1$. Thus $A_{2n}$ is polynomial of degree at most three. Put $u=(a/|b|)^2$ and $g=T_{00}u$. Fourth differences give $W(gu^n(u-1)^4)=0$ for $n\ge0$. Choose $\eta>0$ so small that $p=1-\eta(u-1)^2$ lies in $[0,1]$ on $X$. Expanding $p^k$ gives

$$
W(gu^n p^k)=W(gu^n)-k\eta W(gu^n(u-1)^2).
$$

The left side stays bounded as $k$ increases, so the second differences vanish as well. Now $A_{2n}$ itself is affine and the preceding normalized affine sequence tends to zero. Hence $A_2=A_4=0$.

Finally use $s=4$, $f=\ell$ in $P_s(f)(0)=0$. Since $\Delta^2\ell=4|y|^{-4}$, (15) yields

$$
0=4A_4-48A_2+24W\left(a\sum_j T_{0j}\partial_j\ell(b)\right).
$$

Equation (16) and symmetry imply $\int F_0(v,\xi)\,d\xi=0$. Continuity and nonnegativity force pointwise vanishing at every intercept. Applying (11) twice, using $V_{-1}$ from (7), proves $F_1=F_2=0$. This is `Gravity.QEI.Border.critical`. In particular a nonzero reading of any of these three moments on $P$ forces the infimum of the long-interval averages in (5) at $\sigma=0$ to tend to infinity.

## 5. The gain from a shell of fixed width

For a fixed timelike velocity and an intercept centre $a$, set $x=b+tv$ and

$$
u=t-v\cdot(x-a)=\delta t-v\cdot(b-a),\qquad q=t^2-|x-a|^2 .
$$

Then

$$
u^2=\omega(b-a)+\delta q,\qquad
|q|\le C_{a,L}(1+|t|).
\tag{19}
$$

The second estimate uses the fixed width. It saves one power of time compared with a general linear outer bound. Also $|u|\ge(1-|v|)|t|-|v|(L+|a|)$. Testing (1) contracted with $Y$ against a compactly supported $C^1$ function $J(u)$ gives

$$
\iint J'(u)f_v(t,b)\,dt\,db=0 .
\tag{20}
$$

The intersection of the support with any bounded $u$-interval is compact. This justifies integration by parts and the changes of order for each such test.

### 5.1. A single velocity at $\sigma=-1$

Suppose $V_{-1}$ holds. First extend (20) to any continuous compactly supported function $f$ in place of $J'$. Put $\chi(s)=1-\theta(s-1)$, where $\theta$ is the step used in Section 4. Take

$$
J(u)=\left(\int_0^u f(s)\,ds\right)\chi\left(\frac{u^2}{(4R)^2}\right).
$$

For large $R$, $J'-f$ has size $O_f(1/R)$ and is supported where $4R\le |u|\le8R$. On the shell this implies $R\le|t|\le A_v R$ for some fixed $A_v>1$. The error is at most $C_f W_R(A_v)/R$, tending to zero along a subsequence. Thus the extended identity holds without a zero-mean condition on $f$.

Now set $a=0$ and use this identity with $f(u)=\chi(u^2/(4r)^2)$ at each fixed $r$. Compare it to the same cutoff applied to $\omega(b)$ instead of $u^2$. Both cutoffs are one for $|t|<r$ and zero for $|t|>A_v r$ on the support, with $r$ sufficiently large and $A_v$ enlarged if necessary. This follows from the bounds on $u$, $|b|\ge(1-|v|)|t|-L$ and $\omega(b)\ge\delta|b|^2$. On the intervening region (19) bounds the difference by $C_v/r$. Hence

$$
0\le\int\chi\left(\frac{\omega(b)}{(4r)^2}\right)F_0(v,b)\,db
   \le C_v W_r(A_v)/r.
\tag{21}
$$

The left side increases with $r$. The right side tends to zero on a sequence. Thus $F_0(v,b)=0$ for every $b$ by nonnegativity and continuity. The first cutoff limit was taken at fixed $f$ before choosing this second sequence. No a priori integrability over intercepts was needed. See `Gravity.QEI.Graded.charges_zero`, `Gravity.QEI.Graded.weigh_price` and `Gravity.QEI.Graded.one_speed`.

### 5.2. Two more orders per power of decay

In the open-set case, (11) already gives $F_1=F_2=0$ under $V_{-1}$. Suppose $n=2j+k>2$, $k\in\{0,1\}$, and all lower moments vanish on $P$. Write $H(s)=\theta'(s-1)$ and take

$$
J(u)=\frac{u^{n+1}}{r^{2j}}H(u^2/r^2),\qquad
J'(u)=u^k\Psi(u^2/r^2),\qquad
\Psi(s)=s^j[(n+1)H(s)+2sH'(s)].
$$

Expand $\Psi$ to order $j$ about $\omega(b-a)/r^2$. By (19), after multiplication by $u^k$ the Taylor polynomial has degree at most $n$ in $t$, with leading coefficient

$$
\frac{\delta^n}{j!\,r^{2j}}\Psi^{(j)}(\omega(b-a)/r^2).
$$

All lower powers disappear on integration against $f_v$. Apply (10) with primitive $\Psi^{(j-1)}$ to get the integrated leading term

$$
r^{3-2j}\frac{\delta^n}{j!}\,F_n(v,a)
       \int\Psi^{(j)}(\omega(z))\,dz .
\tag{22}
$$

The last integral is nonzero. Differentiating a three-dimensional dilation gives $\int sG'(s)|_{s=\omega(z)}\,dz=-\tfrac32\int G(\omega(z))\,dz$ for smooth compactly supported $G$. Applying this repeatedly to (22) gives the factor $(n-2)\prod_{\ell=1}^j(\ell-3/2)$ times $\int H(\omega(z))\,dz>0$. This explains the need to handle $n=2$ first.

Take $r=4R$. The Taylor remainder can contribute only where one of the two arguments belongs to $[1,2]$, since elsewhere both the exact value and the whole polynomial are zero. On the support this confines time to $R\le|t|\le A_vR$ for large $R$. By (19) the two arguments differ by $O(1/R)$. Including $u^k$, the error is $O(R^{k-j-1})$. Combining (20) and (22) yields

$$
R^4|F_n(v,a)|\le C_{n,v,a,L} R^{j+k}W_R(A_v).
\tag{23}
$$

All high derivatives here fall on a chosen smooth test. Only first derivatives of $S$ are used. See `Gravity.QEI.Band.principal_main`, `Gravity.QEI.Band.Width.main_price` and `Gravity.QEI.Band.Width.extend`.

### 5.3. Reading the table

For the linear class, $\mathcal L_0<\infty$ gives the first three moments on $P$ by Section 4. For $\sigma>0$ and $\mathcal L_\sigma<\infty$ use $V_{\lceil\sigma\rceil-1}$ in (9) and (11). For $V_\sigma$ at $\sigma\ge0$ use $V_{\lfloor\sigma\rfloor}$. At a single velocity only (9) is available.

For fixed width and integer $d\ge-1$, $V_d$ implies $V_{-1}$. Equation (21) starts the induction. In (23) one can take $j+k\le d+4$, giving all orders through $2d+8$. For $\mathcal L_\sigma<\infty$ at $\sigma>-1$ use $d=\lceil\sigma\rceil-1$. For $V_\sigma$ at $\sigma\ge-1$ use $d=\lfloor\sigma\rfloor$. The single-velocity argument (21) still applies. These implications, together with (7), prove all the sufficient conditions in Theorem 1.

The contrapositive has a useful uniform form. If a moment through order $d+3$ in the linear class, or through order $2d+8$ in the fixed-width class, is nonzero somewhere on $P$, then for some $A>1$ and $\epsilon>0$,

$$
W_R(A)\ge\epsilon R^{-d}\qquad\text{for all sufficiently large }R .
\tag{24}
$$

Here $d$ is integral, $d\ge0$ in the linear class and $d\ge-1$ in the shell class. The multiplier $A$ is part of the conclusion. One cannot read (24) as a bound for every preassigned $A$ from this argument.

## 6. A shell attaining the first possible nonzero order on every line

For each integer $d\ge0$ the next example has width four, satisfies $B_d$ and has

$$
F_{2d+7}(v,b)=-2(1-v_1^2)(-1)^{d+3}
\frac{(d+3)!}{(1-|v|^2)^{d+4}}
       \left(\int_{\mathbb R} H\right)^2\ne0
\qquad (|v|<1).
\tag{25}
$$

Every lower moment of every component is zero on every timelike line. On every null line the component and contraction moments through order $d+1$ converge absolutely and vanish. The same field thus works for all intercepts and directions at a given $d$.

Keep $H=\theta'(\,\cdot-1)$ as in Section 5.2 and put $p=d+2$. Define

$$
B_j(u,x)=\operatorname{sgn}(u)H^{(j)}(u^2-|x|^2).
$$

This is smooth since it is zero for $|u|<1$. In the time and first spatial coordinates put

$$
A(u,x)=
\begin{pmatrix}
 4x_1^2 B_{p+2}-2B_{p+1}&-4ux_1B_{p+2}\\
 -4ux_1B_{p+2}&4u^2B_{p+2}+2B_{p+1}
\end{pmatrix},\qquad
S(t,x)=\int H(s) A(t-s,x)\,ds ,
\tag{26}
$$

taking all other entries to be zero. The entries of the block are $\partial_1^2B_p$, $\partial_u\partial_1 B_p$ and $\partial_u^2 B_p$, so (1) follows. The conditions $1\le u^2-|x|^2\le2$ and $1\le s\le2$ imply $\big||x|-|t|\big|\le4$.

### 6.1. Computing the moments

Fix a timelike velocity. At a given $s$ write $u=t-s$, $b'=b+sv$, $x=b'+uv$ and

$$
z=\frac{v\cdot b'}{\delta},\qquad r=u-z,\qquad
D=|b'|^2+\delta z^2 .
$$

Then $u^2-|x|^2=\delta r^2-D$ and $|r|>|z|$ wherever the kernel contributes. In particular $\operatorname{sgn}u=\operatorname{sgn}r$. Even powers of $r$ against this signed kernel integrate to zero. Odd powers give

$$
\int r^{2\ell+1}\operatorname{sgn}(r)H^{(j)}(\delta r^2-D)\,dr
  =\delta^{-\ell-1}\int(q+D)^\ell H^{(j)}(q)\,dq .
$$

Integration by parts gives zero for $\ell<j$ and $\delta^{-j-1}(-1)^j j!\int H$ for $\ell=j$ on the right. In (26), terms with $B_{p+2}$ have coefficients of degree at most two, and terms with $B_{p+1}$ have constant coefficients. This gives componentwise vanishing for $n\le2p+2$.

For the next order, contraction simplifies the block to

$$
A(Y,Y)=4(b'_1)^2 B_{p+2}-2(1-v_1^2)B_{p+1}.
$$

The first term still integrates to zero after multiplication by $t^{2p+3}$. The second gives exactly (25) on integration in $s$. For each fixed timelike line the two integration variables range over a compact set. See `Gravity.QEI.Band.bead_top`, `Gravity.QEI.Band.mixed_low` and `Gravity.QEI.Band.mixed_top`.

### 6.2. Why the light-speed limit is legitimate

For a smooth $G$ supported in $[1,2]$, $e\le0$ and integers $j,k\ge0$, put

$$
V_{j,k}(G)=\int G(s)(t-s)^{-k}\operatorname{sgn}(t-s)
                  H^{(j)}(e+(t-s)^2)\,ds .
$$

The integrand is zero in a neighbourhood of $s=t$. For $|t|\ge4$ its effective support has diameter at most $1/|t|$, and $|t-s|\ge |t|/2$ on the support. Integrating by parts gives

$$
2V_{j+1,k}(G)=V_{j,k+1}(G')+(k+1)V_{j,k+2}(G).
$$

Induction from $j=0$ yields $|V_{j,k}(G)|\le C_{G,j,k}|t|^{-j-k-1}$ uniformly in $e$. Expand $(t-s)$ and $(t-s)^2$ in (26), take $e=-|x|^2$ and use this bound with $G=H,sH,s^2 H$. On the shell $|x|\le |t|+4$, so uniformly in $x$,

$$
|S_{\mu\nu}(t,x)|\le C(1+|t|)^{-d-3},\qquad
m(t)=O(|t|^{-d-1}).
\tag{27}
$$

The second estimate uses the $O(|t|^2)$ volume of the spatial shell. Thus $B_d$ holds. For $n\le d+1$ the weighted component on any line is bounded by $C'/(1+t^2)$, independently of $v,b$. Dominated convergence sends the zero moments to $|v|=1$. At order zero this gives absolute integrability and zero integrals on every causal affine line with nonzero tangent, for either time orientation. See `Gravity.QEI.Band.val_bound`, `Gravity.QEI.Band.mixed_edge` and `Gravity.QEI.Band.solution`.

For any **prescribed finite** number of vanishing moments and any prescribed polynomial decay rate, choose $d$ sufficiently large. The resulting field is nonzero and can even be taken in spacetime $L^1$ by choosing $d\ge1$. Translating the origin of a light ray preserves vanishing through the stated order, by expanding the translated polynomial weight. Equation (25) shows why the construction makes no assertion of infinite-order cancellation for a single field.

## 7. Sharpness with a linear outer bound

For an integer $d\ge0$ and any $0<a<c$, one can realize $B_d$ in the region $a|t|-L\le |x|\le c|t|+L$ with all component moments through $d+2$ zero for $|v|\le a$, but $F_{d+3}$ nonzero for every intercept at velocities in a neighbourhood of rest.

Choose $\lambda>1$ sufficiently close to one and a nonnegative nonzero smooth function $\chi_0$ compactly supported in $(a^2,c^2/\lambda^4)$. Put

$$
h(q)=\lambda^6\chi_0(q)-(\lambda^2+\lambda^4)\chi_0(q/\lambda^2)
      +\chi_0(q/\lambda^4),\qquad N(u)=(1,-u).
$$

Thus $\int h=\int qh(q)\,dq=0$. Let $G$ be a nonnegative smooth spatial bump supported in the unit ball with $G(0)>0$, and define

$$
T(t,x)=\int_{\mathbb R^3}h(|u|^2)N(u)\otimes N(u)G(x-tu)\,du,
\qquad
S=\Delta_t^{\,d+1}T,\qquad
\Delta_t T(t,x)=T(t+1,x)-T(t,x).
\tag{28}
$$

Each transported term satisfies (1). The separation of the velocity support from $|u|\le a$ gives compact support along all the indicated lines, locally uniformly in the parameters.

To see why every component of $T$ integrates to zero along such a line, first put $y=b+t(v-u)$ and then $s=1/t$ in the integral. The remaining velocity factor at $w=b-y$ is

$$
\int |s|\,h(|v+sw|^2)\,N(v+sw)^{\otimes2}\,ds .
$$

The original integral is absolutely convergent by compactness, and the zero-time slice is negligible. For $w=0$ the integrand vanishes. Otherwise put $e=v\cdot w/|w|^2$, $r=s+e$ and $z=|v|^2-|w|^2e^2$. The support has $|r|>|e|$. Symmetrizing the factors $|s|(1,s,s^2)$ in $r$ gives $|r|(1,-2e,r^2+3e^2)$. The substitution $q=z+|w|^2 r^2$ now leaves only the two zero moments of $h$. See `Gravity.QEI.Both.Balance.line` and `Gravity.QEI.Both.Lane.invisible`.

At the rest line through the origin $T_{00}(t,0)$ is even. In its second moment the substitutions $u=\mu w$, $t=\tau/\mu$ with $\mu=1,\lambda,\lambda^2$ cancel the scaling factors. The result is $(\lambda^2-1)(\lambda^4-1)$ times one strictly positive integral. Thus the zeroth and first moments there vanish and the second does not.

For scalar component moments $M_n$, $\nabla_v M_n=\nabla_b M_{n+1}$, with no derivative of a contraction vector. If all moments through order $k$ vanish on a velocity ball, $M_{k+1}$ is independent of the intercept there. A time shift by one replaces the intercept by $b-v$ and the weight by $(t-1)^n$. Subtraction therefore kills the next moment throughout the ball. Repetition and continuity give componentwise vanishing through $d+2$ on the closed ball. On the rest line each difference raises the first nonzero order by exactly one, by the binomial formula. The same intercept independence at the next order and continuity in $v$ give nonvanishing of $F_{d+3}$ near rest for **all** intercepts.

Finally for $t\ne0$,

$$
T_{ij}(t,x)=|t|^{-3}\int G(y)\,
   (h(|\cdot|^2)N_iN_j)((x-y)/t)\,dy .
$$

One more time derivative gains one inverse power because the velocity kernel and its Euler derivatives are bounded and compactly supported. Repeated finite differences therefore give $S_{ij}=O(|t|^{-d-4})$. The slice volume is $O(|t|^3)$, proving $B_d$. See `Gravity.QEI.Both.Design.decay` and `Gravity.QEI.Both.sharp`.

One may take $a=1$ and any $c>1$. Then every causal line has compactly supported component restrictions with zero integrals. This choice uses transport parameters above light speed in a signed mathematical construction. The shell in Section 6 instead has asymptotic speed exactly one. See `Gravity.QEI.Both.all_causal`.

In the first two rows of the table, once the exponent condition holds, use $d=\lceil\sigma\rceil$ for the bounded column and $d=\lfloor\sigma\rfloor+1$ for the vanishing column. These integers are nonnegative in the respective ranges. Equations (25) and (28) then show sharpness in each cell. The remaining failures, where even order zero is at issue or the velocity is fixed, are treated next.

## 8. The velocity and mass endpoints

The argument below uses general smooth bumps. The Lean existence proofs take `Gravity.QEI.Band.bulb` for $h,p$ and `Gravity.QEI.Both.seed` for $g$. They establish the required examples without quantifying over every bump in the exposition.

### 8.1. A strictly positive reading for every intercept

Let $0<\beta\le1$ and let $h$ be a nonnegative nonzero smooth function supported in $[1,2]$. Put

$$
W(x)=\sqrt{1+|x|^2},\qquad z=x/W(x),\qquad
s=t/(2W(x)),\qquad U(t,x)=-W(x)^{-\beta-1}h(s).
$$

Take the symmetric field

$$
S_{00}=\Delta_x U,\qquad
S_{0i}=\partial_t\partial_i U,\qquad
S_{ij}=\delta_{ij}\partial_t^2 U\quad(i,j>0).
\tag{29}
$$

Mixed derivatives give (1). The field is zero for $t<2$, and nonzero points satisfy $t/4-1\le|x|\le t/2$. In particular the velocity zero is stable. To read off the size, set $a=((\beta+1)h+s h')/2$ and $d=((\beta+3)a+s a')/2$. Then $W^{\beta+3}S$ is the matrix $Q_\beta(s,z)$ with entries

$$
(Q_\beta)_{00}=6a-4|z|^2d,\qquad
(Q_\beta)_{0i}=z_i a',\qquad
(Q_\beta)_{ij}=-\delta_{ij} h''/4 .
$$

In fact $t^\beta m(t)\to C_\beta\in(0,\infty)$ as $t\to+\infty$. To see this, substitute $x=tu$ and use $D=\max(1/8,\sqrt{t^{-2}+|u|^2})$. The expression for $t^\beta m(t)$ becomes the integral of $D^{-\beta-3}$ times the sum of the absolute entries of $Q_\beta(1/(2D),u/D)$. The lower cutoff affects only points where that matrix is zero. The integrand is continuous in $(1/t,u)$ down to $1/t=0$ and supported in the unit ball in $u$. At the limit, a point where $h''(s_0)\ne0$ gives a nonzero diagonal entry at $|u|=1/(2s_0)$. This proves the claimed positive limit and $B_{\beta-1}$.

Strict positivity simultaneously for **all intercepts** needs a uniform argument. Write $u=b/W(b)$ and $t=W(b)y$. If $|v|\le1/16$, the line can meet the support only for $0\le y\le8$, by $W(b+tv)\le W(b)+|t||v|$. On this interval

$$
D=\frac{W(b+tv)}{W(b)}
=\sqrt{1-|u|^2+|u+yv|^2}\ge1/2.
$$

Consequently

$$
W(b)^{\beta+2} F_0(v,b)
=\int_0^8 D^{-\beta-3}
 Q_\beta\left(\frac y{2D},\frac{u+yv}{D}\right)(Y,Y)\,dy .
\tag{30}
$$

The right side extends continuously to $|u|\le1$. At $v=0$ it equals

$$
2\beta\big(3-(\beta+2)|u|^2\big)\int h ,
$$

by integration by parts. For $\beta<1$ this has a strictly positive minimum on the closed ball. Compactness gives a single neighbourhood of $v=0$ with positivity for every $b$. For any $\sigma<0$, choosing $\max(0,1+\sigma)<\beta<1$ meets all four mass conditions at $\sigma$ and disproves both linear zero-order assertions there.

For $\beta=1$ the expression at rest is still positive at every actual intercept $|u|<1$, and $B_0$ holds. By Section 4, zero cannot belong to $P$. Thus every sufficiently small velocity neighbourhood contains a velocity with a negative reading on some line. This distinguishes the open-set and single-velocity experiments at the endpoint without making any claim about each individual nonzero velocity. See `Gravity.QEI.Graded.view_eq`, `Gravity.QEI.Graded.at_rest`, `Gravity.QEI.Graded.strict` and `Gravity.QEI.Graded.asymptote`.

### 8.2. Linear mass growth in a shell

For $|u|=1$ take $N=(1,-u)$ as a covector and set $S=N\otimes N\,g(x-tu)$ for a nonnegative smooth bump $g$ supported in the unit ball with $g(0)>0$. This field is conserved, trace free and nonnegative on every real vector. It has fixed width and $m(t)$ is a positive constant. The rest line through the origin has $F_0>0$. Thus $B_{-1}$ does not suffice in the shell class, and neither does $V_\sigma$ for any $\sigma<-1$. This is the elementary null-dust endpoint. See `Gravity.QEI.Graded.dust_bound` and `Gravity.QEI.Graded.dust_strict`.

### 8.3. Why one velocity never determines the first moment

Let $p$ be a nonnegative nonzero smooth function supported in $[1,2]$. Put $U=p'(t)p(x_1)p(x_2)p(x_3)$, take

$$
S_{00}=U_{11},\quad S_{01}=S_{10}=U_{t1},\quad S_{11}=U_{tt},
$$

and set all other entries to zero. The subscripts on $U$ denote partial derivatives. This is a spacetime-compact conserved field, satisfying all four mass conditions for every exponent and contained in a shell of width four. For every $b$,

$$
F_0(0,b)=0,\qquad
F_1(0,b)=-\left(\int p\right)p''(b_1)p(b_2)p(b_3),
$$

which is nonzero for suitable $b$. Together with Sections 6–8.2 this completes the necessity proof for Theorem 1. See `Gravity.QEI.Graded.sample_moments` and `Gravity.QEI.Graded.probe`.

## 9. Why one-sided support changes uniqueness

Assume the hypotheses of Theorem 2 with $\sigma\ge0$. Sections 2–4 imply $F_0=0$ on $P$ and $V_{-1}$. These two facts suffice. In fact it is enough that a dense set of velocities in $P$ have the following property. For each intercept $a$ some $w\ne0$ and $N\ge0$ give

$$
f_v(t,a+sw)=0\quad\text{for all }s\in\mathbb R,\ t\le-N .
\tag{31}
$$

The entire family in $s$ must share $w,N$. A common past cutoff for the field implies (31).

### 9.1. Polynomial dependence on the intercept

We first show that for every $v\in P$ and all $a,w$, the function $s\mapsto F_n(v,a+sw)$ is a polynomial of degree at most $n+1$.

Apply $k$ arbitrary spatial translation differences to $S$, obtaining $T$. Translation preserves the moment equations, and the difference moments are precisely intercept differences. Induct on $n$ to prove that whenever $k>n+1$, both $F_{n,T}$ and $n e_{n-1,T}$ vanish on $P$. The start uses $F_0=0$. From the preceding order and (8) we obtain the divergence-free field needed for (10) at order $n$ for $T$.

Transfer the $k$ differences on the right side of (10) to the smooth annular weight by changing variables. Each difference contributes $1/r$ since

$$
r[\chi(z-w/r)-\chi(z)]
=-\int_0^1 w\cdot\nabla\chi(z-\tau w/r)\,d\tau .
$$

After removing these factors the weights are uniformly bounded on a fixed annulus away from zero for all sufficiently large $r$. Taking $r=C_0R$ as in (11) gives

$$
r^{3+k}|F_{n,T}(v,a)|\le C_n R^n W_R(A).
$$

Along the $V_{-1}$ sequence the right side is $o(R^{n+1})$. Thus $F_{n,T}=0$, and (8) then gives $K_{n-1,T}=e_{n-1,T}=0$. This completes the induction. Vanishing of all $(n+2)$-fold differences gives the asserted polynomial for the continuous function of $s$. One may see this by interpolating on equally spaced rational grids and using continuity. See `Gravity.QEI.Forward.transfer_many`, `Gravity.QEI.Forward.Slow.kill` and `Gravity.QEI.Forward.as_poly`.

### 9.2. Separating positive and negative intercepts

Fix $v,a$ with (31), and enlarge the length of $w$ if necessary. By the linear bound, stability and (31) there is a $B>1$ such that

$$
|s|\ge1,\quad f_s(t):=f_v(t,a+sw)\ne0
\quad\Longrightarrow\quad |s|\le t\le B|s| .
\tag{32}
$$

Indeed $|a+sw|\le(c+1)|t|+L$ excludes small $|t|$ at large offsets. The sign of $t$ follows from the uniform past cutoff. The upper bound follows from stability.

Put $l=n+1$, $P_n(s)=\int t^n f_s(t)\,dt$ and $H(r)=r^lP_n(1/r)$. This extends to a polynomial. So does

$$
Q_p(r)=r^l\int t^n p(rt/B) f_{1/r}(t)\,dt
$$

for any polynomial $p$, with degree at most $l+\deg p$, by expanding in powers and using Section 9.1 at every order.

Set $\alpha=1/B$ and use the polynomials

$$
p_j(x)=\frac{\int_x^1(1-u^2)^j\,du}
              {\int_{-1}^1(1-u^2)^j\,du},\qquad
q=\frac{1-\alpha^2}{1-\alpha^2/4}<1 .
$$

For $x\in[\alpha,1]$ both $|p_j(x)|$ and $|p_j(-x)-1|$ are at most $q^j/\alpha$, as is seen by restricting the denominator to $[-\alpha/2,\alpha/2]$. By (32), for any fixed $0<\eta<1$, $Q_{p_j}$ is $O_\eta(q^j)$ on $[\eta,1]$. At each fixed $r\in[-1,0)$ it converges to $H(r)$. These statements only use absolute integrals on compact parameter sets away from zero.

Choose $a_0>0$ with $q e^{2a_0}<1$ and then $\eta$ so small that $(1+3\eta)/(1-\eta)\le\cosh a_0$. Map $[\eta,1]$ affinely to $[-1,1]$. The Chebyshev extremal inequality bounds $|Q_{p_j}|$ on $[-\eta,0)$ by

$$
C_\eta q^j e^{(l+2j+1)a_0}\longrightarrow0 .
$$

Thus $H$ vanishes on an interval and hence identically. All moments vanish at the chosen intercept, which was arbitrary. Since the restriction to each line has compact support, density of polynomials gives $f_v(t,b)=0$ for every $t,b$ at these velocities. Continuity extends this to $P$. At each event $S(Y,Y)$ is a polynomial in $v$ vanishing on a nonempty open set. Its coefficients give $S=0$ by symmetry.

See `Gravity.QEI.Forward.two_intervals`, `Gravity.QEI.Forward.visibility` and `Gravity.QEI.Graded.visibility`. The examples (29) for $\sigma<0$ finish Theorem 2.

## 10. Comparison with earlier work and limits of the results

**Compact support and null data.** For smooth compactly supported tensors of rank two in $1+3$ dimensions, a vanishing second momentum light ray transform for all starting events and null directions in an open cap leaves only a scalar multiple of the metric. This is the unit-speed rank-two case of the results of Bhattacharyya, Mondal and Sahoo. Adding (1) makes that scalar constant, and compact support forces it to be zero. In (26), choosing $d\ge1$ makes even the componentwise second moments absolutely convergent and zero on all null lines. Thus a shell of fixed width with any preassigned finite polynomial rate does not give the same uniqueness implication. The compact support assumption in the cited theorem is essential to this comparison. [Bhattacharyya, Mondal and Sahoo, Definition 1.2](https://arxiv.org/pdf/2510.18450#page=2), [Theorems 2–3](https://arxiv.org/pdf/2510.18450#page=3)

**Restricted directions and support theorems.** Large kernels for restricted line data without compact support are familiar. Ilmavirta records the Fourier characterization for scalar Schwartz functions. Boman and Lindskog discuss homogeneous examples for hyperplane data. Stefanov's analytic light ray support theorem uses an outer speed strictly below one and a connected open family containing a ray disjoint from the support. The support in (26) expands at speed one. The momentum ray unique continuation result of Ilmavirta, Kow and Sahoo includes local differential and normal-operator hypotheses. Our sign condition on parallel timelike integrals uses neither of those data. [Ilmavirta, Theorem 5](https://users.jyu.fi/~jojapeil/pub/pseudo-riemann-xrt.pdf#page=11), [Boman and Lindskog, Section 5](https://staff.math.su.se/jabo/Boman-Lindskog.pdf#page=23), [Stefanov, Definition 2.1 and Theorem 2.1](https://arxiv.org/pdf/1504.01184#page=4), [Ilmavirta, Kow and Sahoo, Theorem I](https://arxiv.org/pdf/2304.00327v1#page=2)

**Flux and examples.** Conservation of charge for suitable hypersurfaces follows from the divergence theorem. In (21) the further estimate is the comparison of the clock cutoff with an intercept cutoff, using the shell width. The elementary stream in Section 8.2 has the standard null-dust form. At $\beta=1$ the rest reading in (30) is a constant multiple of $(1+|b|^2)^{-5/2}$, the familiar Plummer density. Here that radial factor enters an example with a one-sided spacetime support and a transition in the velocity quantifier. [Giulini, Corollary 1](https://arxiv.org/pdf/1808.09320#page=19), [Bičák and Kuchař, equations (2.1), (2.4) and (2.9)](https://arxiv.org/pdf/gr-qc/9704053#page=3), [Sideris and Kandrup, equations (2.1)–(2.2)](https://arxiv.org/pdf/astro-ph/0111488#page=4)

**Physical scope.** Fewster and Roman ask whether conservation permits nonnegative averages on timelike geodesics together with negative averages on the generators of a light cone. The moment problem here concerns cancellation on the tested lines. In particular the shell (26) has zero ordinary null integrals. These are signed classical tensors. There is no assumption of a matter equation, a quantum state, a semiclassical Einstein equation or a pointwise energy condition. Indeed, if $S(Y,Y)\ge0$ pointwise for the velocities in a nonempty open set where $F_0=0$ at every intercept, continuity and polarization already give $S=0$. [Fewster and Roman, discussion following equation (II.39)](https://arxiv.org/pdf/gr-qc/0209036v2#page=10)

The sharpness statements quantify over each support class, allowing its constants to vary. They do not classify the best bound at every fixed choice of $c,L$. The calculation at $\mathcal L_0$ gives a necessary growth condition for a nonzero low moment. It does not prescribe examples for every rate of divergence of those logarithmic averages.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.QEI.Graded.classification` | [Statement 1](../../theory/Gpt/GrailQGradedTheorem.lean#L32) |
| `Gravity.QEI.Graded.future_iff` | [Statement 2](../../theory/Gpt/GrailQGradedPencil.lean#L216) |
| `Gravity.QEI.Graded.probe` | [Statement 3](../../theory/Gpt/GrailQGradedProbe.lean#L190) |
| `Gravity.QEI.Graded.positive_front` | [Statement 4](../../theory/Gpt/GrailQGradedTheorem.lean#L52) |
| `Gravity.QEI.Border.critical` | [Statement 5](../../theory/Gpt/GrailQBorderTheorem.lean#L114) |
| `Gravity.QEI.Band.solution` | [Statement 6](../../theory/Gpt/GrailQBandTheorem.lean#L44) |
| `Gravity.QEI.Both.sharp` | [Statement 7](../../theory/Gpt/GrailQBothTheorem.lean#L147) |
| `Gravity.QEI.Graded.Bound.long` | [Statement 8](../../theory/Gpt/GrailQGradedWeight.lean#L139) |
| `Gravity.QEI.Graded.Long.tiny` | [Statement 9](../../theory/Gpt/GrailQGradedWeight.lean#L237) |
| `Gravity.QEI.Graded.free_iff` | [Statement 10](../../theory/Gpt/GrailQGradedWeight.lean#L259) |
| `Gravity.QEI.Border.bounded_integrable` | [Statement 11](../../theory/Gpt/GrailQBorderBudget.lean#L276) |
| `Gravity.QEI.Both.price` | [Statement 12](../../theory/Gpt/GrailQBothOrder.lean#L34) |
| `Gravity.QEI.Both.tested` | [Statement 13](../../theory/Gpt/GrailQBothOrder.lean#L133) |
| `Gravity.QEI.Both.finite_order` | [Statement 14](../../theory/Gpt/GrailQBothOrder.lean#L121) |
| `Gravity.QEI.Border.Budget.panels` | [Statement 15](../../theory/Gpt/GrailQBorderBudget.lean#L127) |
| `Gravity.QEI.Border.Lab.Guard.Sweep.exchange` | [Statement 16](../../theory/Gpt/GrailQBorderExchange.lean#L216) |
| `Gravity.QEI.Border.Lab.Guard.Sweep.angular` | [Statement 17](../../theory/Gpt/GrailQBorderDirections.lean#L179) |
| `Gravity.QEI.Border.Lab.Guard.Sweep.flow` | [Statement 18](../../theory/Gpt/GrailQBorderBalance.lean#L190) |
| `Gravity.QEI.Border.Lab.Guard.Sweep.recover` | [Statement 19](../../theory/Gpt/GrailQBorderTheorem.lean#L32) |
| `Gravity.QEI.Border.Frame.angular_log` | [Statement 20](../../theory/Gpt/GrailQBorderAngular.lean#L246) |
| `Gravity.QEI.Border.Pure.van` | [Statement 21](../../theory/Gpt/GrailQBorderDifference.lean#L305) |
| `Gravity.QEI.Border.Frame.shift` | [Statement 22](../../theory/Gpt/GrailQBorderOperator.lean#L55) |
| `Gravity.QEI.Border.Frame.carry` | [Statement 23](../../theory/Gpt/GrailQBorderOperator.lean#L75) |
| `Gravity.QEI.Graded.charges_zero` | [Statement 24](../../theory/Gpt/GrailQGradedGate.lean#L270) |
| `Gravity.QEI.Graded.weigh_price` | [Statement 25](../../theory/Gpt/GrailQGradedScreen.lean#L100) |
| `Gravity.QEI.Graded.one_speed` | [Statement 26](../../theory/Gpt/GrailQGradedScreen.lean#L146) |
| `Gravity.QEI.Band.principal_main` | [Statement 27](../../theory/Gpt/GrailQBandTerm.lean#L225) |
| `Gravity.QEI.Band.Width.main_price` | [Statement 28](../../theory/Gpt/GrailQBandPrice.lean#L239) |
| `Gravity.QEI.Band.Width.extend` | [Statement 29](../../theory/Gpt/GrailQBandOrder.lean#L101) |
| `Gravity.QEI.Band.bead_top` | [Statement 30](../../theory/Gpt/GrailQBandBead.lean#L230) |
| `Gravity.QEI.Band.mixed_low` | [Statement 31](../../theory/Gpt/GrailQBandMix.lean#L231) |
| `Gravity.QEI.Band.mixed_top` | [Statement 32](../../theory/Gpt/GrailQBandMix.lean#L244) |
| `Gravity.QEI.Band.val_bound` | [Statement 33](../../theory/Gpt/GrailQBandValues.lean#L227) |
| `Gravity.QEI.Band.mixed_edge` | [Statement 34](../../theory/Gpt/GrailQBandMass.lean#L221) |
| `Gravity.QEI.Both.Balance.line` | [Statement 35](../../theory/Gpt/GrailQBothRadial.lean#L155) |
| `Gravity.QEI.Both.Lane.invisible` | [Statement 36](../../theory/Gpt/GrailQBothPacket.lean#L194) |
| `Gravity.QEI.Both.Design.decay` | [Statement 37](../../theory/Gpt/GrailQBothDecay.lean#L353) |
| `Gravity.QEI.Both.all_causal` | [Statement 38](../../theory/Gpt/GrailQBothTheorem.lean#L152) |
| `Gravity.QEI.Graded.view_eq` | [Statement 39](../../theory/Gpt/GrailQGradedSupport.lean#L252) |
| `Gravity.QEI.Graded.at_rest` | [Statement 40](../../theory/Gpt/GrailQGradedSupport.lean#L311) |
| `Gravity.QEI.Graded.strict` | [Statement 41](../../theory/Gpt/GrailQGradedSupport.lean#L368) |
| `Gravity.QEI.Graded.asymptote` | [Statement 42](../../theory/Gpt/GrailQGradedLimit.lean#L170) |
| `Gravity.QEI.Graded.dust_bound` | [Statement 43](../../theory/Gpt/GrailQGradedDust.lean#L96) |
| `Gravity.QEI.Graded.dust_strict` | [Statement 44](../../theory/Gpt/GrailQGradedDust.lean#L74) |
| `Gravity.QEI.Graded.sample_moments` | [Statement 45](../../theory/Gpt/GrailQGradedProbe.lean#L184) |
| `Gravity.QEI.Forward.transfer_many` | [Statement 46](../../theory/Gpt/GrailQOneMoment.lean#L64) |
| `Gravity.QEI.Forward.Slow.kill` | [Statement 47](../../theory/Gpt/GrailQOneShell.lean#L146) |
| `Gravity.QEI.Forward.as_poly` | [Statement 48](../../theory/Gpt/GrailQOneDifferences.lean#L128) |
| `Gravity.QEI.Forward.two_intervals` | [Statement 49](../../theory/Gpt/GrailQOneShell.lean#L395) |
| `Gravity.QEI.Forward.visibility` | [Statement 50](../../theory/Gpt/GrailQOneVisibility.lean#L175) |
| `Gravity.QEI.Graded.visibility` | [Statement 51](../../theory/Gpt/GrailQGradedPencil.lean#L181) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
