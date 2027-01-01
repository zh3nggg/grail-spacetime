# What can timelike observers recover from a conserved shell?

**Negative null averages, sharp growth bounds and the number of velocities needed for recovery**

Consider an observer who can integrate every component of a conserved tensor along every complete inertial timelike line. These data can agree for two smooth tensors even when one is bounded and the other is trace free and unbounded. Both tensors can give strictly positive integrated energy to every timelike observer and strictly negative integrated energy on every light ray through an open set. Even adding any prescribed finite list of time moments need not distinguish them.

We give the exact growth costs for this phenomenon on a shell of fixed thickness. We then ask how much of the tensor can be recovered using only the energy measured by the observer on each line. With one prescribed shift of the time origin per moment order, **six velocities suffice and are necessary**. In the trace-free class the answer is **five**. In either case the set of measured orders must be unbounded. Each velocity means the entire family of parallel lines with their transverse locations recorded.

Everything takes place on a fixed Minkowski background. The tensors are classical external fields. Section 8 explains a quantum field theoretic obstruction to interpreting them as stress expectations.

## 1. Lines, signs and support

Use the inertial metric $\eta=\operatorname{diag}(-1,1,1,1)$. Write $p=(p^0,\mathbf p)$, $e_0=(1,0)$ and $e_i$ for the spatial coordinate vectors. Let $S$ be a symmetric $C^1$ covariant tensor satisfying
$$
 \partial_t S_{0j}=\sum_{i=1}^3\partial_i S_{ij}\qquad (0\le j\le3).
$$
We fix the shell and the open observation region
$$
 \operatorname{supp} S\subseteq
 \{(t,x):\big|\|x\|-|t|\big|\le3/2\},\qquad
 \mathcal O=\{p:|p^0|+\|\mathbf p\|<1/2\}.
 \tag{1}
$$
Neither the thickness nor the spatial norms are invariant under a change of inertial frame. Each spatial slice is compactly supported. The support may extend to arbitrarily large positive and negative times.

For a nonnegative integer $j$ and constant vectors $U,X,Y$ write
$$
 I_j^S(p,U;X,Y)=\int_{\mathbb R}s^j S(p+sU)(X,Y)\,ds .
 \tag{2}
$$
For $\|\mathbf U\|<|U^0|$ the integrand can be nonzero only if
$$
 |s|(|U^0|-\|\mathbf U\|)\le 3/2+|p^0|+\|\mathbf p\|.
$$
All timelike moments therefore exist absolutely. The bound is locally uniform in timelike $U$ and degenerates at the light cone. Let $u_v=(1,v)$, $W_p(t,v)=S(p+tu_v)(u_v,u_v)$ and $R_p(v)=\int W_p(t,v)\,dt$.

Our **basic class** requires, for every $p\in\mathcal O$,

* $R_p(v)\ge0$ for Lebesgue-almost every $\|v\|<1$,
* for every $\|v\|=1$, the scalar $W_p(\cdot,v)$ is compactly supported and $R_p(v)<0$.

Only the tangent contraction is required to have compact support along these null lines. Neither a uniform cutoff nor a uniform negative margin is assumed. The timelike response is continuous in the open velocity ball, so the first inequality holds there everywhere. A unit proper-time tangent is $\gamma u_v$ with $\gamma=(1-\|v\|^2)^{-1/2}$. Its proper-time integral is $\gamma R_p(v)$. The sign is unchanged, while uniform upper bounds in the two normalizations are different. See `Gravity.Flash.Pulse.ScalarShell`, `Gravity.Flash.Pulse.ScalarShell.interior_response` and `Gravity.QEI.Flux.Virial.proper_response`.

The examples satisfy a stronger condition on **all** timelike lines, including those missing $\mathcal O$. Given $\epsilon>0$, our **strict class** consists of smooth members of the basic class with components $O(1+|t|)$ uniformly in space, satisfying the following specifications.

1. For every $p$ and timelike $U$, the bilinear form $(X,Y)\mapsto I_0^S(p,U;X,Y)$ is positive definite. Its value is also strictly positive whenever $X,Y$ are nonzero future causal vectors.
2. On each null line through $p\in\mathcal O$, all components are compactly supported along the line and $I_0^S(p,U;U,U)\le-4|U^0|$ for each nonzero null tangent $U$.
3. For each $p\in\mathcal O$ the timelike function $R_p$ takes values in $(0,\epsilon)$ and has a continuous extension to the closed ball with values in $(0,1]$. At the boundary the extension and the actual null response have opposite signs.

These are integrated inequalities. They give no pointwise energy condition. The full definition is `Gravity.Flash.Pulse.Velocity.Strong`.

## 2. Two sharp growth rates

Translate the frame to $p$, writing $G_p(t,x)=\sum_{i,j=0}^3 |S_{ij}(p+(t,x))|$ and $N_p(t,x)=(-\operatorname{tr}_\eta S(p+(t,x)))_+$. For a nonnegative density $H$ put
$$
 m_H(t)=\int_{\|x\|<|t|}H(t,x)\,d^3x .
$$
Our second cost measures **absolute component size inside the cone**. Cancellations that enter the signed total energy cannot reduce this cost.

Let $A,B$ be nondecreasing real functions on $[0,\infty)$. A budget at $p$ means that for some $C_p>0$ and all sufficiently large $|t|$,
$$
 \sup_{x,i,j}|S_{ij}(p+(t,x))|\le C_p A(|t|),
 \qquad m_{G_p}(t)\le C_p B(|t|).
 \tag{3}
$$
An additional condition on the **negative trace** is
$$
 \forall\delta>0,\qquad
 \int_{|t|>1}|t|^{-3}\,m_{(N_p-\delta)_+}(t)\,dt<\infty .
 \tag{4}
$$
In particular (4) holds if the trace is nonnegative, or if its negative part tends to zero uniformly inside the cone. The quantitative definitions are `Gravity.Flash.Pulse.Budget` and `Gravity.Flash.Pulse.Vertex.tight_iff`.

**Theorem 1 (existence with prescribed costs).** There is a tensor in the indicated class satisfying (3) at every $p\in\mathcal O$ precisely under the conditions in its row. Here $\gtrsim$ means a positive constant lower bound times the displayed function at **every sufficiently large** $u$.

| Class | Component budget | Interior absolute mass budget |
|---|---|---|
| Basic | $A(u)\gtrsim1$ | $B(u)\gtrsim u^2$ |
| Basic, also satisfying (4) throughout $\mathcal O$ | $A(u)\gtrsim u$ | $B(u)\gtrsim u^3$ |
| Basic, with nonnegative trace everywhere | $A(u)\gtrsim u$ | $B(u)\gtrsim u^3$ |
| Basic, trace free | $A(u)\gtrsim u$ | $B(u)\gtrsim u^3$ |

Each row has smooth witnesses in the strict class for every $\epsilon>0$. In particular the bounded and the trace-free costs can be attained with arbitrarily small positive affine timelike responses in $\mathcal O$. The proofs use `Gravity.Flash.Pulse.scalar_area_iff` and `Gravity.Flash.Pulse.scalar_tight_iff` for the lower bounds, and the paired witnesses of Section 4 for sharpness.

The quantifier over observation points can be weakened. For either of the first two rows, if the costs fail, then for **each** allowed tensor the closure of the set of points of $\mathcal O$ satisfying the budget, together with (4) when required, is achronal and has four-dimensional measure zero. Indeed two timelike separated feasible points would supply the future estimate from the earlier point and the past estimate from the later point. Cone inclusion transfers these estimates to an intervening open set, with a fixed shift $r$ in the budget arguments. Apply the resulting lower bounds at $u/2$ and use $r+u/2\le u$ for large $u$ to remove the shift by monotonicity. The two tails for (4) may be supplied separately. In particular it suffices to have budget and negative-trace assumptions on two independently dense sets of vertices. See `Gravity.Flash.Pulse.ScalarShell.separate_cost`. An achronal set meets each vertical line at most once. Apply Fubini to the closure. See `Gravity.Flash.Pulse.ScalarShell.area_obstruction` and `Gravity.Flash.Pulse.ScalarShell.tight_obstruction`.

A sharper statement keeps separate powers for the two costs of $N_p$. For this version assume the smooth tensor has zero integrals of every component on every timelike line. All components on the null lines through $\mathcal O$ have compact support and the tangent integrals are at most $-4|U^0|$. Require the four bounds
$$
 \sup_{x,i,j}|S_{ij}|=O(|t|^\alpha),\quad
 m_{G_p}=O(|t|^\gamma),\quad
 \sup_x N_p=O(|t|^\beta),\quad m_{N_p}=O(|t|^\delta)
$$
in the translated frame. For real exponents the exact existence condition, whether at one observation point or throughout the patch, is
$$
 (\alpha\ge1\ \land\ \gamma\ge3)
 \quad\lor\quad
 (\alpha\ge0\ \land\ \gamma\ge2\ \land\ \beta\ge0\ \land\ \delta\ge2).
 \tag{5}
$$
The first alternative permits arbitrary powers on the negative trace because the witness has zero trace. The second permits a bounded field by allowing enough negative trace. This version is `Gravity.Flash.Pulse.joint_iff`.

## 3. Why cancellation costs an extra power

Here we give the estimates behind the necessary conditions. Work in the chart $(t,v)\mapsto p+t(1,v)$ and abbreviate $G=G_p(t,tv)$, $N=N_p(t,tv)$ and $d=1-\|v\|^2$. The measure is $dt\,d^3v$, so a spatial integral inside the cone carries the weight $|t|^{-3}$. For $0<\rho<1$ put $\mathcal A_U=\{(t,v):\rho U<|t|\le U,\ \|v\|<1\}$.

**The band estimate.** Every nonempty open subset of $\mathcal O$ contains a smaller nonempty open set on which each vertex admits constants $c>0$, $0<\rho<1$ such that at every sufficiently large $U$,
$$
 \int_{\mathcal A_U}G\,dt\,d^3v\ge cU
 \quad\text{or}\quad
 \int_{\mathcal A_U\cap\{d<16/U\}}N\,dt\,d^3v\ge c .
 \tag{6}
$$
The alternative may change with $U$. The proof uses only the basic class. In particular there is no bound on how fast the timelike response may grow as $\|v\|\uparrow1$. See `Gravity.Flash.Pulse.ScalarShell.choice_patch` and `Gravity.QEI.Flux.Virial.BandChoice`.

**From a scalar null cutoff to a tensor identity.** For integers $L>0$, the pairs of vertices and null directions for which $W_p(t,v)=0$ whenever $|t|\ge L$ form closed sets. They cover the product of the vertex region and the sphere. Baire's theorem gives a common cutoff on a smaller open product. At a late event on one of these rays, vary the direction and compensate by moving the vertex. Thus the quadratic form of the tensor vanishes on an open set of null directions at that event. Restriction to the unit sphere is polynomial in the direction coordinates, so vanishing propagates over the sphere. Polarization now gives $S=-c\eta$. Conservation forces $dc=0$ on this open region.

Shrinking the product yields a cap about some $n$ and a number $r>0$ such that the same identity holds for late timelike points in the cap with $0<|t|d<r$. The constants may be different on the two tails. If either constant is nonzero, the first column there is $(c,0,0,0)$. A radial cutoff in the conservation identity for this column gives the first term of (6). In detail, integrate on the indicated time side with a nonnegative cutoff of width comparable to $U$ and with a velocity weight $b(v)\theta(d/\delta)$, where $b$ is supported in the cap and $\theta$ rises from zero to one on $[0,1]$. For $\delta<r/U$, the radial derivative contracts against $cv$ and gives $-2c\,b\|v\|^2\theta'(d/\delta)/\delta$. Its integral has magnitude bounded below by a positive multiple of $U$. The other terms are bounded by a constant times $\int_{\mathcal A_U}G$. See `Gravity.Flash.Pulse.Dark.tube_levels` and `Gravity.QEI.Flux.Virial.Pressure.column_band`.

**When both constants vanish.** A compactly supported time weight $a$, an angular cutoff $b$ and radial functions $h,q,k$ with $\nabla h=qv$, $\nabla q=kv$ give a useful signed identity. Suppress the translated arguments of $S$. Write
$$
 E=t\partial_t,\quad J_i=S_{i0}+v_iS_{00},\quad
 C_{ij}=S_{ij}+v_iS_{0j}+v_jS_{i0}+v_iv_jS_{00},\quad
 \sigma=S_{00}-\sum_iS_{ii}.
$$
Spatial indices run from 1 to 3. Two integrations by parts in the conservation equations yield
$$
 \int abkW_p=\int \mathcal R+\int abq\sigma ,
 \tag{7}
$$
where all integrals are in the chart and
$$
\begin{aligned}
\mathcal R={}&bS_{00}\big[h(2-3E+E^2)a+dq(2E-5)a+d^2ka\big]\\
 &+2\big[h(2-E)a-dqa\big]\,J\cdot\nabla b
 +ha\,C: \nabla^2 b .
\end{aligned}
$$
For example the column identity used twice here is
$$
 \int\Big(\sum_i\partial_{v_i}f\,(S_{ij}+v_iS_{0j})+
 (2f-t\partial_t f)S_{0j}\Big)\,dt\,d^3v=0 .
$$
It follows by the chain rule in the chart and integration by parts. The exact signed formula is `Gravity.QEI.Flux.Virial.signed_cancellation`.

Let $\theta$ be a fixed smooth nondecreasing function, zero below 0 and one above 1. Take $0<\delta\le w$ and $q=-[\theta(d/\delta)-\theta((d-w)/w)]/2$, with $h=0$ at $d=0$. The associated $k$ is the difference of two normalized radial layers. The first is arbitrarily close to the light cone. The second lies in $w<d<2w$. Since $-1/2\le q\le0$, the last term of (7) costs at most $N/2$ in a lower bound. The factors $h,dq,d^2k$ are $O(w)$.

For clarity, there are two distinct cancellations in passing to (6).

* Use a long time cutoff with $w=8/U$. Inside the cone the shell is empty for $|t|d>4$, so the broad radial layer sees the whole timelike integral. Its contribution has the required nonnegative sign. In a fixed short time window the near-null layer instead sees a strictly negative integral on a small cap, by continuity and the common cutoff.
* Compare the long and short cutoffs using an additional intermediate radial width $\varepsilon$ with $\delta\le\varepsilon\le w/2$. Multiply its primitive by the ratio of the two constant values attained at $d\ge2w$. The scaled primitive then agrees there with the first and the scale factor times $\varepsilon$ is at most $8w$. Taking $\varepsilon$ sufficiently small places the intermediate layer in the region of vanishing tensor throughout the time difference. This removes its unknown signed contribution. The matched constants cancel the deep interior remainder in (7). For $0<d<2w$, the same vanishing region removes the intervening times up to $\rho U$ for small enough $\rho$.

The surviving errors on the fixed time interval tend to zero by the factor $w$ or the shrinking layer. The strict negative margin is therefore bounded above by a constant times $U^{-1}\int_{\mathcal A_U}G+\int_{\mathcal A_U\cap\{d<16/U\}}N$. This proves (6). See `Gravity.QEI.Flux.Virial.Outer.scalar_band` and `Gravity.QEI.Flux.Virial.Outer.single_cut`.

**Reading off the costs.** The thin layer in (6) has bounded $dt\,d^3v$ volume. Under (4) its negative-trace integral tends to zero, by splitting at height $\delta$ and then taking $\delta\downarrow0$. Without (4), $N\le G$ still forces $\int_{\mathcal A_U}G\gtrsim 1$. Since $|t|\asymp U$ on the band, some time slice in the band must have $m_{G_p}\gtrsim U^3$ in the first case and $m_{G_p}\gtrsim U^2$ in the second. Its spatial support inside the cone has volume $O(U^2)$ by (1). The corresponding component peaks are at least of order $U$ and $1$. Monotonicity transfers the bounds to the budgets at $U$. These peaks can occur on either time side. The estimate makes no assertion about every individual late slice.

There is also a single-vertex result for bounded solutions. At every observation point the negative trace must exceed a fixed positive height on a set of $dt\,d^3v$ volume bounded away from zero in the thin part of every sufficiently late band, with constants allowed to depend on the vertex. Thus (4) fails at every such point. For a trace-free smooth solution with a global linear bound, nonnegative energy on all timelike lines and the compact null data and negative margin in Section 1, the simultaneous linear component and cubic mass peaks occur on a positive fraction of times in the combined outer bands. See `Gravity.Flash.Pulse.Twins.Uniform.exposure` and `Gravity.Flash.Pulse.Observed.exact`.

**Why one vertex suffices in (5).** Fix the vertex at which the powers are imposed. Here only the long cutoff is needed. Take it equal to one for $|t|\le U/2$ and zero for $|t|\ge U$, with uniformly bounded first two Euler derivatives. On the sphere take the closed sets of directions with null tangent contraction zero outside $[-j,j]$. They cover the sphere, so one contains an open cap. On a smaller cap the null integral is uniformly negative. Use a nonnegative smooth angular test supported there and nonzero on the sphere. For fixed large $U$, let the innermost width in (7) tend to zero. The negative cap contribution stays bounded away from zero, the broad layer has the good sign, and the remainder is bounded by $C/U$ times the integral of $G$. Thus, in the chart measure, with all integrals inside the unit velocity ball,
$$
 c\le {C\over U}\int_{|t|\le U}G+
 C\int_{|t|\le U,\ d<16/U}N .
$$
Under (4) the second integral tends to zero. Indeed the layer has bounded volume, the excess over any fixed positive height tends to zero by dominated convergence, and the compact-time part tends to zero by continuity. Hence the first integral before division by $U$ grows at least linearly. With a global linear component bound the velocity integral of $G$ at each time is uniformly bounded, since the spatial volume is $O(|t|^2)$ at late times. Removing $|t|\le\rho U$ for sufficiently small fixed $\rho$ leaves a linear lower bound. On a positive fraction of the remaining times this velocity integral must exceed a fixed positive constant, giving both peak estimates on those same slices. If $\gamma<3$ or $\alpha<1$, the spatial mass divided by $|t|^3$ tends to zero by the mass bound or the shell volume estimate, contradicting this growth. If (4) fails then $\beta\ge0$ and $\delta\ge2$, since either strict reverse inequality implies (4). The remaining bounds $\alpha\ge0$ and $\gamma\ge2$ follow from $N\le G$ by the same argument. This deduction does not apply (6) at a prescribed vertex.

## 4. Two tensors with the same line data

**Theorem 2 (a pair attaining both costs).** For any $\epsilon>0$ there are smooth tensors $S,T$ in the strict class such that

* $S$ is uniformly bounded and has negative trace somewhere. $T$ is trace free and unbounded.
* At every observation vertex the least nondecreasing budgets, up to multiplicative constants, are $(1,u^2)$ for $S$ and $(u,u^3)$ for $T$.
* For every timelike $U$, every $p$ and all $X,Y$, one has $I_0^S(p,U;X,Y)=I_0^T(p,U;X,Y)$.
* For $p\in\mathcal O$, every nonzero null $U$ and $X\in U^\perp$ in the Minkowski metric, $I_0^S(p,U;U,X)=I_0^T(p,U;U,X)$. This includes the negative reading $X=U$.

Every line integral just compared is absolutely convergent. The null assertion fixes one slot at $U$ and claims no equality for arbitrary pairs of transverse probes. See `Gravity.Flash.Pulse.Twins.resolution_iff`, `Gravity.Flash.Pulse.Twins.Uniform.area_iff` and `Gravity.Flash.Pulse.Twins.single_upper`.

### A potential with a constant timelike integral

Take any nonnegative smooth kernel $K$ of integral one supported in $|\tau|+\|y\|\le1/2$. Let $r=\|x\|$, $\Box=\Delta_x-\partial_t^2$ and set
$$
 \begin{aligned}
 U_0(t,x)&=-\mathbf1_{[-1,1)}(t-r)-\mathbf1_{[-1,1)}(t+r),\\
 F&=K*((r^2-t^2)U_0),\qquad Q=\Delta_x F,\\
 S^0_{0\mu}&=0,\qquad
 S^0_{ij}=(\partial_i\partial_j-\delta_{ij}\Delta_x)\Box F,\\
 T^0_{\mu\nu}&=S^0_{\mu\nu}
 -\tfrac23(\partial_\mu\partial_\nu-\eta_{\mu\nu}\Box)Q .
 \end{aligned} \tag{8}
$$
Indices $i,j$ are spatial. The support bound follows from the kernel radius. Commutation of derivatives gives conservation for both tensors. The trace of $S^0$ is $-2\Box Q$ and the correction cancels it. Stress tensor improvements of this differential form and their disappearance from the integrated tangent null component have a standard precedent. [Hartman and Mathys, equation (3.2)](https://arxiv.org/pdf/2405.10137v1#page=10) · [Appendix A.1](https://arxiv.org/pdf/2405.10137v1#page=17)

On a line $(t,b+tv)$ with $z=\|v\|^2<1$ direct integration gives
$$
 \int_{\mathbb R}F(t,b+tv)\,dt=-\frac4{1-z}+\frac{16}{3(1-z)^2}.
 \tag{9}
$$
For the raw input split the two indicator functions at their endpoint crossings. The integrand on each resulting interval is a multiple of $\|b\|^2+2t\,b\cdot v-(1-z)t^2$. Evaluating its cubic primitive at the paired roots cancels the dependence on $b$. Convolution preserves the answer because it averages translated parallel lines. Thus differentiation in the base point kills the integral, giving zero integrated components for both tensors on every timelike line. This uses the local support bound from Section 1. See `Gravity.Flash.Pulse.weighted_time` and `Gravity.Flash.Pulse.time_scan`.

For a null line put $v=\mathbf U/U^0$ and $b=\mathbf p-p^0v$. Now $|b\cdot v|<1/2$. One must first remove a quadratic background. Replacing $U_0$ by $U_0+1$ changes the potential only by a quadratic polynomial and leaves (8) unchanged. The shifted input is zero far along the selected line, locally uniformly in its intercept. For a raw intercept $b'$ with $\beta=b'\cdot v$ and $|\beta|<1$, its weighted integral is $w+w^2$, where
$$
 w=-1+\frac{\|b'\|^2-\beta^2}{1-\beta^2}.
$$
The transverse fourth derivatives come from the quartic term alone. The negative transverse bi-Laplacian of $\|b'_\perp\|^4$ in two dimensions is $-64$. Tangential derivatives integrate to zero. Consequently
$$
 I_0^{S^0}(p,U;U,U)= I_0^{T^0}(p,U;U,U)
 =-64|U^0|\int
 \frac{K(\tau,y)\,d\tau\,d^3y}
 {\left(1-[(b+\tau v-y)\cdot v]^2\right)^2}
 \le -64|U^0| .
 \tag{10}
$$
For $X\perp U$ the improvement in the mixed contraction is an affine derivative, which gives the other null equalities. See `Gravity.Flash.Pulse.weighted_null`, `Gravity.Flash.Pulse.shift_component`, `Gravity.Flash.Pulse.stress_scan`, `Gravity.Flash.Pulse.ray_value` and `Gravity.Flash.Pulse.Twins.same_flux`. The number 64 reflects the normalization of (8).

### Why the two growth rates differ

The raw potential is $O(1+|t|)$, so moving derivatives to the kernel gives this bound for all the required derivatives. Boundedness of $S^0$ needs an additional cancellation. Set $f(s)=s\mathbf1_{[-1,1)}(s)$ and $P_\pm(t,x)=f(t\mp\|x\|)$. On a kernel translate, the raw potential differs from $2r(P_+-P_-)$ by a uniformly bounded amount, with $r$ measured at the center of the translate.

The wave operator kills a plane profile $f(t\mp n\cdot x)$ after convolution with a smooth compact kernel. Choose $n=x/r$ when $r>0$. At an offset $y$ the corresponding spherical profile differs by a shift in the time argument of size $|\delta(y)|=|\|x-y\|-r+n\cdot y|$. One has $r|\delta(y)|\le\|y\|^2$. Transfer the shift to the smooth differentiated kernel by changing the integration variable. The mean value bound absorbs the factor $r$ without differentiating the discontinuous $f$. This works for each fixed derivative of the kernel. It yields the uniform bound on $S^0$ and its analogues used below. See `Gravity.Flash.Pulse.Front.plane_cancel` and `Gravity.Flash.Pulse.Front.stress_bound`.

### Strict positivity on every timelike line

The two tensors in (8) have zero integrated timelike data. Add the same small multiple of a smooth conserved trace-free field $D$ to both. Its formula is
$$
 D(t,x)(X,Y)=\int_{S^2}
 \chi(x-(t-1)n)\,(X^0-\mathbf X\cdot n)(Y^0-\mathbf Y\cdot n)\,d\mu(n).
 \tag{11}
$$
Here $\mu$ is sphere area measure and $0\le\chi\le1$ is a smooth bump positive at zero and supported in the ball of radius $1/4$. The phase is constant along $(1,n)$, a null direction. This is the flat transport mechanism behind massless particle stresses. [Joudioux, Thaller and Valiente Kroon, Section 2.1](https://arxiv.org/pdf/1903.12251v2#page=6)

Every complete timelike line intersects $\|x\|=|t-1|$. Near an intersection, a nonempty open cap contributes. A nonzero $X$ cannot have $X^0-\mathbf X\cdot n=0$ on that whole cap. This proves positive definiteness after integration and strict positivity for two nonzero future causal vectors. On the observation patch the integrand of the normalized tangent contraction, before angular integration, is bounded by $8/(1+t^2)$ for all $\|v\|\le1$. This bound is for $D$ alone. The timelike integrals of (8) vanish by cancellation. Their null values are given by (10), so choosing a sufficiently small common coefficient in (11) gives the jump and all the strict inequalities in Section 1. See `Gravity.Flash.Pulse.Dust.full_test`, `Gravity.Flash.Pulse.Dust.mean_cont` and `Gravity.Flash.Pulse.Twins.perturb`.

## 5. How far can finite moments see?

First consider the particular pair in (8) with the common positive addition. Let $\Delta I_j=I_j^S-I_j^T$ in the order bounded minus trace free. On **every** timelike line all component differences vanish through order three. For $z=\|\mathbf U/U^0\|^2<1$ the first energy difference is
$$
 \Delta I_4(p,U;U,U)
 =\frac{2(1440+3520z+672z^2)}{3|U^0|^3(1-z)^4}
 \ge \frac{960}{|U^0|^3}.
 \tag{12}
$$
This distinguishes the pair using any one timelike line. For the calculation, write $M_j(P)$ for the scalar moment of a potential. Differentiating along $U+hX$ gives $\partial_{U,X}M_j(P)=M_{j+1}(\partial_XP)$. The support estimate in Section 1 justifies this for the potentials at strictly timelike directions. Since $M_0(F)$ is independent of the intercept, each spacetime derivative adds one vanishing low moment, and (8) has four such derivatives. For $U=(1,v)$, applying $6\partial_z+4z\partial_z^2$ to (9) yields $M_2(Q)=8(5+10z+z^2)/(1-z)^4$. One more spatial Laplacian and integration by parts in the line direction give (12). See `Gravity.Flash.Pulse.Twins.moment_deriv`, `Gravity.Flash.Pulse.Twins.energy_difference` and `Gravity.Flash.Pulse.Twins.TimeOrder.threshold`.

There is also a local null test for this pair. Fix a nonzero null $U$ and $p\in\mathcal O$. Ask which constant $X$ give equality of $I_j(q,U;U,X)$ for **all** nearby $q$. The successive answers are
$$
 \begin{array}{c|c}
 \text{orders tested}&\text{undetected probes}\\ \hline
 0&U^\perp\\
 0,1&\mathbb R U\\
 0,1,2&\{0\}.
 \end{array}
$$
For order zero, three distinct spatial offsets along any nonzero transverse direction suffice. After imposing $X\perp U$, test order one on four offsets along $\mathbf X-X^0v$ if that vector is nonzero. Finally five transverse offsets suffice to detect a nonzero multiple of $U$ at order two. All offsets must stay in the patch. These are sufficient sample counts for the constructed pair. See `Gravity.Flash.Pulse.Twins.three_iff`, `Gravity.Flash.Pulse.Twins.four_iff`, `Gravity.Flash.Pulse.Twins.five_detect` and `Gravity.Flash.Pulse.Twins.NullOrder.local_threshold`.

To see where the counts come from, let $\widehat F$ be the shifted potential used for (10), and put
$$
 H(b)=\int\Delta_x\widehat F(t,b+tv)\,dt,\qquad
 L(b)=\int\Delta_x\Box\widehat F(t,b+tv)\,dt .
$$
Integration by parts in the improvement term gives $\Delta I_0=-2\eta(U,X)L/(3|U^0|)$. For $X\perp U$, $\Delta I_1=-2\partial_{\mathbf X-X^0v}H/(3|U^0|)$. For $X=U$, $\Delta I_2=4H/(3|U^0|)$. Along a transverse direction $a\ne0$, one has $\partial_a^2 L\ge128\|a\|^2$ and $\partial_a^4 H\ge96\|a\|^4$. Indeed the corresponding second and fourth derivatives before applying $\Delta_x$ are $32\|a\|^2$ and $24\|a\|^4$ times the kernel average in (10). This average depends only on the longitudinal intercept and its second derivative is at least four. Rolle's theorem gives the counts. See `Gravity.Flash.Pulse.Twins.flux_difference`, `Gravity.Flash.Pulse.Twins.pulse_curv` and `Gravity.Flash.Pulse.Twins.pulse_fourth`. For a related appearance of the second derivative of the moment weight in a non-minimally coupled light-ray operator see [Freivogel and Stoffels, equation (28)](https://arxiv.org/pdf/2501.08386#page=7).

**Theorem 3 (an arbitrary first distinguishing order).** Given any integer $n\ge0$, there is a pair attaining the two cost rates of Theorem 2 with equality of **all** timelike component moments at **all** origins through order $n+3$. The mixed null equalities of Theorem 2 still hold at order zero. On every rest line,
$$
 \Delta I_{n+4}(p,e_0;e_0,e_0)=960\,\frac{(n+4)!}{4!}.
$$
The strict inequalities of Section 1 hold for any prescribed $\epsilon>0$. The pair depends on $n$. Formula (12) concerned the original pair and is not needed for non-rest lines in this generalization.

Apply to the potential in (8) the operator
$$
 \mathcal D_n=(-\partial_t)^n+4(-\partial_t)^{m(n)},\qquad
 m(n)=\begin{cases}n+2&n\ \text{even},\\ n+1&n\ \text{odd}.\end{cases}
$$
Only afterwards add the common positive field. Each derivative raises the vanishing order on timelike lines. On a rest line integration by parts multiplies the preceding moment by its new order. The higher term is still invisible at $n+4$.

Its role is to protect the null sign. Under (10), $-\partial_t$ corresponds to differentiation in the longitudinal intercept. For $a(x)=(1-x^2)^{-2}$ and $|x|<1$ one has
$$
 a^{(n)}(x)+4a^{(m(n))}(x)\ge1.
$$
Indeed $a^{(n)}(x)=\tfrac{n!}{4}[p_n(1-x)+(-1)^np_n(1+x)]$ with $p_n(u)=u^{-n-1}+(n+1)u^{-n-2}$. The even derivatives of order at least two are at least one, and $p_n(u)\le2p_{n+1}(u)$ on $0<u\le2$. Thus the corrective even derivative controls both signs of an odd derivative. The transverse cancellation and the bounds of Section 4 hold for each fixed order. See `Gravity.Flash.Pulse.Higher.axial_sum` and `Gravity.Flash.Pulse.Higher.ladder_iff`.

For any prescribed $J\subseteq\mathbb N_0$, the bounded and trace-free pair with all these timelike moments equal exists precisely when $J$ is bounded and the respective budget pairs $(A,B)$ and $(C,D)$ satisfy
$$
 A(u)\gtrsim 1,\qquad B(u)\gtrsim u^2,\qquad
 C(u)\gtrsim u,\qquad D(u)\gtrsim u^3 .
$$
Here $D$ is a budget function and the tensor in (11) has already been fixed. This is `Gravity.Flash.Pulse.Higher.budget_order_iff`. Uniqueness for unbounded order sets follows from the one-dimensional argument below.

## 6. One time origin per order

Fix a strictly timelike tangent $U$. Every line parallel to $U$ meets the plane $t=0$ once, at $q=(0,b)$. Suppose only the scalar $S(U,U)$ is measured. For a prescribed real sequence $a_j$ the data are
$$
 \mathcal E_j^S(b,U)=I_j^S(q-a_jU,U;U,U)
 =\int_{\mathbb R}(s+a_j)^j S(q+sU)(U,U)\,ds,
 \qquad j\in J .
 \tag{13}
$$
The same origin rule is used on every parallel line. A change to a proper-time parameter would rescale the tangent, the shift distance and the polynomial weight together.

**Recovery on one line.** Suppose a continuous compactly supported function $f$ has all the translated moments in (13) equal to zero. If $J$ is unbounded, the choice $a_j=(j+1)^2$ forces $f=0$. More generally it suffices that $|a_j|/j$ be unbounded along arbitrarily late members of $J$.

If $f\ne0$, polynomial density on its support gives a first nonzero ordinary moment $m_k=\int s^kf(s)\,ds$. Take $R>0$ with support in $[-R,R]$ and $M=\|f\|_1$. For $j>k$,
$$
 0=\sum_{i=k}^j {j\choose i}a_j^{j-i}m_i,\qquad
 w_i={j\choose i}|a_j|^{j-i}R^i M .
$$
For $|a_j|>2Rj$, the upper bounds $w_i$ decrease by at least a factor two at each step. The terms after the first have total magnitude at most $2w_{k+1}$. Isolating the leading term yields
$$
 |m_k|\,|a_j|\le2R^{k+1}Mj .
$$
This contradicts the escape condition. The radius $R$ can vary from line to line. See `Gravity.Flash.Pulse.Far.scalar`.

If all components are read, a single timelike direction with all its parallel lines now suffices. Another option for unbounded $J$ is to take any $j+1$ distinct origins at each measured order $j$. Vanishing at those shifts makes the translation polynomial identically zero, recovering the ordinary moments through order $j$. If every order is measured, a common fixed origin suffices. See `Gravity.Flash.Pulse.Higher.sparse_recovery`, `Gravity.Flash.Pulse.Higher.anchored` and `Gravity.Flash.Pulse.Higher.order_iff`. The binomial relation for translated origins is standard in momentum ray transforms. [Krishnan, Manna, Sahoo and Sharafutdinov, equation (2.4)](https://arxiv.org/pdf/1808.00768#page=3)

## 7. Exactly six velocities, or five with zero trace

**Theorem 4 (velocity count).** Use (13) with $a_j=(j+1)^2$ and all $b\in\mathbb R^3$. For the basic class, the following are equivalent.

1. $k\ge6$ and $J$ is unbounded.
2. There exists a fixed list of $k$ timelike tangents whose data distinguish all tensors in the class.
3. For each true tensor one may choose a list of $k$ timelike tangents whose data distinguish it from every other tensor in the class.

For the trace-free subclass replace six by five. Both equivalences hold for the respective strict classes at each $\epsilon>0$, and for any intermediate class containing all the strict fields and contained in the basic class, with the same trace restriction on both ends. In item 3 one list must work against all alternatives to the true tensor. The choice of list itself is never used as additional information.

The formal statements are `Gravity.Flash.Pulse.Far.optimum` and `Gravity.Flash.Pulse.Far.classification`. The lower bounds hold for every prescribed sequence of origins. The positive direction also holds under the escape condition of Section 6. See `Gravity.Flash.Pulse.Far.design` and `Gravity.Flash.Pulse.Far.necessary`.

### Recovering the missing components by conservation

Take the six tangents $2e_0\pm e_i$ for $i=1,2,3$, corresponding to velocities $\pm e_i/2$. Suppose two fields have the same moments. Apply Section 6 on each parallel line to their difference $H$. Equality of those six quadratic contractions now holds pointwise. Adding and subtracting the equations in each pair gives
$$
 H_{0i}=0,\qquad H_{ii}=-4H_{00}.
$$
The zeroth conservation equation makes $H_{00}$ constant on each rest line, so the support condition makes it zero. Write $f=H_{12}$, $g=H_{13}$, $h=H_{23}$. The three remaining equations at fixed time read
$$
 g_z=-f_y,\qquad h_z=-f_x,\qquad h_y=-g_x .
 \tag{14}
$$
Translate the spatial origin to the point of interest. For $L$ large, the slice vanishes on the faces $x=L$ and $y=L$. Integration of the last equation gives
$$
 \int_0^L g(0,y,z)\,dy=-\int_0^L h(x,0,z)\,dx .
$$
Differentiate once in $z$ and use the first two equations. The result is $f(0,0,z)=-f(0,0,z)$. Cyclic permutation gives the remaining components. This proof works at $C^1$ regularity. See `Gravity.Flash.Pulse.Velocity.triangle` and `Gravity.Flash.Pulse.Velocity.Six.unique`.

When the traces agree, omit $2e_0-e_3$. The first two pairs and the trace identity give $H_{01}=H_{02}=0$, $H_{11}=H_{22}=-4H_{00}$ and $H_{33}=9H_{00}$. The fifth contraction gives $H_{03}=-13H_{00}/4$. Therefore
$$
 (\partial_t+\tfrac{13}{4}\partial_3)H_{00}=0 .
$$
Each characteristic eventually leaves the shell, so $H_{00}=0$. Equation (14) finishes the proof. The coefficient $13/4$ comes from eliminating unknown entries of the difference tensor. It has no interpretation as a physical propagation speed. See `Gravity.Flash.Pulse.Velocity.Five.transport` and `Gravity.Flash.Pulse.Velocity.Five.unique`.

### Why fewer cannot suffice

There are two independent obstructions.

**Finitely many orders.** For any bounded $J$ two distinct trace-free members of the strict class have identical timelike component moments at all orders in $J$, every direction, every line and every origin. Use two consecutive higher derivatives from Section 5 on the trace-free side and the same small field (11). The first nonzero rest moment after removing the common addition occurs at a different order for the two fields. See `Gravity.Flash.Pulse.Velocity.finite_trace`.

**Finitely many pointwise contractions.** Any five constant linear functionals of a symmetric tensor admit a common nonzero smooth compactly supported conserved perturbation $V$ invisible even pointwise. Its support can be placed in any prescribed ball. If zero trace is required, use one of these five slots for the trace.

Here is a finite-dimensional proof. In coordinates $z$ centered on the ball let $g=r-\sum_\alpha z_\alpha^2$, with $r$ the squared radius. Take
$$
 V_{\alpha\beta}=\chi_0(g)P_{\alpha\beta}(z),\quad
 \chi_0(s)=
 \begin{cases}e^{-1/s}&s>0,\\0&s\le0,\end{cases}
$$
where each of the ten independent polynomials has degree at most 100 in each variable. In the interior, differentiation produces the polynomial $g^2\partial_iP+(\partial_i g)P$ times $\chi_0(g)/g^2$. Vanishing of the four polynomial divergences and the five tests imposes at most
$$
 4\cdot105^4+5\cdot101^4<10\cdot101^4
$$
linear equations. A nonzero polynomial solution is nonzero somewhere in the ball, and flatness of $\chi_0$ gives smooth extension by zero. See `Gravity.Flash.Pulse.Mask.kernel` and `Gravity.Flash.Pulse.Mask.local_kernel`. Compactly supported solutions of underdetermined constant-coefficient systems have a broader algebraic theory. [*Making Waves*, Theorem 3.4](https://link.springer.com/article/10.1007/s44007-023-00056-z)

It remains to stay inside the strict class for **one fixed true field**, independently of the chosen functionals. Use a trace-free base field from (8) plus $cD$ from (11). Place the perturbation in a small ball about $(0,e_1)$, using $e_1$ here as a spatial unit vector. The ball lies in $1/2<\|x\|-|t|<3/2$, so no causal line through $\mathcal O$ reaches it. Every patch reading survives unchanged.

A timelike line elsewhere can cross the ball. Near its center the density in (11) is positive on an open angular cap about $-e_1$. Compactness, after normalizing the probe vectors, gives a uniform positive lower bound there for $D(X,X)$ and for $D(X,Y)$ with both vectors future causal. Choose a sufficiently small multiple of $V$ so that on all these probes $cD+\delta V\ge cD/2$. Integrate on any timelike line, recalling that the base field integrates to zero componentwise. This keeps all required strict signs without a uniform positive lower bound on the line integrals. The alternative differs from the true field while agreeing pointwise on the selected probes. See `Gravity.Flash.Pulse.Mask.strong_fibre`.

## 8. Physical interpretation and earlier results

Fewster and Roman already exhibited the failure of a direct passage from averaged weak energy to averaged null energy and raised the conservation question explicitly. Their example has divergent complete averages. Here both signs occur for smooth conserved fields with absolutely convergent integrals on every tested line, including trace-free examples. Earlier shell calculations of Borde, Ford and Roman treat specified positive and negative shells and derive restrictions from particular sampling and crossing conditions. [Fewster and Roman, after equation (II.39)](https://arxiv.org/pdf/gr-qc/0209036v2#page=10) · [Borde, Ford and Roman, Section III B](https://arxiv.org/pdf/gr-qc/0109061v2#page=8)

The signs are incompatible with an important quantum field interpretation. Fix a null direction and an open interval of time translates of a vertex staying inside $\mathcal O$. Closed subsets defined by a common integer support cutoff cover this interval. Baire's theorem supplies a subinterval on which **all** the finite cuts past one common time equal the negative whole-line responses. This is `Gravity.Flash.Pulse.ScalarShell.translated_interval`. Recenter at a ray in that interval. The resulting uniform convergence to negative values is excluded under the hypotheses of Fewster, Olum and Pfenning for the minimally coupled scalar field in a Hadamard state. This last inference uses their external field theorem. It applies to the whole basic class and makes no exclusion for arbitrary matter theories. [Field and state assumptions](https://arxiv.org/pdf/gr-qc/0609007v3#page=4) · [Theorem II.1](https://arxiv.org/pdf/gr-qc/0609007v3#page=6)

In tensor tomography, potential terms and multiples of the metric are familiar sources of zero null data. The support assumptions are essential in comparing results. Stefanov's support theorem uses an envelope expanding strictly slower than light. Bhattacharyya, Mondal and Sahoo consider moment-weighted null data for spacetime-compact tensors. Our support reaches the light cone, the high moments are timelike, and the shared null data of Theorem 2 concern the observation patch. [Feizmohammadi, Ilmavirta and Oksanen, Lemma 1](https://arxiv.org/pdf/1911.04834v1#page=8) · [Stefanov, Definition 2.1 and Theorem 2.1](https://arxiv.org/pdf/1504.01184v2#page=4) · [Bhattacharyya, Mondal and Sahoo, Theorem 2](https://arxiv.org/pdf/2510.18450#page=3)

Pointwise determination by sufficiently many observer energies is also classical. The velocity count here uses conservation and support to recover components beyond the measured quadratic forms, with matching lower bounds even in the strict class. [Jacobson, notes on the stress tensor](https://physics.umd.edu/grt/taj/675d/675cnotes.html) · [Dupré, Corollary 2.1](https://arxiv.org/pdf/1403.2618v1#page=3)

All recovery statements use exact data. They give no error estimate for noisy moments, no general characterization for arbitrary slower shifts of origin, and no reconstruction from five or six individual worldlines. The geometric support and the classical conservation equation are explicit constraints. Solving an Einstein–matter system or realizing a quantum state would impose further ones.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.Flash.Pulse.Far.classification` | [Statement 1](../../theory/Gpt/GravityAuditPulseFar.lean#L266) |
| `Gravity.Flash.Pulse.ScalarShell` | [Statement 2](../../theory/Gpt/GravityAuditPulseAngles.lean#L254) |
| `Gravity.Flash.Pulse.ScalarShell.interior_response` | [Statement 3](../../theory/Gpt/GravityAuditPulseResolution.lean#L20) |
| `Gravity.QEI.Flux.Virial.proper_response` | [Statement 4](../../theory/Gpt/GravityAuditPulseBoost.lean#L483) |
| `Gravity.Flash.Pulse.Velocity.Strong` | [Statement 5](../../theory/Gpt/GravityAuditPulseFive.lean#L212) |
| `Gravity.Flash.Pulse.Budget` | [Statement 6](../../theory/Gpt/GravityAuditPulseThreshold.lean#L226) |
| `Gravity.Flash.Pulse.Vertex.tight_iff` | [Statement 7](../../theory/Gpt/GravityAuditPulseVertex.lean#L289) |
| `Gravity.Flash.Pulse.scalar_area_iff` | [Statement 8](../../theory/Gpt/GravityAuditPulseScalar.lean#L271) |
| `Gravity.Flash.Pulse.scalar_tight_iff` | [Statement 9](../../theory/Gpt/GravityAuditPulseScalar.lean#L294) |
| `Gravity.Flash.Pulse.ScalarShell.separate_cost` | [Statement 10](../../theory/Gpt/GravityAuditPulseScalar.lean#L146) |
| `Gravity.Flash.Pulse.ScalarShell.area_obstruction` | [Statement 11](../../theory/Gpt/GravityAuditPulseScalar.lean#L247) |
| `Gravity.Flash.Pulse.ScalarShell.tight_obstruction` | [Statement 12](../../theory/Gpt/GravityAuditPulseScalar.lean#L255) |
| `Gravity.Flash.Pulse.joint_iff` | [Statement 13](../../theory/Gpt/GravityAuditTraceScale.lean#L330) |
| `Gravity.Flash.Pulse.ScalarShell.choice_patch` | [Statement 14](../../theory/Gpt/GravityAuditPulseScalar.lean#L34) |
| `Gravity.QEI.Flux.Virial.BandChoice` | [Statement 15](../../theory/Gpt/GravityAuditPulseBand.lean#L38) |
| `Gravity.Flash.Pulse.Dark.tube_levels` | [Statement 16](../../theory/Gpt/GravityAuditPulseAngles.lean#L512) |
| `Gravity.QEI.Flux.Virial.Pressure.column_band` | [Statement 17](../../theory/Gpt/GravityAuditPulsePressure.lean#L219) |
| `Gravity.QEI.Flux.Virial.signed_cancellation` | [Statement 18](../../theory/Gpt/GravityAuditTraceGap.lean#L72) |
| `Gravity.QEI.Flux.Virial.Outer.scalar_band` | [Statement 19](../../theory/Gpt/GravityAuditPulseOuter.lean#L388) |
| `Gravity.QEI.Flux.Virial.Outer.single_cut` | [Statement 20](../../theory/Gpt/GravityAuditPulseOuter.lean#L499) |
| `Gravity.Flash.Pulse.Twins.Uniform.exposure` | [Statement 21](../../theory/Gpt/GravityAuditPulseResolution.lean#L356) |
| `Gravity.Flash.Pulse.Observed.exact` | [Statement 22](../../theory/Gpt/GravityAuditPulseResolution.lean#L136) |
| `Gravity.Flash.Pulse.Twins.resolution_iff` | [Statement 23](../../theory/Gpt/GravityAuditPulseResolution.lean#L539) |
| `Gravity.Flash.Pulse.Twins.Uniform.area_iff` | [Statement 24](../../theory/Gpt/GravityAuditPulseResolution.lean#L424) |
| `Gravity.Flash.Pulse.Twins.single_upper` | [Statement 25](../../theory/Gpt/GravityAuditPulseResolution.lean#L479) |
| `Gravity.Flash.Pulse.weighted_time` | [Statement 26](../../theory/Gpt/GravityAuditPulse.lean#L115) |
| `Gravity.Flash.Pulse.time_scan` | [Statement 27](../../theory/Gpt/GravityAuditPulse.lean#L248) |
| `Gravity.Flash.Pulse.weighted_null` | [Statement 28](../../theory/Gpt/GravityAuditPulse.lean#L142) |
| `Gravity.Flash.Pulse.shift_component` | [Statement 29](../../theory/Gpt/GravityAuditPulseTensor.lean#L175) |
| `Gravity.Flash.Pulse.stress_scan` | [Statement 30](../../theory/Gpt/GravityAuditPulseScreen.lean#L189) |
| `Gravity.Flash.Pulse.ray_value` | [Statement 31](../../theory/Gpt/GravityAuditPulseModel.lean#L43) |
| `Gravity.Flash.Pulse.Twins.same_flux` | [Statement 32](../../theory/Gpt/GravityAuditPulseTwins.lean#L392) |
| `Gravity.Flash.Pulse.Front.plane_cancel` | [Statement 33](../../theory/Gpt/GravityAuditPulseFront.lean#L158) |
| `Gravity.Flash.Pulse.Front.stress_bound` | [Statement 34](../../theory/Gpt/GravityAuditPulseFront.lean#L406) |
| `Gravity.Flash.Pulse.Dust.full_test` | [Statement 35](../../theory/Gpt/GravityAuditPulseStrict.lean#L620) |
| `Gravity.Flash.Pulse.Dust.mean_cont` | [Statement 36](../../theory/Gpt/GravityAuditPulseDust.lean#L521) |
| `Gravity.Flash.Pulse.Twins.perturb` | [Statement 37](../../theory/Gpt/GravityAuditPulseTwins.lean#L455) |
| `Gravity.Flash.Pulse.Twins.moment_deriv` | [Statement 38](../../theory/Gpt/GravityAuditPulseMoments.lean#L50) |
| `Gravity.Flash.Pulse.Twins.energy_difference` | [Statement 39](../../theory/Gpt/GravityAuditPulseMoments.lean#L612) |
| `Gravity.Flash.Pulse.Twins.TimeOrder.threshold` | [Statement 40](../../theory/Gpt/GravityAuditPulseMoments.lean#L637) |
| `Gravity.Flash.Pulse.Twins.three_iff` | [Statement 41](../../theory/Gpt/GravityAuditPulseNull.lean#L265) |
| `Gravity.Flash.Pulse.Twins.four_iff` | [Statement 42](../../theory/Gpt/GravityAuditPulseNull.lean#L288) |
| `Gravity.Flash.Pulse.Twins.five_detect` | [Statement 43](../../theory/Gpt/GravityAuditPulseNull.lean#L308) |
| `Gravity.Flash.Pulse.Twins.NullOrder.local_threshold` | [Statement 44](../../theory/Gpt/GravityAuditPulseNull.lean#L375) |
| `Gravity.Flash.Pulse.Twins.flux_difference` | [Statement 45](../../theory/Gpt/GravityAuditPulseProbe.lean#L336) |
| `Gravity.Flash.Pulse.Twins.pulse_curv` | [Statement 46](../../theory/Gpt/GravityAuditPulseNull.lean#L117) |
| `Gravity.Flash.Pulse.Twins.pulse_fourth` | [Statement 47](../../theory/Gpt/GravityAuditPulseNull.lean#L129) |
| `Gravity.Flash.Pulse.Higher.axial_sum` | [Statement 48](../../theory/Gpt/GravityAuditPulseHigher.lean#L99) |
| `Gravity.Flash.Pulse.Higher.ladder_iff` | [Statement 49](../../theory/Gpt/GravityAuditPulseLadder.lean#L312) |
| `Gravity.Flash.Pulse.Higher.budget_order_iff` | [Statement 50](../../theory/Gpt/GravityAuditPulseInfinite.lean#L267) |
| `Gravity.Flash.Pulse.Far.scalar` | [Statement 51](../../theory/Gpt/GravityAuditPulseFar.lean#L122) |
| `Gravity.Flash.Pulse.Higher.sparse_recovery` | [Statement 52](../../theory/Gpt/GravityAuditPulseInfinite.lean#L129) |
| `Gravity.Flash.Pulse.Higher.anchored` | [Statement 53](../../theory/Gpt/GravityAuditPulseInfinite.lean#L170) |
| `Gravity.Flash.Pulse.Higher.order_iff` | [Statement 54](../../theory/Gpt/GravityAuditPulseInfinite.lean#L240) |
| `Gravity.Flash.Pulse.Far.optimum` | [Statement 55](../../theory/Gpt/GravityAuditPulseFar.lean#L258) |
| `Gravity.Flash.Pulse.Far.design` | [Statement 56](../../theory/Gpt/GravityAuditPulseFar.lean#L208) |
| `Gravity.Flash.Pulse.Far.necessary` | [Statement 57](../../theory/Gpt/GravityAuditPulseFar.lean#L225) |
| `Gravity.Flash.Pulse.Velocity.triangle` | [Statement 58](../../theory/Gpt/GravityAuditPulseVelocity.lean#L54) |
| `Gravity.Flash.Pulse.Velocity.Six.unique` | [Statement 59](../../theory/Gpt/GravityAuditPulseVelocity.lean#L246) |
| `Gravity.Flash.Pulse.Velocity.Five.transport` | [Statement 60](../../theory/Gpt/GravityAuditPulseFive.lean#L120) |
| `Gravity.Flash.Pulse.Velocity.Five.unique` | [Statement 61](../../theory/Gpt/GravityAuditPulseFive.lean#L173) |
| `Gravity.Flash.Pulse.Velocity.finite_trace` | [Statement 62](../../theory/Gpt/GravityAuditPulseFive.lean#L265) |
| `Gravity.Flash.Pulse.Mask.kernel` | [Statement 63](../../theory/Gpt/GravityAuditPulseMask.lean#L136) |
| `Gravity.Flash.Pulse.Mask.local_kernel` | [Statement 64](../../theory/Gpt/GravityAuditPulseLocal.lean#L142) |
| `Gravity.Flash.Pulse.Mask.strong_fibre` | [Statement 65](../../theory/Gpt/GravityAuditPulsePreserve.lean#L367) |
| `Gravity.Flash.Pulse.ScalarShell.translated_interval` | [Statement 66](../../theory/Gpt/GravityAuditPulseResolution.lean#L56) |
| `Gravity.Flash.Pulse.Far.Read` | [Statement 67](../../theory/Gpt/GravityAuditPulseFar.lean#L141) |
| `Gravity.Flash.Pulse.Far.Panel` | [Statement 68](../../theory/Gpt/GravityAuditPulseFar.lean#L192) |
| `Gravity.Flash.Pulse.Far.Personal` | [Statement 69](../../theory/Gpt/GravityAuditPulseFar.lean#L196) |
| `Gravity.Flash.Pulse.Far.Between` | [Statement 70](../../theory/Gpt/GravityAuditPulseFar.lean#L188) |
| `Gravity.Flash.Pulse.Far.Escapes` | [Statement 71](../../theory/Gpt/GravityAuditPulseFar.lean#L18) |
| `Gravity.Flash.Pulse.Far.origin` | [Statement 72](../../theory/Gpt/GravityAuditPulseFar.lean#L21) |
| `Gravity.Flash.Pulse.Higher.sharp_ladder` | [Statement 73](../../theory/Gpt/GravityAuditPulseLadder.lean#L333) |
| `Gravity.Flash.Pulse.Twins.resolved_pair` | [Statement 74](../../theory/Gpt/GravityAuditPulseResolution.lean#L521) |
| `Gravity.Flash.Pulse.Twins.SameFlux.genuine` | [Statement 75](../../theory/Gpt/GravityAuditPulseResolution.lean#L196) |
| `Gravity.Flash.Pulse.Twins.PositivePair.separation` | [Statement 76](../../theory/Gpt/GravityAuditPulseTwins.lean#L447) |
| `Gravity.Flash.Pulse.ScalarShell.single_vertex` | [Statement 77](../../theory/Gpt/GravityAuditPulseResolution.lean#L123) |
| `Gravity.Flash.Pulse.ScalarShell.integrable` | [Statement 78](../../theory/Gpt/GravityAuditPulseScalar.lean#L153) |
| `Gravity.Flash.Pulse.Front.wave_bound` | [Statement 79](../../theory/Gpt/GravityAuditPulseFront.lean#L386) |
| `Gravity.Flash.Pulse.Twins.Uniform.no_tight` | [Statement 80](../../theory/Gpt/GravityAuditPulseResolution.lean#L149) |
| `Gravity.QEI.Flux.Virial.negative_charge` | [Statement 81](../../theory/Gpt/GravityAuditTraceGap.lean#L242) |
| `Gravity.QEI.Flux.Virial.tight_shell_peaks` | [Statement 82](../../theory/Gpt/GravityAuditTraceTail.lean#L245) |
| `Gravity.Flash.Pulse.Velocity.six_unique` | [Statement 83](../../theory/Gpt/GravityAuditPulseVelocity.lean#L305) |
| `Gravity.Flash.Pulse.Velocity.five_unique` | [Statement 84](../../theory/Gpt/GravityAuditPulseFive.lean#L197) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
