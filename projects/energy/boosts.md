# What can timelike sampling tell us about one light ray?

**Two sharp square-root thresholds for null averages of conserved tensors**

A fast timelike observer can follow a light ray for a long affine interval in a short proper time. There are two errors in using this observation. Short proper times make the sampling inequality expensive. Even a small transverse difference in stress can accumulate over the long affine interval.

We determine the transverse regularity needed to balance these errors. For an absolutely integrable null trace, it suffices to beat a square root along a sequence of transverse scales. For a lower bound at **every sufficiently large dilation** of every smooth window, without assuming integrability, it is necessary and sufficient to beat the square root at all small scales. These descriptions refer to nonnegative, nondecreasing bounds. The distinction persists for continuous subadditive moduli of continuity.

The necessity statements hold for smooth, conserved tensors on Minkowski spacetime. All coordinate components can be uniformly continuous and smaller than any prescribed positive bound. The tensors obey two numerical sampling inequalities on every inertial line, one for every constant null direction and one for the observer's own energy density. We make no assumption that these tensors arise from states of a quantum field.

## 1. Two versions of transverse control

Take a continuous real profile $T(u,v)$ on $\mathbb R^2$ and a fixed $K>0$. Write

$$
P(g)=\int_{\mathbb R}|g''|^2,\qquad
I_{b,\delta}(T,g)=\int_{\mathbb R}T(u,b+\delta u)g(u)^2\,du.
$$

All tests are real and smooth with compact support. The global timelike inequality is

$$
I_{b,\delta}(T,g)\ \ge\ -\frac{K}{\delta} P(g)
\qquad (b\in\mathbb R,\ \delta>0,\ g\in C_c^\infty).
\tag{1}
$$

For the **local** inequality it suffices that there be an $s>0$ such that (1) holds at $b=0$ whenever

$$
\delta,R>0,\quad\delta R\le s,\quad\delta R^2\le s,\quad
\operatorname{supp}g\subset[-R,R].
\tag{2}
$$

In the coordinates of Section 2, the maximal displacement in $v$ is $\delta R$ and the squared proper half-length is $2\delta R^2$. Lengths are expressed in a fixed unit. Two positive bounds can be replaced by their minimum.

Let $w$ be a real function on positive radii. We say $T$ is controlled by $w$ if for some $r>0$,

$$
0<t\le r,\quad |v|\le t
\quad\Longrightarrow\quad
|T(u,v)-T(u,0)|\le w(t)\quad\text{for every }u.
\tag{3}
$$

In particular the radius is uniform along the entire ray. We use two conditions, written out to allow nonmonotone bounds.

$$
\begin{aligned}
\text{(A)}\quad
&\forall c,\kappa>0\ \ \exists\,0<t\le\kappa
  \quad w(t)\le c\sqrt t,\\
\text{(B)}\quad
&\forall c,\kappa>0\ \ \exists d>0\ \ \forall\,0<t\le d\
   \exists z\in[t,\kappa]\quad w(z)\le c\sqrt t.
\end{aligned}
$$

For nonnegative $w$, (A) means $\liminf_{t\downarrow0}w(t)/\sqrt t=0$. If $w$ is also nondecreasing, (B) means $w(t)=o(\sqrt t)$. The extra choice of $z$ in (B) reflects that an estimate on a larger interval also controls a smaller one. See `Gravity.QEI.Thin` and `Gravity.QEI.Refined`.

For $R>0$ put

$$
H_T(R)=\int_{-R}^R T(u,0)\,du,\qquad
C_T(R,f)=\int_{\mathbb R} T(u,0)f(u/R)^2\,du.
$$

We call $T$ regular when it is smooth and uniformly continuous, every $T(\cdot,v)$ belongs to $L^1$, and both

$$
\sup_{u,v}(1+|u|)|T(u,v)|,\qquad
\sup_v\int_{\mathbb R}|T(u,v)|\,du
$$

are finite. Uniform convergence of the integrals as the cutoff grows is a separate issue.

**Theorem 1 (scalar thresholds).** Fix $K>0$ and $w$. Quantify throughout over continuous $T$ satisfying (2) and (3).

* Condition (A) is equivalent to the universal assertion $\limsup_{R\to\infty} H_T(R)\ge0$. It is also equivalent to the universal assertion that if $T(\cdot,0)\in L^1$ then $\int_{\mathbb R}T(u,0)\,du\ge0$. This last equivalence still holds if the quantifier is restricted to regular profiles satisfying the global inequality (1).
* Condition (B) is equivalent to the universal assertion
  $$
  \liminf_{R\to\infty} C_T(R,f)\ge0
  \quad\text{for every } f\in C_c^\infty((-1,1)).
  \tag{4}
  $$
  The lower bound means that for each fixed $f$ and $\varepsilon>0$, all sufficiently large $R$ give at least $-\varepsilon$. No integrability of the full trace is required.

Under (A), each fixed $f$ still admits arbitrarily large $R$ with $C_T(R,f)\ge-\varepsilon$. If $H_T$ has a finite limit, even a conditionally convergent one, that limit is nonnegative. When $T(\cdot,0)$ is absolutely integrable, dominated convergence gives $C_T(R,f)\to f(0)^2\int T(u,0)\,du$. Thus integrability matters in separating the two questions.

See `Gravity.QEI.classification`, `Gravity.QEI.Thin.often`, `Gravity.QEI.Recurrent.limit` and `Gravity.QEI.Blocks.scalar_scales`.

## 2. All inertial observers and all null directions

In four-dimensional Minkowski spacetime choose

$$
u=(t_{\rm phys}+z)/2,\qquad v=t_{\rm phys}-z,\qquad
\eta=-2\,du\,dv+dx^2+dy^2.
$$

For a smooth symmetric covariant tensor $S$, write $F(u,v)=S_{uu}(u,v,0,0)$. The ray in question is $(u,0,0,0)$ with affine tangent $\partial_u$. Require $\partial^i S_{ij}=0$. For every $p\in\mathbb R^4$, every unit future timelike vector $U$, every constant null vector $X$ and every real $g\in C_c^\infty(\mathbb R)$ we impose both inequalities below.

$$
\begin{aligned}
\int S_{p+\tau U}(X,X)\, g(\tau)^2\,d\tau
   &\ge -\frac{\eta(X,U)^2}{12\pi^2}P(g),\\
\int S_{p+\tau U}(U,U)\, g(\tau)^2\,d\tau
   &\ge -\frac{1}{16\pi^2}P(g).
\end{aligned}
\tag{5}
$$

These coefficients come from the massless minimally coupled scalar field in four-dimensional flat spacetime. Here (5) is a pair of numerical hypotheses. The paths in both integrals are timelike. [Fewster and Roman, equations (III.10) and (III.11)](https://arxiv.org/pdf/gr-qc/0209036v2#page=12)

Fix $\varepsilon>0$ **before** choosing $S$. Require every component to be uniformly continuous on $\mathbb R^4$ and bounded in absolute value by $\varepsilon$. Strengthen (3) by imposing it on $S_{uu}$ for all fixed $x,y$, with the same $r,w$ for every $u,x,y$. Consider the two additional restrictions separately.

* **Trace free.** $\eta^{ij}S_{ij}=0$.
* **Decay in the affine coordinate.** For some $A>0$, $(1+|u|)|S_{ij}(u,v,x,y)|\le A$ everywhere for all $i,j$.

**Theorem 2 (conserved tensors).** In **each** of these two classes, the following equivalences hold for every $w$.

1. Condition (A) holds if and only if every such tensor with regular $F$ has $\int F(u,0)\,du\ge0$.
2. Condition (B) holds if and only if every such tensor satisfies (4) with $F$ in place of $T$, with no regularity requirement beyond the class hypotheses.

If (A) fails, the two counterexamples may share exactly the same regular $F$. For that $F$ the integral on the central ray is strictly negative and the integral on every other line $(u,v,0,0)$, $v\ne0$, is strictly positive. If (B) fails, the two counterexamples may again share a profile, with one fixed $f$ and one sequence $R_i\to\infty$ on which both readings stay below a common negative constant. The trace-free and decaying tensors are distinct.

See `Gravity.QEI.Tube.anec_criterion`, `Gravity.QEI.Tube.weighted_criterion`, `Gravity.QEI.Tube.bounded_pair` and `Gravity.QEI.Tube.weighted_pair`.

**Reduction to a scalar test.** Set $K_0=(96\pi^2)^{-1}$. In the first line of (5) take $X=\partial_u$, $p=(0,b,0,0)$ and $U=(s,\delta s,0,0)$ with $s=(2\delta)^{-1/2}$. Replacing $g(\tau)$ by $g(s\tau)$ gives (1) for $F$ with $K=K_0$. Thus the positive implications need only this restricted family of tests.

In the opposite direction let $T$ satisfy (1) with $K_0$, and suppose for every causal vector $Z$ that

$$
S_p(Z,Z)\ge (Z^u)^2 T(p^u,p^v).
\tag{6}
$$

Write $s=U^u>0$, $t=U^v$, so $2st=1+|U_\perp|^2$. Along the observer, $\delta=t/s$ and $b=p^v-\delta p^u$. Substitute $u=p^u+s\tau$ and use the test $u\mapsto g((u-p^u)/s)$ in (1). Its penalty is $s^{-3}P(g)$, giving

$$
\int T(p^u+s\tau,p^v+t\tau)\,g(\tau)^2\,d\tau
\ge -\frac{K_0}{s^3 t} P(g).
$$

For null $X$,

$$
-2sX^u\eta(X,U)=(X^u)^2+|sX_\perp-X^u U_\perp|^2.
$$

Hence $(X^u)^2\le4s^2\eta(X,U)^2$ and $4K_0/(st)\le1/(12\pi^2)$. For $Z=U$, $K_0/(st)\le 1/(16\pi^2)$. This proves both inequalities in (5), even when the observer has transverse motion. See `Gravity.QEI.Flat.FixedTests.timelike` and `Gravity.QEI.Tube.Causal.inertial`.

## 3. Where the square root enters

Take $f$ smooth and zero for $|x|\ge1$, set $g(u)=f(u/R)$, $b=0$ and $t=\delta R$. By (2), (3) and $P(g)=R^{-3}P(f)$,

$$
C_T(R,f)\ge
-\frac{K P(f)}{tR^2} - R w(t)\int f^2 .
\tag{7}
$$

The same estimate holds with $w(z)$ in the last term whenever $t\le z\le r$. Choose $R\sqrt t=M$. The first cost becomes $KP(f)/M^2$, and the second is at most $Mc\int f^2$ when the available bound is $c\sqrt t$. Choose $M$ large, then $c$ small. The two local restrictions become $t\le s$ and $M\sqrt t\le s$.

Under (A), arbitrarily small choices of $t$ now give arbitrarily large good $R$. Under (B), start with **any** sufficiently large $R$, put $t=(M/R)^2$ and use (B) with $\kappa=r$ to find the required $z$. This proves (4). See `Gravity.QEI.local_estimate` and `Gravity.QEI.Refined.weak`.

For the ordinary integrals use an even smooth $\chi$ with $0\le\chi\le1$, equal to one for $|u|\le1/2$, zero for $|u|\ge1$ and nonincreasing on $[0,\infty)$. Write $p=\chi^2$. The weight $-d(p(t/R))$ is a probability measure on $[R/2,R]$. Integration by parts gives $C_T(R,\chi)$ as its average of $H_T(t)$, hence as $H_T(r')$ for some $R/2\le r'\le R$. This proves the upper-limit assertion of Theorem 1. The endpoint support of $\chi$ is permitted in (2). For a test with closed support strictly inside $(-1,1)$, one can use $\chi(2\,\cdot)$ instead. See `Gravity.QEI.center_cut`.

## 4. A smooth profile at the critical exponent

We need a **single** profile satisfying (1) for every slope, offset and sampler. Keep $\chi,p$ from Section 3 and put

$$
\begin{aligned}
\rho(u)&=\frac1{16(1+u^2)},\qquad
\ell(u,v)=(v^2+\rho(u)^4)^{1/4},\\
H(u,v)&=\frac{\ell(u,v)-\rho(u)}{1+(1+u^2)\ell(u,v)^2},\\
T_a(u,v)&=a\big(H(u,v)-10^{-6}p(u)p(v)\big).
\end{aligned}
\tag{8}
$$

The quantity under the fourth root is positive at every finite point. Thus (8) is smooth, even on $v=0$. Also

$$
H(u,0)=0,\qquad
0\le H(u,v)\le \frac{\sqrt{|v|}}{1+(1+u^2)|v|}.
\tag{9}
$$

It follows that $(1+|u|)|T_a|\le2a$ and $\int |T_a(u,v)|\,du\le a(\pi+2)$ for $a>0$. Uniform continuity follows from the estimate $|H(u,v)-H(u',v')|\le4|u-u'|+\sqrt{|v-v'|}$ and the bounded derivative of $p$. For $0<|v|\le1/2$ one has

$$
\frac a{2000}\sqrt{|v|}
\le |T_a(|v|^{-1/2},v)-T_a(|v|^{-1/2},0)|
\le \sup_u |T_a(u,v)-T_a(u,0)|
\le a\sqrt{|v|}.
$$

The loss of uniform derivative control occurs at large $|u|$. Smoothness at any fixed point is compatible with this loss.

### 4.1. Controlling all tilted tests

Fix $b,\delta,g$, write $\delta=r^3$ with $r>0$, and set $I=I_{b,\delta}(H,g)$ and $E=I+P(g)/\delta$. Consider any $x$ with $|x|,|b+\delta x|\le1$, and put $h=\max(r,\sqrt{|b+\delta x|})$.

Starting from $x$, move in the direction in which $|b+\delta u|$ increases. Use the two intervals at distances $[1,2]/h$ and $[3,4]/h$ in this direction. On both,

$$
h^2\le |b+\delta u|\le 5h^2,\qquad
\rho(u)\le h/2,\qquad
H(u,b+\delta u)\ge \frac{h}{1000(1+h^2)}.
$$

Indeed $|b+\delta u|=|b+\delta x|+r^3|u-x|$, and either the first or the second term is at least $h^2$. The bound for $\rho$ follows from $|x|\le1$ and $|u-x|\ge1/h$. The last estimate uses $|u|\le1+4/h$ in the denominator of (8).

Choose points $y,z$ minimizing $g^2$ on the respective intervals. Each value is at most $1000(1+h^2)I$. An estimate from just one point would leave an uncontrolled slope, since $P$ does not see affine terms. Use

$$
|g(y)-g(x)-(y-x)g'(x)|^2\le |y-x|^3 P(g)
$$

and its analogue at $z$. Eliminating $g'(x)$ and using $|y-z|\ge1/h$ gives

$$
g(x)^2\le64(g(y)^2+g(z)^2)+8192h^{-3}P(g)
\le150000(2+r^2)E .
$$

The portion of the line where $p(u)p(b+\delta u)$ is nonzero has length at most $2\min(1,r^{-3})$. Consequently

$$
\int p(u)p(b+\delta u)g(u)^2\,du\le900000 E .
$$

Inserting this into (8) proves (1) for all $0<a\le K$. The constants leave positive slack. See `Gravity.QEI.points`, `Gravity.QEI.budget` and `Gravity.QEI.witness_timelike`.

### 4.2. One negative integral within the family of $v$-translates at $x=y=0$

If (A) fails, there are $c,\kappa>0$ with $w(t)>c\sqrt t$ for every $0<t\le\kappa$. Taking $a\le\min(c,K)$ gives (3) on a possibly smaller radius. The central trace in (8) is a nonzero negative compact pulse, so all ordinary integrals with $R\ge1$ equal the same negative number.

For every fixed $v\ne0$, $\int T_a(u,v)\,du>0$. In fact it is at least $a/4000$ when $0<|v|\le1$. One sees the source of this bound by integrating the positive term on $[|v|^{-1/2},2|v|^{-1/2}]$ and bounding the negative mass by $2a/10^6$. For $|v|>1$ the negative term vanishes. The positive mass moves out along the line as $v\to0$. The uniform bound on the absolute integrals in (9) gives no uniform tail estimate. This proves necessity in the first part of Theorem 1. See `Gravity.QEI.critical`.

## 5. Missing a sequence of dilations

For the second part we need counterexamples even when (A) holds. Let $B\ge2$ and set

$$
\begin{aligned}
n_B(u)&=p((2u-3B)/B),&
h_B(u)&=p((u-6B)/(4B)),\\
d_B(v)&=p(v B^2/2),&
Q_B(u,v)&=B^{-1}\big(h_B(u)-10^{-6}n_B(u)d_B(v)\big).
\end{aligned}
$$

This profile is supported in $u\in I_B=[B,10B]$. Its negative term is confined to $[B,2B]$ and its positive term has a plateau on $[4B,8B]$.

Write $J_B=\int h_B g^2$ and $P_B=\int_{I_B}|g''|^2$. Choose minima of $g^2$ on $[4B,5B]$ and $[7B,8B]$. Each is at most $J_B/B$. The two-point estimate of Section 4, using only the integral of $|g''|^2$ on $I_B$, gives for $x\in[B,2B]$

$$
g(x)^2\le 128\,J_B/B+65536\,B^3 P_B .
$$

The negative part intersects a tilted line in length at most $B$, and also at most $4/(B^2\delta)$. Apply the first length bound to the first summand and the second bound to the second summand. This gives

$$
\int n_B(u)d_B(b+\delta u)g(u)^2\,du
   \le128J_B+262144\,B P_B/\delta .
$$

In particular $I_{b,\delta}(Q_B,g)\ge-P_B/\delta$. With $B_{i+1}>10 B_i$ the intervals $I_{B_i}$ are disjoint, so $\sum_i P_{B_i}\le P(g)$. Hence

$$
T=a\sum_{i\ge0}Q_{B_i}
\tag{10}
$$

obeys (1) whenever $0<a\le K$. Each compact test meets only finitely many terms. The sum is smooth, converges uniformly and satisfies $(1+|u|)|T|\le 11a$. The localization of $P_B$ is essential for summing the estimates. See `Gravity.QEI.Blocks.local_interp`, `Gravity.QEI.Blocks.block_budget` and `Gravity.QEI.Blocks.Growth.timelike`.

If (B) fails, some $c,\kappa>0$ admit arbitrarily small $t>0$ with $w(z)>c\sqrt t$ throughout $[t,\kappa]$. Choose these radii successively as $t_i=B_i^{-2}$ with the separation above. Within each block the transverse change is zero for $|v|\le B_i^{-2}$, and at most $a/B_i$ in all cases. Taking $a\le c$ proves (3).

Use one fixed test

$$
f(x)=\chi(8x-3),\qquad \operatorname{supp}f\subset[1/4,1/2].
$$

At $R_i=4B_i$ its square is $n_{B_i}(u)$ and it misses the positive plateau entirely. The negative term is constant on an interval of length $B_i/2$, so $C_T(R_i,f)\le-a/2000000$. This proves necessity for (4). The test vanishes near the origin. A condition prescribing $f(0)=1$ would require a separate necessity argument.

### 5.1. A continuous modulus separating the criteria

Take $B_0=11$, $B_{i+1}=B_i^2$ and

$$
w_*(t)=\sup_i\min\{1/B_i,B_i|t|\}.
$$

It is even, continuous, subadditive and nondecreasing on the positive half-line. Each term is bounded by $\sqrt{|t|}$. At $t=B_i^{-2}$ equality holds, while at $t=B_i^{-3}$ every term is bounded by $B_i^{-2}$. The ratios therefore have lower limit zero and upper limit one. If $a$ is also small compared with the reciprocal Lipschitz constant of $p$, (10) satisfies $|T(u,v)-T(u,v')|\le w_*(v-v')$ for every pair $v,v'$. Indeed only one block can contribute at a fixed $u$, and its difference has both a uniform bound and a Lipschitz bound.

This separation persists after the tensor construction below. For each of the two tensors the ordinary symmetric integrals have nonnegative upper limit, every fixed window has arbitrarily late readings at least $-\varepsilon$ for each $\varepsilon>0$, and the displayed $f$ has a subsequence bounded strictly below zero. See `Gravity.QEI.Blocks.modulus_exact` and `Gravity.QEI.Tube.separated_pair`.

## 6. Completing the profiles to bounded conserved tensors

We give a variable-width construction which preserves every inequality in (5) and keeps all entries small in the prescribed chart.

Start with a profile $T$ satisfying (1) with $K_0$. Supply a smooth profile $F$, a smooth $q(u)>0$ and $C>0$ with

$$
F(u,v)\ge T(u,v)+q(u),\qquad
(1+|u|)\max(|F(u,v)|,q(u))\le C .
\tag{11}
$$

Require $F(u,v)=F(u,2)$ for $|v|>1$. We will give both choices of these data below. The $v$-derivatives vanish outside a fixed compact interval in $v$. Taking maxima there and a smooth positive minorant gives a smooth $0<L(u)\le1$ with

$$
L|F_v|\le q,\qquad L^2|F_{vv}|\le q .
$$

Write $B(u)=C/\sqrt{1+u^2}$, $z=x/L(u)$ and $R(z)=-1/(2(1+z^2))$. Then $R'=z/(1+z^2)^2$ and $R''=(1-3z^2)/(1+z^2)^3$. All three functions have absolute value at most one. Define

$$
A=B+(F-B)R''(z),\quad
V=LF_vR'(z),\quad J=2q+L^2F_{vv}R(z).
$$

For $\xi\in\{0,1\}$ put $d=3C\xi$ and use the coordinate order $(u,v,x,y)$ to set

$$
S_\xi=
\begin{pmatrix}
 A&d&V&0\\
 d&0&0&0\\
 V&0&d+J&0\\
 0&0&0&\xi(3C-J)
\end{pmatrix}.
\tag{12}
$$

Since $R''(0)=1$, the axial profile of both tensors is $F$. For every fixed $u,x,y$ the $v$-differences of $A$ are no larger in absolute value than those of $F$. Conservation follows from $\partial_v A=\partial_x V$ and $\partial_v V=\partial_x J$. The only row differentiated in $u$ is the constant $v$ row. In particular no derivative of $L(u)$ enters the divergence. At $\xi=1$ the transverse pressures sum to $2d$ and the trace vanishes.

Now $B\ge F$ and $R''\le1$ imply $A\ge F$. Also $|V|\le q$ and $q\le J\le3q\le3C$. For a causal vector $Z$ we have $2Z^uZ^v\ge0$, whence

$$
S_\xi(Z,Z)-(Z^u)^2T
\ \ge\ q\big(|Z^u|-|Z^x|\big)^2\ \ge\ 0 .
$$

This proves (6). Let $P_d$ have entries $d$ in positions $uv,vu,xx,yy$ and zero elsewhere. Direct bounds give

$$
(1+|u|)\,|(S_\xi-P_d)_{ij}|\le11C,\qquad |(S_\xi)_{ij}|\le14C.
$$

Uniform continuity deserves attention because $L$ may approach zero. The terms depending only on $u$ have limits at both ends. In the remaining terms one may clamp $v$ to $[-2,2]$ and omit $y$. They are continuous and bounded by a constant times $((1+|u|)(1+x^2))^{-1}$, using $L\le1$ and the rational kernels above. They tend uniformly to zero outside large compact subsets of this reduced domain, hence are uniformly continuous there. Composing with the clamping map preserves this property.

See `Gravity.QEI.Tube.width_exists`, `Gravity.QEI.Tube.shell_conserved`, `Gravity.QEI.Tube.shell_lower`, `Gravity.QEI.Tube.Input.uniform` and `Gravity.QEI.Tube.realize`.

### 6.1. Data for the dilated windows

In (10) take $B_0\ge2$ and $a\le\min(c,K_0,\varepsilon/168)$. Set

$$
q(u)=\frac{a}{10^8(1+u^2)},\qquad F=T+q,\qquad C=12a .
$$

This satisfies (11) and the restriction at $|v|>1$. The extra positive integral is at most $\pi a/10^8$, leaving $C_F(R_i,f)\le-a/4000000$. The choice of $a$ makes $14C\le\varepsilon$. The added term cancels in every transverse difference. For $w_*$ we can further decrease $a$ as in Section 5.1. This proves the second part of Theorem 2.

### 6.2. Data for ordinary integrals and a matching screen

The remaining completion can be chosen to give a geometric result at the same time. Fix an integer $n\ge1$ and $\alpha>0$. A continuous real symmetric matrix field $D$ describes the equation $Y''+D Y=0$ on $\mathbb R$. A conjugate pair means a nonzero solution vanishes at two distinct phases. Require the scalar equality

$$
\operatorname{tr}D(u)=\alpha F(u,0).
\tag{13}
$$

**Theorem 3 (matching the null trace).** In either class of Theorem 2, condition (A) is equivalent to the following universal assertion. For every tensor with regular $F$, a smooth symmetric screen $D$ with no conjugate pair and satisfying (13) must vanish identically. At the scalar level the same criterion holds for continuous symmetric $D$ with continuous $F$ subject only to (2) and (3), without integrability.

For smooth symmetric $D$, the plane-wave realization theorem identifies absence of a conjugate pair with the availability of a complete Brinkmann model, free of conjugate pairs on all geodesics, having $D$ as the screen curvature along a complete null ray. The two problems share just one scalar function of the affine parameter, as specified by (13). The tensor is tested in flat four-dimensional spacetime. The plane wave has dimension $n+2$, which agrees with four when $n=2$. See `Gravity.QEI.Beam.scalar_focusing`, `Gravity.QEI.Tube.focusing_criterion` and `Gravity.Plane.observed_iff`.

For sufficiency, disconjugacy gives a global symmetric $B$ solving $B'=-B^2-D$. With $\theta=\operatorname{tr}B$ and $Q=\operatorname{tr}(B^2)$ we have $\theta'=-Q-\alpha F(u,0)$ and $\theta^2\le n Q$. Integrating by parts against $\chi(u/R)^2$ gives, for each fixed $a_0>0$ and $R\ge2a_0$,

$$
\alpha C_F(R,\chi)+\frac12\int_{-a_0}^{a_0}Q
\le \frac{2n}{R}\int |\chi'|^2.
$$

The arbitrarily late good readings from (A) already imply $Q=0$, hence $B=0$ and $D=0$. See `Gravity.QEI.Beam.often_rigid`.

For necessity when (A) fails take (8) with

$$
0<a\le\min(c,K_0,1/\alpha,\varepsilon/84),
$$

where $c$ is the lower-bound constant in Section 4.2. For the scalar version also take $a\le K$. Write $\lambda=\alpha a/10^8$, $e=2\lambda/n$ and set

$$
\theta(u)=\frac{\lambda u}{1+16u^2},\qquad
H_e(u)=\frac{(16-e/2)u^2-1}{(1+16u^2)^2},
\qquad D=\frac{\lambda H_e}{n}I_n .
$$

Then $-(\theta'+\theta^2/n)=\lambda H_e$, so $B=(\theta/n)I_n$ is a global Riccati solution. In particular $D$ is disconjugate and $D(0)\ne0$. Now put

$$
q(u)=\frac a{10^8}\big(100p(u)+H_e(u)\big),\qquad F_0=T_a+q .
$$

On $|u|\le1/2$ we have $p=1$ and $H_e\ge-1$, while for $|u|>1/2$ we have $H_e>0$. Thus $0<q(u)\le a/(1+u^2)$. The pulse at $v=0$ cancels exactly, giving $\alpha F_0(u,0)=\lambda H_e(u)$. Integration of the Riccati identity yields $\alpha\int F_0(u,0)\,du=-\int\theta^2/n<0$. Every translated integral at $v\ne0$ is positive by Section 4.2.

Finally use

$$
F(u,v)=p(v)F_0(u,v)+(1-p(v))\frac{3a}{1+u^2}.
$$

For $|v|>1/2$, (9) and the bound on $q$ give $F_0\le 3a/(1+u^2)$. Thus $F\ge F_0$, the signs of the integrals persist, and (13) and the transverse bound near zero are unchanged. The resulting regular profile meets (11) with $T=T_a$, $C=6a$. The completion (12) proves the first part of Theorem 2 and the converse in Theorem 3. See `Gravity.QEI.Beam.adjusted_match`, `Gravity.QEI.Tube.kept_regular` and `Gravity.QEI.Tube.bounded_pair`.

## 7. Scope and prior results

Fewster and Roman distinguish two sampling questions for the quantum scalar field. A fixed null contraction can be bounded when integrated along a timelike worldline. Their construction for sampling directly along a null geodesic shows why the latter experiment requires separate treatment. Our assumptions are the two inertial numerical bounds (5). [Fewster and Roman, Sections II–III](https://arxiv.org/pdf/gr-qc/0209036v2#page=12)

The direct motivation for (4) is the argument of Fewster, Olum and Pfenning. They work with a quantum field under geometric and state assumptions, including a flat neighbourhood of fixed positive width with suitable causal relations. Their Theorem II.1 rules out uniform convergence to negative integrals on a family of neighbouring null lines. Our regular example has strictly positive integrals on the neighbouring lines. [Fewster, Olum and Pfenning, Sections II A–C](https://arxiv.org/pdf/gr-qc/0609007v3#page=4), [Theorem II.1](https://arxiv.org/pdf/gr-qc/0609007v3#page=6)

In the cited arXiv version, Theorem III.1 uses precisely the dilation quantifier of (4). Equation (20) bounds the distance between corresponding null and timelike points. Equation (21) uses a stress difference bounded by a constant times the same distance scale. Ordinary uniform continuity alone supplies a modulus with no such linear rate. Bounded directional derivatives, also discussed there, do yield a linear estimate for the corresponding comparison. Our comparison in (3) holds $u$ fixed. The difference in the two rates is the reason for keeping the full transverse bound in (7). This observation concerns that step of the argument in the linked version. It does not settle the theorem for quantum states. [Fewster, Olum and Pfenning, arXiv v3, equations (19)–(23) and following discussion](https://arxiv.org/pdf/gr-qc/0609007v3#page=9)

The optical estimate uses a familiar integration by parts. Weighted Riccati arguments and index forms have both been used to obtain focusing from averaged bounds. Zhang and Zhou give the two-ended smooth cutoff identity and dissipation estimate directly. The extra issue here is matching a nonzero disconjugate screen while retaining the strictly positive margin in (11). [Fewster and Galloway, Section 3](https://arxiv.org/pdf/1012.6038v3#page=6), [Fewster and Kontou, Sections 2–3](https://arxiv.org/pdf/1907.13604v1#page=9), [Zhang and Zhou, Appendix B, equation (B4)](https://arxiv.org/pdf/2608.29556v4#page=15)

The smallness of the examples is in the chosen coordinates. The trace-free example approaches a constant background, and the example decaying to zero has no trace constraint. We impose neither finite total energy nor transverse integrability. We have constructed no two-point function or Hadamard state. The scalar match (13) is insufficient to identify a stress tensor with the source of the curved metric, and the inequalities have not been transported to all geodesics of that metric.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.QEI.classification` | [Statement 1](../../theory/Gpt/GrailQTheorem.lean#L94) |
| `Gravity.QEI.Blocks.scalar_scales` | [Statement 2](../../theory/Gpt/GrailQWindows.lean#L137) |
| `Gravity.QEI.Tube.anec_criterion` | [Statement 3](../../theory/Gpt/GrailQCriteria.lean#L25) |
| `Gravity.QEI.Tube.weighted_criterion` | [Statement 4](../../theory/Gpt/GrailQFinal.lean#L20) |
| `Gravity.QEI.Tube.focusing_criterion` | [Statement 5](../../theory/Gpt/GrailQCriteria.lean#L54) |
| `Gravity.QEI.Beam.scalar_focusing` | [Statement 6](../../theory/Gpt/GrailQFocusing.lean#L63) |
| `Gravity.QEI.Tube.separated_pair` | [Statement 7](../../theory/Gpt/GrailQWeighted.lean#L74) |
| `Gravity.QEI.Thin` | [Statement 8](../../theory/Gpt/GrailQLocal.lean#L35) |
| `Gravity.QEI.Refined` | [Statement 9](../../theory/Gpt/GrailQBoost.lean#L82) |
| `Gravity.QEI.Thin.often` | [Statement 10](../../theory/Gpt/GrailQBoost.lean#L116) |
| `Gravity.QEI.Recurrent.limit` | [Statement 11](../../theory/Gpt/GrailQCuts.lean#L131) |
| `Gravity.QEI.Tube.bounded_pair` | [Statement 12](../../theory/Gpt/GrailQPair.lean#L38) |
| `Gravity.QEI.Tube.weighted_pair` | [Statement 13](../../theory/Gpt/GrailQWeighted.lean#L47) |
| `Gravity.QEI.Flat.FixedTests.timelike` | [Statement 14](../../theory/Gpt/GrailQAxis.lean#L85) |
| `Gravity.QEI.Tube.Causal.inertial` | [Statement 15](../../theory/Gpt/GrailQCausal.lean#L41) |
| `Gravity.QEI.local_estimate` | [Statement 16](../../theory/Gpt/GrailQLocal.lean#L80) |
| `Gravity.QEI.Refined.weak` | [Statement 17](../../theory/Gpt/GrailQBoost.lean#L131) |
| `Gravity.QEI.center_cut` | [Statement 18](../../theory/Gpt/GrailQCuts.lean#L85) |
| `Gravity.QEI.points` | [Statement 19](../../theory/Gpt/GrailQScale.lean#L74) |
| `Gravity.QEI.budget` | [Statement 20](../../theory/Gpt/GrailQBudget.lean#L119) |
| `Gravity.QEI.witness_timelike` | [Statement 21](../../theory/Gpt/GrailQCounter.lean#L41) |
| `Gravity.QEI.critical` | [Statement 22](../../theory/Gpt/GrailQTheorem.lean#L56) |
| `Gravity.QEI.Blocks.local_interp` | [Statement 23](../../theory/Gpt/GrailQExpense.lean#L87) |
| `Gravity.QEI.Blocks.block_budget` | [Statement 24](../../theory/Gpt/GrailQSeries.lean#L94) |
| `Gravity.QEI.Blocks.Growth.timelike` | [Statement 25](../../theory/Gpt/GrailQProbe.lean#L45) |
| `Gravity.QEI.Blocks.modulus_exact` | [Statement 26](../../theory/Gpt/GrailQModulus.lean#L174) |
| `Gravity.QEI.Tube.width_exists` | [Statement 27](../../theory/Gpt/GrailQWidth.lean#L57) |
| `Gravity.QEI.Tube.shell_conserved` | [Statement 28](../../theory/Gpt/GrailQBalance.lean#L48) |
| `Gravity.QEI.Tube.shell_lower` | [Statement 29](../../theory/Gpt/GrailQBounds.lean#L67) |
| `Gravity.QEI.Tube.Input.uniform` | [Statement 30](../../theory/Gpt/GrailQUniform.lean#L86) |
| `Gravity.QEI.Tube.realize` | [Statement 31](../../theory/Gpt/GrailQRealize.lean#L50) |
| `Gravity.Plane.observed_iff` | [Statement 32](../../theory/Gpt/GravityObservation.lean#L21) |
| `Gravity.QEI.Beam.often_rigid` | [Statement 33](../../theory/Gpt/GrailQOptics.lean#L108) |
| `Gravity.QEI.Beam.adjusted_match` | [Statement 34](../../theory/Gpt/GrailQAdjust.lean#L105) |
| `Gravity.QEI.Tube.kept_regular` | [Statement 35](../../theory/Gpt/GrailQKept.lean#L76) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
