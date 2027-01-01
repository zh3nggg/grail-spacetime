# How much shear can a short window hide?

**Exact averages and joint readings for a point source in a vacuum plane wave**

Observe a light beam on a segment of length $21/10$. Suppose its mean squared shear stays within one per cent of a reference value on every interval of length at least one inside the segment. On an interval of length one tenth, the mean can be **twenty-one per cent** above or below the reference. Both extremes occur for smooth four-dimensional vacuum metrics. The short interval can be chosen in advance.

It is harder to prescribe several readings for a single beam. Pairwise inequalities determine exactly which lists of cumulative readings can be approximated arbitrarily closely. On the boundary of this region a derivative constraint enters. When every long interval is tested, the extra information needed is a choice between two slopes at each marked point. A chain of equalities can carry incompatible slope requirements over arbitrarily many points. In fact every odd number from three onwards occurs as the size of a minimal inconsistent list. At a fixed span the largest such conflict depends on the parity of the rounded number of minimum window lengths.

We first describe the optical model and the precise interval of possible short readings. We then derive the finite-data tests, including the distinction between approximation, stable realisation and exact realisation.

## 1. The optical experiment

Use the whole four-dimensional Brinkmann chart with $x\in\mathbb R^2$,

$$
 g_D=-2\,du\,dw+dx^\top dx-x^\top D(u)x\,du^2 .
$$

The real symmetric profile $D$ is smooth, trace-free and compactly supported in $u$. This is a vacuum sandwich wave. Compact support here concerns the range of the null coordinate. The vacuum Einstein equation holds everywhere, and geodesics with arbitrary initial position and velocity extend over the whole real axis.

The central ray $\gamma(u)=(u,0,0)$ is affinely parametrised. In its parallel transverse frame the tidal matrix is $D$ and the Jacobi equation is $Y''=-DY$. Take a vertex $o<-R$ and a two-dimensional pencil of transverse Jacobi fields with matrix

$$
 Y(o)=0,\qquad Y'(o)=I,\qquad Y(u)\ \text{invertible for } o<u\le R .
$$

The initial derivative is the covariant one in this frame. On the observation interval $[-R,R]$ put $B=Y'Y^{-1}$. The Wronskian gives symmetry, and $B'+B^2+D=0$. We require absence of a conjugate pair along this ray in the observation interval. No condition on conjugate points at arbitrarily late times is imposed. All readings in one experiment use this one pencil and one vertex.

Fix a reference intensity $\alpha>0$. The dimensionless observable is

$$
 f(u)=\frac{1}{\alpha}
 \left(\operatorname{tr}(B(u)^2)-\frac12\operatorname{tr}(B(u))^2\right).
\tag{1}
$$

The numerator is the squared norm of the trace-free part of $B$. We require $f>0$ throughout the closed observation interval. In the formal construction the screen fields are lifted to Jacobi fields with all four coordinate components. The smooth representative of $B$ outside the interval merely extends its measured values. In particular no regular optical matrix is required at the vertex. See `Gravity.Windows.Source.cone_jacobi`, `Gravity.Windows.Source.point` and `Gravity.Windows.Source.sandwich`.

Fix a least measured length $L>0$, tolerance $0\le\eta\le1$ and a set of lengths $\mathcal S$ with $L\in\mathcal S\subseteq[L,\infty)$. Write

$$
 m=1-\eta,\qquad p=1+\eta .
$$

The observations are the inequalities

$$
 mh\le \int_x^{x+h}f(u)\,du\le ph
 \quad\text{for every }h\in\mathcal S,\quad -R\le x,\quad x+h\le R .
\tag{2}
$$

All translates that fit are tested. The geometric realisation results below assume

$$
 p\alpha R^2<2 .
\tag{3}
$$

This is a sufficient smallness condition for constructing the entire pencil from a scalar density. We do not claim an optimal range of reference intensities. Different admissible data lists may use different profiles and vertices.

## 2. A short interval at a prescribed position

**Theorem 1 (exact range).** Let $0<t<L$, assume $L+t\in\mathcal S$ and (3), and prescribe $[x,x+t]\subseteq[-R,R]$. Suppose there is room for length $L$ on at least one side,

$$
 -R\le x-L\quad\text{or}\quad x+t+L\le R .
$$

The short integral $z=\int_x^{x+t}f$ is realised by a beam as in Section 1 exactly when

$$
 \boxed{0<z<pL,\qquad mt-2\eta L\le z\le pt+2\eta L.}
\tag{4}
$$

Each admissible $z$ can be attained while satisfying (2) for **every** $h\ge L$. The position condition is automatic for all such intervals if $2R\ge2L+t$. See `Gravity.Windows.Widths.sandwich_iff`, `Gravity.Windows.Widths.realize_all` and `Gravity.Windows.Widths.exact_range`.

The two strict inequalities in (4) matter. Positivity on the short interval gives the first. The remainder of a containing length-$L$ interval has positive integral too, which gives the second. For the other inequalities, subtract the integral on the adjoining length-$L$ interval from the integral on their union. The extreme differences are $m(L+t)-pL$ and $p(L+t)-mL$. This proves necessity using only two lengths.

**Example.** Take $\alpha=L=1$, $R=21/20$, $\eta=1/100$ and $t=1/10$. For every fixed position the entire range of the short **mean** is $[79/100,121/100]$, including both endpoints. Each value may have its own beam. See `Gravity.Windows.Widths.example_range`.

More generally, under $2R\ge2L+t$, the least uniform bound on the absolute error of the short mean is

$$
 \sup\left|\frac zt-1\right|
 =\frac{\min\{\eta(t+2L),\ \max\{t,pL-t\}\}}{t}.
\tag{5}
$$

For $2t\le L$ and $3\eta\le1$ this becomes $\eta(1+2L/t)$. For example, vanishing long-window error alone need not control a shrinking window if $L/t$ grows. The supremum formula is also proved for a broader point-source class with weaker smoothness and nonnegative shear power. See `Gravity.Windows.Widths.point_amplification` and `Gravity.Windows.Widths.point_rate`.

### Prescribing the mass without changing the long bounds

Translate the target to $[0,t]$. A smooth unit step of width $d$ rises monotonically from zero to one inside $[0,d]$ and is constant on both exterior rays. Its derivative can have supremum as close to $1/d$ from above as desired. For instance, average a smooth step of width $d-b$ over a moving interval of length $b<d$. The derivative is a difference of step values divided by $b$.

Choose steps $A,B_0$ of widths $t,L-t$ respectively and form

$$
 H(s)=A(s)-B_0(s+L-t)-B_0(s-t).
$$

On $s\le0$, $H(s)=-B_0(s+L-t)$. On $[0,t]$ it is $A(s)-1$. On $s\ge t$ it is $-B_0(s-t)$. The two descending parts are copies separated by $L$. Consequently

$$
 H(t)-H(0)=1,\qquad -1\le H(s+h)-H(s)\le0
 \quad(h\ge L).
\tag{6}
$$

Indeed $H$ takes values in $[-1,0]$, and any long step that spans the rise starts and ends on the descending parts in the order dictated by monotonicity of $B_0$.

* For $mt\le z\le pt$, take $f=z/t$.
* For $z>pt$, put $P=z-pt$ and $f=p+PH'$. Then $P\le2\eta L$. Equation (6) preserves both long bounds. The strict condition $P<p(L-t)$ allows the descending slopes to be chosen so that $f>0$.
* For $z<mt$, put $P=mt-z$ and $f=m-PH'$. Now $P\le2\eta L$ and $P<mt$. Choose the rising slope so that $f>0$. Again (6) preserves the bounds.

Thus one obtains an everywhere positive smooth density on the full real line, passing all translates of all long tests and attaining the selected $z$. See `Gravity.Windows.step_exists`, `Gravity.Windows.Step.long`, `Gravity.Windows.Step.short` and `Gravity.Windows.Widths.attain`. It remains to produce the geometry.

## 3. From an arbitrary positive density to one vertex

**Realisation lemma.** Let $R,\alpha>0$ and let $f$ be smooth and strictly positive on $\mathbb R$. If

$$
 R\alpha\int_{-R}^{R} f(u)\,du<4 ,
\tag{7}
$$

there is a smooth vacuum model as in Section 1 giving precisely $f$ on $[-R,R]$. See `Gravity.Windows.smooth_realize`. All long-window constructions used here satisfy (7), since $L\le2R$, the interval of length $2R$ has mass at most $2pR$, and (3) holds. This reasoning uses all long lengths for the constructed density even if the given experiment measures just a few.

Start with $v=\sqrt{\alpha f/2}$ on the observation interval. Choose $c<-R$ close enough to $-R$, turn $v$ on smoothly just after $c$ and off after $R$, keeping it smooth and compactly supported. The extension, also denoted by $v$, can be chosen with $v=0$ on $(-\infty,c]$, $v>0$ on $(c,R]$ and

$$
 (R-c)\int_c^R v^2<4 .
$$

Solve
$$
 y''=-v^2y,\qquad y(c)=y(R)=1 .
$$

The Lyapunov inequality rules out a nontrivial solution vanishing at two points of $[c,R]$. In brief, between two zeros a solution attaining absolute maximum $M>0$ has, after choosing its sign, slopes on opposite sides differing by at least $4M$ divided by the distance between the zeros. Integration of the equation bounds the same difference by $M\int v^2$. Thus the initial slope can be chosen uniquely to obtain the prescribed terminal value. The solution stays positive, and concavity gives $y\ge1$ throughout $[c,R]$. Strict concavity in the interior implies $y'(c)>0$. Extending back through the region where $v=0$ gives a straight line crossing zero at a single $o<c$. See `Gravity.Windows.gate`, `Gravity.Windows.Lyapunov.nonzero`, `Gravity.Windows.Lyapunov.shooting` and the vertex construction in `Gravity.Windows.sandwich_source`.

Let $J=\operatorname{diag}(1,-1)$. The two diagonal entries of the point-source matrix are

$$
 Y_\pm(s)=\frac{y(s)}{y'(o)}
           \exp\left(\pm\int_o^s v(r)\,dr\right).
$$

They vanish at $o$ with unit initial derivative and are positive on $(o,R]$. On the observation interval write $b=y'/y$. Then

$$
 B=bI+vJ,\quad b'=-b^2-v^2,\quad
 D=-(v'+2bv)J .
\tag{8}
$$

The identities $Y''=-DY$, $B'+B^2+D=0$ and $\operatorname{tr}D=0$ follow by differentiation. To define the coefficients globally, replace the denominator in $b$ by a smooth positive function of $y$ agreeing with $y$ for $y\ge1$. On the part up to $R$ this change can only affect the formula for $D$ where $v$ is already zero. The resulting profile is smooth with compact support. Its vacuum equation, inverse metric, Lorentz signature and geodesic extension are checked in the coordinate construction. On the measured interval (1) is $2v^2/\alpha=f$. This completes the proof of Theorem 1. See `Gravity.Windows.power_beam`, `Gravity.Windows.Source.point_initial`, `Gravity.Windows.Source.point_current` and `Gravity.Windows.Widths.long_smooth`.

## 4. What linear combinations of windows certify

The next step is a scalar problem on $\mathbb R$. It explains both the asymmetric bounds in (4) and the difference between closure and exact realisation.

Let $\mathcal T$ be any collection of pairs $(h,c)$, with $h\le c$ for each pair and at least one pair with $h>0$. A primitive $F$ must be nondecreasing and obey

$$
 F(x+h)-F(x)\le c\qquad (x\in\mathbb R,\ (h,c)\in\mathcal T).
$$

Negative steps encode lower bounds. The identity function is feasible. A finite list of steps has displacement $a=\sum h_i$ and cost $b=\sum c_i$. Include the empty list. Define

$$
 E(t)=\inf\{b:\text{some list has displacement }a\ge t\}.
$$

The positive step makes the set nonempty, and $b\ge a$ bounds it below. Every feasible primitive satisfies $F(x+t)-F(x)\le E(t)$ by telescoping and monotonicity. Conversely $E$ is nondecreasing, $E(0)=0$, and appending a step shows $E(x+h)\le E(x)+c$. Thus $E$ itself attains the largest possible increment from zero among arbitrary nondecreasing primitives. See `Gravity.Windows.envelope_fits` and `Gravity.Windows.sharp_mono`.

**Theorem 2 (continuous densities).** For primitives whose derivative is a continuous nonnegative density, the supremum of the increment of length $t$ is the **left limit**

$$
 E(t-)=\sup_{s<t}E(s).
$$

Equivalently, a bound $c$ holds for that increment precisely when, for every $\varepsilon>0$, there is a finite list with displacement $a>t-\varepsilon$ and cost $b<c+\varepsilon$. See `Gravity.Windows.sharp_continuous` and `Gravity.Windows.certificate`.

Continuity of the primitive gives the upper bound. For the other direction fix $s<t$ and average $E$ twice over backwards intervals of length $d=(t-s)/2$. The first average is continuous, the second has continuous nonnegative derivative, and both preserve every translation inequality. At $t$ the result is at least $E(s)$, and at zero it is at most $E(0)=0$.

For all lengths $h\ge L$ take the two steps $(h,ph)$ and $(-h,-mh)$. The sharp directed bound $D(t)=E(t-)$ is

$$
 D(t)=
 \begin{cases}
 pt & t\ge L,\\
 \min\{pL,pt+2\eta L\} & 0<t<L,\\
 \min\{0,mt+2\eta L\} & -L<t\le0,\\
 mt & t\le-L .
 \end{cases}
\tag{9}
$$

Here $D(t)$ denotes an increment bound, distinct from the matrix profile of Section 1. To compute it, write $P,N$ for the sums of positive lengths and of absolute negative lengths. Each is zero or at least $L$. Net displacement is $P-N$ and net cost is $pP-mN$. For positive $t<L$, a single step costs at least $pL$, while use of both signs costs at least $pt+(p-m)L$. Both are attainable. For a negative displacement $-L<t<0$ the empty list competes with a mixed list of cost $mt+(p-m)L$. For larger absolute lengths the direct step gives the appropriate bound. Taking left limits gives (9). See `Gravity.Windows.Widths.fare_iff`. The **two** lengths $L,L+t$ alone already give the same sharp bounds on the selected positive $t<L$ and its reverse, as in `Gravity.Windows.Widths.two_windows`.

## 5. Several readings on a common beam

Prescribe a nonempty finite list of marked positions $X_i\in[-R,R]$ and real values $Y_i$. They refer to a primitive of the measured density, so the common requirement is

$$
 Y_i-Y_j=\int_{X_j}^{X_i}f(u)\,du\qquad\text{for all }i,j .
\tag{10}
$$

Adding the same constant to every $Y_i$ has no effect. Every list under consideration must be realised by one beam, with a single vertex for all indices.

For this section assume (3), $L\le2R$, and the following measurement schedule.

* Test length $L$.
* For every spacing $t=X_i-X_j\ge L$, test length $t$.
* For every spacing $0<t=X_i-X_j<L$, test length $L+t$ and require $X_j-L\ge-R$ or $X_i+L\le R$.

As before, test every translate contained in the observation interval. Additional lengths at least $L$ may be included. There are only finitely many mandatory lengths. The room condition is automatic when $3L\le2R$.

**Theorem 3 (closure and interior).** With positions fixed, the following are exact tests.

| Question about the prescribed $Y_i$ | Criterion |
|---|---|
| For every $\varepsilon>0$, can one beam fit all values simultaneously to within $\varepsilon$? | $Y_i-Y_j\le D(X_i-X_j)$ for all ordered pairs. |
| Is there an $\varepsilon>0$ such that every independent perturbation by at most $\varepsilon$ per value is exactly realisable? | $Y_i-Y_j<D(X_i-X_j)$ whenever $i\ne j$. |

A new beam may be chosen for each perturbation. These are closure and interior in the full coordinate space of readings. Repeated positions are allowed. The strict test automatically excludes two indices at the same position. Both conclusions remain true if all lengths at least $L$ are tested. See `Gravity.Windows.Widths.limit_iff` and `Gravity.Windows.Widths.stable_iff`.

**Proof.** Necessity follows from (2) at the measured spacings, and (4) for short spacings. In the interior problem the readings at distinct indices can be moved independently, forcing strict inequalities.

For sufficiency we work on the entire real line with all long lengths. Let $E$ be the envelope before taking its left limit. For $0<r<1$ put

$$
 A_r(t)=(1-r)E(t)+rt,\qquad
 H(x)=\inf_j\{Y_j+A_r(x-X_j)\}.
\tag{11}
$$

Each term satisfies all translation tests and increases by at least $r$ times any positive increment. Taking the infimum preserves both properties. For strict pairwise inequalities, finiteness allows $r,d>0$ sufficiently small that

$$
 Y_i-Y_j\le A_r(X_i-X_j-d)\qquad(i\ne j).
$$

Indeed each strict comparison has slack already at some displacement strictly below the indicated spacing, by the left-limit formula. For $0\le t\le d$ the term with index $i$ now wins at $X_i-t$. Hence $H(X_i-t)=Y_i+A_r(-t)$. Convolution from the left with a nonnegative smooth kernel supported in $[0,d]$ of integral one preserves every translation bound and the lower slope. All marked values acquire the same additive constant. The derivative is everywhere positive and smooth, with exactly the required differences. The argument applies to all sufficiently small independent perturbations since there are finitely many strict comparisons.

For the non-strict test, choose $r,d$ so that $Y_i-Y_j-\varepsilon\le A_r(X_i-X_j-d)$ for **all** pairs, including $i=j$. Equation (11) then places the entire small left interval at $X_i$ between $Y_i-\varepsilon$ and $Y_i$. Smoothing yields a single list within the prescribed error, even if the region has empty interior. The scalar statements hold for general step families by `Gravity.Windows.Marks.robust_iff` and `Gravity.Windows.Marks.closure_iff`. The constructions are `Gravity.Windows.Marks.Margin.realize` and `Gravity.Windows.Marks.Relaxed.approximate`. The realisation lemma of Section 3 transfers them to a common vacuum beam via `Gravity.Windows.Widths.Records.of_smooth`.

## 6. Exact realisation at the boundary

We now ask for equality in (10), without perturbation. Assume that **all** lengths at least $L$ are tested, $3L\le2R$, (3) holds and all marks are interior, $-R<X_i<R$.

**Theorem 4 (two possible slope labels).** The readings are exactly realisable if and only if one can assign to every mark a label

$$
 V_i\in\{m,p\},\qquad V_i>0,
$$

satisfying the following rules. At coincident positions both $Y_i$ and $V_i$ must agree. For $t=X_i-X_j>0$ put $z=Y_i-Y_j$. Require $z>0$ in every row.

| Spacing | Bounds | Consequence of equality |
|---|---|---|
| $0<t<L$ | $z<pL$ and $mt-2\eta L\le z\le pt+2\eta L$ | Equality at the linear lower bound forces $V_i=V_j=m$. Equality at the linear upper bound forces $V_i=V_j=p$. |
| $t=L$ | $mt\le z\le pt$ | Equality at either bound forces $V_i=V_j$. |
| $t>L$ | $mt\le z\le pt$ | Equality at the lower bound forces $V_i=V_j=m$. Equality at the upper bound forces $V_i=V_j=p$. |

The difference between $t=L$ and $t>L$ is essential. Exactly at $L$ an active upper bound can transmit an equality of labels without forcing either one to be $p$. At $\eta=0$ the two values coincide. At $\eta=1$ the value $m=0$ is unavailable. The labels can be checked by putting equalities into connected components and looking for incompatible prescriptions in a component. The Lean criterion is the existence of a Boolean choice at each mark. See `Gravity.Windows.Widths.exact_iff`.

### Necessity

Write $F'=f$. Move the two endpoints by $ah$ and $bh$. The derivative at $h=0$ of $F(X_i+ah)-F(X_j+bh)$ is $af(X_i)-bf(X_j)$. If a linear inequality is saturated and remains valid for small displacements of both signs, the derivatives of the two sides agree.

For $t>L$ each endpoint can be moved independently. For $t<L$ the neighbouring intervals still satisfy the room condition, so (4) applies and again the motions are independent. At $t=L$ the always available two-sided motion is common translation. It forces equality of the endpoint values. Clip the values of $f$ at the marks into $[m,p]$, then send every clipped value other than $m$ to $p$. This preserves the forced equalities, keeps positive labels and proves necessity. See `Gravity.Windows.Widths.touch`, `Gravity.Windows.Widths.contacts`, `Gravity.Windows.Widths.force` and `Gravity.Windows.Widths.Tangent.painted`.

### Sufficiency

Give each mark a short affine segment of its assigned slope, prescribing $Y_i+V_i s$ at $X_i+s$ for $|s|\le d$. We need enough slack to keep a positive lower slope after extension and smoothing. For $0<r<1$ put $m_r=\max(m,r)$. Use the following directed bound,

$$
 D_r(t)=
 \begin{cases}
 pt & t\ge L,\\
 \min\{pL-r(L-t),\,pt+(p-m_r)L\} & 0<t<L,\\
 \min\{rt,\,m_rt+(p-m_r)L\} & -L<t\le0,\\
 m_rt & t\le-L .
 \end{cases}
\tag{12}
$$

It vanishes at zero, passes all long tests and increases by at least $r$ times the displacement. One way to obtain it is to subtract $rt$ from the primitive, use (9) with long rates $m_r-r,p-r$ after normalising their midpoint, and then add $rt$ back. See `Gravity.Windows.Widths.toll_charge`.

For sufficiently small common $r,d>0$ every pair of points on the prescribed affine segments satisfies the bound (12). This can be checked in four cases.

* Strict inequalities have slack under small movements. At a short spacing the strict $0<z<pL$ leaves room for the tightened bounds involving $r$.
* On an active linear face at $t\ne L$, both slopes agree with that face, so the perturbed difference moves along it. At a lower contact requiring $m$, positivity of the label allows $r<m$.
* At $t=L$ with equal slopes $V$, the shifted difference is $z+V\Delta$ at displacement $L+\Delta$. For $\Delta\ge0$, $m\le V\le p$ preserves the long bounds. For $\Delta<0$, the upper cap in (12) is $pL+r\Delta$, and $V\ge r$ gives the required inequality. The other short bounds have slack near $L$ when $\eta>0$. For $\eta=0$ the only slope is one.
* At a coincident pair the two affine prescriptions are identical.

Finiteness gives a common choice. See `Gravity.Windows.Widths.float_short`, `Gravity.Windows.Widths.float_at_length` and `Gravity.Windows.Widths.float_long`. Extend by the infimum of all translates of $D_r$ anchored at the prescribed segments. Each anchor attains its own value, since all other offers there are at least as large. The function therefore agrees with each small affine segment. A smooth nonnegative convolution of sufficiently small support, recentered by the first moment of its kernel, preserves every marked value even when their slopes differ. It also preserves the translation bounds and the positive lower slope. See `Gravity.Windows.Marks.Charge.affine` and `Gravity.Windows.Marks.Kernel.affine_interpolate`. Applying Section 3 finishes the common-beam construction, `Gravity.Windows.Widths.Tangent.records`.

## 7. Minimal conflicts of unbounded size

Here is a three-point test of the boundary rule. Set $L=1$, $\eta=1/10$, $R=2$, $\alpha=1/4$. The marks are

$$
 (0,0),\qquad (2/5,16/25),\qquad (4/5,4/5).
$$

Each pair can be realised by a smooth vacuum model on the specified interval. The first spacing $2/5$ carries mass $16/25$, exactly the upper linear bound. The second spacing $2/5$ carries mass $4/25$, exactly the lower linear bound. The middle point would need both $11/10$ and $9/10$ as its slope. Thus no common beam realises the list. See `Gravity.Windows.Widths.Triple.pairwise_incomplete`.

**Theorem 5 (no uniform finite test size).** For every even $N\ge2$ there is an inconsistent list of $N+1$ marks such that deleting any one mark restores exact realisability. The examples have $L=1$, $\eta=1/10$, $R=N+3$, $\alpha=R^{-2}$. The observation span therefore grows with the list. For fixed $R/L$ a finite bound follows directly from Theorem 4, as shown below. Section 7.1 determines the exact answer.

**Corollary (fixed span).** Under the hypotheses of Theorem 4 every inconsistent list contains an inconsistent sublist of size at most $\lceil 2R/L\rceil+2$.

First check each pair. A conflicting duplicate, failed inequality or prescription of a forbidden slope gives a witness of size at most two. Merge identical duplicates. Connect marks at distance exactly $L$ when equality in the table requires equal labels. All other active constraints prescribe a specific label at their endpoints. If every connected component has at most one prescribed value, assigning it throughout the component and choosing any available label for each free component solves the problem. Otherwise connect two conflicting prescriptions by a simple path, possibly a single vertex. Its positions lie in one translate of $L\mathbb Z$ inside $(-R,R)$, hence there are at most $\lceil 2R/L\rceil$ vertices. Add the other endpoint of each prescribing pair. These marks retain both prescriptions and the entire equality path, proving inconsistency. The formal proof groups all marks in the same lattice translate. It selects the lower slope at a mark if one additional position can force that choice on the group. A second additional position rules out conflicting requirements. See `Gravity.Windows.Widths.bounded_iff` and `Gravity.Windows.Widths.obstruction_bound`.

Take

$$
 \begin{aligned}
 X_0&=0,\quad X_i=i+1\quad(1\le i<N),\quad X_N=N+2,\\
 Y_i&=X_i+\delta_i/10,\qquad
 \delta_0=\delta_N=0,\qquad
 \delta_i=1+(i\bmod 2)\quad(1\le i<N).
 \end{aligned}
$$

The first and last spacings have length two. The intervening spacings have length one. Successive slopes alternate between the two extremes, starting high and ending low. Every nonadjacent comparison is strict. The first edge forces the high label, the last forces the low label, and each unit edge carries equality of labels across it. This rules out the full list.

Remove index $k$. Give all surviving indices to its left the high label and all those to its right the low label. The remaining edges satisfy Theorem 4, including every pair crossing the gap. A single smooth vacuum beam therefore realises the reduced list. In fact any nonempty finite resampling of the list, including repetitions, is realisable exactly when it omits an index. See `Gravity.Windows.Widths.Chain.remote`, `Gravity.Windows.Widths.Chain.possible_iff` and `Gravity.Windows.Widths.Chain.minimal`.

In the language of finite consistency tests this family has no uniform finite Helly number. Every one of these inconsistent lists is in the closure from Theorem 3. No short spacing is needed to produce the obstruction.

**Theorem 6 (least witness size).** Let $A=2R/L>4$ and $D=\lceil A\rceil$. Fix any $0<\eta<1$ and $\alpha>0$ with $(1+\eta)\alpha R^2<2$. Let $H$ be the least integer such that every inconsistent finite nonempty list of interior marks contains an inconsistent nonempty sublist of size at most $H$. Then
$$
 D-3\le H\le D+2.
$$
This is uniform in the tolerance and reference intensity in the indicated ranges. See `Gravity.Windows.Widths.least_witness_size`.

For the lower bound take any even $N\ge2$ with $N+2<A$. Starting from the chain above, use
$$
 \widetilde X_i=L(X_i-(N+2)/2),\qquad
 \widetilde Y_i=L(X_i+\eta\delta_i).
$$
All positions are interior. For any positive gap $t=X_i-X_j$ we have $t\ge1$. The two long-window inequalities reduce to $-t\le\delta_i-\delta_j\le t$ after cancellation of the strictly positive factor $L\eta$. The equality tests are unchanged, since the critical spacing is exactly $t=1$ and both slope choices are positive. Thus the same obstruction and the same assignments after deleting a mark work at every such tolerance. The Lean proof also covers resampling with duplicate marks. See `Gravity.Windows.Widths.Chain.Scaled.possible_iff` and `Gravity.Windows.Widths.Chain.Scaled.minimal`.

Choose $N=2\lfloor(D-3)/2\rfloor$. Then $N+2\le D-1<A$ and $N+1\ge D-3$. The resulting list is inconsistent but every smaller sublist is realisable. Together with the finite upper bound this proves the claim. See `Gravity.Windows.Widths.Chain.Scaled.lower`.

### 7.1. The sharp test size

**Theorem 7 (exact witness size).** Use every interval of length at least $L$ in $[-R,R]$, with $L>0$. Assume $A=2R/L\ge3$, $0\le\eta\le1$, $\alpha>0$ and $(1+\eta)\alpha R^2<2$. The marks lie in the open interval and repeated positions are allowed. With $D=\lceil A\rceil$, the least uniform witness size is
$$
 H =
 \begin{cases}
 2 & \eta=0\text{ or }\eta=1,\\
 D+2 & 0<\eta<1,\quad D\text{ odd},\\
 D+1 & 0<\eta<1,\quad D\text{ even}.
 \end{cases}
$$

In particular, at positive tolerance strictly below one, $H$ is the largest odd integer at most $D+2$. A test with budget $j$ works for all finite lists exactly when $j\ge H$. Each sublist may use its own vacuum beam. All readings in any one realisation must come from the same beam with the same vertex. See `Gravity.Windows.Widths.exact_witness_size` and `Gravity.Windows.Widths.witness_size_iff`.

For example, at $A=3$ and $A=4$ one needs five marks when $0<\eta<1$. An arbitrarily small increase past four raises the worst case to seven. This statement concerns exact readings. No minimum separation between distinct positions is assumed.

**Endpoint tolerances.** At $\eta=0$ the two allowed labels coincide. At $\eta=1$ the lower label is zero and strict positivity excludes it. In either case all feasible pairs use a single common slope, so the pairwise tests assemble by Theorem 4. A single mark is always possible. Two different readings at the same position give a two-mark obstruction. See `Gravity.Windows.Widths.endpoint_witness_size`.

**Why parity matters.** For $0<\eta<1$ put $X/L=x$ and $Y/L=x+\eta h$, allowing additive constants in both coordinates. Write $d>0$ for an ordered gap in $x$ and $b$ for the matching increment in $h$. The two slopes are $1+s\eta$ with $s=\pm1$. Theorem 4 gives the following rules.

| Gap | Numerical constraints | Contact rule |
|---|---|---|
| $d>1$ | $\lvert b\rvert\le d$ | $b=sd$ forces $s$ at both ends. |
| $d=1$ | $\lvert b\rvert\le1$ | $\lvert b\rvert=1$ requires equal signs. |
| $0<d<1$ | $\lvert b\rvert\le d+2$ and $0<d+\eta b<1+\eta$ | $b=s(d+2)$ forces $s$ at both ends. |

Remove duplicate copies of identical marks. Equal positions with different readings or a failed numerical test yield a conflict on two marks. Otherwise connect the unit gaps that require equal signs. A consistent choice exists unless some component receives opposite prescriptions. Choose a shortest path between opposite prescriptions, including a path of length zero if both occur at one mark. A simple path of unit steps on a line is monotone. After translation its positions are $0,\ldots,k$. Keep these $k+1$ marks and at most two other marks that force the endpoint signs. The result remains inconsistent.

As $k<A$, this proves $H\le D+2$. For even $D$ it suffices to rule out $k=D-1$, which would be odd and at least three. In that case $A\le k+1$. The consecutive height increments $\sigma_i=h_i-h_{i-1}$ are signs. Two equal consecutive signs $s$ would force $s$ across their combined gap of two. One end of this new forcing pair would be closer to an opposite prescription, contradicting minimality. Thus the increments alternate. Set $h_0=0$, so $h_2=0$.

Let $s$ be the sign prescribed at zero by a second mark at $z$. We claim $\sigma_1=s$.

* If $z=-d<0$, the available span forces $d<1$. Then $h_z=-s(d+2)$. The comparison with position one either exceeds the long-gap bound or saturates it with sign $s$, moving the prescription one step inward. Both are impossible.
* If $0<z<1$, then $h_z=s(z+2)$, contradicting the bound $2-z$ in the comparison with position two.
* A gap of one cannot prescribe a sign. For $z>1$ we have $h_z=sz$. If $\sigma_1=-s$, the increment from one to $z$ is $s(z+1)$. For $z\ge2$ this exceeds the long-gap bound in magnitude. For $1<z<2$ it forces $s$ at one by the short-gap rule, again contradicting minimality.

Apply the same argument to $(k-x,h_k-h)$. Reversing both coordinates preserves the ordered increments, including the strict mass tests. The sign prescribed at the right is therefore $\sigma_k$. The two endpoint signs differ, whereas alternation over an odd number of steps makes $\sigma_1=\sigma_k$. This proves the improved upper bound. See `Gravity.Windows.Widths.Parity.odd_impossible` and `Gravity.Windows.Widths.parity_witness_size`.

**Attainment.** Take $k=2\lfloor(D-1)/2\rfloor$, the largest even integer strictly below $A$. In particular $k\ge2$. Use the main chain $x_i=i$, $h_i=i\bmod 2$ for $0\le i\le k$. Insert two further marks at
$$
 z=1+\varepsilon,\qquad w=k-1-\varepsilon,\qquad
 h_z=h_w=1+\varepsilon,\qquad
 0<\varepsilon<\min\left\{\tfrac14,\frac{1-\eta}{1+\eta}\right\}.
$$
The formal construction takes $\varepsilon=(1-\eta)/8$. Centre the positions by $X=L(x-k/2)$ and take $Y=L(x+\eta h)$. All positions are distinct and interior.

Adjacent integers carry equality of signs. All other integer comparisons are strict. The pair $0,z$ forces the positive sign, and $w,k$ forces the negative sign. Each added mark has two other nearby integer comparisons. At distance $\varepsilon$ the absolute height difference is $\varepsilon$ and both masses are strictly admissible. At distance $1-\varepsilon$ it is $1+\varepsilon<3-\varepsilon$. The smaller mass is positive by the choice of $\varepsilon$, while the larger is
$$
 1-\varepsilon+\eta(1+\varepsilon)=1+\eta-(1-\eta)\varepsilon<1+\eta .
$$
All remaining integer comparisons with an added mark have distance at least $2-\varepsilon>1+\varepsilon$. The added marks themselves have equal heights, so their comparison is strict even when $k=2$ and $w<z$.

Both prescribed signs propagate along the entire chain. Deleting either added mark or either endpoint removes one prescription. Deleting an internal integer disconnects the two prescriptions. Hence every proper nonempty sublist is realisable. The full conflict has $k+3$ marks, which is $D+2$ for odd $D$ and $D+1$ for even $D$. This proves sharpness. See `Gravity.Windows.Widths.ParityLower.minimal` and `Gravity.Windows.Widths.ParityLower.lower`. As $\eta$ tends to one, the admissible range for $\varepsilon$ shrinks to zero.

## 8. Scope and prior results

For a related notion of finiteness see [Fefferman and Shvartsman, Theorem 1.1](https://arxiv.org/pdf/1708.00811#page=3). Their local hypotheses on compact convex values yield a Lipschitz selection with a dimension-dependent seminorm bound. The present test keeps every numerical bound unchanged, including equality cases, and asks for a realising smooth vacuum beam.

The motivating observation is the appearance of **moving averages of squared shear** in the vacuum approximation of an Einstein–Vlasov background. The cited result concerns a sequence with wavelength parameter $h$, windows of length $h^{1-\delta}$ for sufficiently small fixed $\delta>0$, and regularity and margin hypotheses on the ray family and displacement maps. Its limiting observable includes the background Ricci contraction. Here (2) is an explicit hypothesis at all allowed translations, with a constant reference intensity. The examples do not furnish a high-frequency approximation of a specified background, and the window estimates supply no new convergence scale for that approximation theorem. [OpenAI, *Vacuum gravitational collapse III*, Focusing by vacuum waves](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-III-Vacuum-waves-and-the-focusing-of-light-December-30-2026/build/main.tex#L153-L185)

Several tools have established precedents.

* Cropp and Visser give the linearly polarised Rosen envelope equation. With polarisation derivative $2v$ and envelope $y$ it gives the scalar equation in Section 3. [Equations (14)–(19)](https://arxiv.org/pdf/1004.2734#page=4)
* The scalar two-zero obstruction uses the classical Lyapunov constant four. [Niculescu, Corollary 1, attributed to Wintner](https://www.aos.ro/wp-content/anale/MVol3Nr1Art.12.pdf#page=3)
* Altisen and Moy study the tightest equivalent upper and lower arrival constraints for cumulative curves. Section 4 isolates the left-limit formula for continuous densities with arbitrary signed steps. [Theorems 8–10](https://matthieu-moy.fr/publications/causality-springer.pdf#page=26)
* The infimum extension is related to semi-Lipschitz extension in a quasi-metric. A signed cost can be shifted by subtracting the identity increment. [Mustăţa, Theorem 2 and equation (9)](https://ictp.acad.ro/jnaat/journal/article/download/2001-vol30-no1-art8/Mustata-pdf#page=3)
* Deville and Mudarra treat smooth approximation inside an open set while preserving boundary data and controlling a Lipschitz constant. The interpolation here requires smoothness **at** each marked point while keeping all of the long-interval inequalities, including equalities. [Theorem 1.2](https://carlosmu.folk.ntnu.no/ApproxLipBoundary.pdf#page=2)

The results combine the exact open and closed endpoints of the short-window range, a common-vertex vacuum realisation and the equality conditions for joint readings. We make no priority claim for the individual optical, extension or smoothing techniques. The full boundary criterion uses interior marks and every long length. With the smaller length schedule of Section 5 the conclusions established here are closure and interior.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.Windows.Widths.exact_iff` | [Statement 1](../../theory/Gpt/RootMarkCriterion.lean#L78) |
| `Gravity.Windows.Source.cone_jacobi` | [Statement 2](../../theory/Gpt/RootWindowCone.lean#L58) |
| `Gravity.Windows.Source.point` | [Statement 3](../../theory/Gpt/RootWindowObservatory.lean#L25) |
| `Gravity.Windows.Source.sandwich` | [Statement 4](../../theory/Gpt/RootWindowSandwich.lean#L55) |
| `Gravity.Windows.Widths.sandwich_iff` | [Statement 5](../../theory/Gpt/RootWindowRange.lean#L49) |
| `Gravity.Windows.Widths.realize_all` | [Statement 6](../../theory/Gpt/RootWindowRange.lean#L31) |
| `Gravity.Windows.Widths.exact_range` | [Statement 7](../../theory/Gpt/RootWindowRange.lean#L62) |
| `Gravity.Windows.Widths.example_range` | [Statement 8](../../theory/Gpt/RootWindowExample.lean#L19) |
| `Gravity.Windows.Widths.point_amplification` | [Statement 9](../../theory/Gpt/RootWindowPointOptimal.lean#L93) |
| `Gravity.Windows.Widths.point_rate` | [Statement 10](../../theory/Gpt/RootWindowPointOptimal.lean#L99) |
| `Gravity.Windows.step_exists` | [Statement 11](../../theory/Gpt/RootWindowStep.lean#L28) |
| `Gravity.Windows.Step.long` | [Statement 12](../../theory/Gpt/RootWindowDefect.lean#L52) |
| `Gravity.Windows.Step.short` | [Statement 13](../../theory/Gpt/RootWindowDefect.lean#L67) |
| `Gravity.Windows.Widths.attain` | [Statement 14](../../theory/Gpt/RootWindowAttain.lean#L81) |
| `Gravity.Windows.smooth_realize` | [Statement 15](../../theory/Gpt/RootWindowSandwich.lean#L67) |
| `Gravity.Windows.gate` | [Statement 16](../../theory/Gpt/RootWindowGate.lean#L15) |
| `Gravity.Windows.Lyapunov.nonzero` | [Statement 17](../../theory/Gpt/RootWindowShoot.lean#L12) |
| `Gravity.Windows.Lyapunov.shooting` | [Statement 18](../../theory/Gpt/RootWindowShoot.lean#L29) |
| `Gravity.Windows.sandwich_source` | [Statement 19](../../theory/Gpt/RootWindowGate.lean#L96) |
| `Gravity.Windows.power_beam` | [Statement 20](../../theory/Gpt/RootWindowMatrix.lean#L48) |
| `Gravity.Windows.Source.point_initial` | [Statement 21](../../theory/Gpt/RootWindowCone.lean#L32) |
| `Gravity.Windows.Source.point_current` | [Statement 22](../../theory/Gpt/RootWindowCone.lean#L41) |
| `Gravity.Windows.Widths.long_smooth` | [Statement 23](../../theory/Gpt/RootWindowRange.lean#L21) |
| `Gravity.Windows.envelope_fits` | [Statement 24](../../theory/Gpt/RootWindowPaths.lean#L75) |
| `Gravity.Windows.sharp_mono` | [Statement 25](../../theory/Gpt/RootWindowPaths.lean#L91) |
| `Gravity.Windows.sharp_continuous` | [Statement 26](../../theory/Gpt/RootWindowDual.lean#L75) |
| `Gravity.Windows.certificate` | [Statement 27](../../theory/Gpt/RootWindowDual.lean#L82) |
| `Gravity.Windows.Widths.fare_iff` | [Statement 28](../../theory/Gpt/RootMarkPrice.lean#L35) |
| `Gravity.Windows.Widths.two_windows` | [Statement 29](../../theory/Gpt/RootWindowSharp.lean#L87) |
| `Gravity.Windows.Widths.limit_iff` | [Statement 30](../../theory/Gpt/RootMarkTheorems.lean#L54) |
| `Gravity.Windows.Widths.stable_iff` | [Statement 31](../../theory/Gpt/RootMarkTheorems.lean#L44) |
| `Gravity.Windows.Marks.robust_iff` | [Statement 32](../../theory/Gpt/RootMarkInterior.lean#L71) |
| `Gravity.Windows.Marks.closure_iff` | [Statement 33](../../theory/Gpt/RootMarkClosed.lean#L45) |
| `Gravity.Windows.Marks.Margin.realize` | [Statement 34](../../theory/Gpt/RootMarkEnvelope.lean#L90) |
| `Gravity.Windows.Marks.Relaxed.approximate` | [Statement 35](../../theory/Gpt/RootMarkApprox.lean#L70) |
| `Gravity.Windows.Widths.Records.of_smooth` | [Statement 36](../../theory/Gpt/RootMarkObserv.lean#L64) |
| `Gravity.Windows.Widths.touch` | [Statement 37](../../theory/Gpt/RootMarkTouch.lean#L32) |
| `Gravity.Windows.Widths.contacts` | [Statement 38](../../theory/Gpt/RootMarkForce.lean#L14) |
| `Gravity.Windows.Widths.force` | [Statement 39](../../theory/Gpt/RootMarkForce.lean#L60) |
| `Gravity.Windows.Widths.Tangent.painted` | [Statement 40](../../theory/Gpt/RootMarkCriterion.lean#L44) |
| `Gravity.Windows.Widths.toll_charge` | [Statement 41](../../theory/Gpt/RootMarkToll.lean#L61) |
| `Gravity.Windows.Widths.float_short` | [Statement 42](../../theory/Gpt/RootMarkShort.lean#L14) |
| `Gravity.Windows.Widths.float_at_length` | [Statement 43](../../theory/Gpt/RootMarkLength.lean#L39) |
| `Gravity.Windows.Widths.float_long` | [Statement 44](../../theory/Gpt/RootMarkLong.lean#L12) |
| `Gravity.Windows.Marks.Charge.affine` | [Statement 45](../../theory/Gpt/RootMarkAffine.lean#L51) |
| `Gravity.Windows.Marks.Kernel.affine_interpolate` | [Statement 46](../../theory/Gpt/RootMarkCenter.lean#L38) |
| `Gravity.Windows.Widths.Tangent.records` | [Statement 47](../../theory/Gpt/RootMarkFinite.lean#L69) |
| `Gravity.Windows.Widths.Triple.pairwise_incomplete` | [Statement 48](../../theory/Gpt/RootMarkTriple.lean#L54) |
| `Gravity.Windows.Widths.Chain.remote` | [Statement 49](../../theory/Gpt/RootMarkChain.lean#L68) |
| `Gravity.Windows.Widths.Chain.possible_iff` | [Statement 50](../../theory/Gpt/RootMarkHelly.lean#L42) |
| `Gravity.Windows.Widths.Chain.minimal` | [Statement 51](../../theory/Gpt/RootMarkHelly.lean#L57) |

| `Gravity.Windows.Widths.bounded_iff` | [Statement 52](../../theory/Gpt/RootMarkBound.lean#L212) |
| `Gravity.Windows.Widths.obstruction_bound` | [Statement 53](../../theory/Gpt/RootMarkBound.lean#L231) |
| `Gravity.Windows.Widths.Chain.Scaled.possible_iff` | [Statement 54](../../theory/Gpt/RootMarkScaled.lean#L148) |
| `Gravity.Windows.Widths.Chain.Scaled.minimal` | [Statement 55](../../theory/Gpt/RootMarkScaled.lean#L175) |
| `Gravity.Windows.Widths.Chain.Scaled.lower` | [Statement 56](../../theory/Gpt/RootMarkScaled.lean#L204) |
| `Gravity.Windows.Widths.least_witness_size` | [Statement 57](../../theory/Gpt/RootMarkSpan.lean#L25) |

| `Gravity.Windows.Widths.ParityLower.with_z` | [Statement 58](../../theory/Gpt/RootParityPairs.lean#L78) |
| `Gravity.Windows.Widths.ParityLower.with_w` | [Statement 59](../../theory/Gpt/RootParityPairs.lean#L103) |
| `Gravity.Windows.Widths.ParityLower.z_w` | [Statement 60](../../theory/Gpt/RootParityPairs.lean#L129) |
| `Gravity.Windows.Widths.ParityLower.separate` | [Statement 61](../../theory/Gpt/RootParityLowerLine.lean#L58) |
| `Gravity.Windows.Widths.ParityLower.line_contacts` | [Statement 62](../../theory/Gpt/RootParityLowerLine.lean#L116) |
| `Gravity.Windows.Widths.ParityLower.impossible` | [Statement 63](../../theory/Gpt/RootParityLowerLine.lean#L160) |
| `Gravity.Windows.Widths.ParityLower.feasible` | [Statement 64](../../theory/Gpt/RootParityLower.lean#L56) |
| `Gravity.Windows.Widths.ParityLower.possible_iff` | [Statement 65](../../theory/Gpt/RootParityLower.lean#L85) |
| `Gravity.Windows.Widths.ParityLower.minimal` | [Statement 66](../../theory/Gpt/RootParityLower.lean#L108) |
| `Gravity.Windows.Widths.ParityLower.lower` | [Statement 67](../../theory/Gpt/RootParityLower.lean#L136) |
| `Gravity.Windows.Widths.Parity.odd_impossible` | [Statement 68](../../theory/Gpt/RootParityLocal.lean#L129) |
| `Gravity.Windows.Widths.ParityUpper.consistent` | [Statement 69](../../theory/Gpt/RootParityUpper.lean#L172) |
| `Gravity.Windows.Widths.ParityUpper.small_conflict` | [Statement 70](../../theory/Gpt/RootParityUpper.lean#L249) |
| `Gravity.Windows.Widths.ParityUpper.shorter` | [Statement 71](../../theory/Gpt/RootParityUpper.lean#L290) |
| `Gravity.Windows.Widths.even_witness_size` | [Statement 72](../../theory/Gpt/RootParityUpper.lean#L338) |
| `Gravity.Windows.Widths.parity_witness_size` | [Statement 73](../../theory/Gpt/RootParityUpper.lean#L359) |
| `Gravity.Windows.Widths.two_le_witness_size` | [Statement 74](../../theory/Gpt/RootParityEnds.lean#L54) |
| `Gravity.Windows.Widths.endpoint_witness_size` | [Statement 75](../../theory/Gpt/RootParityEnds.lean#L80) |
| `Gravity.Windows.Widths.exact_witness_size` | [Statement 76](../../theory/Gpt/RootParityExact.lean#L26) |
| `Gravity.Windows.Widths.witness_size_iff` | [Statement 77](../../theory/Gpt/RootParityExact.lean#L45) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
