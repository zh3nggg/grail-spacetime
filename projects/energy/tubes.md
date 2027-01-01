# How fast may a tube around a light ray narrow?

**An exact aperture criterion for two timelike sampling inequalities in plane waves**

Suppose a stress tensor obeys a lower bound when sampled by freely falling observers. The sampler must be switched on and off inside a prescribed open tube about a complete light ray. How much of the tube is needed to control the average energy on the ray itself?

For the two numerical bounds below, the answer in a Brinkmann plane wave depends only on the straight segments one can fit in a two-dimensional section of the tube. For an even aperture decreasing away from the origin, the test is whether $R^2 W(R)$ is unbounded. In particular, decay as $R^{-2}$ already permits strictly negative null averages.

The converse has to account for observers with transverse motion, even observers entering and leaving the tube many times. We construct a single smooth source and metric which obey **both** bounds for all such observers. The source satisfies the Einstein equation everywhere. The central ray is achronal and sees nonzero tidal curvature, yet no geodesic contains a conjugate pair.

These are results about classical tensors subject to specified inequalities. The numerical constants have a quantum field theoretic origin in flat spacetime. We impose the inequalities as hypotheses in the curved metric.

## 1. The metric and the two experiments

Fix $n\ge1$ and $\alpha>0$. On $\mathbb R^2\times\mathbb R^n$ use a fixed chart $(u,v,x)$ and the metric

$$
g=-2\,du\,dv+dx^\top dx-x^\top D(u)x\,du^2,
\qquad D\in C^\infty(\mathbb R,\operatorname{Sym}_n(\mathbb R)).
$$

The reference ray is $c(u)=(u,0,0)$ with affine tangent $k=\partial_u$. Its screen equation is $Y''+D Y=0$. A conjugate pair on this ray means that a nonzero solution vanishes at two distinct phases. The null generic condition **on this ray** is equivalent to $D(u)\ne0$ at some phase.

We require $G(g)=\alpha S$ at every point, with $G$ the Einstein tensor. The only possible source is

$$
S=T(u)\,du\otimes du,\qquad
T(u)=S_{c(u)}(k,k)=\alpha^{-1}\operatorname{tr}D(u).
\tag{1}
$$

In fact the only potentially nonzero Ricci component is $\operatorname{Ric}_{uu}=\operatorname{tr}D$, and $g^{uu}=0$. This explains a special feature of this problem. A timelike observer and the reference ray at equal $u$ sample exactly the same coefficient $T(u)$. See `Gravity.Tube.EinsteinPair.source` and `Gravity.Tube.focal_iff`.

Let $W:\mathbb R\to(0,\infty)$ be continuous. The allowed region is

$$
\mathcal U_W=\{(u,v,x):v^2+|x|^2<W(u)^2\}.
$$

Every observer is a complete future unit timelike geodesic $P:\mathbb R\to M$, with $V=\dot P$, $g(V,V)=-1$ and $\dot u>0$. Dots denote proper-time derivatives. A real $f\in C_c^\infty(\mathbb R)$ is admissible if $P(\operatorname{supp}f)\subset\mathcal U_W$, using the **closed** support. The support may be disconnected. There is no restriction on the rest of the worldline. Put $J(f)=\int_{\mathbb R}|f''|^2\,d\tau$.

Consider the following laws. Each is required for every observer and every admissible $f$.

* **Null contraction.** For every parallel null field $X$ along $P$,
  $$
  \int_{\mathbb R} S_{P(\tau)}(X,X) f(\tau)^2\,d\tau
     \ \ge\ -\frac{g(X,V)^2}{12\pi^2}J(f).
  \tag{2}
  $$
  The inner product on the right can be evaluated at any proper time.
* **Energy density.**
  $$
  \int_{\mathbb R} S_{P(\tau)}(V,V) f(\tau)^2\,d\tau
     \ \ge\ -\frac{1}{16\pi^2}J(f).
  \tag{3}
  $$

Both experiments use a **timelike** sampling curve. The vector used in the contraction in (2) can point in any null direction. The formal predicates are `Gravity.Tube.Supported`, `Gravity.Tube.NullLaw` and `Gravity.Tube.EnergyLaw`.

## 2. A criterion that reads only the aperture

Call an aperture wide if

$$
\sup\left\{\delta R^3:
  R\ge1,\ \delta>0,\ \beta\in\mathbb R,\
  |\beta+\delta u|<W(u)\ \text{for all } |u|\le R
  \right\}=+\infty .
\tag{4}
$$

The offset $\beta$ is free and the window in the affine coordinate is centred at zero. No monotonicity at infinity is assumed.

**Theorem 1.** For each fixed $n,\alpha,W$ as above, (4) is equivalent to each of the following three universal statements. In each statement we quantify over all $D,S$ satisfying (1) and **at least one entire law** (2) or (3).

1. For all $\varepsilon,A>0$ there is an $r\ge A$ with $\int_{-r}^r T(u)\,du\ge-\varepsilon$.
2. If $T\in L^1(\mathbb R)$, then $\int_{\mathbb R}T(u)\,du\ge0$.
3. If the null generic condition holds on $c$, there are conjugate points on $c$.

The first assertion concerns the upper limit of ordinary symmetric integrals. The third needs no convergence assumption. The equivalences also hold if one chooses a single law in advance, or requires both. Indeed, the forward implication applies whenever either full law holds. The witness below satisfies both laws in the same metric and defeats all three conclusions.

More precisely, if (4) fails then for every $\varepsilon>0$ there is an example satisfying (1), (2) and (3) simultaneously, with

$$
\int_{\mathbb R}T<0,\qquad \int_{\mathbb R}|T|<\varepsilon,\qquad
D(u)=0\ \text{and}\ T(u)=0\quad (|u|>2).
\tag{5}
$$

The source is smooth, symmetric, trace free and covariantly conserved in $g$. Every geodesic is complete and free of conjugate pairs. Causal reachability is a partial order with compact diamonds. Every absolutely continuous future causal connector between two points of $c$ has null or zero velocity almost everywhere. In particular $c$ is achronal. It satisfies the null generic condition. The compact support in (5) is in **phase** $u$ alone.

See `Gravity.Tube.classification`, `Gravity.Tube.Countermodel` and `Gravity.Tube.width_dichotomy`.

**Two-point form.** Condition (4) is equivalent to requiring that for every $K>0$ some $R\ge1$ satisfy

$$
K|s-t|\le R^3(W(s)+W(t))
\qquad(-R\le s,t\le R).
\tag{6}
$$

Subtracting the affine values gives the necessity. For sufficiency use (6) with $2K$ and put $\delta=2K/R^3$. Every lower bound $-W(s)-\delta s$ is at most every upper bound $W(t)-\delta t$. The supremum of the lower bounds is thus an offset for the closed strip. Halving that offset and $\delta$ gives strict containment and product $K$. See `Gravity.Tube.wide_iff_pairs`.

If $W$ is even and nonincreasing on $[0,\infty)$, the endpoints give $\delta R<W(R)$. Conversely $\beta=0$ and $\delta=W(R)/(2R)$ work. Hence (4) is exactly unboundedness of $R^2 W(R)$ for $R\ge1$. For example, a uniform positive lower bound suffices, and

$$
W(u)=(1+u^2)^{-p/2},\qquad p\ge0
$$

satisfies (4) precisely for $p<2$. The general test (6) still sees narrow openings inside the interval. See `Gravity.Tube.wide_iff_symmetric` and `Gravity.Tube.power_classification`.

## 3. From long segments to the three conclusions

On $x=0$ all Christoffel symbols vanish. For a segment in (4), take the entire geodesic

$$
u=s\tau,\qquad v=\beta+\delta u,\qquad x=0,
\qquad s=(2\delta)^{-1/2}.
$$

Let $h$ be a smooth test supported in $[-R,R]$ and set $f(\tau)=h(s\tau)$. Then $J(f)=s^3 J(h)$, with $J(h)$ computed in $u$. In (2) take $X=\partial_u$, so $g(X,V)=-\delta s$. The factors on the left after changing variables are $1/s$ in (2) and $s$ in (3). Either law gives

$$
\int T h^2 \ge -\frac{K}{\delta} J(h),
\qquad
K=
\begin{cases}
1/(96\pi^2)&\text{from (2)},\\
1/(32\pi^2)&\text{from (3)}.
\end{cases}
\tag{7}
$$

This is `Gravity.Tube.NullLaw.axis` or `Gravity.Tube.EnergyLaw.axis`.

Fix a smooth even cutoff $\chi$ supported in $[-1,1]$, equal to one on $[-1/2,1/2]$, nonnegative and nonincreasing for positive arguments. Write $h_R(u)=\chi(u/R)$. The cost in (7) is $KJ(\chi)/(\delta R^3)$. Along segments where the product tends to infinity, $R$ must tend to infinity as well, since the values at $\pm1$ bound $\delta$.

To pass to ordinary integrals, put $F(t)=\int_{-t}^{t}T$. Integration by parts expresses $\int T h_R^2$ as the average of $F(t)$ against the probability density $-(h_R^2)'(t)$ on $[R/2,R]$. It equals $F(r)$ for some $r$ in that interval. This proves assertion 1, and absolute integrability gives assertion 2. The formal proof of the averaging step uses the second mean value theorem in `Gravity.QEI.center_cut`.

For assertion 3 assume there is no conjugate pair. Whole-line disconjugacy gives a global symmetric solution $B$ of $B'=-B^2-D$. Write $\theta=\operatorname{tr}B$ and $Q=\operatorname{tr}(B^2)$. Then

$$
\theta'=-Q-\alpha T,\qquad \theta^2\le n Q.
$$

Integration against $h_R^2$ and $2|\theta h_R h_R'|\le Q h_R^2/2+2n|h_R'|^2$ give

$$
\frac12\int Q h_R^2
\le \frac{2n}{R}\int |\chi'|^2+
\frac{\alpha K J(\chi)}{\delta R^3}.
\tag{8}
$$

Along the same sequence, the integral of $Q$ on every fixed compact interval is therefore zero. Continuity and symmetry force $B=0$, so $D=0$. This contradicts the generic condition. In particular the focusing argument uses the weighted estimates directly, without strengthening the upper limit in assertion 1. See `Gravity.Parallel.whole_iff_disconjugate` and `Gravity.QEI.Beam.no_pair`.

## 4. A uniform estimate for graphs that leave the tube

Suppose (4) fails. We first prove the inequality needed to deal with observers outside the central plane. Let $\eta:\mathbb R\to\mathbb R$ be continuous with

$$
\eta(t)-\eta(s)\ge \delta(t-s)\quad(t\ge s),\qquad \delta>0.
$$

There is a constant $C=C(W)>0$ with the following property. For each $|y|\le2$ there is some $z$ with

$$
|\eta(z)|\ge W(z),\qquad \delta|y-z|^3\le C .
\tag{9}
$$

To see this, if the graph stays inside on $[-R,R]$, one can inscribe an affine graph of slope $\delta$ on the same interval. Anchor it at a zero of $\eta$, at the left endpoint if $\eta$ is positive throughout, or at the right endpoint if it is negative throughout. Its absolute value is everywhere at most $|\eta|$.

Choose $L>0$ larger than every product in (4), and let $M\ge1$ bound $W$ on $[-3,3]$. For $\delta\le4M$ take $R=\max(1,(L/\delta)^{1/3})$. By the preceding paragraph the graph exits somewhere in $[-R,R]$, and $|y-z|\le3R$. For $\delta>4M$ either the graph is already outside at $y$, or it is outside at $y+4M/\delta$, still in $[-3,3]$. These bounds prove (9), uniformly in the offset and the shape of the graph. See `Gravity.Tube.Fast.insert` and `Gravity.Tube.escape_bound`.

If $|\eta|<W$ on the closed support of $h$, then $h(z)=h'(z)=0$ at the point given by (9). Two integrations and Cauchy–Schwarz yield

$$
h(y)^2\le |y-z|^3 J(h)\le \frac C\delta J(h).
$$

Consequently **every** continuous $T$ supported in $[-2,2]$ with $\|T\|_1\le K/C$ satisfies

$$
\int T h^2 \ge -\frac K\delta J(h)
\tag{10}
$$

for all these graphs and tests. The estimate uses the closed support pointwise and does not count its components. See `Gravity.Tube.graph_small`.

## 5. A single metric for all observers

Choose a nonzero smooth $b$ supported in $[-2,2]$ and take

$$
B=bI,\qquad D=-(b'+b^2)I,\qquad
T=-\frac n\alpha(b'+b^2).
$$

Multiplying a fixed bump by a small positive scalar makes $\|T\|_1$ arbitrarily small while

$$
\int T=-\frac n\alpha\int b^2<0 .
$$

Arrange $\|b\|_\infty\max_{[-2,2]}W\le1$ and take $\|T\|_1$ small enough for (5) and (10), using $K=1/(192\pi^2)$ in (10). This choice precedes the choice of observer.

Every observer has $u=a+s\tau$ with constant $s>0$. Define

$$
H=2v-x^\top B(u)x .
$$

The unit-speed identity and $B'=-B^2-D$ give

$$
s\dot H=1+|\dot x-sB x|^2 .
\tag{11}
$$

Thus $\eta=H/4$ as a function of $u$ has slope at least $\delta=1/(4s^2)$. Inside the tube, $|v|<W$ and $|x^\top Bx|\le W$. The second bound uses the smallness of $b$ on its support and $b=0$ elsewhere. Hence $|\eta|<W$ wherever the test is supported. This is the step that makes a scalar graph estimate control transverse geodesics.

For a parallel $X$ the component $X^u$ is constant. Set $h(u)=f((u-a)/s)$, so $J(h)=s^{-3}J(f)$. Multiplying (10) by $(X^u)^2/s$ gives

$$
\int S(X,X) f^2\,d\tau
  \ge -\frac{4K(X^u)^2}{s^2}J(f).
\tag{12}
$$

For $X=V$ this implies (3). For null $X$ the identity

$$
-2sX^u g(X,V)=(X^u)^2+|sX^\perp-X^u\dot x|^2
$$

implies $(X^u)^2\le4s^2 g(X,V)^2$, including the case $X^u=0$. Now $16K=1/(12\pi^2)$, proving (2). Here $X^\perp$ denotes the coordinate transverse components. See `Gravity.Tube.GraphLaw.proper`, `Gravity.Tube.null_angle` and `Gravity.Tube.GraphLaw.geodesics`.

## 6. Geometry of the example

The same $B$ is a whole-line symmetric Riccati solution. Hence the transverse equation has no conjugate pair. For a geodesic with nonzero $u$-speed, a Jacobi field vanishing at two parameters has vanishing $u$-component by affinity, then vanishing transverse components by disconjugacy, and finally vanishing $v$-component. At zero $u$-speed the corresponding equations are triangular with the same conclusion. The affine phase and global linear transverse equation also yield completeness. The null field $du$ is parallel, so (1) is trace free and covariantly conserved. Equation (5) implies $D\not\equiv0$.

For the causal assertion one can use the same height $H$. For a causal velocity $k$ at a differentiability point of a curve,

$$
k^u\,dH(k)=|k^\perp-k^u Bx|^2-g(k,k).
$$

If $k^u>0$ this gives $dH(k)\ge0$. If $k^u=0$ then $k^\perp=0$ and the future convention gives $k^v\ge0$. Hence $H$ is nondecreasing. It vanishes on the axis, so along a connector between two axis points it is constant. The identity forces $g(k,k)=0$ almost everywhere. See `Gravity.Tube.height_rigidity`.

Compact diamonds and the partial order also follow from the plane-wave causal characterization used in `Gravity.Tube.Example.geometric`. In this isotropic example they can be seen directly. Put $a(u)=\exp(\int_0^u b)$, $y=x/a$, $w=H/2$ and $dU=a^{-2}\,du$. Then $g=a^2(-2\,dU\,dw+dy^\top dy)$. The function $a$ is bounded above and away from zero because $b$ has compact support, so $U$ ranges over the whole real axis. This gives a global causal chart. The construction in `Gravity.Tube.example_of_narrow` proves all failures in Theorem 1 with the same metric and source.

## 7. Relation to quantum energy inequalities

The two coefficients in (2) and (3) are those for inertial observers in four-dimensional Minkowski spacetime, with a massless minimally coupled real scalar field and vacuum normal ordering. Fewster and Roman also show why directly replacing the sampling worldline by a null geodesic is problematic. [Fewster and Roman, Sections II and III, equations (III.10)–(III.11)](https://arxiv.org/pdf/gr-qc/0209036v2#page=12)

Fewster, Olum and Pfenning use boosted timelike segments and rescaled samplers near a null line. Their flat neighbourhood has a fixed positive tubular radius, and its internal causal relations are unaffected by the exterior. They explicitly discuss the exclusion of narrowing apertures. The neighbourhood and field hypotheses there differ from imposing (2) or (3) on the support of a sampler in a curved metric. [Fewster, Olum and Pfenning, Section II A, equations (2)–(3)](https://arxiv.org/pdf/gr-qc/0609007v3#page=4), [Section III](https://arxiv.org/pdf/gr-qc/0609007v3#page=9)

Kontou and Olum study an obstruction to uniform convergence to negative averages on a family of null geodesics. Their curved-background analysis includes geometric hypotheses such as null convergence in the tube. The earlier argument was conditional on a quantum inequality, and the later paper develops the null-projected estimate. Our examples have negative Ricci contraction somewhere on the axis. [Kontou and Olum, Theorem 1 and Section IV](https://arxiv.org/pdf/1212.2290#page=4), [subsequent proof, Sections II A–B](https://arxiv.org/pdf/1507.00297#page=3)

The classification here concerns an arbitrary positive continuous **coordinate** aperture, a prescribed second-derivative cost, and two laws tested on the actual geodesics of the same plane wave. It includes a converse for every failing aperture. Only $n=2$ corresponds to the spacetime dimension of the flat quantum bounds. We keep the coefficients fixed in the other dimensions for this mathematical comparison.

The construction supplies no Hadamard state, renormalized expectation value or treatment of local geometric counterterms. It leaves open the self-consistent semiclassical question posed by Graham and Olum. Changing the cost or requiring entire causal diamonds to fit in the tube would change the problem. [Graham and Olum, Condition 1](https://arxiv.org/pdf/0705.3193#page=2)

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.Tube.classification` | [Statement 1](../../theory/Gpt/GravityAuditTubeClassification.lean#L49) |
| `Gravity.Tube.power_classification` | [Statement 2](../../theory/Gpt/GravityAuditTubeClassification.lean#L65) |
| `Gravity.Tube.width_dichotomy` | [Statement 3](../../theory/Gpt/GravityAuditTubeTheorem.lean#L89) |
| `Gravity.Tube.EinsteinPair.source` | [Statement 4](../../theory/Gpt/GravityAuditTubeEinstein.lean#L49) |
| `Gravity.Tube.focal_iff` | [Statement 5](../../theory/Gpt/GravityAuditTubeEinstein.lean#L57) |
| `Gravity.Tube.Supported` | [Statement 6](../../theory/Gpt/GravityAuditTubeGeometry.lean#L29) |
| `Gravity.Tube.NullLaw` | [Statement 7](../../theory/Gpt/GravityAuditTubeGeometry.lean#L35) |
| `Gravity.Tube.EnergyLaw` | [Statement 8](../../theory/Gpt/GravityAuditTubeGeometry.lean#L40) |
| `Gravity.Tube.Countermodel` | [Statement 9](../../theory/Gpt/GravityAuditTubeTheorem.lean#L17) |
| `Gravity.Tube.wide_iff_pairs` | [Statement 10](../../theory/Gpt/GravityAuditTubePairs.lean#L41) |
| `Gravity.Tube.wide_iff_symmetric` | [Statement 11](../../theory/Gpt/GravityAuditTubeWidth.lean#L75) |
| `Gravity.Tube.NullLaw.axis` | [Statement 12](../../theory/Gpt/GravityAuditTubeAxis.lean#L76) |
| `Gravity.Tube.EnergyLaw.axis` | [Statement 13](../../theory/Gpt/GravityAuditTubeAxis.lean#L97) |
| `Gravity.QEI.center_cut` | [Statement 14](../../theory/Gpt/GrailQCuts.lean#L85) |
| `Gravity.Parallel.whole_iff_disconjugate` | [Statement 15](../../theory/Gpt/GravityGlobalBeam.lean#L67) |
| `Gravity.QEI.Beam.no_pair` | [Statement 16](../../theory/Gpt/GrailQBeam.lean#L45) |
| `Gravity.Tube.Fast.insert` | [Statement 17](../../theory/Gpt/GravityAuditTubeWidth.lean#L26) |
| `Gravity.Tube.escape_bound` | [Statement 18](../../theory/Gpt/GravityAuditTubeEscape.lean#L54) |
| `Gravity.Tube.graph_small` | [Statement 19](../../theory/Gpt/GravityAuditTubeScalar.lean#L61) |
| `Gravity.Tube.GraphLaw.proper` | [Statement 20](../../theory/Gpt/GravityAuditTubeProper.lean#L64) |
| `Gravity.Tube.null_angle` | [Statement 21](../../theory/Gpt/GravityAuditTubeGeometry.lean#L78) |
| `Gravity.Tube.GraphLaw.geodesics` | [Statement 22](../../theory/Gpt/GravityAuditTubePrices.lean#L37) |
| `Gravity.Tube.height_rigidity` | [Statement 23](../../theory/Gpt/GravityAuditTubeAchronal.lean#L21) |
| `Gravity.Tube.Example.geometric` | [Statement 24](../../theory/Gpt/GravityAuditTubeTheorem.lean#L44) |
| `Gravity.Tube.example_of_narrow` | [Statement 25](../../theory/Gpt/GravityAuditTubeModel.lean#L56) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
