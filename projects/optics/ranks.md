# Which sampled eigenvalues force conjugate points?

**A classification by spectral rank, trace bounds and directional bounds**

Integrating a symmetric tidal matrix gives a list of real eigenvalues. Suppose the $k$th largest stays asymptotically nonnegative on every permitted pair of distant endpoints. When must a nonzero solution of the Jacobi equation vanish twice?

The answer depends on what the instrument misses. If $k<n$, one unobserved direction can absorb the entire negative trace needed to keep the system disconjugate. This happens even when the favorable subspace is fixed, the trace is uniformly small and its absolute integral over the whole line is arbitrarily small. For the smallest eigenvalue the same construction fails. Controlling the negative part in **all directions** removes the discrepancy between ranks.

We give necessary and sufficient conditions on the permitted endpoint pairs in each case. The conditions concern ordinary samples, including isolated points. The system can be any continuous real symmetric matrix function, and a different subspace may witness each reading.

## 1. The test and the six answers

Fix $n\ge1$, $1\le k\le n$, a relation $\Gamma\subseteq\mathbb R^2$ and constants $C>0$, $p>1$. Let $D: \mathbb R\to\operatorname{Sym}_n(\mathbb R)$ be continuous. Write
$$
 M(u,v)=\int_{-u}^v D(t)\,dt,\qquad
 \lambda_1(M)\ge\cdots\ge\lambda_n(M),\qquad
 K=\bigcap_{t\in\mathbb R}\ker D(t),\qquad d=\dim K .
$$
Eigenvalues are counted with multiplicity. For $\Gamma_r=\Gamma\cap[r,\infty)^2$ the weak reading is
$$
 \forall\varepsilon>0\quad\exists r\quad
 \forall (u,v)\in\Gamma_r,\qquad \lambda_k(M(u,v))\ge-\varepsilon .
 \tag{1}
$$
This is the nonnegative lower limit along the original relation. We do not discard any endpoint pairs. The condition makes sense even when a tail is empty.

For a class of coefficients $\mathcal D$, ask whether the following implication holds **for every** $D\in\mathcal D$.
$$
 d<k\quad\text{and (1)}
 \quad\Longrightarrow\quad
 \begin{gathered}
 \exists a<b,\quad \exists y\in C^2(\mathbb R,\mathbb R^n),\quad y\not\equiv0,\\
 y''+Dy=0,\qquad y(a)=y(b)=0 .
 \end{gathered} \tag{2}
$$

There are three possible answers for the required sampling condition.

* **Cofinality** means $\Gamma_r\ne\varnothing$ for every $r$.
* **Strip test** means no $\Gamma_r$ can be covered by $\{u\in A\}\cup\{v\in B\}$ for two closed subsets $A,B$ of the line, each of finite Lebesgue measure.
* **Grid test** rules out such a cover on any tail when each side is a union of closed intervals in the cells $[j,j+1]$, $j\in\mathbb N_0$. On a given side there must be a fixed finite upper bound on the number of intervals per cell and a finite sum of their lengths across all cells. Singletons count as intervals. The two sides can have different count bounds.

Each union of grid intervals is closed by local finiteness. Thus the strip test implies the grid test, which in turn implies cofinality. Both implications are strict.

For $f\ge0$ put $\mathcal U(f)=\sup_{0\le b-a\le1}\int_a^b f$. Write $f_-=\max(-f,0)$. A scalar or matrix function $F$ has the **short interval lower bound** if
$$
 \forall\eta>0\quad\exists\delta>0\quad
 \forall a\le b\le a+\delta,\qquad \int_a^b F(t)\,dt\ \ge\ -\eta I .
 \tag{3}
$$
Use $I=1$ for scalars. All matrix inequalities are in the quadratic form order.

**Theorem 1 (classification).** Each entry is equivalent to the validity of (2) for the indicated class. In the two rows using $W$, there must exist a continuous $W:\mathbb R\to[0,\infty)$, chosen separately for each $D$.

| Restriction on $D$ | $1\le k<n$ | $k=n$ |
|---|---|---|
| Continuity and symmetry alone | Strip test | Strip test |
| $\mathcal U((\operatorname{tr}D)_-)\le C$ | Strip test | Grid test |
| $\operatorname{tr}D\ge-C$, or alternatively (3) for $\operatorname{tr}D$ | Strip test | Cofinality |
| $D\ge-WI$ and $\mathcal U(W)\le C$ | Grid test | Grid test |
| $D\ge-WI$ and $\mathcal U(W^p)\le C$ | Cofinality | Cofinality |
| (3) for $D$ | Cofinality | Cofinality |

The alternatives in row three give separate equivalences. The first column is empty for $n=1$. The formal entry point is `Gravity.Parallel.rank_dichotomy`. The definitions `Gravity.Parallel.GlobalTests` and `Gravity.Parallel.PowerBudget` fix the order of quantifiers. `Gravity.Parallel.rank_limit_iff` converts the ordered lower limit to the subspace test below. The one-based index $k$ corresponds to index $k-1$ in the descending Lean spectrum.

Two simple relations separate the three sampling conditions.

1. The diagonal pairs $(j,j)$ for positive integers $j$ are cofinal and fit a grid of singletons.
2. In each cell $[j,j+1]$, sample all diagonal pairs $(x,x)$ at $x=j+\ell/(m+1)$ for $1\le m\le j+1$ and $1\le\ell\le m$. These times form a closed null set. If two proposed grids have a total of $N$ slots per cell, eventually all intervals have length less than $1/(N+2)$. In each sufficiently late cell the $N+1$ points with $m=N+1$ cannot all be intercepted. The relation passes the grid test and fails the strip test. See `Gravity.Burst.no_thin` and `Gravity.Burst.covered`.

## 2. What the common kernel accounts for

For any symmetric $M$, the inequality $\lambda_k(M)\ge c$ holds exactly when some subspace $S$ of dimension at least $k$ satisfies
$$
 x^\top Mx\ge c\|x\|^2\qquad(x\in S).
 \tag{4}
$$
Use the first $k$ eigenvectors for one direction. For the other, intersect $S$ with the span of eigenvectors with indices $k,\ldots,n$. This is `Gravity.Parallel.kHigh_iff_eigenvalue`. If $d<k$, every such $S$ meets $K^\perp$ in a nonzero vector. Thus each reading supplies a unit witness in one fixed compact set, the sphere in $K^\perp$. There is no need to choose the witnesses coherently.

On $K$, all the matrices $M(u,v)$ vanish. Hence (1) is automatic for $k\le d$. This obstruction occurs with exactly any prescribed common kernel. Choose a linear projection $A$ with that kernel and put $D=-A^\top A$. Integrating the equation against a putative two-zero solution on $[a,b]$ gives $\int_a^b(\|y'\|^2+\|Ay\|^2)=0$, which excludes a nonzero solution by uniqueness. For every cofinal relation this one coefficient satisfies (1) exactly at the ranks $k\le d$. See `Gravity.Parallel.realize_all_ranks`.

**Theorem 2 (recovery away from exceptional endpoints).** If $D$ has no conjugate pair, there exist $r$, $\rho>0$ and closed $A,B$ of finite length such that for every $u,v\ge r$ with $u\notin A$, $v\notin B$,
$$
 M(u,v)\le0,\qquad \ker M(u,v)=K,\qquad
 \lambda_j(M(u,v))=
 0\ (j\le d),\qquad \lambda_j(M(u,v))<-\rho\ (j>d).
 \tag{5}
$$
The same two exceptional sets work for all directions and all the eigenvalues. This is `Gravity.Parallel.recovery`. It implies the first row in the forward direction. If (1) holds, choose $\varepsilon<\rho$ and use the strip test to find a permitted pair outside both sets. This contradicts (5) at rank $k>d$.

## 3. Proof of the uniform gap

### Finite Riccati fields

In the absence of conjugate points there is a symmetric solution of
$$
 B'=-B^2-D
 \tag{6}
$$
on every compact interval $[-L,L]$. Launch the matrix solution $Y(q)=0,\ Y'(q)=I$ at any $q<-L$. It stays invertible on the window, and the Wronskian identity makes $B=Y'Y^{-1}$ symmetric.

Conversely, if such fields exist on arbitrarily large symmetric intervals, there can be no conjugate pair. For a solution $y$ put $z=y'-By$. Then $z'=-Bz$ and
$$
 (y^\top z)'=\|z\|^2 .
$$
Two zero endpoints would force $z=0$ between them, hence $y=0$ by uniqueness. Segment solutions continuous at the endpoints extend to whole-line $C^2$ solutions by taking initial data at an interior point. This step uses continuity of $D$ and uniqueness for the linear system. See `Gravity.Parallel.picone`, `Gravity.Parallel.conjugate_iff_not_long` and `Gravity.Parallel.conjugate_iff_global`.

In fact the conclusion of (2) is equivalent to a **single fixed window** $[-L,L]$ with the following property. Every $a<-L$ is conjugate to some point of the window, and every $b>L$ is conjugate to some point of the same window. If one pair exists, choose a large window admitting no field (6). A vertex solution from outside the window must become singular somewhere in it, since invertibility throughout would give (6). Time reversal gives the other side. The partner may depend on the vertex. See `Gravity.Parallel.bilateral_iff_pair`.

### A cost that survives changes of direction

Let $E$ be a compact set of unit vectors disjoint from $K$. There are $a,e>0$ such that every field (6) on a window containing $[-a-1,a+1]$ satisfies
$$
 \int_{-a}^a\|B(t)x\|^2dt\ge e\quad(x\in E).
 \tag{7}
$$
For each $x\in E$, some component of $Dx$ has a fixed sign and is separated from zero on a short interval. This persists in a neighborhood of $x$.

Here is why the lower bound is uniform over fields. On the enlarged compact interval choose $M_0\ge0$ with $D\ge-M_0 I$. For a constant unit vector $w$, $f=w^\top Bw$ satisfies $f'\le M_0-f^2$. Multiplying by the square of a linear ramp rising from zero to one on the preceding unit interval and completing the square gives $f(t)\le 1+M_0$. A falling ramp on the following interval gives $f(t)\ge-1-M_0$. Symmetry gives the same operator norm bound on the inner interval.

For any component of $Bx$ its derivative is the corresponding component of $-Dx-B^2x$. If $\int\|Bx\|^2$ were arbitrarily small, that component of $Bx$ would be small somewhere in both the first and last thirds of the sign interval. The error integral of $B^2x$ is small by the operator bound and Cauchy–Schwarz. This contradicts the fixed contribution from $Dx$ between the chosen points. A finite subcover of $E$ gives common $a,e$. See `Gravity.Parallel.Beam.operator_bound` and `Gravity.Parallel.compact_charged`.

### One estimate for all eigenvectors

For continuous symmetric $F$ on $[0,L]$ and $c>0$,
$$
 \left|\left\{t:\lambda_1\!\left(F(t)-\int_0^tF(s)^2ds\right)\ge c\right\}\right|
 \le\frac{n}{c} .
 \tag{8}
$$
Put $Z=cI+\int_0^tF^2$. At a point in the set, $Z-F$ has an eigenvector $x\ne0$ with eigenvalue $-\mu\le0$. Thus $Fx=Zx+\mu x$ and $\|Fx\|\ge\|Zx\|$. Applying $FZ^{-1}$ to $Zx$ shows that its squared Frobenius norm is at least one. On the whole interval
$$
 \left(-\operatorname{tr}Z^{-1}\right)'=
 \operatorname{tr}(Z^{-1}F^2 Z^{-1})=\|FZ^{-1}\|_{\rm F}^2\ge0 .
$$
Integration proves (8). This argument allows the maximizing vector to change at every point. The formal estimate is `Gravity.Parallel.matrix_high_volume`. Inverse traces and the dimension factor in a matrix half-line oscillation estimate already appear in Byers, Harris and Kwong. [Theorem 1 and Section 5, equations (5.1)–(5.7)](https://www.sciencedirect.com/science/article/pii/0022039686901178) A related inverse-trace derivative controls the weighted length of a high-value set in [Coles and Kinyon, (16)–(18)](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-24/issue-1/Summability-Methods-for-Oscillation-of-Linear-Second-Order-Matrix-Differential/10.1216/rmjm/1181072450.pdf#page=16). That half-line argument concerns matrix averages.

### Passing from finite windows to two closed sets

For $a\le u,v\le L$, integrate (6) to write
$$
 M(u,v)+\int_{-a}^a B^2 =
 \left(B(-u)-\int_a^u B(-s)^2ds\right)
 +\left(-B(v)-\int_a^v B(s)^2ds\right).
$$
If $x^\top M(u,v)x\ge 2c-e$ for some $x\in E$, one bracket has a Rayleigh quotient at least $c$. Applying (8) separately to the two shifted half-intervals gives two sets of length at most $n/c$ each. The sets may depend on $L$.

Take $c=e/8$. A pair with a witness at level $4c-e=-e/2$ admits a whole open rectangle of pairs at level $2c-e$ with the same witness. On each side require a change of less than one in the endpoint and less than $c$ in the sum of absolute entry changes of the corresponding matrix primitive. Each neighborhood is symmetric in its center and its test point. For centers beyond $a+1$, every sufficiently large finite window contains this rectangle.

A rectangle covered by two coordinate strips has one entire side marked. Choose an ultrafilter extending the filter of large windows. Mark a center if its entire neighborhood lies in the corresponding finite mark for an ultrafilter-large set of windows. Each rectangle is covered on one of the two sides. Any finite collection of selected neighborhoods on one side fits in one finite mark, so their open union has length at most $n/c$ by inner regularity and compactness. Symmetry of the neighborhoods places the closure of the selected centers inside this open union. Thus the closed marks still have the length bound. See `Gravity.glue_rectangles` and `Gravity.Parallel.restricted_strip`.

Take $E$ to be the unit sphere of $K^\perp$ if $d<n$. Outside the marks the quadratic form is strictly below $-e/2$ on $E$. Together with $M K=0$ this proves (5). For $d=n$ the matrix is identically zero.

## 4. How lower bounds change the exceptional sets

**A common directional allowance.** Suppose $D\ge-WI$ and $\mathcal U(W)\le C$. Consider an endpoint pair where a unit vector $x\in K^\perp$ gives $x^\top Mx\ge-\rho/2$. Moving both ends outwards by any amounts for which each added interval has $W$-integral less than $\rho/4$ preserves a reading above $-\rho$ in the **same** direction. Beyond the depth in (5), the resulting rectangle must be covered by the same two marks. Thus at least one endpoint has every such forward extension inside its mark.

For a fixed mark $A$ and cost $W$, put
$$
 P(A)=\{s:\forall t>s,\ \int_s^t W<\rho/4\ \Longrightarrow\ t\in A\}.
$$
Use $W(-t)$ on the left. In each unit cell divide the cumulative cost into bins of width $\rho/8$. The number of bins is bounded in terms of $C,\rho$. For two members of $P(A)$ in the same bin, every intermediate point lies in $A$. Taking closed hulls gives an interval for each bin, whose length is at most the length of $A$ in the cell. The sum over all cells is finite. Doing this on both sides covers all sufficiently late high readings by two grids. This proves sufficiency in row four. See `Gravity.protected_grid`, `Gravity.passes_to_closed` and `Gravity.Parallel.cone_thin`.

**Short intervals.** Under (3) for $D$, take $\eta<\rho/4$. Extending any high pair by up to the corresponding $\delta$ on either side keeps its witness above $-\rho$. Neither mark in (5) can contain an interval of this fixed length sufficiently far out. Therefore no sufficiently late high pair exists, and cofinality alone suffices. A unit bound on $W^p$ implies (3) since $\int_I W\le C^{1/p}|I|^{1-1/p}$ when $|I|\le1$. The formal implications are `Gravity.Parallel.rank_short` and `Gravity.Parallel.rank_power`. The scalar idea of spreading a high primitive over a short interval, including a one-sided local power bound, has a precedent in Kwong and Zettl. [Corollary 5 and the following example](https://www.sciencedirect.com/science/article/pii/0022039682900523)

**The special role of the last rank.** For $k=n$, (1) gives $\operatorname{tr}M\ge-n\varepsilon$ on the same tail. Also $d<n$ means $D\not\equiv0$. The scalar finite-interval trace criterion now applies. To recall its mechanism, $\theta=\operatorname{tr}B$ satisfies $\theta'=-\operatorname{tr}D-\operatorname{tr}(B^2)$ and $\theta^2\le n\operatorname{tr}(B^2)$. A nonzero component of $D$ forces a positive lower bound on the central integral of $\operatorname{tr}(B^2)$ for every sufficiently long Riccati field. The two endpoint primitives of the trace add, so a scalar unit budget on negative increments suffices to group their high values into boundedly many intervals per cell. A scalar short interval bound instead propagates each high value across a fixed width. The resulting two criteria are `Gravity.Parallel.fixed_windowL1_iff` and `Gravity.Parallel.focus_of_short_lower`. See also `Gravity.Parallel.trace_unit_iff`, `Gravity.Parallel.trace_short_iff` and `Gravity.Parallel.trace_bound_iff` for the exact rank split.

## 5. Smooth examples proving necessity

**Empty tails.** If $\Gamma_r$ is empty for some $r$, (1) holds for every $D$. Take $D=-\min(C,1)I/n$. It has trivial common kernel, lies in every class in the table and has no conjugate pair. See `Gravity.Parallel.bounded_negative_model`.

**A covered tail.** For closed marks of finite length, one can choose a smooth scalar $f$ that equals $h$ on the reflected left mark, equals $-h$ on the right mark, and has the respective signs on those half-lines. First move the tail beyond $1$ to separate the two sets. Enclosing the marks in open neighborhoods of finite length gives $\|f\|_\infty\le h$ and $\int f^2=O(h^2)$. Thus for every sufficiently late sample
$$
 P(u,v):=f(-u)-f(v)-\int_{-u}^v f^2\ \ge\ h-O(h^2)>0 .
 \tag{9}
$$
With $B=fI$ and $D=-B'-B^2$, the cut is $P(u,v)I$. Equation (6) on the entire line excludes conjugate points. If the marks are grids, use smooth bumps with summable collars, bounded overlap and uniformly bounded variation per bump. The bounded count per cell gives $\mathcal U(|f'|)=O(h)$. In this version the endpoint gain is at least $h$ and the same quadratic estimate holds. One can arrange both $\mathcal U(|\operatorname{tr}D|)\le C$ and a directional allowance with $\mathcal U(W)\le C$. This defeats every rank simultaneously. See `Gravity.smooth_mask`, `Gravity.ThinStrip.tiny_mask` and `Gravity.Parallel.simultaneous_example_L1`.

**One omitted direction.** Suppose $n>1$ and choose any coordinate axis in advance, written last for convenience. For the smooth $f$ in (9) set
$$
 B=\operatorname{diag}(f,\ldots,f,-(n-1)f),\qquad D=-B'-B^2 .
$$
Then
$$
 \operatorname{tr}D=-n(n-1)f^2,\qquad
 M=\operatorname{diag}(P,\ldots,P,Q),\qquad
 Q=-(n-1)P-n(n-1)\int_{-u}^v f^2 .
$$
The derivative drops out of the trace. The same hyperplane witnesses every rank below $n$ on every sufficiently late sample, with a uniform positive margin. On a nonempty late sample the integral of $-f'-f^2$ is positive, so this expression is positive somewhere. At that time the last entry $(n-1)f'-(n-1)^2 f^2$ is strictly negative. Hence $D$ is invertible somewhere and $K=0$.

More precisely, for each $\epsilon>0$ and each chosen axis, a covered tail is **equivalent** to existence of a smooth disconjugate $D$ invertible somewhere with
$$
 -\epsilon\le\operatorname{tr}D\le0,\qquad
 \int_{\mathbb R}|\operatorname{tr}D|<\epsilon ,
$$
and with the indicated fixed hyperplane and axis as eigenspaces of every sufficiently late sampled cut, with $P\ge c>0$ and $Q\le-(n-1)P$. Indeed the construction gives such examples after scaling. When there is an empty tail, enlarge the relation by adding the integer diagonal. The enlarged relation is cofinal and still admits a cover on a tail. Conversely (5) forbids these readings on a relation passing the strip test. See `Gravity.Parallel.fixed_plane_iff` and `Gravity.Parallel.fixed_plane_obstruction`.

This proves necessity also for the trace rows when $k<n$. It explains why improving just the size of the trace allowance, however far, need not control a single missing direction. The construction permits a small negative trace. It does not impose $\operatorname{tr}D\equiv0$.

## 6. The positive largest-eigenvalue question

For independent endpoints a question printed by Došlý in 1990 asks whether
$$
 \liminf_{\alpha\to-\infty,\ \beta\to+\infty}
 \lambda_{\max}\!\left(\int_\alpha^\beta D(t)\,dt\right)>0
 \tag{10}
$$
forces conjugate points. The eigenvalues there are ordered increasingly, so the largest is denoted by $\lambda_n$. Corollary 1 fixes a vector before the endpoints vary. The conjecture on page 96 allows maximization after integration. [Došlý, equation (4.1) and Corollary 1](https://dml.cz/bitstream/handle/10338.dmlcz/129471/MathSlov_40-1990-1_10.pdf#page=9) · [Displayed conjecture, page 96](https://dml.cz/bitstream/handle/10338.dmlcz/129471/MathSlov_40-1990-1_10.pdf#page=11)

The answer to (10) is yes, **without** any common-kernel restriction. If there were no pair, the nonpositivity in (5) would already contradict (10). Any two finite-length marks miss an independent pair arbitrarily far out. The limit is a product-filter lower limit in the extended reals, and includes the case $+\infty$. The statement `Gravity.Parallel.dosly_system` uses the original endpoints and a globally defined solution of $y'=z,\ z'=-Dy$. On arbitrary relations the universal strict largest-eigenvalue assertion is equivalent to the strip test, or to the grid test under a positive unit directional allowance. See `Gravity.Parallel.strict_iff` and `Gravity.Parallel.strict_L1_iff`.

The relationship between disconjugacy, principal solutions and symmetric Riccati fields on an open interval is classical. In Došlý's earlier notation one specializes the two coefficients to $I$ and $-D$. [Došlý, Section 2](https://dml.cz/bitstream/handle/10338.dmlcz/107300/ArchMath_023-1987-4_5.pdf#page=3) · [Section 5, equation (5.1)](https://dml.cz/bitstream/handle/10338.dmlcz/107300/ArchMath_023-1987-4_5.pdf#page=9)

The classification here concerns arbitrary relations, the weak threshold with its exact kernel obstruction, and how the coefficient class changes the necessary sampling condition. The comparison with (10) makes no claim of historical priority for its resolution. The statements are about a matrix differential equation. Applying them to a particular spacetime requires identifying its parallel screen and its curvature convention. They neither require nor construct a stress-energy model.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.Parallel.rank_dichotomy` | [Statement 1](../../theory/Gpt/GravityAuditDichotomy.lean#L37) |
| `Gravity.Parallel.GlobalTests` | [Statement 2](../../theory/Gpt/GravityAuditClassification.lean#L26) |
| `Gravity.Parallel.PowerBudget` | [Statement 3](../../theory/Gpt/GravityAuditDichotomy.lean#L15) |
| `Gravity.Parallel.rank_limit_iff` | [Statement 4](../../theory/Gpt/GravityAuditClassification.lean#L32) |
| `Gravity.Burst.no_thin` | [Statement 5](../../theory/Gpt/RootSpacing.lean#L31) |
| `Gravity.Burst.covered` | [Statement 6](../../theory/Gpt/RootBurst.lean#L61) |
| `Gravity.Parallel.kHigh_iff_eigenvalue` | [Statement 7](../../theory/Gpt/GravityAuditMinMax.lean#L62) |
| `Gravity.Parallel.realize_all_ranks` | [Statement 8](../../theory/Gpt/GravityAuditKernelModel.lean#L157) |
| `Gravity.Parallel.recovery` | [Statement 9](../../theory/Gpt/GravityGap.lean#L111) |
| `Gravity.Parallel.picone` | [Statement 10](../../theory/Gpt/GravityPicone.lean#L43) |
| `Gravity.Parallel.conjugate_iff_not_long` | [Statement 11](../../theory/Gpt/GravityPicone.lean#L85) |
| `Gravity.Parallel.conjugate_iff_global` | [Statement 12](../../theory/Gpt/GravityAuditGlobal.lean#L233) |
| `Gravity.Parallel.bilateral_iff_pair` | [Statement 13](../../theory/Gpt/GravityBilateral.lean#L28) |
| `Gravity.Parallel.Beam.operator_bound` | [Statement 14](../../theory/Gpt/GravityAuditBound.lean#L120) |
| `Gravity.Parallel.compact_charged` | [Statement 15](../../theory/Gpt/GravityCone.lean#L119) |
| `Gravity.Parallel.matrix_high_volume` | [Statement 16](../../theory/Gpt/GravityAuditSpectral.lean#L200) |
| `Gravity.glue_rectangles` | [Statement 17](../../theory/Gpt/GravityPatch.lean#L53) |
| `Gravity.Parallel.restricted_strip` | [Statement 18](../../theory/Gpt/GravityRestricted.lean#L72) |
| `Gravity.protected_grid` | [Statement 19](../../theory/Gpt/RootReach.lean#L43) |
| `Gravity.passes_to_closed` | [Statement 20](../../theory/Gpt/RootDilation.lean#L11) |
| `Gravity.Parallel.cone_thin` | [Statement 21](../../theory/Gpt/RootCone.lean#L53) |
| `Gravity.Parallel.rank_short` | [Statement 22](../../theory/Gpt/RootStrong.lean#L58) |
| `Gravity.Parallel.rank_power` | [Statement 23](../../theory/Gpt/RootPowers.lean#L41) |
| `Gravity.Parallel.fixed_windowL1_iff` | [Statement 24](../../theory/Gpt/RootEndpoint.lean#L34) |
| `Gravity.Parallel.focus_of_short_lower` | [Statement 25](../../theory/Gpt/RootUniform.lean#L101) |
| `Gravity.Parallel.trace_unit_iff` | [Statement 26](../../theory/Gpt/RootRanks.lean#L34) |
| `Gravity.Parallel.trace_short_iff` | [Statement 27](../../theory/Gpt/RootRanks.lean#L54) |
| `Gravity.Parallel.trace_bound_iff` | [Statement 28](../../theory/Gpt/RootRanks.lean#L66) |
| `Gravity.Parallel.bounded_negative_model` | [Statement 29](../../theory/Gpt/GravityAuditCofinal.lean#L28) |
| `Gravity.smooth_mask` | [Statement 30](../../theory/Gpt/GravityWitness.lean#L50) |
| `Gravity.ThinStrip.tiny_mask` | [Statement 31](../../theory/Gpt/RootSmall.lean#L62) |
| `Gravity.Parallel.simultaneous_example_L1` | [Statement 32](../../theory/Gpt/RootDirectional.lean#L29) |
| `Gravity.Parallel.fixed_plane_iff` | [Statement 33](../../theory/Gpt/GravityAuditPlane.lean#L118) |
| `Gravity.Parallel.fixed_plane_obstruction` | [Statement 34](../../theory/Gpt/GravityAuditPlane.lean#L100) |
| `Gravity.Parallel.dosly_system` | [Statement 35](../../theory/Gpt/GravityDoslyGlobal.lean#L40) |
| `Gravity.Parallel.strict_iff` | [Statement 36](../../theory/Gpt/GravitySpectralSharp.lean#L91) |
| `Gravity.Parallel.strict_L1_iff` | [Statement 37](../../theory/Gpt/RootSpecSharp.lean#L39) |
| `Gravity.Parallel.cut_neBot_iff_cofinal` | [Statement 38](../../theory/Gpt/GravityAuditCofinal.lean#L16) |
| `Gravity.Parallel.global_pair_iff_target` | [Statement 39](../../theory/Gpt/GravityAuditClassification.lean#L37) |
| `Gravity.Parallel.directional_iff` | [Statement 40](../../theory/Gpt/RootDirectional.lean#L48) |
| `Gravity.Parallel.dosly_bilateral` | [Statement 41](../../theory/Gpt/GravityBilateral.lean#L67) |
| `Gravity.Parallel.FixedPlaneSplit` | [Statement 42](../../theory/Gpt/GravityAuditPlane.lean#L53) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
