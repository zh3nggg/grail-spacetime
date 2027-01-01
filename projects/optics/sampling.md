# Which endpoint samples force focusing?

**A covering criterion for the Raychaudhuri equation and its change under a local curvature bound**

Suppose we can integrate curvature from $-u$ to $v$ only for certain pairs $(u,v)$. A common clock gives a curve of pairs. Separate uncertainties in the two cutoffs give rectangles. Even if both cutoffs go to infinity, a sequence of positive readings can coexist with a nonzero tidal field and no conjugate points.

Here is a test that uses only the permitted pairs. Try to intercept every sufficiently late pair by marking a closed set of finite length on each of two copies of the real line. A pair is intercepted if **either** endpoint is marked. If this is impossible, an asymptotically nonnegative lower bound on the readings forces focusing for every nonzero continuous symmetric tidal field. If it is possible, smooth isotropic examples defeat the test. A uniform local $L^1$ bound on the negative part of the trace changes the answer. One must then limit how many intervals may be marked in each unit cell.

We prove both criteria, compute the exact cost of marking a monotone path and separate two orders of quantifiers for interval averages. The last separation occurs on a complete generic null geodesic of a smooth four-dimensional plane wave.

## 1. What a sample says

Let $\Gamma\subseteq\mathbb R^2$ be any relation and put $\Gamma_r=\Gamma\cap[r,\infty)^2$. We call $\Gamma$ cofinal if every $\Gamma_r$ is nonempty. We impose no measurability on $\Gamma$. For a continuous real function $R$ write

$$
 I_R(u,v)=\int_{-u}^{v} R(t)\,dt .
$$

The sampled lower bound means
$$
 \forall\varepsilon>0\quad\exists r\quad
 \forall (u,v)\in\Gamma_r,\qquad I_R(u,v)\ge-\varepsilon . \tag{1}
$$
This definition uses only finite integrals. It does not require either one-sided improper integral to exist. An empty tail makes (1) vacuous.

Fix a real $m>0$. Our optical data are continuous $R,Q$ and a differentiable $\theta$ on the whole line satisfying
$$
 \theta'=-R-Q,\qquad \theta^2\le mQ.
 \tag{2}
$$
For a symmetric optical matrix $B$ on an $m$-dimensional parallel screen, these equations follow from $B'=-B^2-D$ with $\theta=\operatorname{tr}B$, $Q=\operatorname{tr}(B^2)$ and $R=\operatorname{tr}D$. In particular $Q\ge0$. In the scalar theorem $m$ need not be integral. Write $J_a=\int_{-a}^a Q$.

A **strip cover** of a relation consists of closed $A,B\subseteq\mathbb R$ of finite Lebesgue measure such that every pair satisfies $u\in A$ or $v\in B$. A relation *passes the strip test* if no tail admits such a cover.

**Theorem 1 (endpoint criterion).** The following statements are equivalent.

1. $\Gamma$ passes the strip test.
2. For every solution of (2), every $a,r\in\mathbb R$ and every $b>-J_a$, some $(u,v)\in\Gamma_r$ has $I_R(u,v)<b$.
3. For each fixed continuous $R$, if $I_R\ge b$ on $\Gamma_r$, then for each $a\ge0$ and $\varepsilon>0$ there is $L\ge a$ such that **every** solution of (2) on **every** $[-T,T]$ with $T\ge L$ has $J_a<\varepsilon-b$.

For cofinal $\Gamma$ these are also equivalent to the assertion that (1) forces $R=0$ for every solution of (2). In the forward implication it forces $\theta=Q=R=0$. Part 2 uses oriented integrals, although $a\ge0$ suffices for the principal application. In part 3 the differential identity holds at the endpoints as well, with the functions defined on the line. The solutions on different intervals need not agree.

The formal statements are `Gravity.detects_iff`, `Gravity.finite_test_iff`, `Gravity.rigidity_iff` and `Gravity.Detects.rigidity`.

### The two exceptional sets

For $u,v\ge a$ integration gives
$$
 I_R(u,v)+J_a =
 \left[\theta(-u)-\int_a^u Q(-s)\,ds\right]+
 \left[-\theta(v)-\int_a^v Q(s)\,ds\right].
 \tag{3}
$$
Fix $c,d>0$. On $[a,\infty)$ put $z(t)=c+\int_a^t Q(-s)\,ds$. Where the left bracket is at least $c$ we have $\theta(-t)\ge z(t)>0$, and
$$
 \frac{d}{dt}\frac{-m}{z(t)}=\frac{mQ(-t)}{z(t)^2}\ge1 .
$$
The derivative is nonnegative elsewhere. Its integral on any initial segment is at most $m/c$. Continuity gives a closed exceptional set of length at most $m/c$. The right bracket gives a second set of length at most $m/d$. Thus
$$
 I_R(u,v)\ge c+d-J_a\quad\Longrightarrow\quad u\in A\ \text{or}\ v\in B,
 \qquad |A|\le m/c,\quad |B|\le m/d . \tag{4}
$$
Taking $c+d=b+J_a$ proves part 2 from part 1. Under (1), any $J_a>0$ gives a contradiction. Equation (2) then gives the three vanishing conclusions. The quantitative assertion is `Gravity.Optical.strip_bound`.

### A smooth example for every cover

Suppose a tail has a cover. Move the tail past $1$ and discard the unused parts of $A$ and $B$. Enclose the remaining closed sets in open neighborhoods of finite length contained in $(0,\infty)$. Choose smooth functions between zero and one supported there and equal to one on the marked sets. Reflect the first to the negative axis and subtract the second on the positive axis. Multiply the result by $h>0$ to obtain $\theta$.

Take $Q=\theta^2/m$ and $R=-\theta'-Q$. On the sampled tail, $\theta(-u)-\theta(v)\ge h$ while $\int_{\mathbb R}Q=O(h^2)$. Thus $I_R$ has a strictly positive uniform lower bound there for sufficiently small $h$. Both $\|\theta\|_\infty$ and $\|\theta\|_1$ can be made arbitrarily small. For a cofinal relation the strict lower bound itself proves $R\not\equiv0$. The construction is `Gravity.smooth_mask`. Closedness matters here because the prescribed plateaus must survive passage to limits.

## 2. A finite observation forces a conjugate point in a fixed window

The radius $L$ in Theorem 1 is chosen before the optical solution. To see why, put
$$
 F(u)=\int_{-u}^0R,\qquad G(v)=\int_0^vR .
$$
Suppose $F+G\ge b$ on $\Gamma_r$. Fix $k,\eta>0$ and start both half-lines at $\max(r,a)$. Call a level ample for a function if its closed superlevel set has length greater than $k$ on some finite initial interval. For every $x$, either $x$ is ample for $F$ or $b-x$ is ample for $G$. Otherwise two closed sets of length at most $k$ would cover a tail.

There are ample levels $x,y$ for the two functions with $x+y\ge b-\eta$. Indeed, very low levels are ample by continuity on compact intervals. Starting at a low ample level for $F$, move up in steps of $\eta$. At the first failure, use the preceding level and the complementary level for $G$ at failure. If there is no failure, keep any ample level of $G$ and go high enough for $F$. This is `Gravity.ample_pair`.

Take $\eta=\varepsilon/2$, $c=d=\varepsilon/4$ and $k>4m/\varepsilon$. Choose $L$ large enough to contain both finite witnesses. If $J_a\ge\varepsilon-b$, every pair in the product of those two superlevel sets satisfies the left side of (4). Neither factor fits in its exceptional set. This is impossible. The product need not lie in $\Gamma$ because the inequality on it follows from the two primitive levels. For a finite solution, `Gravity.Slab.completion` permits using (4) after extending the optical data with a possibly different $R$ outside the slab. All the cuts used in the contradiction lie inside it. Restricting a global solution proves the converse implication from part 3 to part 2 for $a\ge0$, and $J_a\le J_0$ when $a<0$.

A useful precedent for working inside a long finite segment is the vacuum estimate $\int_{s_0}^{s_2}|H|^2\,ds\le 2/s_0+2/(\ell-s_2)$ for an optical matrix launched at the vertex. It motivates keeping the inner interval fixed while the ends recede. Here the prescribed trace can have either sign and only its sampled integrals constrain the result. [*Vacuum gravitational collapse VI*, proof of “Limit of long segments without conjugate points”](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-VI-Black-hole-formation-and-the-concealment-of-vacuum-singularities-December-30-2026/build/main.tex#L7720-L7764) · [TeX source, lines 7720–7764](https://raw.githubusercontent.com/openai/math/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-VI-Black-hole-formation-and-the-concealment-of-vacuum-singularities-December-30-2026/build/main.tex)

**Theorem 2 (trace and focusing).** Fix any positive integer $n$. Passing the strip test is equivalent to the following universal assertion. If $D: \mathbb R\to\operatorname{Sym}_n(\mathbb R)$ is continuous, $D\not\equiv0$ and $R=\operatorname{tr}D$ satisfies (1), then
$$
 \exists L>0\quad\forall q<-L\quad
 \exists s\in[-L,L]\quad q,s\ \text{are conjugate for }Y''+D Y=0 .
 \tag{5}
$$
Conjugacy means that a nonzero vector solution vanishes at both times. The segment formulation requires continuity at the endpoints and the differential equation in the interior. The nontriviality condition is on the full matrix. It permits an identically zero trace.

For the proof, launch the matrix solution $Y(q)=0$, $Y'(q)=I$. If no point of the window is conjugate to $q$, then $Y$ is invertible there. Its conserved Wronskian makes $B=Y'Y^{-1}$ symmetric. Hence (2) holds with $m=n$. A nonzero entry of $D$ has a fixed sign and magnitude at least $c>0$ on some $[t,t+3s]$ with $s>0$. Choose a core $[-a,a]$ containing this interval. After changing signs if necessary the corresponding entry $f$ of $B$ satisfies $f^2\le nQ$ and $f'\le-c+Q$ there. Consequently
$$
 J_a\ \ge\ \min\{s(cs/4)^2/n,\ cs/4\}.
$$
Indeed, a smaller integral gives a point with $|f|<cs/4$ in each of the first and last thirds, contradicting the integrated derivative bound. Taking $b$ close to zero from below in part 3 rules this out for all sufficiently large windows. Conversely the smooth example gives $D=(R/n)I$ and the positive scalar solution $\exp(\int_0^t\theta/n)$. Dividing by this solution reduces a second solution to a constant plus a multiple of a strictly increasing primitive, which precludes two zeros. For a relation with an empty tail any nonzero disconjugate example suffices, for instance $D=-I$.

See `Gravity.Probe.local_bound` and `Gravity.Parallel.fixed_window_iff`. This argument assumes a continuous symmetric screen coefficient. A spacetime interpretation requires identifying that coefficient with the tidal operator along the chosen ray.

## 3. Paths and rectangles

**Theorem 3 (price of a path).** Let $U,V$ be nondecreasing $C^1$ functions on $[0,\infty)$ tending to $+\infty$, and let $\Gamma=\{(U(s),V(s)):s\ge0\}$. Initial values may be arbitrary and the functions can have plateaus. Then
$$
 \inf_{\substack{A,B\ {\rm closed}\\
 U(s)\in A\ \lor\ V(s)\in B\ \ \forall s\ge0}}
 (|A|+|B|)
 =\int_0^\infty \min(U',V')\,ds .
 \tag{6}
$$
The infimum uses the entire path and permits infinite cost. The strip test, and equivalently the universal assertion (5) with the lower bound along this path, holds exactly when
$$
 \int_0^\infty \frac{U'V'}{U'+V'}\,ds=\infty ,
 \tag{7}
$$
where the integrand is zero at a simultaneous stop.

Monotone change of variables gives the lower bound in (6) by charging each parameter value to a coordinate that covers it. Assigning each value to the slower coordinate, breaking ties on one side, attains the other bound for measurable marks. To obtain the closed infimum, enlarge those marks to open sets at arbitrarily small extra cost, pull them back to the half-line and shrink the resulting two-set cover to a closed cover. Both coordinate maps take closed subsets of the half-line to closed sets because they tend to infinity. A bounded initial segment can always be marked at finite cost. Finally the integrand in (7) lies between one half and one times the slower speed. See `Gravity.half_path_formulas`, `Gravity.half_path_detects_iff_lintegral` and `Gravity.Parallel.half_path_focus_iff`.

The weight in (7), the forward implication for optical data and the danger of alternating the moving endpoint are explicit in Zhang and Zhou. Their proof estimates the derivative of accumulated optical energy along a prescribed path. Here (6) gives a converse for each individual path and embeds it in a criterion that needs no parametrization. The independent-cutoff obstruction in four-dimensional flat and open FRW cosmology also has a separate geometric derivation. [Zhang and Zhou, Proposition 1 and Appendix B](https://arxiv.org/pdf/2608.29556v4#page=15) · [Their alternating example](https://arxiv.org/pdf/2608.29556v4#page=16) · [Burwig and Easson, Theorem 1](https://arxiv.org/pdf/2605.18965v2#page=5)

For a union $\bigcup_j S_j\times T_j$ of closed products, suppose each of the two families is locally finite and pairwise disjoint up to null sets. The union has a strip cover exactly when $\sum_j\min(|S_j|,|T_j|)<\infty$. A product forces one whole factor into its mark. Conversely choose the cheaper factor in each product and use local finiteness for closedness. This is `Gravity.boxTrace_closedStrip_iff`. It applies to a whole family, while the focusing criterion tests every tail.

## 4. The endpoint of local integrability

Write $R_-=\max\{-R,0\}$ and
$$
 \mathcal U(W)=\sup_{0\le b-a\le1}\int_a^b W(t)\,dt .
$$
A **grid** on one half-line consists of at most $K$ closed intervals in each $[j,j+1]$, $j=0,1,\ldots$, for one fixed finite $K$. Singletons are allowed. The sum of the lengths of all these intervals must be finite. A grid cover marks one grid on each side, with possibly different bounds on their counts. As before, hitting either side suffices.

**Theorem 4 (local $L^1$ criterion).** Suppose we restrict parts 2 and 3 of Theorem 1 and the universal assertion in Theorem 2 to profiles with $\mathcal U(R_-)<\infty$. Each restricted assertion is equivalent to the absence of a grid cover on every tail. In part 3 the bound is on the given whole-line $R$. For cofinal $\Gamma$, the same criterion characterizes scalar rigidity even with any prescribed bound $\mathcal U(R_-)\le C$, $C>0$, or the stronger bound $\mathcal U(|R|)\le C$.

These assertions are `Gravity.detectsL1_iff`, `Gravity.finite_testL1_iff`, `Gravity.Parallel.fixed_windowL1_iff`, `Gravity.rigidityNegL1_iff` and `Gravity.rigidityL1_iff`.

**From length to a bound on the number of intervals.** Suppose $I_R\ge b$ on a sampled tail. For every $d>0$ the relation
$$
 \{(x,y): F(x)+G(y)\ge b-4d\}
$$
passes the ordinary strip test if the original relation passes the grid test. To prove this, assume a closed strip cover $A,B$ of the displayed relation beyond some depth $s$. Let $p$ be the supremum of $F$ on the unmarked part of $[s,\infty)$. This set is nonempty, and any unmarked point on the other side gives a finite upper bound. Then $G\le q=b-4d-p$ off $B$ beyond $s$. Each sufficiently late sampled pair has $F\ge p+2d$ or $G\ge q+2d$.

In each unit cell group the high points of $F$ according to the cumulative integral of $R_-(-t)$ from the cell's left end, in bins of size $d$. There are boundedly many bins. Between two high points of one bin the primitive can drop by at most $d$. Their entire closed hull lies in $A$, using continuity for limiting endpoints. Hulls for ordered bins have disjoint interiors, or one may simply bound their total length by the fixed count times the length of $A$ in the cell. The same argument applies to $G$ and $B$. This gives a grid cover, a contradiction. Letting $d$ be arbitrarily small now transfers the bounds from Theorem 1. See `Gravity.relaxed_cut`.

**The converse.** Place a smooth bump of height one over each marked interval, with summable extra widths and uniformly bounded variation per bump. The count bound gives uniformly bounded variation per unit interval for the sum. The square of the sum is integrable because the overlap is bounded and the total support length is finite. Reflect and subtract the two sums as in Section 1. Multiplication by $h$ yields a gain of at least $h$ in the endpoint term, total quadratic cost $O(h^2)$ and $\mathcal U(|R|)=O(h)+O(h^2)$. This proves the claimed sharpness even at arbitrarily small positive $C$. See `Gravity.ThinStrip.tiny_mask`.

The two tests differ on a countable diagonal schedule. In cell $j$ sample $(t,t)$ for
$$
 t=j+\frac{\ell}{k+2},\qquad 0\le k\le j,\qquad 1\le\ell\le k+1 .
$$
The set of all times is closed and null. Given two grids with a total of $k$ slots per cell, eventually every slot has length less than $1/(k+2)$. In each such cell with $j\ge k$, there are $k+1$ points spaced by $1/(k+2)$. At least one escapes. See `Gravity.Burst.strict` and `Gravity.Burst.strict_matrix`.

**Above $L^1$.** For any real $p>1$, $\mathcal U(R_-^p)<\infty$ makes every cofinal relation sufficient for the scalar rigidity conclusion. More generally, the proof uses a bound on a continuous cost $P(R_-)$ with $x\le K_\eta+\eta P(x)$ for every $x\ge0$, with a suitable finite $K_\eta$ for each $\eta>0$. Integrating shows that negative increments of the signed integral tend uniformly to zero with interval length. See `Gravity.ShortLower.of_penalty` and `Gravity.Optical.rigidity_of_power`.

## 5. Which interval width may shrink?

Write $H(\varepsilon,d,r)$ when there exist $u,v>r$ such that $I_R(x,y)\ge-\varepsilon$ throughout $[u,u+d]\times[v,v+d]$. Consider the two statements
$$
\begin{aligned}
 &\forall\varepsilon>0\quad\exists d>0\quad\forall r\quad H(\varepsilon,d,r), &&\text{uniform width},\\
 &\forall\varepsilon>0\quad\forall r\quad\exists d>0\quad H(\varepsilon,d,r), &&\text{variable width}.
\end{aligned}
\tag{8}
$$
These are exactly the corresponding formulations with intervals strictly before and after any prescribed pair of affine times $t_1<t_2$. For continuous $R$ the second is equivalent to finding a single successful pair beyond every depth at every tolerance. Use half the tolerance at that pair and continuity. The first forces rigidity under (2) by (4), since two finite-length marks cannot contain a whole side of fixed length far out. See `Gravity.uniformWidth_iff_affine`, `Gravity.variableWidth_iff_affine`, `Gravity.variableWidth_iff_farPairs` and `Gravity.Optical.rigid_of_uniformWidth`.

A quantitative way to recover uniform control is to suppose that for each $\eta>0$ there are $d>0$ and $r$ such that whenever $u>r$ and $u\le x\le u+d$,
$$
 \int_{-x}^{-u}R\ge-L-\eta,\qquad
 \int_u^x R\ge-P-\eta .
$$
Then for any $b>L+P-J_a$, **every** sufficiently late pair has $I_R<b$. Otherwise a late value at least $b$ would propagate outwards to a rectangle of fixed width above the threshold in (4). In particular variable width implies $J_a\le L+P$ for every core. Zero losses follow from a uniform lower bound on $R$, or from the superlinear control above. A uniform upper bound also upgrades variable width to uniform width by shrinking the two integration ends inwards. See `Gravity.Optical.uniform_cut`, `Gravity.Optical.loss_budget`, `Gravity.FarPairs.uniform_of_tail_lower` and `Gravity.VariableWidth.uniform_of_upper`.

**Theorem 5 (a complete ray separating the two statements).** Given any $C>0$, there is a smooth metric on $\mathbb R^4$
$$
 ds^2=-2\,du\,dv+dx^2+dy^2+k(u)(x^2+y^2)\,du^2
$$
whose complete affine null ray $\gamma(t)=(t,0,0,0)$ satisfies the null generic condition and has no conjugate pair. Along that ray $R=\operatorname{Ric}(\dot\gamma,\dot\gamma)=-2k$ is smooth with $\mathcal U(|R|)\le C$. It satisfies variable width, fails uniform width and is unbounded both above and below.

Use the squares $[j,j+2^{-j}]^2$ in Theorem 4. One slot per cell suffices. The construction gives positive sampled cuts and a positive scalar Jacobi solution for $m=2$. With $k=-R/2$ the transverse Jacobi equations on the ray are $X''=kX$. Both remaining components have vanishing second derivative. Thus even a four-component Jacobi field continuous at the endpoints and satisfying the equation only in the interior cannot be nonzero with two zeros. A component of the antisymmetrized generic curvature tensor is nonzero where $k\ne0$. The metric, inverse, signature, affine equation and ray assertions are included in `Gravity.Wave.tiny_variable_width`. For the plane-wave curvature convention see [Harte and Drivas, Section II](https://arxiv.org/pdf/1202.0540#page=4).

**Relation to the earlier example.** The shrinking plateaus in [Zhang and Zhou, Appendix B.1, (B7)](https://arxiv.org/pdf/2608.29556v4#page=16) already give a route to this phenomenon. Here is our inference from their construction. Scale their expansion by $h>0$ and take $R=-(h\Theta)'-(h\Theta)^2/2$. The opposite plateaus give a gain of at least $2h-h^2$ on the selected cuts. Each unit interval meets a bounded number of spikes of uniformly bounded variation, so the local absolute integral is $O(h)+O(h^2)$. The positive solution is $\exp(\int h\Theta/2)$. Thus the small local bound alone should not be read as a separate priority claim. The covering tests address general endpoint relations.

The order of the quantifiers in (8) matters when comparing published statements. Penrose, Sorkin and Woolgar, and later de Aguiar Alves, Landulfo and Costa, put a positive width before the arbitrary pair of times. [Focusing Theorem 2 as quoted on page 7](https://arxiv.org/pdf/gr-qc/9301015v2#page=7) · [Theorem 1, equation (18)](https://arxiv.org/pdf/2408.00154v3#page=5)

Cameron's Theorem 5.1 puts the width after the pair of times. The surrounding discussion asks for finite continuous curvature along the ray and gives a $C^2$ metric as sufficient regularity. Read with pointwise finiteness, that single-geodesic implication is contradicted by Theorem 5. A global bound would exclude the example. This comparison concerns the displayed focusing hypothesis on one geodesic. It makes no claim about a mass theorem with additional global assumptions. [Cameron, Section 5, equation (48)](https://link.springer.com/article/10.1007/s00023-022-01240-7#Sec5)

Both versions are attributed in later accounts to Borde. We compare the cited formulations directly and leave the exact wording of the original unassigned. [Borde, *Geodesic focusing, energy conditions and singularities*](https://doi.org/10.1088/0264-9381/4/2/015)

The statements throughout concern Ricci or screen curvature. Interpreting them as averaged stress-energy conditions requires an additional relation between curvature and matter. The example imposes neither a vacuum field equation nor a condition on every complete causal geodesic.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.detects_iff` | [Statement 1](../../theory/Gpt/GravityWitness.lean#L117) |
| `Gravity.finite_test_iff` | [Statement 2](../../theory/Gpt/GravityFiniteTest.lean#L66) |
| `Gravity.rigidity_iff` | [Statement 3](../../theory/Gpt/GravityWitness.lean#L129) |
| `Gravity.Detects.rigidity` | [Statement 4](../../theory/Gpt/GravityOptical.lean#L109) |
| `Gravity.Optical.strip_bound` | [Statement 5](../../theory/Gpt/GravityOptical.lean#L66) |
| `Gravity.smooth_mask` | [Statement 6](../../theory/Gpt/GravityWitness.lean#L50) |
| `Gravity.ample_pair` | [Statement 7](../../theory/Gpt/GravityLevels.lean#L64) |
| `Gravity.Slab.completion` | [Statement 8](../../theory/Gpt/GravitySlab.lean#L24) |
| `Gravity.Probe.local_bound` | [Statement 9](../../theory/Gpt/GravityProbe.lean#L75) |
| `Gravity.Parallel.fixed_window_iff` | [Statement 10](../../theory/Gpt/GravityFocus.lean#L100) |
| `Gravity.half_path_formulas` | [Statement 11](../../theory/Gpt/GravityAuditHalfLine.lean#L61) |
| `Gravity.half_path_detects_iff_lintegral` | [Statement 12](../../theory/Gpt/GravityAuditHalfLine.lean#L122) |
| `Gravity.Parallel.half_path_focus_iff` | [Statement 13](../../theory/Gpt/GravityPathFocus.lean#L15) |
| `Gravity.boxTrace_closedStrip_iff` | [Statement 14](../../theory/Gpt/GravityAuditBoxes.lean#L83) |
| `Gravity.detectsL1_iff` | [Statement 15](../../theory/Gpt/RootDichotomy.lean#L34) |
| `Gravity.finite_testL1_iff` | [Statement 16](../../theory/Gpt/RootFinite.lean#L31) |
| `Gravity.Parallel.fixed_windowL1_iff` | [Statement 17](../../theory/Gpt/RootEndpoint.lean#L34) |
| `Gravity.rigidityNegL1_iff` | [Statement 18](../../theory/Gpt/RootDichotomy.lean#L76) |
| `Gravity.rigidityL1_iff` | [Statement 19](../../theory/Gpt/RootDichotomy.lean#L66) |
| `Gravity.relaxed_cut` | [Statement 20](../../theory/Gpt/RootClosure.lean#L50) |
| `Gravity.ThinStrip.tiny_mask` | [Statement 21](../../theory/Gpt/RootSmall.lean#L62) |
| `Gravity.Burst.strict` | [Statement 22](../../theory/Gpt/RootSpacing.lean#L68) |
| `Gravity.Burst.strict_matrix` | [Statement 23](../../theory/Gpt/RootSpacing.lean#L72) |
| `Gravity.ShortLower.of_penalty` | [Statement 24](../../theory/Gpt/RootIntegrability.lean#L38) |
| `Gravity.Optical.rigidity_of_power` | [Statement 25](../../theory/Gpt/RootIntegrability.lean#L68) |
| `Gravity.uniformWidth_iff_affine` | [Statement 26](../../theory/Gpt/GravityAuditWidths.lean#L54) |
| `Gravity.variableWidth_iff_affine` | [Statement 27](../../theory/Gpt/GravityAuditWidths.lean#L67) |
| `Gravity.variableWidth_iff_farPairs` | [Statement 28](../../theory/Gpt/GravityAuditWidths.lean#L167) |
| `Gravity.Optical.rigid_of_uniformWidth` | [Statement 29](../../theory/Gpt/GravityAuditWidths.lean#L123) |
| `Gravity.Optical.uniform_cut` | [Statement 30](../../theory/Gpt/RootDefect.lean#L14) |
| `Gravity.Optical.loss_budget` | [Statement 31](../../theory/Gpt/RootDefect.lean#L40) |
| `Gravity.FarPairs.uniform_of_tail_lower` | [Statement 32](../../theory/Gpt/RootSpread.lean#L61) |
| `Gravity.VariableWidth.uniform_of_upper` | [Statement 33](../../theory/Gpt/GravityAuditWidths.lean#L211) |
| `Gravity.Wave.tiny_variable_width` | [Statement 34](../../theory/Gpt/RootDyadic.lean#L30) |
| `Gravity.Optical` | [Statement 35](../../theory/Gpt/GravityOptical.lean#L14) |
| `Gravity.SampledANCC` | [Statement 36](../../theory/Gpt/GravityOptical.lean#L106) |
| `Gravity.ClosedStrip` | [Statement 37](../../theory/Gpt/GravitySampling.lean#L13) |
| `Gravity.ThinStrip` | [Statement 38](../../theory/Gpt/RootGrid.lean#L23) |
| `Gravity.Parallel.FixedWindow` | [Statement 39](../../theory/Gpt/GravityFocus.lean#L20) |
| `Gravity.Parallel.FixedWindowL1` | [Statement 40](../../theory/Gpt/RootFocus.lean#L43) |
| `Gravity.Wave.generic` | [Statement 41](../../theory/Gpt/GravityWaveGeometry.lean#L50) |
| `Gravity.Wave.hasConjugates` | [Statement 42](../../theory/Gpt/GravityWaveGeometry.lean#L35) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
