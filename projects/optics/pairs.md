# Which affine origins give positive or zero readings?

**Affine origins II. Joint classification of the strict and weak sign sets**

Choose an affine origin on a null geodesic and integrate its tidal matrix over intervals extending farther and farther in both directions. The two distances from the origin may differ. Follow one ordered eigenvalue of the integrals and take its lower limit. Which origins give a positive answer, which give exactly zero, and which give a negative answer?

For example, start with the middle-thirds Cantor set. Give $1/4$ a positive reading, zero to every other point of the set except the endpoints of its construction intervals, and negative readings to the endpoints and to every point off the set. One smooth plane wave realizes these three instructions along a single ray. In **every** realization some endpoints must have negative readings arbitrarily close to zero.

We give an exact criterion for prescribing the three regions, including a test for when the negative readings can be kept uniformly away from zero. The same sequence of radii works for every admissible prescription.

## 1. Two sets from one observation

Let $D\colon\mathbb R\to\operatorname{Sym}_n(\mathbb R)$ be continuous, $n\ge1$. Call $D$ disconjugate if the only $C^2$ solution on $\mathbb R$ of $y''+Dy=0$ vanishing at two distinct points is the zero solution. Put
$$
 K=\bigcap_{t\in\mathbb R}\ker D(t),\qquad d=\dim K .
$$
Fix a rank $1\le k\le n$, in decreasing order with multiplicity. Choose any relation $\Gamma\subseteq\mathbb R^2$ for which $\Gamma_r=\Gamma\cap[r,\infty)^2$ is nonempty for every real $r$. We call such a schedule cofinal. For an origin $x$, set
$$
 M_x(u,v)=\int_{x-u}^{x+v}D(t)\,dt,\qquad
 L_k(x)=\sup_r\inf_{(u,v)\in\Gamma_r}\lambda_k\bigl(M_x(u,v)\bigr).
 \tag{1}
$$
These are the observations of [Part I](origins.md). We translate every interval in the same schedule, keeping the affine scale fixed. All pairs enter (1), even for nonmeasurable $\Gamma$. A tail threshold may depend on $x$. A sign assigned to an origin refers to its lower limit, which may be infinite. Write
$$
 A=\{x:L_k(x)>0\},\qquad B=\{x:L_k(x)\ge0\}.
 \tag{2}
$$
The zero set is $B\setminus A$. We assume $d<k$ in the classification. If $d\ge k$, every integral already has a kernel of dimension at least $k$, so $B=\mathbb R$.

An $F_\sigma$ set is a countable union of closed sets, and an $F_{\sigma\delta}$ set is a countable intersection of $F_\sigma$ sets. Write $\mathcal E$ for the sets covered by countably many closed sets of Lebesgue measure zero. A set in $\mathcal E$ may be a proper subset of every null $F_\sigma$ set covering it.

**Theorem 1 (joint classification).** For fixed $n,k$, the sets $A,B\subseteq\mathbb R$ occur in (2) for some cofinal schedule and some continuous symmetric disconjugate $D$ with $d<k$ if and only if
$$
 A\subseteq B,\qquad A\in F_\sigma,\qquad
 B\in F_{\sigma\delta}\cap\mathcal E.
 \tag{3}
$$
In particular, $A$ is itself a null $F_\sigma$ set.

For the converse, choose **any** null $F_\sigma$ set $Z\supseteq B$ and real numbers $a>0>b$. Use only the schedule
$$
 (u,v)=(c_m,c_m),\qquad c_m=m^2+m+2,\qquad m=0,1,\ldots .
 \tag{4}
$$
One smooth disconjugate profile $D=RI_n$ with $K=\{0\}$ realizes the following table simultaneously for every origin and every rank $1\le l\le n$.

| Origin | Behavior of $\lambda_l(M_x(c_m,c_m))$ |
|---|---|
| $x\in A$ | Converges to $a$ |
| $x\in B\setminus A$ | Lower limit $0$ |
| $x\in Z\setminus B$ | Lower limit in $[b,0)$ |
| $x\notin Z$ | Lower limit $b$ |

Every rank has canonical level $b$ in the sense of Part I, Section 2. In that limit the two endpoint distances tend independently to infinity. For each neighborhood of $b$ one may discard a closed set of finite Lebesgue measure in each endpoint variable. Formula (1) retains all the scheduled pairs. The table leaves upper limits off $A$ unspecified. The profile may depend on $n,A,B,Z,a,b$.

The equivalence is `Gravity.Parallel.origin_pair_classification`. Lean uses index $j=k-1$, so $d<k$ is written $d\le j$. The four rows are encoded in `Gravity.Parallel.OriginTable`.

## 2. Necessity and the size of the negative gap

For every real $t$ one has
$$
 \{L_k>t\}=\bigcup_{m\ge0}\ \bigcap_{(u,v)\in\Gamma_m}
 \left\{x:\lambda_k\bigl(M_x(u,v)\bigr)\ge t+\frac1{m+1}\right\}.
 \tag{5}
$$
Indeed, a lower limit above $t$ gives a positive margin on a tail. Increase $m$ to reach that tail and fit $1/(m+1)$ inside the margin. The reverse implication follows directly from (1). For each pair the integral varies continuously in $x$, as does each ordered eigenvalue, even at crossings. The inner intersection in (5) is closed regardless of its cardinality. Hence $A$ is $F_\sigma$ and
$$
 B=\bigcap_{j\ge0}\{L_k>-1/(j+1)\}
 \tag{6}
$$
is $F_{\sigma\delta}$.

So far there has been no use of disconjugacy. The spectral input from Part I, Section 3, is that for a disconjugate system, outside a set in $\mathcal E$ the canonical spectrum is a cluster point of the raw observations. Its $k$th coordinate is strictly negative when $d<k$. The lower limit is at most that coordinate, which puts $B$ in $\mathcal E$ and proves necessity in (3).

**Theorem 2 (uniform negative margin).** Under the model assumptions of Theorem 1 there is a realization with
$$
 \exists\delta>0\quad\forall x\notin B,\qquad L_k(x)\le-\delta
 \tag{7}
$$
if and only if $A\subseteq B$ and **both** sets are null $F_\sigma$ sets.

More precisely, suppose the actual set $B$ of a record (1) is not $F_\sigma$. For every $F_\sigma$ set $H\supseteq B$ and every $t<0$ there is some $x\in H$ with
$$
 t<L_k(x)<0.
 \tag{8}
$$
This last assertion needs neither disconjugacy nor a bound on $d$.

**Proof.** If (8) failed, $B=H\cap\{L_k>t\}$ would be $F_\sigma$ by (5). In particular (7) makes $B$ an $F_\sigma$ set by taking $H=\mathbb R$. Necessity now follows from Theorem 1. Conversely take $Z=B$ in that theorem and choose $b=-\delta$ for any desired $\delta>0$. This gives the same negative lower limit at every point off $B$. The formal results are `Gravity.Parallel.margin_classification` and `Gravity.Parallel.near_misses`.

**The opening example.** Write $C$ for the middle-thirds Cantor set and $P$ for the countable set of endpoints of all its construction intervals. Take $B=C\setminus P$ and $A=\{1/4\}$. The expansion $1/4=(0.020202\ldots)_3$ gives $A\subset B$. The set $B$ is a $G_\delta$ set, hence $F_{\sigma\delta}$, contained in the closed null set $C$. It cannot be $F_\sigma$. Each closed subset of $B$ has empty interior relative to $C$, since $P$ is dense there. Each singleton in $P$ also has empty relative interior. An $F_\sigma$ representation of $B$ would contradict the Baire category theorem in $C$. Apply Theorem 1 with $Z=C$ and (8) with $H=C$. Thus even inside this null cover no uniform negative gap is possible.

## 3. A common starting time for countably many tests

Write $s_m(x)=c_m-x$. A selector for a set $E$ is a smooth $f\colon\mathbb R\to[0,1]$ with $f(1)=1$ such that
$$
 \begin{aligned}
 x\in E&\ \Longrightarrow\ f(s_m(x))=1\quad\text{eventually},\\
 x\notin E&\ \Longrightarrow\ f(s_m(x))=0\quad\text{infinitely often}.
 \end{aligned}
 \tag{9}
$$

**Synchronization lemma.** Let $A$ and all $E_j$ be $F_\sigma$ sets with $A\subseteq E_j$ for every $j\ge0$. There exist selectors $f_j$ for $E_j$ such that
$$
 \forall x\in A\ \exists m_0(x)\ \forall m\ge m_0(x)\ \forall j\ge0,
 \qquad f_j(s_m(x))=1.
 \tag{10}
$$
There is no measure hypothesis in this lemma. Choosing selectors independently in (9) would only give a starting time depending on both $x$ and $j$. The assertion is `Gravity.Origin.synchronized_gates`.

**Proof.** Recall the construction in Part I, Section 5. For $E=\bigcup_i C_i$ with $C_i$ closed, choose continuous $q_i\colon\mathbb R\to[0,1/4]$ with zero set $C_i$, for example truncated distance, or the constant $1/4$ if $C_i$ is empty. Set
$$
 r_m(x)=\min_{0\le i\le m}\{i+m q_i(x)\}.
$$
At step $m$ mark for value one those $x$ with $x\in C_i$ and $r_m(x)=i$ for some $i\le m$. Mark for zero those with $r_m(x)\in[i+1/4,i+3/4]$ for some $i\le m$. These two sets are closed and disjoint. A point in $E$ eventually receives the first mark, since its first witnessing index eventually wins the minimum. At a point off $E$, $r_m(x)$ tends to infinity, and $r_{m+1}(x)\le r_m(x)+1/4$ by reusing a minimizing index. First crossings of $i+1/4$ therefore give arbitrarily late zero marks.

For each type of mark, retain $|x|\le m$ and send $x$ to $s_m(x)$. The images lie in disjoint intervals $[m^2+2,(m+1)^2+1]$ separated by gaps of one. Each family is locally finite. The two unions are thus closed and disjoint, and the point $1$ can be added to the first. Smooth separation gives (9) while retaining every prescribed mark.

Write $A=\bigcup_i K_i$ with $K_i$ closed. In the list for $E_j$ first put
$$
 K_0,K_1,\ldots,K_{j-1},
$$
followed by any complete closed-set representation of $E_j$. Use the same functions $q_i$ for these initial entries in every list containing them. This preserves $E_j$ because $A\subseteq E_j$.

Fix $x\in A$ and let $i$ be its first witness in the list for $A$. For all $j>i$, once $m\ge i$ the term with index $i$ equals $i$. Each earlier term $l+m q_l(x)$ eventually exceeds $i$, with the same bound on $m$ for all such $j$. Later terms are automatically larger. Requiring also $m\ge|x|$ gives the value one in every list with $j>i$. There are only finitely many $j\le i$, so their individual starting times in (9) have a finite maximum. This proves (10).

## 4. One smooth function with three behaviors

Assume (3). Write $B=\bigcap_{j\ge0}E_j$ with each $E_j$ of type $F_\sigma$. Take the synchronized selectors $f_j$ and a selector $f_A$ for $A$. Put $c=-b>0$ and $\Delta=a+c$.

Choose one more selector $f_Z$ for $Z$, with
$$
 f_Z(t)=0\quad(t\le0),\qquad \int_{\mathbb R} f_Z^2<\frac{c}{\Delta^2}.
 \tag{11}
$$
This is where the null cover matters. In the construction of Section 3 applied to $Z$ the entire closed set marked for one is null. It fits inside an open subset of $(0,\infty)$ of arbitrarily small measure disjoint from the set marked for zero. Smooth separation inside this open set gives (11).

Take a smooth $\chi\colon\mathbb R\to[0,1]$ equal to zero on $(-\infty,0]$ and one on $[1,\infty)$. Set
$$
 \begin{aligned}
 w_j&=2^{-j-1},\qquad e_j(t)=\chi(t-j)(1-f_j(t)),\\
 F(t)&=1-\sum_{j\ge0} w_j e_j(t),\qquad
 Q(t)=\prod_{j\ge0}(1-e_j(t)),\\
 H(t)&=f_Z(t)\bigl(cF(t)+a f_A(t) Q(t)\bigr),\qquad f(t)=H(t)/\Delta .
 \end{aligned}
 \tag{12}
$$
On any compact interval only finitely many $e_j$ can be nonzero. Thus all the functions are smooth and $F,Q$ take values in $[0,1]$. In particular $0\le f\le f_Z$ and $f(1)=1$.

The sum and product do different jobs. The sum makes late failures at high indices cheap. The product shuts off the positive contribution on the very sample that detects a failure. Two independent infinite sets of failure times might never meet.

Fix $x$ and abbreviate $s_m=s_m(x)$.

- If $x\in A$, (10) makes $F(s_m)=Q(s_m)=1$ eventually. Both $f_A(s_m)$ and $f_Z(s_m)$ are eventually one, giving $H(s_m)=\Delta$ eventually.
- If $x\in B\setminus A$, then $f_Z(s_m)=1$ eventually. Every fixed $e_j(s_m)$ eventually vanishes. After the first $N$ tests have settled, $1-F(s_m)\le2^{-N}$, so $F(s_m)\to1$. Hence $\liminf H(s_m)\ge c$. Infinitely many zeros of $f_A(s_m)$ give equality.
- If $x\notin B$, choose one $j$ with $x\notin E_j$. Infinitely often $f_j(s_m)=0$ and $s_m\ge j+1$. Then $e_j(s_m)=1$, so $Q(s_m)=0$ and $F(s_m)\le1-w_j$. We obtain $0\le\liminf H(s_m)\le c(1-w_j)<c$.
- If $x\notin Z$, infinitely many zeros of $f_Z(s_m)$ give $\liminf H(s_m)=0$.

This construction is `Gravity.Origin.blend`.

## 5. From the function to a tidal matrix

We use the energy calibration of Part I. Set
$$
 \psi(t)=f(t)f(2-t),\qquad
 p=\sqrt{\frac{c-\Delta^2\int_{\mathbb R}f^2}{\int_{\mathbb R}\psi^2}},
 \qquad
 \theta(t)=\Delta f(-t)+p\psi(t).
 \tag{13}
$$
Here $\psi(1)=1$ and $\psi$ vanishes outside $(0,2)$, so the denominator is finite and positive. The numerator is positive by (11) and $0\le f\le f_Z$. Since the two summands of $\theta$ have zero product everywhere,
$$
 \int_{\mathbb R}\theta^2=c,\qquad
 \theta(-1)=\Delta,\qquad \theta(t)=0\quad(t\ge2).
$$

Take $R=-\theta'-\theta^2$ and $D=RI_n$. To see disconjugacy directly, write $z=y'-\theta y$ for a solution $y$. Then $z'=-\theta z$ and $(y^\top z)'=\|z\|^2$. Two zeros of $y$ force $z=0$ between them, hence $y=0$ there and everywhere by uniqueness. Moreover,
$$
 \int_{-1}^2 R=\Delta-\int_{-1}^2\theta^2\ge a>0 ,
$$
so $K=\{0\}$ even when $B$ is empty.

For each fixed $x$, all sufficiently large $m$ give
$$
 \lambda_l\bigl(M_x(c_m,c_m)\bigr)
 =\theta(x-c_m)-\theta(x+c_m)-\int_{x-c_m}^{x+c_m}\theta^2
 =H(s_m(x))-c+o(1).
 \tag{14}
$$
This holds for every $l$. The four conclusions of Section 4 now yield exactly the table in Section 1. For the canonical level, allow the two endpoint distances to tend independently to infinity. For any $\epsilon>0$, the closed sets where $\theta(-u)\ge\epsilon$ or $\theta(v)\ge\epsilon$ have finite length in their respective variables. Outside them the boundary terms are small and the integral tends to $c$. The canonical level is therefore $-c=b$. This proves Theorem 1.

The simultaneous realization is `Gravity.Parallel.paired_profiles`. The version `Gravity.Parallel.paired_profiles_with_cut` also records the negative trace integral used below.

## 6. Geometric realization and related results

**One complete ray.** Use the smooth plane wave on $\mathbb R^{n+2}$ with metric
$$
 g=-2\,du\,dv+dz^\top dz-R(u)|z|^2\,du^2 .
$$
Along $\gamma(t)=(u,v,z)=(t,0,0)$ the parallel screen measures precisely $R(t)I_n$. The chosen ray is generic because $R$ is nonzero somewhere. Part I, Section 6, gives geodesic completeness and absence of conjugate pairs on all geodesics. In particular, if $du/dt=\alpha$, the transverse coefficient is $\alpha^2 R(u_0+\alpha t)I_n$ and $\alpha\theta(u_0+\alpha t)I_n$ is a global Riccati field for it. A parallel generator with $\alpha=0$ has zero tidal matrix. We prescribe the table on the chosen ray.

The source is signed. With zero cosmological constant, for each coupling $\kappa>0$ the unique smooth conserved source is $T=(nR/\kappa)\,du\otimes du$. Since $\theta(0)=\theta(2)=0$,
$$
 \int_0^2\operatorname{Ric}(\dot\gamma,\dot\gamma)\,dt
 =n\int_0^2R=-np^2\int_0^2\psi^2<0.
$$
By continuity there is a nonempty open interval $I\subset(0,2)$ on which $R<0$. At every point of the slab $u\in I$, we have $T(X,X)<0$ for every vector with $X^u\ne0$, so the pointwise null energy condition fails. The parallel null generators still have zero contraction. The construction provides no vacuum example or quantum state realizing the source.

The characterization for a complete ray in this class is `Gravity.Plane.observed_origin_pair_iff`, and the simultaneous realization is `Gravity.Plane.paired_wave`. The source statement is `Gravity.Plane.Brinkmann.source_of_negative_cut`.

**Continuous functions of an origin.** The descriptive complexity has classical precedents. Sierpiński's proof for convergence sets on the line separates eventual membership from infinitely many failures and uses a diagonal enumeration with decreasing amplitudes. His sequence for a prescribed $F_{\sigma\delta}$ set converges to zero there and diverges elsewhere. Taking the negatives of its absolute values already realizes the prescribed nonnegative lower-limit set for an unrestricted sequence of continuous functions. [Sierpiński, Lemma IV and its proof](https://matwbn.icm.edu.pl/ksiazki/fm/fm2/fm217.pdf#page=5) · [Final construction, pp. 47–49](https://matwbn.icm.edu.pl/ksiazki/fm/fm2/fm217.pdf#page=7)

Barabanov, Karpuk and Bykov state that a real function on a metric space is a pointwise upper limit of continuous functions precisely when its upper level sets $\{g\ge r\}$ are $G_\delta$. They attribute the equivalence to Remark 3 of Karpuk's 2014 paper. Changing sign, a real function is a pointwise lower limit of continuous functions if and only if its strict upper level sets are $F_\sigma$. [Barabanov, Karpuk and Bykov, Definition 1.2 and Remark 1.1](https://rmi.tsu.ge/eng/QUALITDE-2017/Barabanov_Bykov_Karpuk_workshop_2017.pdf#page=3)

This criterion already accounts for the two sets at the level of continuous functions. To see it, write $B=\bigcap_{j\ge0}D_j$ with decreasing $F_\sigma$ sets $D_j$ and $D_0=Z$. Give a function the value $a$ on $A$, zero on $B\setminus A$, $b/(j+1)$ on $D_j\setminus D_{j+1}$ and $b$ off $Z$. Every strict upper level set is empty, the whole line, $A$, or one of the $D_j$. A continuous sequence with this lower limit can be truncated to $[b,a]$, giving convergence on $A$ as well.

Our task is to obtain the readings from translates of **one smooth disconjugate system**. The common null cover keeps the total square integral small enough to calibrate the canonical spectrum. The synchronization in (10) lets the product in (12) suppress the positive contribution on the very subsequence detecting a failed test, while retaining the prescribed positive limit on $A$. The proof uses the same fixed radii for every input and gives one complete spacetime realizing the resulting observations at every spectral rank.

## Lean statement index

The index includes supporting definitions and intermediate results. The Cantor set example is an application in prose.

| Declaration | Source |
| --- | --- |
| `Gravity.Origin.blend` | [Statement 1](../../theory/Gpt/GravityAuditOriginBlend.lean#L13) |
| `Gravity.Origin.Blend.weight` | [Statement 2](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L16) |
| `Gravity.Origin.Blend.weight_pos` | [Statement 3](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L18) |
| `Gravity.Origin.Blend.weight_step` | [Statement 4](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L20) |
| `Gravity.Origin.Blend.error` | [Statement 5](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L25) |
| `Gravity.Origin.Blend.error_smooth` | [Statement 6](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L28) |
| `Gravity.Origin.Blend.error_bounds` | [Statement 7](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L33) |
| `Gravity.Origin.Blend.inactive` | [Statement 8](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L39) |
| `Gravity.Origin.Blend.hit` | [Statement 9](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L42) |
| `Gravity.Origin.Blend.miss` | [Statement 10](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L44) |
| `Gravity.Origin.Blend.loss` | [Statement 11](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L47) |
| `Gravity.Origin.Blend.keep` | [Statement 12](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L50) |
| `Gravity.Origin.Blend.F` | [Statement 13](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L53) |
| `Gravity.Origin.Blend.Q` | [Statement 14](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L55) |
| `Gravity.Origin.Blend.stable` | [Statement 15](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L58) |
| `Gravity.Origin.Blend.F_smooth` | [Statement 16](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L76) |
| `Gravity.Origin.Blend.Q_smooth` | [Statement 17](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L86) |
| `Gravity.Origin.Blend.loss_zero` | [Statement 18](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L96) |
| `Gravity.Origin.Blend.tail` | [Statement 19](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L100) |
| `Gravity.Origin.Blend.F_bounds` | [Statement 20](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L115) |
| `Gravity.Origin.Blend.Q_bounds` | [Statement 21](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L122) |
| `Gravity.Origin.Blend.both_full` | [Statement 22](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L129) |
| `Gravity.Origin.Blend.both_miss` | [Statement 23](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L137) |
| `Gravity.Origin.Blend.F_tendsto` | [Statement 24](../../theory/Gpt/GravityAuditOriginBlendFinite.lean#L149) |
| `Gravity.Plane.axis_trace_cut` | [Statement 25](../../theory/Gpt/GravityOriginPairObserved.lean#L19) |
| `Gravity.Plane.Brinkmann.source_of_negative_cut` | [Statement 26](../../theory/Gpt/GravityOriginPairObserved.lean#L28) |
| `Gravity.Plane.observed_origin_pair_iff` | [Statement 27](../../theory/Gpt/GravityOriginPairObserved.lean#L66) |
| `Gravity.Plane.paired_wave` | [Statement 28](../../theory/Gpt/GravityOriginPairObserved.lean#L88) |
| `Gravity.Origin.gate_of_gauge` | [Statement 29](../../theory/Gpt/GravityOriginPairSync.lean#L17) |
| `Gravity.Origin.prepend` | [Statement 30](../../theory/Gpt/GravityOriginPairSync.lean#L45) |
| `Gravity.Origin.Gauge.prepend_gauge` | [Statement 31](../../theory/Gpt/GravityOriginPairSync.lean#L50) |
| `Gravity.Origin.prepend_cover` | [Statement 32](../../theory/Gpt/GravityOriginPairSync.lean#L74) |
| `Gravity.Origin.Gauge.prefix_hit` | [Statement 33](../../theory/Gpt/GravityOriginPairSync.lean#L89) |
| `Gravity.Origin.synchronized_gates` | [Statement 34](../../theory/Gpt/GravityOriginPairSync.lean#L109) |
| `Gravity.Parallel.OriginTable` | [Statement 35](../../theory/Gpt/GravityOriginPairTable.lean#L18) |
| `Gravity.Parallel.OriginTable.loci` | [Statement 36](../../theory/Gpt/GravityOriginPairTable.lean#L27) |
| `Gravity.Origin.PairSelector.table` | [Statement 37](../../theory/Gpt/GravityOriginPairTable.lean#L71) |
| `Gravity.SmallOrigins.has_cover` | [Statement 38](../../theory/Gpt/GravityOriginPairTheorem.lean#L17) |
| `Gravity.Origin.gate_of_fsigma` | [Statement 39](../../theory/Gpt/GravityOriginPairTheorem.lean#L24) |
| `Gravity.Origin.pair_selector` | [Statement 40](../../theory/Gpt/GravityOriginPairTheorem.lean#L32) |
| `Gravity.Parallel.paired_profiles_with_cut` | [Statement 41](../../theory/Gpt/GravityOriginPairTheorem.lean#L62) |
| `Gravity.Parallel.paired_profiles` | [Statement 42](../../theory/Gpt/GravityOriginPairTheorem.lean#L109) |
| `Gravity.Parallel.PairedOrigins` | [Statement 43](../../theory/Gpt/GravityOriginPairTheorem.lean#L118) |
| `Gravity.Parallel.origin_pair_classification` | [Statement 44](../../theory/Gpt/GravityOriginPairTheorem.lean#L126) |
| `Gravity.Origin.schedule_liminf` | [Statement 45](../../theory/Gpt/GravityOriginPairTransfer.lean#L18) |
| `Gravity.Origin.compensate` | [Statement 46](../../theory/Gpt/GravityOriginPairTransfer.lean#L64) |
| `Gravity.Origin.compensation_cut` | [Statement 47](../../theory/Gpt/GravityOriginPairTransfer.lean#L117) |
| `Gravity.IsFσ.inter` | [Statement 48](../../theory/Gpt/GravityPairCover.lean#L9) |
| `Gravity.IsFσ.null_of_small` | [Statement 49](../../theory/Gpt/GravityPairCover.lean#L22) |
| `Gravity.Parallel.near_misses` | [Statement 50](../../theory/Gpt/GravityPairCover.lean#L30) |
| `Gravity.Parallel.MarginOrigins` | [Statement 51](../../theory/Gpt/GravityPairMargin.lean#L12) |
| `Gravity.Parallel.margin_classification` | [Statement 52](../../theory/Gpt/GravityPairMargin.lean#L19) |
| `Gravity.IsFσ` | [Statement 53](../../theory/Gpt/GravityPairNecessary.lean#L10) |
| `Gravity.PairClass` | [Statement 54](../../theory/Gpt/GravityPairNecessary.lean#L13) |
| `Gravity.Parallel.level_origins` | [Statement 55](../../theory/Gpt/GravityPairNecessary.lean#L19) |
| `Gravity.Parallel.level_origins_closed` | [Statement 56](../../theory/Gpt/GravityPairNecessary.lean#L24) |
| `Gravity.Parallel.level_origins_eq` | [Statement 57](../../theory/Gpt/GravityPairNecessary.lean#L39) |
| `Gravity.Parallel.strict_level_fsigma` | [Statement 58](../../theory/Gpt/GravityPairNecessary.lean#L67) |
| `Gravity.Parallel.weak_level_fsigmadelta` | [Statement 59](../../theory/Gpt/GravityPairNecessary.lean#L72) |
| `Gravity.Parallel.weak_margin_fsigma` | [Statement 60](../../theory/Gpt/GravityPairNecessary.lean#L90) |
| `Gravity.Parallel.pair_necessary` | [Statement 61](../../theory/Gpt/GravityPairNecessary.lean#L104) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md)
