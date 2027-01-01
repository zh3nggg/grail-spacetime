# Can three sheets determine a plane wave?

**Rigidity from unlabelled causal comparisons in a Brinkmann chart**

Take three copies of the real plane in a four-dimensional spacetime. The planes pass through the vertices of a right isosceles triangle in every transverse section. For every ordered pair of events on their union, record a single bit saying whether the first can send a causal signal to the second. Erase the coordinates, the names of the planes and even the partition into planes.

For the plane waves studied here, those comparisons determine the whole spacetime up to isometry. More precisely, every bijection of such records preserving all answers extends to an isometry, and the extension is unique even among arbitrary functions satisfying a source-to-target comparison rule. Focusing at large separations is allowed.

Each sheet and the set of comparisons are infinite. What supplies a length scale is the known **shape and size of the transverse array**. The theorem concerns exact data in a prescribed class of spacetimes.

## 1. Data and statement

Work on $M_n=\mathbb R^2\times\mathbb R^n$ with coordinates $(u,v,x)$ and $n\ge1$. Let $D$ be a continuous real symmetric matrix function of $u$ on the whole real axis. Write

$$
g_D=-2\,du\,dv+dx^\top dx-x^\top D(u)x\,du^2 .
$$

Write $p\preceq_D q$ if there exists an absolutely continuous curve from $p$ to $q$ on a compact interval with velocity $k$ satisfying, almost everywhere,

$$
 k^u\ge0,\qquad g_D(k,k)\le0,\qquad
 k^u=0\ \Longrightarrow\ k^v\ge0 .
$$

Vertical null segments and zero velocity are allowed. The tangent condition is the future closed cone for the unit timelike field $(1,(1-x^\top D(u)x)/2,0)$. See [`Reach`](../../lean/Grail/Order/Metric.lean#L182), [`unit_timelike`](../../lean/Grail/Order/Metric.lean#L148) and [`future_iff_time`](../../lean/Grail/Order/Metric.lean#L153).

Put $S_n=\{0,e_1,\ldots,e_n\}$, using the standard Euclidean basis. The sample $X_n$ consists of all $(u,v,x)$ with $x\in S_n$. For the recorded comparisons both endpoints lie in the sample. The connecting curves can travel anywhere in $M_n$.

**Theorem 1 (unlabelled rigidity).** Let $D,E$ be profiles of transverse dimensions $n,m\ge1$. Suppose a set bijection $F:X_n\to X_m$ satisfies

$$
 p\preceq_D q\quad\Longleftrightarrow\quad F(p)\preceq_E F(q)
 \qquad(p,q\in X_n).
 \tag{1}
$$

Then $m=n$. In equal dimensions (1) holds exactly for the maps below.

There are an orthogonal matrix $Q$, a vector $a$ and constants $c>0$, $d,b\in\mathbb R$ such that $x\mapsto Qx+a$ permutes $S_n$, $E(t)a=0$ for every $t$, and one of the following holds.

* **Direct form.** For all $t$ one has $D(t)=c^2Q^\top E(ct+d)Q$, and
  $F(u,v,x)=(cu+d,c^{-1}v+b,Qx+a)$.
* **Interchange.** Both profiles vanish identically, and
  $F(u,v,x)=(cv+d,c^{-1}u+b,Qx+a)$.

In either case the same formula on all points defines a smooth bijection $I$ with smooth inverse, $I^*g_E=g_D$, and it preserves and reflects causal reachability everywhere. Moreover, **the only function** $J:M_n\to M_n$ satisfying

$$
 x\preceq_D p\quad\Longleftrightarrow\quad F(x)\preceq_E J(p)
 \qquad(x\in X_n,\ p\in M_n)
 \tag{2}
$$

is $I$. Equation (2) is a test of possible extensions. The input of the theorem is just (1).

The Lean proof first establishes [`OrderMatch.dimension`](../../lean/Grail/Order/Rigidity.lean#L224). In a common dimension the classification and extension are assembled in [`unlabelled_classification`](../../lean/Grail/Order/Rigidity.lean#L557). The two extension conditions are [`ExtendsOrder`](../../lean/Grail/Order/Rigidity.lean#L367) and [`SourceMatch`](../../lean/Grail/Order/Rigidity.lean#L519). In the formal record the site comes first, so that a sample event is written $(x,u,v)$.

**Residual freedom.** In dimension $n\ge2$ the origin is fixed and only a permutation of the basis vectors can remain in the transverse part. Indeed, the origin is the only vertex at unit distance from every other vertex. For $n=1$, moving the origin forces $E=0$ and hence $D=0$. See [`SitePlacement.shift_exception`](../../lean/Grail/Order/Rigidity.lean#L614) and [`SitePlacement.permutation`](../../lean/Grail/Order/Rigidity.lean#L636).

For instance, in four dimensions even a flat array permits exchange of the two longitudinal coordinates. With $D=E$ the constant two-by-two identity, the direct form forces $c=1$. Both longitudinal translations and the permutation of the two axis sites remain possible.

## 2. Short flights and their mixed term

The expression of the metric in terms of a symmetric quadratic potential is essential. For $s<t$ sufficiently close, a source $(s,v,x)$ reaches $(t,w,y)$ exactly when

$$
 w-v\ge\tau_D(s,t;x,y)
   =\tfrac12\big(y^\top Y'(t)-x^\top Y'(s)\big),
 \qquad Y''=-DY,\quad Y(s)=x,\quad Y(t)=y .
 \tag{3}
$$

There are two points about the use of (3).

* Around any given phase one can solve $B'=-B^2-D$ with $B$ symmetric, for example by taking the logarithmic derivative of a matrix solution with initial data $(I,0)$. Compose $B$ with a continuously differentiable map from the real line into that interval which agrees locally with the identity. If the result is $C$, use the auxiliary profile $-C'-C^2$. It admits a global Riccati solution and agrees with $D$ on a smaller interval. Monotonicity of $u$ confines every connecting curve to the interval between its endpoint phases. Hence the replacement leaves all the short comparisons unchanged. See [`local_riccati`](../../lean/Grail/Order/Calibration.lean#L180), [`reach_eq_on`](../../lean/Grail/Order/Calibration.lean#L231) and [`patch_model`](../../lean/Grail/Order/Calibration.lean#L407).
* With such a $B$, put $w_Y=Y'-BY$. Along a curve $P=(u,v,x)$ consider $H_Y=2v-x^\top Bx-2x^\top w_Y+Y^\top w_Y$, evaluating the varying coefficients at $u$. The identity

$$
 \dot u\,\dot H_Y
 =\|\dot x-\dot u(Bx+w_Y)\|^2-g_D(\dot P,\dot P)
$$

gives monotonicity on the part with $\dot u>0$. Where $\dot u=0$ the cone forces $\dot x=0$ and $\dot v\ge0$. This handles arbitrary allowed parametrisations. At either endpoint $H_Y=2v-x^\top Y'$ with the local value of $v$. The Jacobi arc attains the lower bound. Adding a nonnegative longitudinal drift gives every larger value. See [`reach_threshold`](../../lean/Grail/Order/Thresholds.lean#L20).

Suppress $s,t$ temporarily and form the mixed difference

$$
 C_D(x,y)=\tau_D(x,y)-\tau_D(x,0)-\tau_D(0,y)+\tau_D(0,0).
 \tag{4}
$$

Every separate change of longitudinal zero at a source or a target cancels. The constant Wronskian of two Jacobi fields shows that $C_D(x,y)=-x^\top Z'(s)$, where $Z(s)=0$ and $Z(t)=y$. Thus $C_D(x,y)=-x^\top J_s(t)^{-1}y$ with $J_s(s)=0$ and $J'_s(s)=I$. In particular,

$$
 \lim_{h\downarrow0} h\, C_D(s,s+h;x,y)=-x^\top y .
 \tag{5}
$$

The formal proof uses [`cross_initial`](../../lean/Grail/Order/Thresholds.lean#L458), [`cross_velocity`](../../lean/Grail/Order/Thresholds.lean#L115) and [`cross_angle`](../../lean/Grail/Order/Stations.lean#L304). Formula (4) will recover a relative scale after the sheets and the relevant families of lines have been found.

## 3. Recovering a topology without a list of sheets

**Theorem 2 (sample topology).** For any transverse subset $S\subseteq\mathbb R^n$ take all events with $x\in S$, with the reachability relation $R$ induced by the ambient spacetime. This relation determines the subspace topology. For two totally disconnected transverse sets, an order isomorphism carries whole sheets to whole sheets and determines a homeomorphism of their site sets.

Here is an order-only neighbourhood test. A pair $aRb$ is **forked** if two events in the interval from $a$ to $b$ are incomparable. Say $a$ is rich before $p$ when there is an infinite sequence of events between $a$ and $p$, indexed by the natural numbers, whose consecutive pairs are forked in increasing order. Define rich after using an infinite decreasing sequence between $p$ and $b$. With $R^3$ denoting three successive comparisons, a set $N$ is a neighbourhood of $p$ exactly when some such $a,b$ satisfy

$$
 \{q:aR^3q,\ qR^3b\}\subseteq N .
 \tag{6}
$$

All quantified intermediate events are sample events. In particular, closeness in the ambient chart never enters the test. See [`orderNeighborhood`](../../lean/Grail/Order/Topology.lean#L851) and [`order_nhds_iff`](../../lean/Grail/Order/Topology.lean#L874).

To see why it works, a fork forces a strict increase of phase. At fixed phase every causal curve is vertical. The bounded monotone sequence of phases therefore contains a fork in a short comparison interval. A comparison at exact equality in (3) cannot contain two incomparable events. Equality forces any intermediate event to lie on the extremal arc. Hence a short fork gives **positive longitudinal slack**.

Slack persists when the endpoints are perturbed. One useful deformation of a causal curve is

$$
 \tilde u=cu+d,\qquad \tilde x=x+uH+X,\qquad
 \tilde v=c^{-1}(v+H^\top x)+mu+b .
$$

Here $c>0$. The mixed terms in the cone calculation cancel. The remaining change is a continuous coefficient times $\dot u^2$. The positive drift supplied by the slack makes that coefficient strictly negative at the reference parameters. Compactness of the curve image makes the choice uniform, including for non-isolated transverse sites. The three comparisons in (6) allow the middle step to supply the slack.

For the converse, choose short segments of sufficiently large positive longitudinal slope in the sheet containing $p$. Their interior admits forks. Nested intervals on either side give the two sequences. In the auxiliary comparison geometry of Section 2, the corresponding small diamonds are compact and shrink to $p$ by closedness and antisymmetry. This gives anchors whose box fits inside any prescribed neighbourhood.

Apply the test in both directions. The image of any sheet is connected. Its projection to a totally disconnected site set is constant, and the same holds for the inverse. This proves the assertion about the sheets. For $S_n$ we recover their number $n+1$ and hence $n$. See [`OrderMatch.homeomorph`](../../lean/Grail/Order/Topology.lean#L909), [`OrderMatch.sites`](../../lean/Grail/Order/Topology.lean#L1006) and [`station_card`](../../lean/Grail/Order/Stations.lean#L377).

## 4. Finding the longitudinal directions

Let $\sigma$ be the site permutation recovered above and put $a=\sigma(0)$. The difficulty is that we cannot yet compare the transverse lengths in the two records.

On the origin sheet, short horizontal and vertical intervals are chains. From any event we may choose one short interval of each kind with incomparable future endpoints. At least one of the two image chains must advance in phase. Its continuity and the absence of a fork force short first arrivals back to the same site to be relayable through that site at intermediate phases.

This is a restrictive requirement. On a regular short interval the extremal arc between prescribed endpoints is unique. If it can pass through the same transverse point $a$ at every intermediate phase, the arc is constant there. Its equation forces $E(t)a=0$. Applying the argument locally and using continuity gives the assertion at every phase. This is the content of [`chain_vanish_near`](../../lean/Grail/Order/Stations.lean#L649) and [`image_of_origin`](../../lean/Grail/Order/Stations.lean#L687). Translation by $-a$ is now an isometry of the target chart.

On the resulting two origin sheets, consider intervals order-isomorphic to a closed interval of the real line. These detect the two coordinate directions. Two increasing coordinates admit incomparable intermediate points. A drop in $v$ also fails the test, for a different reason. If a drop is possible on the origin sheet, the rescaling $(x,v)\mapsto(\lambda x,\lambda^2 v)$ and translation in $v$ allow arbitrary drops between those two phases. The interval then contains an upwards unbounded vertical half-line at the departure phase. A least upper bound in the interval would still be an upper bound after being lowered, a contradiction. See [`origin_not_decrease`](../../lean/Grail/Order/Sheets.lean#L267) and [`origin_axes`](../../lean/Grail/Order/Sheets.lean#L292).

The two directions cannot merge. Their assignment is locally constant and therefore fixed globally. On the origin sheet two increasing real order isomorphisms act on the two coordinates, possibly interchanging their roles. See [`AxisMatch.origin_law`](../../lean/Grail/Order/Sheets.lean#L594).

* In the direct case, the origin phases from which a signal can reach a given off-origin event with phase $u$ form exactly $(-\infty,u)$. The upper endpoint identifies a common phase map $\phi$ on every sheet.
* In the interchanged case the image of each off-origin vertical line sweeps through all phases, once each. On a short interval any two points on this image must attain the first-arrival threshold. Otherwise another point between them at the arrival phase would have to belong to the same image line. The relay argument then forces the profile to annihilate each of the shifted sites. They span the transverse space. Apply the argument in both directions. Both profiles vanish and we can undo the flat interchange.

See [`Alignment.phase`](../../lean/Grail/Order/Stations.lean#L41), [`Alignment.sweep`](../../lean/Grail/Order/Stations.lean#L98) and [`Interchanged.flat`](../../lean/Grail/Order/Sheets.lean#L1061). We are left with an increasing phase map $\phi$, increasing longitudinal maps on the fibres and unknown target sites $V_i=\sigma(e_i)-a$.

## 5. The clock and the transverse ruler

Four successive endpoint identifications from (3), with alternate directions reversed, give an equality of translations on one longitudinal fibre. Writing $W$ for its increasing coordinate change, we obtain

$$
 W(v+C_D(s,t;e_i,e_j))=W(v)+C_E(\phi(s),\phi(t);V_i,V_j).
 \tag{7}
$$

The set of source translations for which the increment on the right is independent of $v$ is a closed additive subgroup. At $s=0$, $i=j$, $t=1/T$, the source translation equals $-T+o(1)$ as $T\to\infty$. Subtracting translations at $T$ and $T+r$ gives every real shift in the limit. Consequently $W$ is affine.

Endpoint comparisons transport the same positive slope to neighbouring fibres and hence to all fibres. Let $c$ be its reciprocal. See [`Edge.loop`](../../lean/Grail/Order/Calibration.lean#L317), [`cross_asymptotic`](../../lean/Grail/Order/Thresholds.lean#L788), [`affine_of_shifts`](../../lean/Grail/Order/Thresholds.lean#L765) and [`NearEdges.propagate`](../../lean/Grail/Order/Calibration.lean#L374). Equation (7) now says $C_D=c\,C_E$ on the corresponding short spans, by [`Alignment.comparison`](../../lean/Grail/Order/Stations.lean#L223).

Compare a general pair $(i,j)$ with one reference pair $(k,k)$, cross multiplying before passing to the short-time limit (5). Both unknown time scales cancel. The result is

$$
 V_i^\top V_j=\delta_{ij}\|V_k\|^2 .
$$

One of the other vertices is at distance one from $a$. Thus the $V_i$ are an orthonormal basis. With $Qe_i=V_i$, the two problems can be expressed in a common frame. No differentiability of $\phi$ was used. See [`Alignment.gram`](../../lean/Grail/Order/Stations.lean#L412) and [`Alignment.orthogonal`](../../lean/Grail/Order/Stations.lean#L451).

For clarity, write $\widehat E=Q^\top E Q$. The decisive recovery step is the following local pair of identities, valid for each $s$ and all sufficiently nearby $t$.

$$
 \phi(t)-\phi(s)=c(t-s),\qquad
 \int_s^t D(z)\,dz=c\int_{\phi(s)}^{\phi(t)}\widehat E(z)\,dz .
 \tag{8}
$$

The formal argument obtains these identities by **adding local measurements**. Write $C_{st}$ for the matrix of the mixed differences on the standard basis. The time increment is recovered in the limit by summing $-1/C_{st}(i,i)$ over a partition. For the integral of the profile the contribution from three adjacent phases $r<s<t$ is

$$
 -\big[C_{st}\big(e_j-C_{rt}^{-1} C_{rs}e_j\big)\big]_i
 -C_{rs}(j,i).
 \tag{9}
$$

The intermediate vector $C_{rt}^{-1} C_{rs}e_j$ extrapolates the Jacobi field with values $0,e_j$ at $r,s$ to phase $t$. Thus (9) uses only values on the original sites. See [`advance_eq`](../../lean/Grail/Order/Thresholds.lean#L497) and [`networkSplit_eq`](../../lean/Grail/Order/Thresholds.lean#L565).

The errors of the two sums tend to zero with the mesh size. The image partitions also have mesh tending to zero since $\phi$ is an order isomorphism on a real interval. Replacing $C_D$ by $c\,C_{\widehat E}$ divides the elapsed-time sum by $c$ and multiplies the integral sum by $c$. This proves (8). See [`elapsed_error`](../../lean/Grail/Order/Thresholds.lean#L366), [`relay_error`](../../lean/Grail/Order/Thresholds.lean#L378), [`network_limits`](../../lean/Grail/Order/Thresholds.lean#L595) and [`NearScale.germ`](../../lean/Grail/Order/Calibration.lean#L513).

By connectedness $\phi(t)=ct+d$ everywhere. Differentiating the second identity now gives $D(t)=c^2\widehat E(ct+d)$. After removing this isometry, each remaining longitudinal map is a translation. The short comparisons force their offsets to agree. See [`NearScale.clock`](../../lean/Grail/Order/Calibration.lean#L540) and [`FiberMatch.common_offset`](../../lean/Grail/Order/Calibration.lean#L843). This finishes the direct case. In the converse direction substitution verifies the pullback identity. The condition $E(t)a=0$ kills both additional terms from the transverse translation. The time orientation is preserved in each case.

## 6. Why the extension is unique

For any transverse array $S$ whose affine span is the whole transverse space, consider the set of observed sources in the causal past of a point. The map from the point to this set is injective, by [`past_separates`](../../lean/Grail/Order/Rigidity.lean#L490).

Indeed, different target phases are separated by a source phase strictly between them, sufficiently near the later phase. For two targets at the same phase, take an earlier, sufficiently close source phase. Equal sampled pasts give identical longitudinal thresholds at each site. Subtract the equations for two sites. Formula (4) makes the difference of the two relevant initial transverse velocities orthogonal to every site difference. It must vanish. Uniqueness for the Jacobi initial value problem gives equal terminal transverse positions. One threshold then determines the remaining longitudinal coordinate. See [`past_phase_le`](../../lean/Grail/Order/Rigidity.lean#L439), [`past_equation`](../../lean/Grail/Order/Rigidity.lean#L448) and [`one_phase_separates`](../../lean/Grail/Order/Rigidity.lean#L462).

Apply this in the target spacetime. The extension $I$ above and any $J$ satisfying (2) give $I(p)$ and $J(p)$ the same past on the whole target sample, since $F$ is onto. They agree pointwise. See [`ExtendsOrder.unique`](../../lean/Grail/Order/Rigidity.lean#L540) and [`unique_order_extension`](../../lean/Grail/Order/Rigidity.lean#L545).

## 7. Scope and prior results

Several steps have direct precedents in the literature.

* A strict longitudinal inequality involving an action infimum characterises chronological reachability in wave-type spacetimes. Causal reachability gives the corresponding weak inequality. Attainment of the infimum matters at equality. Section 2 establishes the closed threshold on short intervals in our path class. [Flores and Sánchez, Proposition 4.3](https://arxiv.org/pdf/0712.0592#page=13), [Minguzzi, Lemma 2.1](https://arxiv.org/pdf/1211.2685#page=19)
* The causal automorphisms of a flat two-dimensional sheet are increasing homeomorphisms of the two null coordinates, with a possible exchange. Here the sheets must first be recovered. The argument allows distant focusing and uses comparisons between sheets to force affine clocks. [García-Parrado Gómez-Lobo and Minguzzi, Theorem 1.1](https://arxiv.org/pdf/1105.2192#page=2)

* Holland and Sparling give the affine change of phase, squared scaling and orthogonal conjugation in their isometry classification. Here the task is to deduce an isometry inducing the **given** arbitrary record bijection. The site constraint and the uniqueness in (2) concern this additional datum. [Holland and Sparling, Theorem 7 and equation (9)](https://arxiv.org/pdf/2405.12748#page=11)
* The off-caustic quadratic expression for Synge's world function in terms of Jacobi propagators already exhibits the inverse mixed block behind (4). Our use of it is local. The proof of (3) deals with the full class of absolutely continuous causal paths. [Harte, equation (37)](https://arxiv.org/pdf/1210.1449#page=11)

Other reconstruction theorems use different observation sets or different data.

* Braun proves uniqueness of extension under conditions including a dense domain and dense image. Here the finite union of sheets has empty interior and is closed. [Braun, Proposition 3.1](https://arxiv.org/pdf/2507.01907#page=10)
* Lassas, Oksanen and Yang use numerical Lorentzian distances and a smooth correspondence on timelike hypersurfaces. Even for $n=1$, where our sheets have codimension one, (1) starts with binary data and a bare set bijection. [Lassas, Oksanen and Yang, Theorem 1](https://arxiv.org/pdf/1412.1350#page=5)
* Earliest light observation sets on an open neighbourhood and boundary light observation sets on an open boundary region give important conformal recovery results. The source and receiver geometry here is much more specialised. [Kurylev, Lassas and Uhlmann, Theorem 1.2](https://arxiv.org/pdf/1405.3386#page=6), [Hintz and Uhlmann, Theorem 1.2](https://arxiv.org/pdf/1705.01215#page=3)

The particular combination under study is a finite transverse array, unlabelled binary comparisons and uniqueness of a metric extension including the prescribed sample map. These comparisons with previous work do not establish priority.

The result gives neither a noise bound nor a finite measurement protocol. The assumption of full sheets matters throughout the proof. Only the topology assertion is formulated for arbitrary transverse subsets. Affine spanning suffices for the injectivity in Section 6 **in a fixed background**. The spacetime comparison of Theorem 1 uses the standard array. At continuous regularity $D$ is a coefficient of the metric. No assertion about a classical curvature tensor of an arbitrary continuous metric is required.

[Lean statements](../../lean/Statements.lean) · [Verification and proof architecture](../../VERIFICATION.md) · [Project index](../../README.md)
