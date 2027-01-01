# How many emitters determine a plane wave?

**Causal comparisons from calibrated null lines, integer grids and finite arrays**

For each known emission event and each receiver, record one bit. Can a causal signal travel from the event to the receiver? Suppose we know which sources sent the signals, but can change the identities of the receivers independently on each observation plane. Which properties of the spacetime can still be recovered?

In four dimensions, use five suitably placed complete null lines at each of a dense set of calibrated launch phases. With sufficiently accurate short flights these data identify a smooth plane wave and its null radiation. On one such array the two critical powers are **seven** for the travel time and **five** for the longitudinal reading. A six-site array that determines quadratics reduces these powers to three and one. For these two designs in the null radiation class, an allowance equal to a fixed positive multiple of either corresponding critical power at every launch phase already permits ambiguity between inequivalent metrics. In vacuum, the six-site design can work even without a reception clock.

A complete line contains infinitely many source events. There is a second way to economise. Keep only the events at integer heights and alternate between two triples of transverse positions. Three positions per active phase and five in total are simultaneously optimal. With only finitely many events at each phase the scope changes again. Four events per active launch phase in a suitably varied countable dense plan can recover the support and polarisation directions defined in Section 7. On a particular two-parameter family, four events support an exact comparison of density and amplitude. For this family we also determine how often the reception phase must be sampled, with and without feedback.

The common calculation is the recovery of a quadratic function **modulo an unknown affine function**. We first explain the measurement, then give the error thresholds and their counterexamples. Sections 5–7 change the data available to the observer. Sections 8–9 analyse one nonanalytic family. Under a global no-conjugate-points hypothesis, Section 10 uses the same quadratic function to locate an event or decide which of two events can influence the other.

## 1. What a launch measures

Take a real symmetric matrix function $D$ on $\mathbb R$. In transverse dimension $n$ use the whole chart $\mathbb R^2\times\mathbb R^n$ with metric

$$
g_D=-2\,du\,dv+dx^\top dx-x^\top D(u)x\,du^2 .
$$

Write $p\preceq_D q$ if an absolutely continuous curve on a compact interval joins them, with velocity $k$ satisfying almost everywhere

$$
k^u\ge 0,\qquad g_D(k,k)\le 0,\qquad
k^u=0\ \Longrightarrow\ k^v\ge 0.
$$

Vertical null segments and zero velocity are allowed. Paths can leave the sets of sources and receivers. We use dimensionless coordinates throughout. We hold the affine phase $u$, the transverse frame and the longitudinal scale fixed when specifying a launch.

Throughout Sections 1–9, $n=2$. We use three classes.

* **Continuous profiles.** $D$ is continuous and symmetric. Recovery means equality of the matrix functions. There is no need to assign a classical curvature tensor to a general continuous metric.
* **Vacuum.** $D$ is smooth and the Einstein tensor vanishes everywhere.
* **Null radiation.** Fix $\kappa>0$ and zero cosmological constant. Both $D$ and the stress tensor $A$ are smooth, the Einstein tensor equals $\kappa A$ everywhere, $A$ is covariantly conserved and $A(k,k)\ge0$ for every null $k$. Vacuum belongs to this class.

With the convention $Y''=-DY$ the transverse curvature is $R_{iuju}=D_{ij}$. Write $m=\operatorname{tr}D/2$, $W=D-mI$. In these coordinates the null radiation class has $A=(2m/\kappa)\,du\otimes du$ with $m\ge 0$. The trace-free matrix $W$ gives the Weyl part. The central curve $(u,0,0)$ is a complete null geodesic. The smooth spacetimes in these classes are geodesically complete. Focusing at large separations is allowed. See `Gravity.Plane.VacuumProfile.geometry`, `Gravity.Plane.EnergySolution.geometry` and `Gravity.Plane.weyl_profile`.

At a phase $a$, site $z$ and height $r$, the launch event is $(a,r,z)$. A **line** comprises every real $r$ at fixed $(a,z)$. It is a null generator, so counting lines says nothing about the number of timelike clocks needed for a physical implementation. For a target $(a+h,v,x)$ record which launch events reach it. At each fixed $a$, for all sufficiently small $h>0$, the answer from a line is $r\le f_z$ with

$$
f_z=\gamma+z^\top\xi-\tfrac12 z^\top G_D(a,h)z,\qquad
G_D(a,h)=J(a+h)^{-1}C(a+h).
\tag{1}
$$

Here $J,C$ solve the Jacobi equation with data $(0,I)$ and $(I,0)$ respectively at $a$. The matrix $G_D$ is symmetric. The receiver coordinates $(x,v)\mapsto(\xi,\gamma)$ form a bijection of $\mathbb R^3$. For example, $\xi=J(a+h)^{-1}x$. Each target supplies one exact real threshold per complete line. For longer flights it can happen that every height is accepted.

To see (1), solve the Jacobi equation with endpoint values $z,x$. The initial velocity is $J(a+h)^{-1}x-G_Dz$. The least longitudinal increment is one half of $[Y^\top Y']_a^{a+h}$. A Wronskian identity gives the cross term, and the term depending only on the target is absorbed in $\gamma$. The lower bound holds for every allowed curve. Locally one can use a symmetric solution of $B'=-B^2-D$ and complete a square in the transverse velocity. On a vertical part of a curve the cone gives $\dot x=0$ and $\dot v\ge0$. The extremal attains the bound. Locality follows from monotonicity of $u$, so the argument only needs a short regular interval. The formal short-interval comparison appears in `Gravity.Plane.local_catalogue` and `Gravity.Plane.Invariant.measurement`. The quadratic endpoint formula has a direct precursor in the plane-wave world function. [Harte, equation (37)](https://arxiv.org/pdf/1210.1449#page=11)

For $S\subseteq\mathbb R^2$ put

$$
V_S=\{M\in\operatorname{Sym}_2:
        \exists e\in\mathbb R,\ \ell\in\mathbb R^2,\ 
        z^\top Mz=e+\ell^\top z\ \text{for all }z\in S\}.
$$

With all heights on $S$ and sufficiently short positive delays $h,k$, the existence of a pair of targets with identical readings amounts to $G_D(a,h)-G_E(a,k)\in V_S$. A single translation of $(\xi,\gamma)$ then pairs the **entire** receiver planes. See `Gravity.Plane.Signal.gap` and `Gravity.Plane.Signal.catalogue`. The receivers need no common transverse positions or longitudinal origins. It will matter whether one has to match a sequence of delays or every sufficiently small delay.

## 2. Two errors and an exact design rule

Fix the launch phases $T\subseteq\mathbb R$ and the same finite $S$ at each $a\in T$. Let $w(a,h)$ and $\delta(a,h)$ be any nonnegative real allowances for $h>0$. No monotonicity or measurability is required. A comparison from the first model at delay $h$ to the second at delay $k$ must satisfy

$$
|k-h|\le w(a,h),\qquad |f_z-f'_z|\le\delta(a,h)\quad(z\in S).
\tag{2}
$$

Equivalently, a positive answer on either side must give a positive answer on the other after lowering the launch height by $\delta(a,h)$. This latter rule makes sense even away from a regular interval. For two given targets at short delays, the threshold part of (2) is also equivalent to their admitting a common list of reported thresholds. At each site the reported value may differ from either true value by at most $\delta/2$, independently across sites.

Use one of these protocols throughout.

* **Weak match.** At every $a\in T$, for each $\eta>0$ there are $0<h,k<\eta$ and one pair of targets satisfying (2).
* **Full match.** At every $a\in T$, for each $\eta>0$, every sufficiently small $h>0$ admits a $0<k<\eta$ and a bijection of the two receiver planes satisfying (2) for every paired target. Require this also with models interchanged, using the delay of the new first model for both budgets.

The matching maps may change at every comparison. For a budget $b$ write $\mathcal F_j(b)$ if, **for every** $\varepsilon>0$, the following good phases $a\in T$ are dense in $\mathbb R$.

| Protocol | Condition to be good at $\varepsilon$ |
|---|---|
| Weak | $b(a,h)<\varepsilon h^j$ for all sufficiently small $h>0$ |
| Full | $b(a,h)<\varepsilon h^j$ for arbitrarily small $h>0$ |

In the weak protocol the matching sequence can avoid favourable delays. In the full protocol one may choose them. The dense set may depend on $\varepsilon$.

Use these tests on the array.

| Test | Condition |
|---|---|
| $Q$ | Values on $S$ determine every polynomial of total degree at most two. |
| $H$ | $V_S$ contains no nonzero trace-free matrix. |
| $N$ | $I\notin V_S$. |
| $C_5$ | At least five different sites, all on one circle. |
| $R$ | $H$ and $N$ hold, and every nonzero member of $V_S$ is invertible. |

**Theorem 1 (joint error criterion).** Put $b(a,h)=w(a,h)+h^2\delta(a,h)$. In the stated protocol every matching pair agrees in the given chart exactly under the following conditions, with the disjunction in each row taken over the entire experiment.

$$
\begin{aligned}
\text{Vacuum}\quad&
 (Q\land\mathcal F_1(\delta))\ \lor\
 (H\land\mathcal F_3(b))\ \lor\
 (C_5\land\mathcal F_1(w+\delta)),\\
\text{Null radiation or continuous profiles}\quad&
 (Q\land\mathcal F_3(b))\ \lor\
 (R\land\mathcal F_7(b)).
\end{aligned}
\tag{3}
$$

In the radiation class equality includes the stress tensors. In both smooth classes the very same criteria are necessary if one only asks that every matching pair admit a surjection $F$ with $F^*g_E=g_D$, of class $C^3$ near every point. Thus they also classify uniform recovery up to isometry. The geometric comparison puts no requirements on the action of $F$ on the data. A particular pair of isometric models can of course have different coordinate profiles.

The formal statements are `Gravity.Plane.Readout.readout_classification`, `Gravity.Plane.Invariant.geometry_classification` and `Gravity.Plane.Invariant.finite_geometry`. They also allow arbitrary $S$ with error $\delta(a,h)\beta(z)$ when a fixed $K>0$ satisfies $\|z\|^2\le K\beta(z)$ on $S$.

**Power laws.** Take $w=C h^p$, $\delta=B h^r$ with $C,B>0$. For either protocol, $T$ must be dense. The remaining conditions are

| Class | Necessary and sufficient |
|---|---|
| Vacuum | $r>1$ and at least one of $Q$, $(H\land p>3)$, $(C_5\land p>1)$ |
| Null radiation | $(Q\land p>3\land r>1)$ or $(R\land p>7\land r>5)$ |

See `Gravity.Plane.Invariant.power_classification`. For example, $0,e_1,-e_1,e_2,(1,2)$ have $V_S$ spanned by the matrix with rows $(0,1)$ and $(1,-2)$. This array satisfies $R$ and fails $Q$. Five is the minimum for $H$ and hence for uniform recovery even with exact synchronisation. One six-line choice satisfying $Q$ consists of the pairwise sums, with repetition, of $0,e_1,e_2$. Five sites on a circle can identify vacuum with just relative timing error tending to zero and $\delta=o(h)$, while in the radiation class a scalar profile can be invisible there even with exact data. See `Gravity.Plane.vacuum_optimum`, `Gravity.Plane.Seventh.seventh_optimum` and `Gravity.Plane.Seventh.opposite_arrays`.

**Why the errors cannot be tested separately.** In the full protocol take

$$
 w=h^8+h^3\sin^2(\pi/h),\qquad
 \delta=h^6+h\cos^2(\pi/h).
$$

Each error acting alone allows recovery on the five-site example above. Use $h=1/j$ for one allowance and $h=1/(j+1/2)$ for the other. Together they give $b=2h^8+h^3$. For every finite array there is a matching pair in the radiation class with no such surjective pullback. With $S=\mathbb R^2$ and the same absolute threshold error at every site, recovery succeeds. A bounded quadratic polynomial on the whole plane has zero quadratic part. This explains the weight restriction for general arrays. See `Gravity.Plane.Invariant.separate_imperfections`.

## 3. Why the seventh power appears

### Align the delays

Define $\Delta=G_D(a,h)-G_E(a,k)$ and take $\beta(z)=1$ for the ordinary finite array. For fixed short delays, (1) shows that the existence of a matching pair of targets within the threshold budget is equivalent to

$$
 \exists e,\ell,\quad
 |z^\top\Delta z-e-z^\top\ell|\le 2\delta(a,h)\beta(z)\qquad(z\in S).
\tag{4}
$$

For two prescribed targets the affine coefficients are already fixed. Here they are free because one can choose the second target given any first target. For any linear functional $L$ on symmetric matrices vanishing on $V_S$, (4) gives $|L(\Delta)|\le C_L\delta(a,h)$. One can extend $L$ to all matrices by symmetrisation. The space of possible evaluations, including the affine terms, is finite dimensional. Its closedness in the topology of pointwise convergence gives the estimate even for an infinite $S$. See `Gravity.Plane.Readout.read_bound`.

The Jacobi equation gives $h^2\partial_h G_D(a,h)\to-I$. At sufficiently small delays with $k\ge h/2$ one has

$$
 h^2|z^\top(G_E(a,k)-G_E(a,h))z|
 \le 12|k-h|\,\|z\|^2 .
$$

Thus after returning to a common delay the observable difference of $hG$ is bounded by a constant times $b/h$. For the third and seventh power tests the selected tight delays have $k/h\to1$. See `Gravity.Plane.Readout.movement` and `Gravity.Plane.Readout.Same.moment`.

### Keep the lower iterates intact

For a fixed launch phase define

$$
 (K_DY)(t)=-\int_a^t ds\int_a^s D(r)Y(r)\,dr,\qquad J_0(t)=(t-a)I.
$$

Put $U_i=(K_D^i I)(a+h)$, $V_i=h^{-1}(K_D^i J_0)(a+h)$, and set

$$
 \Gamma_D=hG_D(a,h)-I,\qquad P_1=U_1-V_1,\qquad
 P_2=U_2-V_2-V_1P_1.
$$

Successive substitutions in $C=I+K_DC$, $J=J_0+K_DJ$, $JG_D=C$ give

$$
 \frac{\Gamma_D}{h^2}\to-\frac{D(a)}3,\quad
 \frac{\Gamma_D-P_1}{h^4}\to-\frac{D(a)^2}{45},\quad
 \frac{\Gamma_D-P_1-P_2}{h^6}\to-\frac{2D(a)^3}{945}.
\tag{5}
$$

Here $P_1,P_2$ retain their full dependence on $h$. Replacing them by their leading limits before dividing by the next power would require error estimates unavailable for a general continuous profile. See `Gravity.Plane.Seventh.expansion`, `Gravity.Plane.Seventh.first_near` and `Gravity.Plane.Seventh.second_near`.

For example, $\mathcal F_3(b)$ forces $D-E$ to belong to $V_S$ everywhere. Indeed, apply $L$ to the first limit. For any fixed $\varepsilon>0$ the observable difference in that limit is bounded by a constant times $\varepsilon$ on a dense set of phases. Pass to the closure by continuity and then let $\varepsilon$ tend to zero. This argument also explains why no common dense set for all accuracies is needed.

If $Q$ holds, this already proves equality. For vacuum, $H$ suffices at this step. With $Q$ in vacuum, the leading scalar term of $G$ forces $k/h\to1$ using $\mathcal F_1(\delta)$ alone, and the trace-free part gives the result. A circular five-site array cancels that leading scalar term. In return the prescribed budget must control the relative delay, as expressed by $\mathcal F_1(w+\delta)$.

Now assume $R$ and $\mathcal F_7(b)$. The complete difference of the two first iterates lies in $V_S$ because the profile difference does. The second limit therefore gives $D^2-E^2\in V_S$. On an open interval where $X=D-E\ne0$, its trace and determinant are nonzero. Since trace is injective on $V_S$, we have $D^2-E^2=\lambda X$. The matrix $D+E-\lambda I$ anticommutes with $X$. Neither eigenvalue of $X$ vanishes and their sum is nonzero, so $D+E=\lambda I$. See `Gravity.Plane.Seventh.Resolving.data`.

This local identity places the full second-iterate difference in $V_S$ as well. In each product use $2(DU-EV)=(D+E)(U-V)+(D-E)(U+V)$, retaining the order of factors. The sums of the first iterates are scalar on the interval. We can now use the third limit. Choose $L$ annihilating $V_S$ with $L(I)=1$. By the two-dimensional Cayley–Hamilton identity,

$$
 L(D^3-E^3)=\tfrac14 L(X^3+3\lambda^2X)
          =-\tfrac14\operatorname{tr}(X)\det X\ne0 .
$$

The third limit forces the left side to vanish, a contradiction. This is the source of the power seven in $b$.

## 4. Sharpness and the geometry of the counterexamples

If $H$ fails, choose an invisible nonzero trace-free matrix. Two separated pulses in that polarisation can be compared with the same first pulse and a reversed second pulse. Locally their signal matrices differ by a multiple of the invisible matrix. Keeping the first pulse fixed prevents a single change of frame from explaining both changes. In the continuous and null radiation classes, failure of $N$ permits a nonzero scalar profile to be hidden against flat space. Such a profile has nonzero trace somewhere and lies outside the vacuum class. A nonzero singular invisible form with nonzero trace can be given positive trace by choosing its sign. For the corresponding constant profile the kernel direction has exactly the free signal, and the remaining difference is a multiple of the form. These obstructions survive exact synchronisation. See `Gravity.Plane.vacuum_ambiguity`, `Gravity.Plane.Seventh.singular_catalogues` and `Gravity.Plane.Seventh.Synchronized.necessary`.

Suppose $R$ holds but $Q$ fails. Take a nonzero $M\in V_S$ and a small $t>0$. Consider the constant profiles

$$
 D_+=I+tM,\qquad D_-=I-tM,\qquad |t\operatorname{tr}M|<1 .
$$

Both have strictly positive radiation density and nonzero Weyl curvature. The two signal matrices lie in $\operatorname{span}(I,M)$. Only one scalar combination is visible. Its leading term is $1/h$, so the intermediate value theorem supplies exact matches in both directions for every sufficiently short window. For every such sequence matching $D_+$ to $D_-$,

$$
 \frac{k-h}{h^7}\ \longrightarrow\
 -\frac4{945}t^3\operatorname{tr}(M)\det M .
\tag{6}
$$

Indeed $D_+-D_-$ and $D_+^2-D_-^2$ are invisible. Apply the last limit in (5) and the scalar mean value theorem to the remaining comparison. The limit in (6) is nonzero but can be made smaller in absolute value than any prescribed positive constant. This proves sharpness at the endpoint, including the existence of exact threshold matches. See `Gravity.Plane.Seventh.Resolving.hidden` and `Gravity.Plane.Invariant.seventh_distinct`.

There is even a pointwise obstruction to local isometry. For $\operatorname{Ric}(w,w)\ne0$ define $A_w$ by $g(X,A_wY)=R(X,w,Y,w)$. The quotient

$$
 \frac{\operatorname{tr}(A_w^2)}{\operatorname{Ric}(w,w)^2}
 =\frac{\operatorname{tr}(D^2)}{\operatorname{tr}(D)^2}
 =\frac12+\frac{t^2\operatorname{tr}(M_0^2)}{(2\pm t\operatorname{tr}M)^2},
 \qquad M_0=M-\tfrac12\operatorname{tr}(M)I
$$

is independent of the admissible $w$ and differs on the two sides. No linear map between a pair of tangent spaces can preserve both the metric and curvature. The quotient uses a direction with nonzero Ricci contraction. It has no application here to vacuum. See `Gravity.Plane.Invariant.normalized_trace` and `Gravity.Plane.Invariant.Equivalent.index_eq`.

For general allowances, failure of a fine-scale test leaves an open interval with no good measured phase for some $\varepsilon>0$. Use a small smooth nonnegative bump $f$ supported inside that interval. The corresponding examples are $fI$ against zero for the cubic obstruction and $I+fM$ against $I-fM$ for the seventh order one. In vacuum compare $P$ with $(1+f)P$. In the noncircular $H$ case with $Q$ false, take $P=M_0$ **after** choosing the array. For the circular case the scalar term disappears and the leading observable is of order $h$, so an order-$h$ delay change suffices. Outside the chosen interval the comparison is locally exact.

In a noncircular array the timing counterexamples can absorb the second error as well. Use the auxiliary allowance $\max(w,h^2\delta/(6K))$ with $\|z\|^2\le K\beta(z)$. Whenever the resulting exact delay match exceeds $w$, return to delay $h$ and use the movement estimate of Section 3. The residual is at most $2\delta\beta(z)$. The construction preserves each protocol's quantifiers. Circular vacuum arrays use a direct choice between relative timing error and readout error. See `Gravity.Plane.Readout.Reposition.same` and `Gravity.Plane.Invariant.vacuum_maps_iff`.

For the global distinction, a surjective $C^3$ metric pullback to a nonflat target forces

$$
 E(t)=c^{-2}O\,D((t-d)/c)\,O^\top,\qquad c\ne0,\quad O O^\top=I .
\tag{7}
$$

The proof derives curvature naturality from the differentiated metric identity. The parallel null direction at a nonflat point fixes the image of the vertical direction up to scale, and parallelism propagates it. This gives affine phase and constant orthogonal screen action. Constant and nonconstant profiles cannot be related this way. For the localised seventh-order pair one instead compares the sets of curvature types. Writing $\tau=\operatorname{tr}M$, equality at positive amplitudes $t,s$ requires $1/s=1/t+\tau$. Matching in both directions would make the nonempty set of positive reciprocal amplitudes stable under a downward translation by $|\tau|$, which is impossible. See `Gravity.Plane.Invariant.MapsOnto.profile` and `Gravity.Plane.Invariant.global_distinct`. The affine and orthogonal form for isometric diffeomorphisms is classical in this setting. [Holland and Sparling, Theorem 7 and equation (9)](https://arxiv.org/pdf/2405.12748#page=11)

## 5. When no reception clock is shared

Keep the launch phases, sites and heights calibrated. Use exact thresholds, but allow independent positive delays tending to zero, with no bound relating them. In the full protocol the catalogue still has to match both ways.

**Theorem 2 (unknown reception phase).** For smooth vacuum waves the uniform condition is $Q$ and dense $T$, with a minimum of six lines. With exact synchronisation the condition is $H$ and dense $T$, with a minimum of five. These conditions apply to both protocols. For a fixed null radiation solution and an array satisfying $Q$, uniqueness among all radiation solutions is equivalent to

$$
 \overline T=\mathbb R,\qquad
 \overline{\{a: W(a)\ne0\}}=\mathbb R .
\tag{8}
$$

Here uniqueness means equality in the chart, including the source. The competitor need not have dense Weyl activity. See `Gravity.Plane.vacuum_sampling_iff`, `Gravity.Plane.asynchronous_iff`, `Gravity.Plane.asynchronous_optimum` and `Gravity.Plane.energy_sampling_iff`.

By $Q$, one matching pair gives the full matrix $G$ at the two delays. For smooth profiles,

$$
 G=h^{-1}I-\tfrac h3D-\tfrac{h^2}{12}D'
     -h^3\left(\tfrac1{45}D^2+\tfrac1{60}D''\right)+o(h^3)
$$

with the profile evaluated at $a$. Write $G_0$ for the trace-free part and $\tau=\operatorname{tr}G/2$. Two combinations eliminate the unknown delay,

$$
 -3\tau G_0\to W,\qquad
 \tau^3G_0+\tfrac13\tau^2 W+\tfrac1{12}\tau W'
       \ \longrightarrow\ \tfrac1{15}mW-\tfrac1{60}W'' .
$$

The first limit determines $W$ on the dense launch set and hence everywhere. Only then are its derivatives available in the second limit. This recovers $m$ wherever $W\ne0$ and by continuity on the closure. See `Gravity.Plane.signal_with_tail`, `Gravity.Plane.SignalCurve.corrected_limit` and `Gravity.Plane.recovered_region`.

If a point lies outside either closure in (8), one can add a nonnegative smooth radiation bump attaining any prescribed height $\varepsilon>0$ there, without changing the Weyl tensor. All transverse sites can be used, with full matches. In a purely scalar interval the only signal coefficient is scalar, and its reciprocal tends continuously to zero from above. Adjusting the reception delay aligns it. A gap in $T$ permits a change supported entirely inside the gap. See `Gravity.Plane.hidden_energy`.

**The order of design choices matters.** A fixed array working for every target satisfying the second part of (8) needs $Q$. For any array failing $Q$ one can first choose a nonzero constant trace-free $P$ depending on that array. All profiles $P+\kappa\rho I/2$ with smooth nonnegative $\rho$ then have matching short catalogues at every launch phase, even for arbitrarily different densities. If the nonzero constant $P$ is known **before** choosing the array, five lines are optimal for determining $\rho$. See `Gravity.Plane.energy_array_iff`, `Gravity.Plane.hidden_emissions` and `Gravity.Plane.fixed_emission_optimum`.

Finally allow the array to change with $a$. A budget $B(a)$ permits recovery for every target with dense Weyl activity exactly when $\{a\in T:B(a)\ge5\}$ is dense. Two five-line arrays used on disjoint countable dense subsets suffice. They measure the scalar and one trace-free component at a time, so that each limiting argument can be made on its own dense subset. The lower bound already holds for recovering strictly positive densities with a known constant nonzero polarisation. See `Gravity.Plane.launch_budget_iff`.

## 6. Integer heights

We now change the launch data and synchronise both endpoint phases. At a given $a$ use a table of events $(z,r)$, with the phase $a$ understood. A **catalogue** lists the binary response of every target on the plane $u=a+h$. Catalogue equality means that a bijection of receiver planes preserves every response, with the launch labels fixed. For the grid and finite-table results, both protocols require this entire catalogue at each matching window. They differ in whether the matching windows are arbitrarily short or include all sufficiently short windows. The upper bound on the short window can depend on $a$ and the profiles.

### A fixed array

For each $z\in S$ use all heights $j\sigma(z)$, $j\in\mathbb Z$, with fixed $\sigma(z)>0$. First take $S$ finite. A circuit is a minimal affine dependence on distinct sites. Write its coefficients as $c_i$, so that $\sum c_i=\sum c_i z_i=0$. They are unique up to nonzero scale and at most four are needed. Put

$$
 L_c(M)=-\tfrac12\sum_i c_i z_i^\top Mz_i,\qquad
 \Gamma_c=\left\{\sum_i c_i j_i\sigma(z_i): j_i\in\mathbb Z\right\}.
$$

Let $\mathcal I$ mean that **some** $\Gamma_c$ is dense in $\mathbb R$. Equivalently, two of the numbers $c_i\sigma(z_i)$ in a single circuit have irrational ratio.

**Theorem 3 (integer catalogue).** The following conditions, together with density of $T$, are necessary and sufficient for uniform recovery.

| Matching delays at each $a\in T$ | Smooth vacuum | Continuous profiles or smooth null radiation |
|---|---|---|
| Arbitrarily short | $H\land\mathcal I$ | $R\land\mathcal I$ |
| All sufficiently short | $H\land(\mathcal I\lor N)$ | $R$ |

In the smooth classes the same tests apply to recovery up to a surjective $C^3$ metric pullback. See `Gravity.Plane.Grid.Fixed.classification`.

For one short window with signal matrices $A,B$, catalogue equality is equivalent to identical three-way signs of $L_c(A)-s$ and $L_c(B)-s$ for **every** $c$ and $s\in\Gamma_c$. A discrete group imposes agreement in the same open mesh interval or equality at the same mesh point. This distinction keeps track of exact arrival. Formula (1) puts the responses in an affine space of dimension three. Fixed integer readings restrict each row to a half-open cell. Feasibility reduces to minimal relations, and the proof also constructs a pairing of all targets. See `Gravity.Plane.Grid.Circuit.fixed_iff`, `Gravity.Plane.Grid.Circuit.fine_iff` and `Gravity.Plane.Grid.Circuit.mesh_rule`. The finite strict feasibility test has a direct precedent in [Fu, Li, Liang and Wang, Lemma 3.2(ii)](https://arxiv.org/pdf/2408.03527v2#page=7).

One dense circuit upgrades the whole grid comparison to an exact real-threshold comparison. To see the propagation mechanism, divide each affine evaluation row by its pitch and choose a basis of at most three rows. The remaining rows are combinations of the basis, with one independent offset each. Irrational coefficients determine an offset exactly from translates by integers. Each nonbasis row uses at least two basis coordinates. Any two such supports intersect. Exchanging a common basis coordinate with an already determined row exposes an irrational coefficient in a previously rational row. This forces the other offsets as well. This upgrade even works for arbitrary site sets given matching in both directions. The circuit-by-circuit **sufficiency** assertion above is for finite sets. See `Gravity.Plane.Grid.Circuit.fine.exact`.

For the all-short protocol there is a second way to see an exact signal. When $L_c(I)\ne0$, its leading value $L_c(I)/h$ tends to infinity in magnitude. The midpoint between the two signals passes through mesh points at arbitrarily small delays. At those delays equality of the catalogue forces exact equality of the two scalar circuit readings. A basis exchange supplies enough such channels when $N$ holds. Each recovered linear measurement can use its own sequence of delays. Apply (5) successively to each measurement, extending the lower-order identities by continuity before going to the next order. See `Gravity.Plane.Grid.Frame.detect` and `Gravity.Plane.Grid.Moment.Complete.resolving`.

For the opposite implication when $\mathcal I$ fails, the same pair of smooth vacuum profiles works for all finite arrays and pitches under the arbitrarily-short protocol,

$$
 D(t)=\operatorname{diag}(1,-1),\qquad E(t)=(1+t^2)D(t).
$$

Channels with $L_c(I)=0$ have identical eventual three-way signs about zero. The other channels have leading term $L_c(I)/h$ with a vanishing correction. For finitely many discrete meshes one can take arbitrarily large $1/h$ staying a fixed positive distance from all the corresponding mesh points. In a sufficiently short interval put one more equally spaced candidate than there are meshes. For sufficiently small exclusion radius each mesh rules out at most one candidate. When $N$ also fails, only the first kind of channel occurs, giving all-short agreement. Equation (7) precludes the geometric identification. See `Gravity.Plane.Grid.Circuit.common_pair`.

### Changing the array at launch

**Theorem 4 (two site counts).** Let $n(a)$ bound the number of events at $a$, $m(a)$ the number of sites there and $B$ the total number of distinct sites over all phases. Each budget can be infinite. The exact feasibility condition is

$$
 B\ge5,\qquad
 \overline{\{a:n(a)=\infty\ \text{and}\ m(a)\ge3\}}=\mathbb R .
\tag{9}
$$

It suffices for an array using countably many events in total, at most three sites per phase, and recovering every continuous profile from arbitrarily short catalogue matches. It is necessary even if arbitrary heights are available and the only aim is geometric recovery for smooth vacuum from all sufficiently short catalogues. See `Gravity.Plane.Grid.Triad.budget`.

For the construction, choose two disjoint countable dense subsets of the good phases in (9). On the first use $\{0,u,ku\}$, on the second $\{0,v,kv\}$, with

$$
 u=(1,0),\qquad v=(1,s),\quad s\ne0,\qquad k=\sqrt2 .
$$

Use integer heights. Each triple reads the quadratic form on its direction by the dense-circuit test. The common kernel on symmetric matrices is spanned by the matrix with rows $(0,1)$ and $(1,-2/s)$. Its trace and determinant are nonzero and it is nonscalar. The argument through the cubic matrix term of (5) applies with each channel on its own dense set. For all-short matching one can use $k=2$ instead. See `Gravity.Plane.Grid.Triad.alternating_universal` and `Gravity.Plane.Grid.Triad.alternating_full`.

With at most two sites, an affine function absorbs every quadratic discrepancy. At phases with finitely many events, the finite-table obstruction below applies even if the table sizes are unbounded across phases. If the two resources in (9) never coincide on some open interval, a smooth, localised change in the amplitude of a constant vacuum profile is invisible. Finally, fewer than five sites over the entire experiment cannot satisfy $H$ even if used together at every phase.

## 7. Finitely many events per phase

The preceding construction used infinitely many heights at each active phase. If every table is finite, ask which part of the polarisation remains identifiable. Define **agreement of directions** by

$$
 \overline{\{t: W_D(t)\ne0\}}=\overline{\{t: W_E(t)\ne0\}},\qquad
 W_E(t)=c(t)W_D(t),\quad c(t)>0
$$

at every point of simultaneous nonvanishing for the second condition. Equivalently, positive proportionality holds on a dense set, counting two zeros as proportional. This can leave individual zero phases undetermined. See `Gravity.Plane.Grid.orientation_support`.

Write $P=\operatorname{diag}(1,-1)$ and let $C_\times$ have off-diagonal entries $1$ and diagonal entries $0$. The following test uses an event table already fixed at each phase $a$.

1. For each subtable $U$ of at most four events, let $B_U$ be the space of evaluations of affine functions of $z$ on its rows. Consider all nonzero linear functionals $\varphi$ on $\mathbb R^U$ with kernel $B_U$ which annihilate both the row heights and the squared site radii.
2. Form $L(M)=-\varphi((z^\top Mz)_U)/2$. Mark the pair $(a,p)$ with $p=(L(P),L(C_\times))$. All nonzero multiples of a functional are allowed.

**Theorem 5 (direction and aperture).** A fixed plan with each table finite recovers agreement of directions for all continuous symmetric profiles from arbitrarily short catalogue matches if and only if the marked pairs are dense in $\mathbb R\times\mathbb R^2$. Necessity already holds for distinguishing a nonzero constant vacuum profile from an everywhere nonzero smooth vacuum wave using all sufficiently short windows. See `Gravity.Plane.Grid.finite_design`.

To prove this, each binary string gives half-space constraints in three receiver variables. Helly's theorem reduces feasibility to four rows. Moving the intercept up slightly makes positive answers strict while preserving all finitely many negative answers, so a feasible string has a full open set of representatives. This gives a bijection of targets when the feasible strings coincide. In the short-window limit the $I/h$ and height terms fix every strict sign they dominate. The functionals in steps 1–2 are exactly the remaining tests of the sign of $L(G_D)$. See `Gravity.Plane.Grid.book_helly` and `Gravity.Plane.Grid.finite_stencil`.

A failure of positive proportionality at a simultaneous nonzero point gives opposite strict signs on a neighbourhood of phases and test directions. A missing open piece of one support gives a sign against zero. Density detects either discrepancy. Conversely, an open hole in the measured phase-direction set permits a small smooth twist of a constant polarisation inside that phase interval. Its separating directions lie in the hole and its reflection through zero. The construction matches all sufficiently short catalogues at each launch phase. In particular a finite **total** set of sites is inadequate here, since it supplies only finitely many lines of test directions. See `Gravity.Plane.Grid.finite_station_twist`. Any fixed finite table using at most three sites gives identical sufficiently short catalogues for every pair of continuous symmetric profiles. Four events can separate particular pairs, even smooth vacuum waves with pointwise positively proportional profiles. See `Gravity.Plane.Grid.three_stations` and `Gravity.Plane.Grid.four_minimum`. If one profile's trace-free part is analytic at every active launch phase, a plan satisfying the density test gives equivalence between direction agreement and catalogue agreement, for either protocol. See `Gravity.Plane.Grid.Rich.analytic_iff`.

For unrestricted sites it suffices and is necessary that the phases permitting four events be dense, by `Gravity.Plane.Grid.direction_budget`. The whole plan can be countable. For an angular restriction, fix a centre angle $s$ and an arc width $\ell\ge0$. Allow sites at unit radius at the angles $s+t$ with

$$
 (-\ell/2,\ell/2)\subseteq\overline T_{\rm ang},\qquad
 T_{\rm ang}\subseteq[-\ell/2,\ell/2],\qquad t\in T_{\rm ang}.
$$

A plan exists exactly when the same phase condition holds and $\ell\ge\pi/2$. All launch heights can be zero. Four distinct spatial points on the circle, at angles $\theta_i$, give the direction line

$$
 \mathbb R(-\sin\psi,\cos\psi),\qquad
 \psi=\tfrac12\sum_{i=1}^4\theta_i .
$$

Indeed the product of the equations of two chords vanishes on the four sites. Its second harmonic is proportional to $\cos(2\theta-\psi)$, the component invisible modulo affine functions. The other independent harmonic cannot also be affine on those four sites. Letting four distinct points approach each available angle sweeps a dense set of lines exactly at and above the stated aperture. The angle is measured in the chosen transverse plane. At the critical width $\pi/2$ the endpoints need not be available. The construction permits arbitrarily small spacing between distinct sites and uses infinitely many positions in total. See `Gravity.Plane.Grid.circle_capacity_iff` and `Gravity.Plane.Grid.aperture_budget`. The harmonic coefficient formula also follows from the highest coefficients in the proof of [Austin, Theorem 3.1](https://epub.oeaw.ac.at/0xc1aa5572%200x003e1ec6.pdf#page=4).

The direction criterion is a uniform guarantee. A nonanalytic family can retain amplitude information in a single exceptional test direction. This leads to a separate sampling question.

## 8. Four events and one bit

Consider the specific two-parameter family

$$
 \begin{aligned}
 F(t)&=\begin{cases} e^{-2/t}\sin^2(1/t),&t>0,\\0,&t\le0,\end{cases}\\
 D_{q,c}(t)&=qI+c(P+F'''(t)C_\times),\qquad q\ge0,\quad c>0 .
 \end{aligned}
$$

These are complete smooth solutions with density $2q/\kappa$, including vacuum at $q=0$. The trace-free parts for any two parameter pairs are everywhere positive multiples of one another. The amplitude $c$ is one Weyl component in the fixed frame.

Launch at $a=0$, height zero, from the four sites $\pm(1,1)$ and $\pm(-1,1)$. Let $B_{q,c}(h)$ be the answer to one question about the **whole** plane $u=h$.

> Is there a target reached from both sites $\pm(-1,1)$ and from neither site $\pm(1,1)$?

For sufficiently small $h>0$, this is exactly $G_D(0,h)_{12}>0$. Taking opposite sites cancels the affine slopes in (1). See `Gravity.Plane.Grid.Amplitude.gate_iff`.

**Theorem 6 (order from one pattern).** The implication $B_{q,c}(h)\Rightarrow B_{r,d}(h)$ holds for every sufficiently small positive $h$ if and only if $q<r$ or $q=r$ and $c\le d$. A strict parameter inequality gives strictly different answers at arbitrarily small delays. Different parameters exclude even a surjective $C^3$ metric pullback. Yet for every launch phase and each fixed finite event table, the two full catalogues agree at arbitrarily short delays. See `Gravity.Plane.Grid.Amplitude.amplitude_order` and `Gravity.Plane.Grid.Amplitude.strict_bits`.

If the receiver axis $x=0$ is distinguished, just the two sites $(1,1)$ and $(-1,1)$ suffice for this family. Along the axis the two arrival thresholds are ordered by the same off-diagonal entry. Taking rational target heights and rational positive delays still distinguishes the parameters by the patterns that occur. See `Gravity.Plane.Grid.Amplitude.axial_pair_iff`.

The last quantifier explains the dependence on the matching protocol. The matching delays may depend on the table. The usual finite Taylor expansion of the off-diagonal signal at zero cannot by itself separate these examples. The perturbation is flat to all orders there.

### A sign comparison from area

Fix the end delay $h$ and solve $X''=-D_{q,c}X$ with $X(0)=hI$, $X(h)=0$. Write $Y=X'$, $U=\det X$, $H=Y\operatorname{adj}X$. Then $Y(0)=-hG_D(0,h)$. Direct differentiation gives

$$
 H'=\det(Y)I-UD_{q,c},\qquad U'=\operatorname{tr}H,\qquad
 U''=2\det Y-2qU .
$$

Since the off-diagonal entry of $D$ is $cF'''$, the quantity
$Z=H_{12}/c+F''U-F'U'+FU''$ obeys

$$
 Z'=FU''',\qquad Z(0)=-h^2G_D(0,h)_{12}/c,\qquad Z(h)=F(h)U''(h).
\tag{10}
$$

At the terminal point $U'''=U^{(5)}=0$ and $U^{(4)}=-4qU''$. Uniformly for $0\le t\le h$ as $h\downarrow0$, $U''\to2$, $U^{(4)}\to-8q$, $U^{(6)}\to32q^2-8c^2$. These follow from the two-dimensional adjugate formula and uniform convergence $X\to0$, $Y\to-I$.

For ordered models $A=(q,c)<B=(r,d)$ compare $U_A''(h)U_B'''(t)-U_B''(h)U_A'''(t)$. If $q<r$, its derivative is strictly negative. At equal $q$ and $c<d$ its third derivative is strictly negative with the first two derivatives zero at $h$. In either case the expression is positive for $t<h$. Integrating (10) gives $G_A(0,h)_{12}\ge0\Rightarrow G_B(0,h)_{12}>0$. At an envelope zero both entries are positive. At a positive running maximum both are negative for small $h$. Between these points their sum vanishes somewhere, where the entries must have opposite strict signs. This proves strict separation.

The geometric check uses (7). The minimum size of the trace-free part fixes the amplitude ratio in terms of the affine phase scale. Consequently $F'''(at+b)^2=F'''(t)^2$ for some nonzero $a$. If $|a|\ne1$, iterating the contraction or its inverse forces the function to be constant. This is impossible. The trace and minimum amplitude now give both parameters. See `Gravity.Plane.Grid.Amplitude.geometry_iff`.

## 9. How often must the bit be read?

The reception phases are calibrated. Number the oscillations by

$$
 I_n=\left[\frac1{(n+2)\pi},\frac1{(n+1)\pi}\right),\qquad n=0,1,\ldots .
$$

**Theorem 7 (sampling budget).** One plan must identify every $q\ge0$ and $c>0$.

* **Fixed in advance.** Prescribe a finite nonnegative integer $m_n$ of queries in each $I_n$. A plan separating the parameters even after deletion of any finite prefix exists exactly when
  $$
    \sum_{n\ge0}\frac{m_n}{(n+1)^4}=\infty .
  $$
* **With feedback.** Fix $\sigma(j)\to\infty$. At step $j$ choose one phase in $I_{\sigma(j)}$ as a function of the previous $j$ bits. An injective honest answer record is possible exactly when
  $$
    \sum_{j\ge0}\frac{2^j}{(\sigma(j)+1)^4}=\infty .
  $$
  In that case the plan can guarantee that two records which are correct after finitely many errors and eventually agree come from the same parameters. Early errors are allowed to affect subsequent choices.

In both cases the phases can be chosen from any prescribed dense subset of the real line. These are infinite-record identification statements. The unit of cost is one existence query on a receiver plane. As $n$ increases the delays decrease. The protocol is applicable to records accessible in the requested order or to repeated trials. It makes no claim that one observer evolving towards the future can perform the queries in this order. See `Gravity.Plane.Grid.Amplitude.envelope_criterion`, `Gravity.Plane.Grid.Amplitude.Feedback.feedback_criterion` and `Gravity.Plane.Grid.Amplitude.Feedback.dense_planned`. The rational case appears in `Gravity.Plane.Grid.Amplitude.Feedback.receiver_dichotomy`.

### The width of a useful query

Define
$$
 J_m(h)=\int_0^h F(t)(h-t)^m\,dt,\quad
 Q(h)=\frac{F(h)}{4J_1(h)},\quad R(h)=\frac{J_3(h)}{6J_1(h)},\quad
 \Theta_q(h)=\frac{Q(h)-q}{R(h)}+4q^2 .
$$

These scalar functions are used for design and proof. The actual response is the causal bit. For each fixed $k<c^2$, at all sufficiently small $h$, $\Theta_q(h)\le k$ implies yes. For each $k>c^2$, $\Theta_q(h)\ge k$ implies no. This leaves equality undecided. Compare $U'''(t)$ in (10) with

$$
 U''(h)\left(4q(h-t)+\tfrac23(k-4q^2)(h-t)^3\right).
$$

The value and first two derivatives agree at $h$. The third derivative of the difference tends uniformly to $8(k-c^2)$. Integrate backwards three times and use $F\ge0$ in (10). See `Gravity.Plane.Grid.Amplitude.balance_rate`, `Gravity.Plane.Grid.Amplitude.Family.barrier` and `Gravity.Plane.Grid.Amplitude.channel_sign`.

For $h\in I_n$ one has $J_m(h)\asymp e^{-2/h}h^{2m+2}$, with constants depending on $m$. For the upper bound use $1/t\ge 1/h+(h-t)/h^2$. For the lower bound integrate over $1/t\in(n+1)\pi+[5\pi/4,7\pi/4]$. There $\sin^2(1/t)\ge1/2$ and both the interval length in $t$ and its distance from $h$ are bounded below by positive multiples of $h^2$. Thus

$$
 R(h)\asymp h^4\asymp w_n,\qquad w_n=(n+1)^{-4}.
$$

$Q$ vanishes at each left endpoint and $\sup_{h\in I_n}Q(h)$ tends to infinity as $n\to\infty$. Hence for any fixed $b>0$ and bounded range $0\le y\le M$ one can select $h$ in each sufficiently late cycle with $\Theta_y(h)=b$ and $R(h)\ge c_0 w_n$ for a fixed $c_0>0$. See `Gravity.Plane.Grid.Amplitude.width_bounds` and `Gravity.Plane.Grid.Amplitude.envelope_cycles`.

### Necessity and sufficiency

A fixed list separates exactly when for each $q\ge0$ every open interval strictly inside $(0,\infty)$ is visited by $\Theta_q$ arbitrarily late. A missed interval hides two amplitudes whose squares are in its interior. Arbitrarily late hits in a fixed interval whose closure lies strictly between the two squares separate them. For two distinct densities the threshold difference at a common delay diverges in magnitude. See `Gravity.Plane.Grid.Amplitude.sample_classification`.

For a prescribed bounded test interval a hit requires $|q-Q(h)|\le Cw_n$ with a constant depending on $q$ and the interval. If the fixed-plan series converges, apply the first Borel–Cantelli lemma for all positive integer choices of $C$. For almost every density all amplitudes then have the same eventual answers. Even the full catalogue of any one fixed finite table eventually agrees, with the start of agreement allowed to depend on the table and amplitudes. Conversely, if the series diverges, use successive finite blocks of queries to cover $[0,M]$ in intervals of length proportional to $w_n$. At the endpoint of each interval choose the threshold in the interior of a prescribed rational test interval. The whole small interval of densities hits that test. Repeat every pair of integer range and rational test arbitrarily late. See `Gravity.Plane.Grid.Amplitude.Cycles.blind` and `Gravity.Plane.Grid.Amplitude.envelope_criterion`.

For feedback, compare two ordered parameter pairs. At equal density let $x$ be that density and choose $[b-\epsilon,b+\epsilon]$ strictly between the two amplitude squares. At different densities take $x$ between them. The diverging shift of the thresholds then gives the same comparison with a fixed positive margin. Start a block at depth $N$ with $[0,M]$ containing $x$. At the current midpoint $y$ query $\Theta_y(h)=b$. Since

$$
 \Theta_x-\Theta_y=(y-x)\left(R^{-1}-4(x+y)\right),
$$

a common no leaves $x$ in the left half below $y-\epsilon c_0 w_{\sigma(j)}$, and a common yes in the right half above $y+\epsilon c_0 w_{\sigma(j)}$, for all sufficiently late queries. If both records agree throughout the block, the remaining interval of length $L_J$ must satisfy

$$
 2^J L_J=2^N M-2\epsilon c_0\sum_{j=N}^{J-1}2^j w_{\sigma(j)} .
$$

Divergence makes this negative after finitely many steps. Reset the bracket for each block and repeat a countable list of rational tests arbitrarily late. The procedure needs no knowledge of the protected point $x$. Resetting is important when earlier answers can be wrong. To restrict queries to a dense set one can approximate $\Theta_0$ and $\Theta_1$ with errors tending to zero inside each cell. The error for any fixed $q$ is their affine combination with coefficients $1-q,q$. See `Gravity.Plane.Grid.Amplitude.Feedback.bracket_width` and `Gravity.Plane.Grid.Amplitude.Feedback.make_policy`.

For necessity there are at most $2^j$ questions at level $j$ of a binary tree. A stronger statement controls **actual paths**, allowing the visited cells to depend on the replies. For any strategy identifying all parameters, at almost every $q\ge0$ only countably many $c>0$ can have an honest path with cells $\tau(j)\to\infty$ and finite $\sum_j2^jw_{\tau(j)}$. Give the root a credit $K$. A node with credit $L$ spends the smaller of $L$ and the width $R(h)$ and splits the remainder equally between its children. The total spent in the tree is at most $K$. A path with finite weighted width has all its widths paid in full for some integer $K$. Borel–Cantelli applied to the paid widths, simultaneously for all integer credits and integer enlargement factors, now identifies every such path eventually with the recursion for a reference amplitude after a finite prefix. There are only countably many prefixes. See `Gravity.Plane.Grid.Amplitude.Feedback.path_countable` and `Gravity.Plane.Grid.Amplitude.Feedback.almost_every_path`.

For example, $\sigma(j)=2^{\lfloor j/m\rfloor}+j$ succeeds exactly for integers $m\ge4$. For a nondecreasing schedule let $D(k)$ count the queries in cells numbered below $2^k$. If $D(k)=4k-\alpha\log_2(k+1)+O(1)$, success is equivalent to $\alpha\le1$. The proof sums the nonnegative weights $2^j16^{-k}$ over $\sigma(j)<2^k$ in either order. See `Gravity.Plane.Grid.Amplitude.Feedback.stride_criterion` and `Gravity.Plane.Grid.Amplitude.Feedback.critical_logarithm`.

**Calibration boundary.** Allow tolerance $\alpha\ge0$ in the normalised comparison. For every $k<c^2-\alpha$, sufficiently late queries with $\Theta_q\le k$ must answer yes. For every $k>c^2+\alpha$, sufficiently late queries with $\Theta_q\ge k$ must answer no. Use the feedback policies constructed above that reset the bracket. They separate every strictly ordered pair of one-sided comparison bounds. More precisely, for $q,K\ge0$ and $(q,K)<(r,L)$ in lexicographic order, a record obeying just the no rule above $K$ at density $q$ and one obeying just the yes rule below $L$ at density $r$ cannot agree eventually. Each record drives its own queries. This separation property is stronger than injectivity on honest records. Under this hypothesis two models with allowances $\alpha,\beta$ admit eventually agreeing records exactly when

$$
 q=r,\qquad |c^2-d^2|\le\alpha+\beta .
$$

An intersection of the two allowed intervals supplies a common comparison value. Disjoint intervals admit a separating bracket. Suppose the reported answers are eventually the actual causal bits at perturbed positive phases tending to zero. The record then meets the band rule if the limsup of the absolute change in $\Theta_q$ from the requested to the actual phases is at most $\alpha$. This criterion for normalised errors does not identify a class of physical clocks generating every permitted answer sequence. See `Gravity.Plane.Grid.Amplitude.Feedback.resolves.overlap_iff` and `Gravity.Plane.Grid.Amplitude.Feedback.inBand_of_perturbed`.

## 10. Two global uses of line readings

Here $n\ge1$ is arbitrary. Each profile is continuous and symmetric, and the equation $Y''=-DY$ has **no conjugate pair on the whole real axis**. This means that a solution vanishing at two different phases vanishes identically. The thresholds (1) now hold for every positive delay. The smooth examples used for lower bounds satisfy the same condition. We impose no energy condition in this section. See `Gravity.Plane.observed_iff` and `Gravity.Plane.Observed.geometry`.

### Location in a known model

**Theorem 8.** Given the model, the least number of lines at phases at or before $a$ separating all events at phases $b>a$ is $n+2$. One can take $0,e_1,\dots,e_n,-e_1$ at $a$ in every model. A set of sites used only at $a$ works in every model exactly when it spans affinely and is contained in no ellipsoid surface. See `Gravity.Plane.unknown_optimum` and `Gravity.Plane.single_launch_universal`.

At a fixed target phase, equality of two readings can be tested using the terminal velocities of Jacobi arcs to the midpoint of the two targets' transverse positions. With at most $n+1$ earlier lines, resolving all targets on this plane forces all launch phases to coincide and the sites to span affinely. Indeed, velocities from lines at different phases can be made equal by propagating the Jacobi path through the two sites on to the target phase. The velocity list then cannot span affinely. See `Gravity.Plane.resolving_iff_velocities` and `Gravity.Plane.small_resolving_iff`. At $n+1$ affinely independent sites every list of real numbers can be fitted by an affine function. A change of target phase can therefore be absorbed by a change of target, proving the extra line is necessary.

For two positive delays $h<k$ the form $(G_D(a,h)-G_D(a,k))/2$ is positive definite. Extending an extremal from $z\ne0$ to zero at $a+h$ by the zero path up to $a+k$ cannot be optimal. Equality would give a single Jacobi arc with two zeros. Thus the obstruction to separating different target phases is a positive definite quadratic form equal to an affine function on the sites. Completing the square gives an ellipsoid surface. Conversely every such form, up to a common positive scale, occurs for the delays $1,2$ in a constant nonpositive model. Diagonalise it and choose a scalar channel $D_i=-d_i^2$ in each direction. The coefficient difference is $d_i/(2\sinh(2d_i))$, whose values for $d_i\ge1$ include an interval abutting zero. See `Gravity.Plane.delay_gap_matrix` and `Gravity.Plane.prescribe_gap`.

If the target phase $b$ is known and every earlier launch phase is available, a different criterion applies. Keep the origin and the standard basis sites except $e_j$. These sites separate events on $u=b$ exactly when some $D_{ij}(t)\ne0$ for $i\ne j$ and **some $t<b$**. With no such earlier coupling, reflection in the missing coordinate preserves the past measurements. See `Gravity.Plane.omitted_phase_iff`.

### Causal order in an unknown model

**Theorem 9.** Suppose each of two later targets is read separately, with no supplied reception phases. The question is whether every two compatible models give the same answer to the comparison of the two targets. With a single launch phase $a$, the precise uniform condition is determination of all quadratic polynomials on $\mathbb R^n$. The optimum number of lines is $\binom{n+2}{2}$ even if their launch phases may differ, provided all are at or before $a$. The same lower bound holds per scan when both targets are scanned separately by the same protocol. Each scan starts with an empty record and chooses its next line by an arbitrary function of that scan's previous real answers. See `Gravity.Plane.transfer_iff`, `Gravity.Plane.order_optimum` and `Gravity.Plane.Adaptive.optimum`.

For the upper bound, reconstruct each entire threshold polynomial from its values on the pairwise sums of $0,e_1,\ldots,e_n$ with repetition. The first target reaches the second exactly when the first polynomial is everywhere at most the second. Necessity follows from transitivity. For sufficiency, failure of the phase order would violate the inequality through its quadratic part. At equal phase the linear terms force equal transverse positions. At increasing phases, extend the extremal joining the targets backwards to the launch plane to test the required longitudinal increment. See `Gravity.Plane.latest_order_iff` and `Gravity.Plane.finite_future_order`.

For the lower bound, an open set of quadratic coefficients is realised by actual models and targets at $a+3$. The profile vanishes outside $[a+2,a+4]$. In particular the other target at $a+1$ has fixed early data. Requiring correct comparisons with every such earlier target forces injectivity on the open coefficient set. Each fixed earlier question is a smooth real function of these coefficients. On a smaller open set a nonconstant question can be fixed at one response while retaining a smooth slice of codimension one. A constant question costs no dimension. Iterating along one branch gives the dimension bound without any continuity requirement on the choice of the next question. See `Gravity.Plane.code_realization`, `Gravity.Plane.Adaptive.reply_dimension` and `Gravity.Plane.Adaptive.collision`. This argument concerns separate scans. A rule choosing each line using joint replies from both targets has different information.

If the reception phase is calibrated instead, a single launch array can identify the entire future profile in this disconjugate class. For each phase in a prescribed subset of $(a,\infty)$ require just one common target reading at that same phase. The uniform criterion is quadratic interpolation on the sites and density of those phases in $(a,\infty)$. This uses recovery from the full parametrised matrix curve, after the finite readings have determined it. See `Gravity.Plane.future_sampling_iff` and `Gravity.Plane.profile_of_source`.

## 11. Relation to other observation problems

The endpoint formula, the affine phase law for isometries, the circuit test for linear inequalities and the circle interpolation coefficients have the precedents identified above. Several other distinctions delimit the results.

* Coll, Ferrando and Morales-Lladosa obtain uniqueness for a regular null configuration of four emission events in Minkowski spacetime. The known-model result here includes curved disconjugate backgrounds and the obstruction for an arbitrary simultaneous array. [Proposition 2](https://arxiv.org/pdf/0910.2568#page=10)
* Holland and Sparling recover the potential through the Lagrange–Schwarzian of a parametrised Hamiltonian curve. Our array problem asks which restrictions of the source quadratic function suffice to determine the curve or to compare two events. [Theorem 21](https://arxiv.org/pdf/2503.12503v1#page=55)
* Korzyński, Miśkiewicz and Serbenta use two ensembles of freely falling clocks, a quadratic expansion near a reference null ray and leading-order integrals of the null stress contraction. Here the exact quadratic dependence is in the transverse source sites of a prescribed plane-wave chart. The target coordinates can be fitted separately at each delay. [Measurement design](https://arxiv.org/pdf/2102.00095#page=2), [equations (8)–(9)](https://arxiv.org/pdf/2102.00095#page=18), [equations (53)–(54)](https://arxiv.org/pdf/2102.00095#page=34)
* Adaptive thresholds can produce exponential improvements in binary measurements of sparse signals. The weighted divergence criterion above concerns identification over an infinite sequence of prescribed oscillation cells for one nonlinear optical family. [Baraniuk, Foucart, Needell, Plan and Wootters, Theorem 1](https://arxiv.org/pdf/1407.8246#page=5)

The contribution studied here is the classification of specific causal data under explicit design and error constraints, with matching models for the converse directions. These comparisons do not establish priority. A complete line, a complete catalogue and a yes-or-no existence query have different information costs. None of the counts bounds the number of laboratory clocks, the precision needed for a finite recording time, or the dynamic range of a physical receiver. The coordinate model, the allowed relabellings and the order of the quantifiers are part of each result.

## Formal statements

| Lean declaration | Source |
| --- | --- |
| `Gravity.Plane.Invariant.power_classification` | [Statement 1](../../theory/Gpt/GravityLaunchSeparation.lean#L621) |
| `Gravity.Plane.VacuumProfile.geometry` | [Statement 2](../../theory/Gpt/GravityLaunchVacuum.lean#L301) |
| `Gravity.Plane.EnergySolution.geometry` | [Statement 3](../../theory/Gpt/GravityLaunchRicci.lean#L694) |
| `Gravity.Plane.weyl_profile` | [Statement 4](../../theory/Gpt/GravityLaunchRicci.lean#L652) |
| `Gravity.Plane.local_catalogue` | [Statement 5](../../theory/Gpt/GravityLaunch.lean#L2294) |
| `Gravity.Plane.Invariant.measurement` | [Statement 6](../../theory/Gpt/GravityLaunchSeparation.lean#L516) |
| `Gravity.Plane.Signal.gap` | [Statement 7](../../theory/Gpt/GravityLaunchVacuum.lean#L530) |
| `Gravity.Plane.Signal.catalogue` | [Statement 8](../../theory/Gpt/GravityLaunchVacuum.lean#L545) |
| `Gravity.Plane.Readout.readout_classification` | [Statement 9](../../theory/Gpt/GravityLaunchReadout.lean#L1125) |
| `Gravity.Plane.Invariant.geometry_classification` | [Statement 10](../../theory/Gpt/GravityLaunchSeparation.lean#L399) |
| `Gravity.Plane.Invariant.finite_geometry` | [Statement 11](../../theory/Gpt/GravityLaunchSeparation.lean#L419) |
| `Gravity.Plane.vacuum_optimum` | [Statement 12](../../theory/Gpt/GravityLaunchVacuum.lean#L477) |
| `Gravity.Plane.Seventh.seventh_optimum` | [Statement 13](../../theory/Gpt/GravityLaunchSeventh.lean#L945) |
| `Gravity.Plane.Seventh.opposite_arrays` | [Statement 14](../../theory/Gpt/GravityLaunchSeventh.lean#L957) |
| `Gravity.Plane.Invariant.separate_imperfections` | [Statement 15](../../theory/Gpt/GravityLaunchSeparation.lean#L444) |
| `Gravity.Plane.Readout.read_bound` | [Statement 16](../../theory/Gpt/GravityLaunchReadout.lean#L179) |
| `Gravity.Plane.Readout.movement` | [Statement 17](../../theory/Gpt/GravityLaunchReadout.lean#L299) |
| `Gravity.Plane.Readout.Same.moment` | [Statement 18](../../theory/Gpt/GravityLaunchReadout.lean#L435) |
| `Gravity.Plane.Seventh.expansion` | [Statement 19](../../theory/Gpt/GravityLaunchVolterra.lean#L217) |
| `Gravity.Plane.Seventh.first_near` | [Statement 20](../../theory/Gpt/GravityLaunchVolterra.lean#L391) |
| `Gravity.Plane.Seventh.second_near` | [Statement 21](../../theory/Gpt/GravityLaunchVolterra.lean#L403) |
| `Gravity.Plane.Seventh.Resolving.data` | [Statement 22](../../theory/Gpt/GravityLaunchSeventh.lean#L288) |
| `Gravity.Plane.vacuum_ambiguity` | [Statement 23](../../theory/Gpt/GravityLaunchVacuum.lean#L396) |
| `Gravity.Plane.Seventh.singular_catalogues` | [Statement 24](../../theory/Gpt/GravityLaunchSeventh.lean#L513) |
| `Gravity.Plane.Seventh.Synchronized.necessary` | [Statement 25](../../theory/Gpt/GravityLaunchSeventh.lean#L563) |
| `Gravity.Plane.Seventh.Resolving.hidden` | [Statement 26](../../theory/Gpt/GravityLaunchSeventh.lean#L791) |
| `Gravity.Plane.Invariant.seventh_distinct` | [Statement 27](../../theory/Gpt/GravityLaunchInvariant.lean#L1073) |
| `Gravity.Plane.Invariant.normalized_trace` | [Statement 28](../../theory/Gpt/GravityLaunchInvariant.lean#L106) |
| `Gravity.Plane.Invariant.Equivalent.index_eq` | [Statement 29](../../theory/Gpt/GravityLaunchInvariant.lean#L141) |
| `Gravity.Plane.Readout.Reposition.same` | [Statement 30](../../theory/Gpt/GravityLaunchReadout.lean#L649) |
| `Gravity.Plane.Invariant.vacuum_maps_iff` | [Statement 31](../../theory/Gpt/GravityLaunchSeparation.lean#L340) |
| `Gravity.Plane.Invariant.MapsOnto.profile` | [Statement 32](../../theory/Gpt/GravityLaunchInvariant.lean#L1000) |
| `Gravity.Plane.Invariant.global_distinct` | [Statement 33](../../theory/Gpt/GravityLaunchInvariant.lean#L285) |
| `Gravity.Plane.vacuum_sampling_iff` | [Statement 34](../../theory/Gpt/GravityLaunchVacuum.lean#L471) |
| `Gravity.Plane.asynchronous_iff` | [Statement 35](../../theory/Gpt/GravityLaunchVacuum.lean#L955) |
| `Gravity.Plane.asynchronous_optimum` | [Statement 36](../../theory/Gpt/GravityLaunchVacuum.lean#L962) |
| `Gravity.Plane.energy_sampling_iff` | [Statement 37](../../theory/Gpt/GravityLaunchRicci.lean#L743) |
| `Gravity.Plane.signal_with_tail` | [Statement 38](../../theory/Gpt/GravityLaunchRicci.lean#L211) |
| `Gravity.Plane.SignalCurve.corrected_limit` | [Statement 39](../../theory/Gpt/GravityLaunchRicci.lean#L308) |
| `Gravity.Plane.recovered_region` | [Statement 40](../../theory/Gpt/GravityLaunchRicci.lean#L765) |
| `Gravity.Plane.hidden_energy` | [Statement 41](../../theory/Gpt/GravityLaunchRicci.lean#L786) |
| `Gravity.Plane.energy_array_iff` | [Statement 42](../../theory/Gpt/GravityLaunchRicci.lean#L853) |
| `Gravity.Plane.hidden_emissions` | [Statement 43](../../theory/Gpt/GravityAuditEmission.lean#L209) |
| `Gravity.Plane.fixed_emission_optimum` | [Statement 44](../../theory/Gpt/GravityAuditPolar.lean#L276) |
| `Gravity.Plane.launch_budget_iff` | [Statement 45](../../theory/Gpt/GravityAuditPolar.lean#L622) |
| `Gravity.Plane.Grid.Fixed.classification` | [Statement 46](../../theory/Gpt/GravityLaunchTransfer.lean#L542) |
| `Gravity.Plane.Grid.Circuit.fixed_iff` | [Statement 47](../../theory/Gpt/GravityLaunchCircuits.lean#L378) |
| `Gravity.Plane.Grid.Circuit.fine_iff` | [Statement 48](../../theory/Gpt/GravityLaunchCircuits.lean#L552) |
| `Gravity.Plane.Grid.Circuit.mesh_rule` | [Statement 49](../../theory/Gpt/GravityLaunchCircuits.lean#L470) |
| `Gravity.Plane.Grid.Circuit.fine.exact` | [Statement 50](../../theory/Gpt/GravityLaunchCircuits.lean#L1141) |
| `Gravity.Plane.Grid.Frame.detect` | [Statement 51](../../theory/Gpt/GravityLaunchCircuits.lean#L1289) |
| `Gravity.Plane.Grid.Moment.Complete.resolving` | [Statement 52](../../theory/Gpt/GravityLaunchCircuits.lean#L1526) |
| `Gravity.Plane.Grid.Circuit.common_pair` | [Statement 53](../../theory/Gpt/GravityLaunchTransfer.lean#L329) |
| `Gravity.Plane.Grid.Triad.budget` | [Statement 54](../../theory/Gpt/GravityLaunchTransfer.lean#L964) |
| `Gravity.Plane.Grid.Triad.alternating_universal` | [Statement 55](../../theory/Gpt/GravityLaunchTransfer.lean#L897) |
| `Gravity.Plane.Grid.Triad.alternating_full` | [Statement 56](../../theory/Gpt/GravityLaunchTransfer.lean#L910) |
| `Gravity.Plane.Grid.orientation_support` | [Statement 57](../../theory/Gpt/GravityLaunchAxes.lean#L1326) |
| `Gravity.Plane.Grid.finite_design` | [Statement 58](../../theory/Gpt/GravityLaunchAxes.lean#L818) |
| `Gravity.Plane.Grid.book_helly` | [Statement 59](../../theory/Gpt/GravityLaunchAxes.lean#L103) |
| `Gravity.Plane.Grid.finite_stencil` | [Statement 60](../../theory/Gpt/GravityLaunchAxes.lean#L409) |
| `Gravity.Plane.Grid.finite_station_twist` | [Statement 61](../../theory/Gpt/GravityLaunchAperture.lean#L290) |
| `Gravity.Plane.Grid.three_stations` | [Statement 62](../../theory/Gpt/GravityLaunchOscillation.lean#L593) |
| `Gravity.Plane.Grid.four_minimum` | [Statement 63](../../theory/Gpt/GravityLaunchOscillation.lean#L603) |
| `Gravity.Plane.Grid.Rich.analytic_iff` | [Statement 64](../../theory/Gpt/GravityLaunchAxes.lean#L831) |
| `Gravity.Plane.Grid.direction_budget` | [Statement 65](../../theory/Gpt/GravityLaunchAxes.lean#L1037) |
| `Gravity.Plane.Grid.circle_capacity_iff` | [Statement 66](../../theory/Gpt/GravityLaunchAperture.lean#L595) |
| `Gravity.Plane.Grid.aperture_budget` | [Statement 67](../../theory/Gpt/GravityLaunchAperture.lean#L853) |
| `Gravity.Plane.Grid.Amplitude.gate_iff` | [Statement 68](../../theory/Gpt/GravityLaunchOptics.lean#L39) |
| `Gravity.Plane.Grid.Amplitude.amplitude_order` | [Statement 69](../../theory/Gpt/GravityLaunchAmplitude.lean#L973) |
| `Gravity.Plane.Grid.Amplitude.strict_bits` | [Statement 70](../../theory/Gpt/GravityLaunchAmplitude.lean#L317) |
| `Gravity.Plane.Grid.Amplitude.axial_pair_iff` | [Statement 71](../../theory/Gpt/GravityLaunchAmplitude.lean#L1061) |
| `Gravity.Plane.Grid.Amplitude.geometry_iff` | [Statement 72](../../theory/Gpt/GravityLaunchAmplitude.lean#L439) |
| `Gravity.Plane.Grid.Amplitude.envelope_criterion` | [Statement 73](../../theory/Gpt/GravityLaunchReceiver.lean#L1303) |
| `Gravity.Plane.Grid.Amplitude.Feedback.feedback_criterion` | [Statement 74](../../theory/Gpt/GravityLaunchFeedback.lean#L1799) |
| `Gravity.Plane.Grid.Amplitude.Feedback.receiver_dichotomy` | [Statement 75](../../theory/Gpt/GravityLaunchFeedback.lean#L1822) |
| `Gravity.Plane.Grid.Amplitude.balance_rate` | [Statement 76](../../theory/Gpt/GravityLaunchAmplitude.lean#L35) |
| `Gravity.Plane.Grid.Amplitude.Family.barrier` | [Statement 77](../../theory/Gpt/GravityLaunchReceiver.lean#L30) |
| `Gravity.Plane.Grid.Amplitude.channel_sign` | [Statement 78](../../theory/Gpt/GravityLaunchReceiver.lean#L177) |
| `Gravity.Plane.Grid.Amplitude.width_bounds` | [Statement 79](../../theory/Gpt/GravityLaunchReceiver.lean#L1216) |
| `Gravity.Plane.Grid.Amplitude.envelope_cycles` | [Statement 80](../../theory/Gpt/GravityLaunchReceiver.lean#L1281) |
| `Gravity.Plane.Grid.Amplitude.sample_classification` | [Statement 81](../../theory/Gpt/GravityLaunchReceiver.lean#L380) |
| `Gravity.Plane.Grid.Amplitude.Cycles.blind` | [Statement 82](../../theory/Gpt/GravityLaunchReceiver.lean#L759) |
| `Gravity.Plane.Grid.Amplitude.Feedback.bracket_width` | [Statement 83](../../theory/Gpt/GravityLaunchFeedback.lean#L427) |
| `Gravity.Plane.Grid.Amplitude.Feedback.make_policy` | [Statement 84](../../theory/Gpt/GravityLaunchFeedback.lean#L595) |
| `Gravity.Plane.Grid.Amplitude.Feedback.path_countable` | [Statement 85](../../theory/Gpt/GravityLaunchFeedback.lean#L1235) |
| `Gravity.Plane.Grid.Amplitude.Feedback.almost_every_path` | [Statement 86](../../theory/Gpt/GravityLaunchFeedback.lean#L1321) |
| `Gravity.Plane.Grid.Amplitude.Feedback.stride_criterion` | [Statement 87](../../theory/Gpt/GravityLaunchFeedback.lean#L1764) |
| `Gravity.Plane.Grid.Amplitude.Feedback.critical_logarithm` | [Statement 88](../../theory/Gpt/GravityLaunchFeedback.lean#L1442) |
| `Gravity.Plane.Grid.Amplitude.Feedback.resolves.overlap_iff` | [Statement 89](../../theory/Gpt/GravityLaunchFeedback.lean#L1600) |
| `Gravity.Plane.Grid.Amplitude.Feedback.inBand_of_perturbed` | [Statement 90](../../theory/Gpt/GravityLaunchFeedback.lean#L1561) |
| `Gravity.Plane.observed_iff` | [Statement 91](../../theory/Gpt/GravityObservation.lean#L21) |
| `Gravity.Plane.Observed.geometry` | [Statement 92](../../theory/Gpt/GravityVisibility.lean#L18) |
| `Gravity.Plane.unknown_optimum` | [Statement 93](../../theory/Gpt/GravityLineUnknown.lean#L109) |
| `Gravity.Plane.single_launch_universal` | [Statement 94](../../theory/Gpt/GravityLineModel.lean#L86) |
| `Gravity.Plane.resolving_iff_velocities` | [Statement 95](../../theory/Gpt/GravityLineVelocity.lean#L55) |
| `Gravity.Plane.small_resolving_iff` | [Statement 96](../../theory/Gpt/GravityLinePhase.lean#L69) |
| `Gravity.Plane.delay_gap_matrix` | [Statement 97](../../theory/Gpt/GravityLineEllipsoid.lean#L52) |
| `Gravity.Plane.prescribe_gap` | [Statement 98](../../theory/Gpt/GravityLineModel.lean#L60) |
| `Gravity.Plane.omitted_phase_iff` | [Statement 99](../../theory/Gpt/GravityPointRows.lean#L52) |
| `Gravity.Plane.transfer_iff` | [Statement 100](../../theory/Gpt/GravityLaunch.lean#L858) |
| `Gravity.Plane.order_optimum` | [Statement 101](../../theory/Gpt/GravityLaunch.lean#L2081) |
| `Gravity.Plane.Adaptive.optimum` | [Statement 102](../../theory/Gpt/GravityAuditAdaptive.lean#L307) |
| `Gravity.Plane.latest_order_iff` | [Statement 103](../../theory/Gpt/GravityLaunch.lean#L228) |
| `Gravity.Plane.finite_future_order` | [Statement 104](../../theory/Gpt/GravityLaunch.lean#L236) |
| `Gravity.Plane.code_realization` | [Statement 105](../../theory/Gpt/GravityLaunch.lean#L1699) |
| `Gravity.Plane.Adaptive.reply_dimension` | [Statement 106](../../theory/Gpt/GravityAuditAdaptive.lean#L119) |
| `Gravity.Plane.Adaptive.collision` | [Statement 107](../../theory/Gpt/GravityAuditAdaptive.lean#L274) |
| `Gravity.Plane.future_sampling_iff` | [Statement 108](../../theory/Gpt/GravityLaunch.lean#L1598) |
| `Gravity.Plane.profile_of_source` | [Statement 109](../../theory/Gpt/GravityLaunch.lean#L1168) |

[Reproduction](../../theory/README.md) · [Scope and credits](../../STATUS.md) · [Project index](../../README.md)
