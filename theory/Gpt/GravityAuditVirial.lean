import Gpt.GrailQFluxTheorem

/-!
A second cancellation for trace-free fields. A zero-mass difference of
two speed layers has a bounded second primitive. In the velocity chart
this gains one power of the layer width even at an arbitrary angular cap.
No positivity of the local stress tensor or matter field equation is used.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R ε : ℝ}

def TraceFree (S : Tensor) : Prop :=
  ∀ x, (∑ i : Fin 3, S x i.succ i.succ) = S x 0 0

def balanced (f : Chart → ℝ) : Prop := Integrable f ∧ (∫ p, f p) = 0

lemma balanced.plus {f g : Chart → ℝ} (hf : balanced f) (hg : balanced g) :
    balanced (fun p => f p + g p) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2,add_zero]⟩

lemma balanced.minus {f g : Chart → ℝ} (hf : balanced f) (hg : balanced g) :
    balanced (fun p => f p - g p) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2,sub_zero]⟩

lemma balanced.total {f : Fin 3 → Chart → ℝ} (hf : ∀ i, balanced (f i)) :
    balanced (fun p => ∑ i, f i p) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (hf i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (hf i).1)]
  exact Finset.sum_eq_zero fun i _ => (hf i).2

def column (S : Tensor) (o : Pt) (j : Fin 4) (f : Chart → ℝ) (p : Chart) :=
  (∑ i, D (unitX i) f p * stream S o i j p) +
    (2*f p - p.1 * D unitT f p) * F S o 0 j p

lemma column_zero (h : C1 S) (hc : Conserved S) (o : Pt) (j : Fin 4)
    {f : Chart → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    balanced (column S o j f) := by
  let := volume_chart
  let a (i : Fin 3) := fun z => f z * stream S o i j z
  let b := fun z => f z * (T z * F S o 0 j z)
  have ha (i : Fin 3) : balanced (D (unitX i) (a i)) :=
    ⟨D.integrable volume (hf.mul (h.stream_smooth o i j)) hk.mul_right (unitX i),
      D.zero volume (hf.mul (h.stream_smooth o i j)) hk.mul_right (unitX i)⟩
  have hb : balanced (D unitT b) :=
    ⟨D.integrable volume (hf.mul (T.smooth.mul (h.pull o 0 j))) hk.mul_right unitT,
      D.zero volume (hf.mul (T.smooth.mul (h.pull o 0 j))) hk.mul_right unitT⟩
  have he : column S o j f = fun p =>
      (∑ i, D (unitX i) (a i) p) - D unitT b p := by
    funext p
    have hu (i : Fin 3) := D.mul hf (h.stream_smooth o i j) (unitX i) p
    simp only [a,b,hu,Finset.sum_add_distrib,← Finset.mul_sum,h.column hc]
    rw [D.mul hf (T.smooth.mul (h.pull o 0 j)),D.mul T.smooth (h.pull o 0 j),D.T_self]
    unfold column T
    ring
  rw [he]
  exact (balanced.total ha).minus hb

def C (S : Tensor) (o : Pt) (i j : Fin 3) (p : Chart) :=
  stream S o i j.succ p + V j p * stream S o i 0 p

def Q (S : Tensor) (o : Pt) (j : Fin 3) (f : Chart → ℝ) (p : Chart) :=
  (∑ i, D (unitX i) f p * C S o i j p) +
    (3*f p - p.1 * D unitT f p) * stream S o j 0 p

lemma Q_zero (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (o : Pt) (j : Fin 3)
    {f : Chart → ℝ} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    balanced (Q S o j f) := by
  have he : Q S o j f =
      fun p => column S o j.succ f p + column S o 0 (fun x => f x * V j x) p := by
    funext p
    have hx (i : Fin 3) : D (unitX i) (V j) p = if j = i then 1 else 0 := by
      simpa only [Fin.succ_inj] using! D.Y_space i j.succ p
    have ht : D unitT (V j) p = 0 := D.Y_time j.succ p
    have he (i : Fin 3) : D (unitX i) (fun x => f x * V j x) p * stream S o i 0 p =
        (if j = i then f p * stream S o i 0 p else 0) +
        D (unitX i) f p * (V j p * stream S o i 0 p) := by
      rw [D.mul hf (V.smooth j),hx]
      split <;> ring
    simp only [column,Q,C,he,Finset.sum_add_distrib,mul_add,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    rw [D.mul hf (V.smooth j) unitT p,ht]
    have hu : stream S o j 0 p = F S o 0 j.succ p + V j p * F S o 0 0 p := by
      unfold stream F
      rw [hs _ j.succ 0]
    rw [hu]
    ring
  rw [he]
  exact (column_zero h hc o j.succ hf hk).plus
    (column_zero h hc o 0 (hf.mul (V.smooth j)) hk.mul_right)

lemma trace_eq (hz : TraceFree S) (o : Pt) (p : Chart) :
    correction S o p = density S o p := by
  rw [density,Fin.sum_univ_succ]
  simp only [Y,driver_time,driver_space,mul_one,correction,stream,Finset.sum_add_distrib]
  have hi : (∑ i : Fin 3, F S o i.succ i.succ p) = F S o 0 0 p := hz _
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma radial_stream (hs : Symmetric S) (o : Pt) (p : Chart) :
    (∑ i, V i p * stream S o i 0 p) =
      density S o p - (1 - a2 p.2) * F S o 0 0 p := by
  have hi (i : Fin 3) : V i p * stream S o i 0 p =
      F S o 0 i.succ p * p.2 i + (p.2 i)^2 * F S o 0 0 p := by
    unfold stream F V
    rw [hs _ i.succ 0]
    ring
  conv_rhs => rw [density,Fin.sum_univ_succ]
  simp only [hi,Finset.sum_add_distrib,← Finset.sum_mul,Y,driver_time,driver_space,a2]
  ring

lemma radial_C (hs : Symmetric S) (o : Pt) (p : Chart) (j : Fin 3) :
    (∑ i, V i p * C S o i j p) =
      J S o j p - (1 - a2 p.2) * stream S o j 0 p := by
  have hi (i : Fin 3) : V i p * C S o i j p =
      stream S o j i.succ p * Y i.succ p + (p.2 i)^2 * stream S o j 0 p := by
    simp only [C,stream,F,V,Y,driver_space]
    rw [hs _ i.succ j.succ,hs _ i.succ 0,hs _ 0 j.succ]
    ring
  conv_rhs => rw [J,Fin.sum_univ_succ]
  simp only [hi,Finset.sum_add_distrib,← Finset.sum_mul,Y,driver_time,driver_space,a2]
  ring

def dx (f : Vel → ℝ) (i : Fin 3) := D (Pi.single i (1:ℝ)) f
def ts (f : ℝ → ℝ) (t : ℝ) := t * deriv f t

def Radial (f g : Vel → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ ∀ v i, dx f i v = g v * v i

def wt (a : ℝ → ℝ) (b c : Vel → ℝ) (p : Chart) := a p.1 * (b p.2 * c p.2)

variable {a : ℝ → ℝ} {b c u : Vel → ℝ}

lemma wt_reg (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : Radial c u) :
    ContDiff ℝ 1 (wt a b c) :=
  (ha.comp contDiff_fst).mul ((hb.mul hu.1).comp contDiff_snd)

lemma wt_cpt (ha : HasCompactSupport a) (b : Vel → ℝ) (hu : Radial c u) :
    HasCompactSupport (wt a b c) := product_support ha (show HasCompactSupport (fun v => b v * c v) from hu.2.1.mul_left)

lemma wt_space (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : Radial c u)
    (p : Chart) (i : Fin 3) :
    D (unitX i) (wt a b c) p =
      a p.1 * c p.2 * dx b i p.2 + a p.1 * b p.2 * u p.2 * V i p := by
  unfold wt
  rw [product_X ha (hb.mul hu.1),D.mul hb hu.1]
  change _ * (_ * dx c i p.2 + dx b i p.2 * _) = _
  rw [hu.2.2]
  unfold V
  ring

lemma wt_time (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : Radial c u)
    (p : Chart) :
    p.1 * D unitT (wt a b c) p = ts a p.1 * (b p.2 * c p.2) := by
  unfold wt
  rw [product_T ha (hb.mul hu.1),ts]
  ring

def ang (S : Tensor) (o : Pt) (b : Vel → ℝ) (p : Chart) :=
  ∑ i, dx b i p.2 * stream S o i 0 p

def bent (S : Tensor) (o : Pt) (b : Vel → ℝ) (p : Chart) :=
  ∑ j, ∑ i, dx (dx b j) i p.2 * C S o i j p

lemma wt_part (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hu : Radial c u)
    (p : Chart) (q : Fin 3 → ℝ) :
    (∑ i, D (unitX i) (wt a b c) p * q i) =
      a p.1 * c p.2 * (∑ i, dx b i p.2 * q i) +
      a p.1 * b p.2 * u p.2 * (∑ i, V i p * q i) := by
  simp only [wt_space ha hb hu,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma wt_budget (hz : TraceFree S) (o : Pt) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hu : Radial c u) (p : Chart) :
    budget S o (wt a b c) p =
      a p.1 * c p.2 * cross S o b p +
      a p.1 * b p.2 * u p.2 * (W S o p - (1 - a2 p.2) * density S o p) +
      (3 * a p.1 - ts a p.1) * b p.2 * c p.2 * density S o p := by
  rw [budget,wt_part ha hb hu p (fun i => J S o i p),radial,trace_eq hz,wt_time ha hb hu]
  unfold wt cross dx
  ring

lemma wt_column (hs : Symmetric S) (o : Pt) (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hu : Radial c u) (p : Chart) :
    column S o 0 (wt a b c) p =
      a p.1 * c p.2 * ang S o b p +
      a p.1 * b p.2 * u p.2 * (density S o p - (1 - a2 p.2) * F S o 0 0 p) +
      (2 * a p.1 - ts a p.1) * b p.2 * c p.2 * F S o 0 0 p := by
  rw [column,wt_part ha hb hu p (fun i => stream S o i 0 p),radial_stream hs,wt_time ha hb hu]
  unfold wt ang
  ring

lemma wt_Q (hs : Symmetric S) (o : Pt) (ha : ContDiff ℝ 1 a)
    (hb : ∀ j, ContDiff ℝ 1 (dx b j)) (hu : Radial c u) (p : Chart) :
    (∑ j, Q S o j (wt a (dx b j) c) p) =
      a p.1 * c p.2 * bent S o b p +
      a p.1 * u p.2 * (cross S o b p - (1-a2 p.2) * ang S o b p) +
      (3 * a p.1 - ts a p.1) * c p.2 * ang S o b p := by
  unfold bent cross ang
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Q,wt_part ha (hb j) hu p (fun i => C S o i j p),radial_C hs,wt_time ha (hb j) hu]
  rw [Finset.mul_sum]
  unfold wt dx
  ring

def gap (z : Vel) := 1 - a2 z
def withGap (f : Vel → ℝ) := fun z => gap z * f z

lemma gap_grad (z : Vel) (i : Fin 3) : dx gap i z = -2 * z i := by
  have hc : ContDiff ℝ 1 gap := contDiff_const.sub (a2_smooth.of_le (by simp))
  have hd := D.path hc (Pi.single i (1:ℝ)) z
  have he := (a2_path z (Pi.single i (1:ℝ))).const_sub 1
  refine (hd.unique he).trans ?_
  simp [velDot,Pi.single_apply,mul_ite]

lemma Radial.gapmul (hu : Radial c u) :
    Radial (withGap c) (fun z => gap z * u z - 2 * c z) := by
  have hc : ContDiff ℝ 1 gap := contDiff_const.sub (a2_smooth.of_le (by simp))
  refine ⟨hc.mul hu.1,hu.2.1.mul_left,?_⟩
  intro z i
  unfold dx withGap
  rw [D.mul hc hu.1]
  change gap z * dx c i z + dx gap i z * c z = _
  rw [hu.2.2,gap_grad]
  ring

def remnant (S : Tensor) (o : Pt) (a : ℝ → ℝ) (b h p k : Vel → ℝ) (z : Chart) :=
  (h z.2 * (2*a z.1 - 3*ts a z.1 + ts (ts a) z.1) +
   (gap z.2 * p z.2) * (2*ts a z.1 - 5*a z.1) +
   (gap z.2 * (gap z.2 * k z.2)) * a z.1) * b z.2 * F S o 0 0 z +
  2 * (h z.2 * (2*a z.1 - ts a z.1) - (gap z.2 * p z.2) * a z.1) * ang S o b z +
  (h z.2 * a z.1) * bent S o b z

set_option maxHeartbeats 600000 in
theorem cancellation (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (o : Pt) (ha : ContDiff ℝ 1 a) (ht : ContDiff ℝ 1 (ts a))
    (hk : HasCompactSupport a) (hb : ContDiff ℝ 1 b) (hd : ∀ j, ContDiff ℝ 1 (dx b j))
    {l q k : Vel → ℝ} (hl : Radial l q) (hq : Radial q k) :
    balanced (fun z => a z.1 * b z.2 * k z.2 * W S o z - remnant S o a b l q k z) := by
  have htk : HasCompactSupport (ts a) := hk.deriv.mul_left
  have h₀ : balanced (budget S o (wt a b q)) :=
    budget_zero h hc o (wt_reg ha hb hq) (wt_cpt hk b hq)
  have h₁ := column_zero h hc o 0 (wt_reg ha hb hq.gapmul) (wt_cpt hk b hq.gapmul)
  have h₂ := column_zero h hc o 0 (wt_reg ht hb hl) (wt_cpt htk b hl)
  have h₃ := column_zero h hc o 0 (wt_reg ha hb hl) (wt_cpt hk b hl)
  have h₄ := balanced.total (fun i => Q_zero h hc hs o i (wt_reg ha (hd i) hl)
    (wt_cpt hk _ hl))
  convert (((h₀.plus h₁).plus h₂).minus h₃).minus h₄ using 1
  funext z
  rw [wt_budget hz o ha hb hq,wt_column hs o ha hb hq.gapmul,
    wt_column hs o ht hb hl,wt_column hs o ha hb hl,wt_Q hs o ha hd hl]
  unfold remnant withGap gap
  ring


/-! Compare a layer at distance ε to a layer no wider than δ.
A bound for the second primitive is uniform in the thinner layer. -/

def gapShift (ε x : ℝ) := θ ((x-ε)/ε)
def broad (ε : ℝ) (v : Vel) := slope ((gap v-ε)/ε) / ε
def spread (δ ε x : ℝ) := (θ (x/δ) - gapShift ε x) / 4
def bump (δ ε x : ℝ) := ∫ y in 0..x, spread δ ε y
def low (δ ε : ℝ) (v : Vel) := bump δ ε (gap v)
def mid (δ ε : ℝ) (v : Vel) := -2 * spread δ ε (gap v)
def high (δ ε : ℝ) (v : Vel) := K δ v - broad ε v

lemma broad_nonneg (he : 0 < ε) (v : Vel) : 0 ≤ broad ε v :=
  div_nonneg (slope_pos _) he.le

lemma broad_live (he : 0 < ε) (hv : broad ε v ≠ 0) : ε < gap v ∧ gap v < 2*ε := by
  constructor
  · by_contra! h
    exact hv (by simp [broad,slope_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) he.le)])
  · by_contra! h
    have hh : 1 ≤ (gap v-ε)/ε := (le_div_iff₀ he).mpr (by linarith)
    exact hv (by rw [broad,slope_right hh,zero_div])

lemma spread_smooth (δ ε : ℝ) : ContDiff ℝ 1 (spread δ ε) :=
  ((θ_one.comp (contDiff_id.div_const δ)).sub
    (θ_one.comp ((contDiff_id.sub contDiff_const).div_const ε))).div_const _

lemma spread_out (hd : 0 < δ) (he : δ ≤ ε) (hx : t ≤ 0 ∨ 2*ε ≤ t) :
    spread δ ε t = 0 := by
  have hp := hd.trans_le he
  unfold spread gapShift θ
  rcases hx with hx|hx
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hd.le),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : t-ε ≤ 0) hp.le)]
    norm_num
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr
      (by linarith : 1*δ ≤ t)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hp).mpr
      (by linarith : 1*ε ≤ t-ε))]
  norm_num

lemma spread_bound (δ ε t : ℝ) : |spread δ ε t| ≤ 1/4 := by
  unfold spread gapShift
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [abs_le]
  have h (x : ℝ) : 0 ≤ θ x ∧ θ x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  constructor <;> linarith [h (t/δ),h ((t-ε)/ε)]

lemma bump_deriv (δ ε t : ℝ) : HasDerivAt (bump δ ε) (spread δ ε t) t := by
  have hc := (spread_smooth δ ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma bump_smooth (δ ε : ℝ) : ContDiff ℝ 1 (bump δ ε) := by
  have he : deriv (bump δ ε) = spread δ ε := funext fun _ => (bump_deriv _ _ _).deriv
  rw [contDiff_one_iff_deriv,he]
  exact ⟨fun _ => (bump_deriv _ _ _).differentiableAt,(spread_smooth _ _).continuous⟩

lemma bump_off (hd : 0 < δ) (he : δ ≤ ε) (ht : t ≤ 0) : bump δ ε t = 0 := by
  unfold bump
  have hh : EqOn (spread δ ε) (fun _ => (0:ℝ)) (uIcc 0 t) := by
    rw [uIcc_of_ge ht]
    exact fun _ hx => spread_out hd he (Or.inl hx.2)
  rw [intervalIntegral.integral_congr hh]
  simp

lemma bump_bound (hd : 0 < δ) (he : δ ≤ ε) (t : ℝ) : |bump δ ε t| ≤ ε := by
  have he' := hd.trans_le he
  rcases le_or_gt t 0 with ht|ht
  · rw [bump_off hd he ht,abs_zero]
    exact he'.le
  have ht' (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 2*ε) : |bump δ ε x| ≤ ε := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := x) (f := spread δ ε) (C := 1/4)
      (fun y _ => by rw [Real.norm_eq_abs]; exact spread_bound _ _ _)
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx] at hi
    unfold bump
    linarith
  rcases le_or_gt t (2*ε) with huu|huu
  · exact ht' t ht.le huu
  have hc := (spread_smooth δ ε).continuous
  have hh : EqOn (spread δ ε) (fun _ => (0:ℝ)) (uIcc (2*ε) t) := by
    rw [uIcc_of_le huu.le]
    exact fun _ hx => spread_out hd he (Or.inr hx.1)
  have heq : bump δ ε t = bump δ ε (2*ε) := by
    unfold bump
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (2*ε)) (hc.intervalIntegrable _ t),
      intervalIntegral.integral_congr hh]
    simp
  rw [heq]
  exact ht' _ (by positivity) le_rfl

lemma gap_reg : ContDiff ℝ 1 gap := contDiff_const.sub (a2_smooth.of_le (by simp))

lemma gap_path (v : Vel) (i : Fin 3) : HasDerivAt
    (fun s : ℝ => gap (v + s • Pi.single i (1:ℝ))) (-2*v i) 0 :=
  (gap_grad v i) ▸ D.path gap_reg (Pi.single i (1:ℝ)) v

lemma low_rad (hd : 0 < δ) (he : δ ≤ ε) : Radial (low δ ε) (mid δ ε) := by
  have hc : ContDiff ℝ 1 (low δ ε) := (bump_smooth δ ε).comp gap_reg
  refine ⟨hc,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact unit_ball
    intro v hv
    exact le_of_not_gt fun h => hv (bump_off hd he (sub_nonpos.mpr h.le))
  intro v i
  have hq := (bump_deriv δ ε _).comp 0 (gap_path v i)
  refine ((D.path hc (Pi.single i (1:ℝ)) v).unique hq).trans ?_
  simp only [zero_smul,add_zero,mid]
  ring

lemma mid_rad (hd : 0 < δ) (he : δ ≤ ε) : Radial (mid δ ε) (high δ ε) := by
  have hc : ContDiff ℝ 1 (mid δ ε) :=
    contDiff_const.mul ((spread_smooth δ ε).comp gap_reg)
  refine ⟨hc,?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact unit_ball
    intro v hv
    exact le_of_not_gt fun h => hv (by
      rw [mid,spread_out hd he (Or.inl (show gap v ≤ 0 from sub_nonpos.mpr h.le)),mul_zero])
  intro v i
  have hx := (θ_diff _).hasDerivAt.comp 0 ((gap_path v i).div_const δ)
  have hy := (θ_diff _).hasDerivAt.comp 0 (((gap_path v i).sub_const ε).div_const ε)
  have hq := (((hx.sub hy).div_const 4).const_mul (-2))
  refine ((D.path hc (Pi.single i (1:ℝ)) v).unique hq).trans ?_
  simp only [zero_smul,add_zero,high,broad,K,slope,gap]
  ring

lemma layers_off (hd : 0 < δ) (he : δ ≤ ε) (hv : 1 ≤ a2 v) :
    low δ ε v = 0 ∧ mid δ ε v = 0 ∧ high δ ε v = 0 := by
  have hv' : gap v ≤ 0 := sub_nonpos.mpr hv
  have hb : broad ε v = 0 := by
    by_contra hn
    linarith [(broad_live (hd.trans_le he) hn).1]
  rw [low,bump_off hd he hv',mid,spread_out hd he (Or.inl hv'),high,K_off hd hv,hb]
  simp

lemma mid_bound (hd : 0 < δ) (he : δ ≤ ε) (v : Vel) :
    |gap v * mid δ ε v| ≤ ε := by
  rcases le_or_gt (gap v) 0 with hh|hh
  · rw [mid,spread_out hd he (Or.inl hh),mul_zero,mul_zero,abs_zero]
    exact hd.le.trans he
  rcases le_or_gt (2*ε) (gap v) with hx|hx
  · rw [mid,spread_out hd he (Or.inr hx),mul_zero,mul_zero,abs_zero]
    exact hd.le.trans he
  rw [mid,abs_mul,abs_mul,abs_of_pos hh,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [hh,hx,spread_bound δ ε (gap v)]

lemma high_bound {A : ℝ} (ha : 1 ≤ A) (hs : ∀ t, slope t ≤ A)
    (hd : 0 < δ) (he : δ ≤ ε) (v : Vel) :
    |gap v * (gap v * high δ ε v)| ≤ 5*A*ε := by
  have hp := hd.trans_le he
  have hi : |gap v * (gap v * K δ v)| ≤ A*ε := by
    by_cases h : K δ v = 0
    · simp [h,mul_nonneg (zero_le_one.trans ha) hp.le]
    obtain ⟨hl,hu⟩ := K_inside hd h
    rw [abs_mul,abs_of_nonneg (show 0 ≤ gap v from sub_nonneg.mpr hu.le),mul_comm A]
    exact mul_le_mul (by unfold gap; linarith) (defect_bound ha hs hd v)
      (abs_nonneg _) hp.le
  have hj : |gap v * (gap v * broad ε v)| ≤ (2*ε)*(2*A) := by
    by_cases h : broad ε v = 0
    · simp [h]
      positivity
    obtain ⟨hl,hu⟩ := broad_live hp h
    have hv := hp.trans hl
    have hh : gap v * broad ε v ≤ 2*A := by
      calc
        _ ≤ 2*ε * broad ε v := mul_le_mul_of_nonneg_right hu.le (broad_nonneg hp v)
        _ = 2*slope ((gap v-ε)/ε) := by rw [broad,mul_assoc,mul_div_cancel₀ _ hp.ne']
        _ ≤ 2*A := by gcongr; exact hs _
    rw [abs_of_nonneg (mul_nonneg hv.le (mul_nonneg hv.le (broad_nonneg hp v)))]
    exact mul_le_mul hu.le hh (mul_nonneg hv.le (broad_nonneg hp v)) (by positivity)
  rw [high,mul_sub,mul_sub]
  exact (abs_sub _ _).trans ((add_le_add hi hj).trans_eq (by ring))


/-! Bounds at the time and angular cutoffs. The width δ plays
no role in the constants. -/

variable {A B L G : ℝ}

lemma ts_reg (R : ℝ) : ContDiff ℝ 1 (ts (η R)) := by
  have h : ContDiff ℝ (1+1) (η R) := by
    have hh : ContDiff ℝ (1+1) θ := Real.smoothTransition.contDiff (n := 2)
    exact hh.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))
  exact contDiff_id.mul h.deriv'

lemma ts_comp (a : ℝ → ℝ) (c : ℝ) : ts (fun s => a (c*s)) = fun s => ts a (c*s) := by
  funext s
  rw [ts,ts,deriv_comp_mul_left,smul_eq_mul]
  ring

lemma η_comp (R : ℝ) : η R = fun s => η 1 (R⁻¹*s) := by
  funext s
  unfold η
  congr 2
  rw [mul_pow,inv_pow,one_pow,div_one,div_eq_mul_inv,mul_comm]

lemma ts_cont (ha : ContDiff ℝ 1 a) : Continuous (ts a) :=
  continuous_id.mul (ha.continuous_deriv le_rfl)

def timeSize (t : ℝ) := |η 1 t| + |ts (η 1) t| + |ts (ts (η 1)) t|

lemma time_cap : ∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ), 0 < R → ∀ t, |t| ≤ 2*R →
    |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G := by
  have hc : Continuous timeSize :=
    (((η_smooth 1).continuous.abs).add (ts_cont (η_smooth 1)).abs).add
      (ts_cont (ts_reg 1)).abs
  obtain ⟨G,hG⟩ := (isCompact_Icc (a := -(2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max G 1,le_max_right _ _,?_⟩
  intro R hR x hx
  have hx' : |R⁻¹*x| ≤ 2 := by
    rw [abs_mul,abs_inv,abs_of_pos hR,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ hR).mpr hx
  have hu := (hG _ (abs_le.mp hx')).trans (le_max_left G 1)
  rw [Real.norm_eq_abs] at hu
  have he := (le_abs_self _).trans hu
  unfold timeSize at he
  rw [η_comp R,ts_comp,ts_comp]
  dsimp only
  generalize R⁻¹*x = s at *
  have h₀ := abs_nonneg (η 1 s)
  have h₁ := abs_nonneg (ts (η 1) s)
  have h₂ := abs_nonneg (ts (ts (η 1)) s)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma time_off (hR : 0 < R) (ht : 2*R < |t|) :
    η R t = 0 ∧ ts (η R) t = 0 ∧ ts (ts (η R)) t = 0 := by
  have h : η R =ᶠ[𝓝 t] (fun _ => 0) :=
    (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono
      (fun _ hu => η_off hR hu.le)
  have h' : ts (η R) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [h.eventuallyEq_nhds] with x hx
    rw [ts,hx.deriv_eq]
    simp
  refine ⟨h.self_of_nhds,h'.self_of_nhds,?_⟩
  rw [ts,h'.deriv_eq]
  simp

lemma cap_deriv_reg (n : Vel) (a : ℝ) (i : Fin 3) : ContDiff ℝ 1 (dx (cap n a) i) := by
  have h : ContDiff ℝ (1+1) (cap n a) := by
    have hh : ContDiff ℝ (1+1) θ := Real.smoothTransition.contDiff (n := 2)
    apply hh.comp
    unfold velDot
    fun_prop
  exact (h.fderiv_right le_rfl).clm_apply contDiff_const

def gradSize (b : Vel → ℝ) (v : Vel) := ∑ j, ∑ i, |dx (dx b j) i v|

lemma grad_cap (hd : ∀ i, ContDiff ℝ 1 (dx b i)) :
    ∃ B, 0 ≤ B ∧ ∀ v, a2 v ≤ 1 → gradSize b v ≤ B := by
  have hc : Continuous (gradSize b) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
      (D.cont (hd j) (Pi.single i (1:ℝ))).abs
  obtain ⟨G,hG⟩ := unit_ball.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max G 0,le_max_right _ _,?_⟩
  intro v hv
  have hh := hG v hv
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans (hh.trans (le_max_left _ _))

lemma ang_bound (S : Tensor) (o : Pt) (hb : Angular b A) (hv : a2 p.2 ≤ 1) :
    |ang S o b p| ≤ 6*A*gross S o p := by
  have ha := zero_le_one.trans hb.cap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => A * (2*gross S o p)) ?_).trans_eq ?_)
  · intro i _
    rw [abs_mul]
    exact mul_le_mul (hb.bound _ _) (stream_bound _ _ _ _ hv) (abs_nonneg _) ha
  simp
  ring

lemma bent_bound (S : Tensor) (o : Pt) (hb : gradSize b p.2 ≤ B) (hv : a2 p.2 ≤ 1) :
    |bent S o b p| ≤ 4*B*gross S o p := by
  have hi (i j : Fin 3) : |C S o i j p| ≤ 4*gross S o p := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hu := (mul_le_of_le_one_left (abs_nonneg _) (coord_le hv j)).trans
      (stream_bound S o i 0 hv)
    change _ + |p.2 j| * _ ≤ _
    linarith only [hu,stream_bound S o i j.succ hv]
  calc
    _ ≤ gradSize b p.2 * (4*gross S o p) := by
      unfold gradSize bent
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro j _
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi i j) (abs_nonneg _)
    _ ≤ B * (4*gross S o p) :=
      mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num) (gross_pos _ _ _))
    _ = _ := by ring

def allowance (A B L G : ℝ) := (13+5*L)*G + 48*G*A + 4*G*B

private lemma algebra_bound {x y z f e l q k a c m : ℝ}
    (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hp : 0 ≤ ε)
    (hx : |x| ≤ G) (hy : |y| ≤ G) (hz : |z| ≤ G) (hf : |f| ≤ 1) (he : |e| ≤ m)
    (hl' : |l| ≤ ε) (hq : |q| ≤ ε) (hk : |k| ≤ 5*L*ε)
    (ha' : |a| ≤ 6*A*m) (hc : |c| ≤ 4*B*m) :
    |(l*(2*x-3*y+z)+q*(2*y-5*x)+k*x)*f*e+2*(l*(2*x-y)-q*x)*a+(l*x)*c| ≤
      allowance A B L G * ε * m := by
  have h₁ : |2*x-3*y+z| ≤ 6*G := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) hz).trans ?_)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [hx,hy]
  have h₂ : |2*y-5*x| ≤ 7*G := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith only [hx,hy]
  have h₃ : |2*x-y| ≤ 3*G := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx,hy]
  have h₄ : |l*(2*x-3*y+z)+q*(2*y-5*x)+k*x| ≤ ε*(6*G)+ε*(7*G)+(5*L*ε)*G := by
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul hl' h₁ (abs_nonneg _) hp)
        (by rw [abs_mul]; exact mul_le_mul hq h₂ (abs_nonneg _) hp)))
      (by rw [abs_mul]; exact mul_le_mul hk hx (abs_nonneg _) (by positivity)))
  have h₅ : |l*(2*x-y)-q*x| ≤ ε*(3*G)+ε*G := by
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul hl' h₃ (abs_nonneg _) hp)
      (by rw [abs_mul]; exact mul_le_mul hq hx (abs_nonneg _) hp))
  have hi := mul_le_mul (mul_le_mul h₄ hf (abs_nonneg _) (by positivity)) he
    (abs_nonneg _) (by positivity)
  have hj := mul_le_mul (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 2))
    ha' (abs_nonneg _) (by positivity)
  have hk' := mul_le_mul (mul_le_mul hl' hx (abs_nonneg _) hp)
    hc (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (add_le_add (add_le_add hi hj) hk').trans_eq (by unfold allowance; ring)

/-! Spatial variation in the physical, three-dimensional time slices. -/

def window (U : ℝ) : Set Chart := Icc (-U) U ×ˢ {v | a2 v < 1}
def confined (S : Tensor) (o : Pt) (U : ℝ) := (window U).indicator (gross S o)

def volumeCost (S : Tensor) (o : Pt) (U : ℝ) :=
  ∫ t in Icc (-U) U, interiorMass S o t / |t|^3

lemma confined_int (h : C1 S) (o : Pt) (U : ℝ) : Integrable (confined S o U) := by
  have hm : MeasurableSet {v : Vel | a2 v < 1} := (isOpen_lt a2_cont continuous_const).measurableSet
  have hh : IntegrableOn (gross S o) (window U) :=
    ((h.total_cont o).continuousOn.integrableOn_compact
      ((isCompact_Icc (a := -U) (b := U)).prod unit_ball)).mono_set
        (fun _ hx => ⟨hx.1,(show _ < (1:ℝ) from hx.2).le⟩)
  exact hh.integrable_indicator (measurableSet_Icc.prod hm)

def boxMass (S : Tensor) (o : Pt) (U : ℝ) :=
  (Icc (-U) U).indicator (massChart S o)

lemma boxMass_eq (S : Tensor) (o : Pt) (U : ℝ) :
    boxMass S o U = fun t => ∫ v : Vel, confined S o U (t,v) := by
  funext t
  by_cases hu : t ∈ Icc (-U) U
  · rw [boxMass,Set.indicator_of_mem hu,massChart]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : a2 v < 1
    · rw [confined,Set.indicator_of_mem (show (t,v) ∈ window U from ⟨hu,hv⟩),
        mask,Set.indicator_of_mem (show (t,v) ∈ inside from hv)]
    rw [confined,Set.indicator_of_notMem (show (t,v) ∉ window U from fun h' => hv h'.2),
      mask,Set.indicator_of_notMem (show (t,v) ∉ inside from hv)]
  have he (v : Vel) : (t,v) ∉ window U := fun h' => hu h'.1
  simp [boxMass,confined,he,hu]

lemma confined_mass (h : C1 S) (o : Pt) (U : ℝ) :
    (∫ p, confined S o U p) = volumeCost S o U := by
  have hi : Integrable (confined S o U) ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    confined_int h o U
  rw [volumeCost,← integral_indicator measurableSet_Icc,
    show (volume : Measure Chart) = (volume : Measure ℝ).prod (volume : Measure Vel) from rfl,
    integral_prod _ hi,← boxMass_eq]
  apply integral_congr_ae
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with t ht
  simp only [boxMass,Set.indicator,mass_identity S o ht]

lemma remnant_bound (S : Tensor) (o : Pt) (hb : Angular b A)
    (hB : ∀ v, a2 v ≤ 1 → gradSize b v ≤ B)
    (hL : 1 ≤ L) (hs : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ t, |t| ≤ 2*R →
      |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (p : Chart) :
    |remnant S o (η R) b (low δ ε) (mid δ ε) (high δ ε) p| ≤
      allowance A B L G * ε * confined S o (2*R) p := by
  by_cases hw : p ∈ window (2*R)
  · rw [confined,Set.indicator_of_mem hw]
    have hv : a2 p.2 ≤ 1 := (show a2 p.2 < 1 from hw.2).le
    obtain ⟨h₁,h₂,h₃⟩ := ht p.1 (abs_le.mpr hw.1)
    exact algebra_bound (zero_le_one.trans hG) (zero_le_one.trans hL) (hd.le.trans he)
      h₁ h₂ h₃ (hb.abs_bound p.2) (entry_bound S o 0 0 p)
      (bump_bound hd he (gap p.2)) (mid_bound hd he _) (high_bound hL hs hd he _)
      (ang_bound S o hb hv) (bent_bound S o (hB p.2 hv) hv)
  rw [confined,Set.indicator_of_notMem hw,mul_zero]
  rcases le_or_gt 1 (a2 p.2) with hv|hv
  · obtain ⟨hl,hm,hh⟩ := layers_off hd he hv
    simp [remnant,hl,hm,hh]
  have hx : 2*R < |p.1| := lt_of_not_ge fun hx => hw ⟨abs_le.mp hx,hv⟩
  obtain ⟨h₁,h₂,h₃⟩ := time_off hr hx
  simp [remnant,h₁,h₂,h₃]

/-- A direct deep-interior condition on the reading, not every component.
A fixed-width shell at the vertex implies this with twice its width. -/
def Hollow (S : Tensor) (o : Pt) (κ : ℝ) :=
  ∀ p : Chart, κ < |p.1| * gap p.2 → W S o p = 0

def innerEdge (S : Tensor) (o : Pt) (R : ℝ) (b : Vel → ℝ) (ε : ℝ) (p : Chart) :=
  2 * η R p.1 * b p.2 * broad ε p.2 * W S o p

lemma innerEdge_int (h : C1 S) (o : Pt) (hb : Angular b A)
    (hr : 0 < R) (he : 0 < ε) : Integrable (innerEdge S o R b ε) := by
  have hx : HasCompactSupport (broad ε) := by
    apply HasCompactSupport.of_support_subset_isCompact unit_ball
    intro v hv
    have hh := he.trans (broad_live he hv).1
    exact (sub_pos.mp hh).le
  have hu : Continuous (broad ε) :=
    (slope_cont.comp ((gap_reg.continuous.sub continuous_const).div_const ε)).div_const ε
  have hk := product_support (η_compact hr) (show HasCompactSupport (fun v => b v * broad ε v)
    from hx.mul_left)
  have heq : innerEdge S o R b ε =
      (fun p : Chart => η R p.1 * (b p.2 * broad ε p.2)) * (fun p => 2 * W S o p) := by
    funext p
    simp only [innerEdge,Pi.mul_apply]
    ring
  rw [heq]
  exact ((((η_smooth R).continuous.comp continuous_fst).mul
    ((hb.smooth.continuous.mul hu).comp continuous_snd)).mul
      (continuous_const.mul (h.read_cont o))).integrable_of_hasCompactSupport hk.mul_right

lemma innerEdge_nonnegative (h : C1 S) (ha : AWEC S o) (hb : Angular b A)
    (hr : 0 < R) (he : 0 < ε) (hu : Hollow S o (R*ε)) :
    0 ≤ ∫ p, innerEdge S o R b ε p := by
  rw [chart_integral (innerEdge_int h o hb hr he)]
  apply integral_nonneg_of_ae
  filter_upwards [ha] with v hv
  by_cases hh : broad ε v = 0
  · simp [innerEdge,hh]
  have hq := (broad_live he hh).1
  have heq (t : ℝ) : innerEdge S o R b ε (t,v) = 2 * b v * broad ε v * W S o (t,v) := by
    rcases le_or_gt |t| R with ht|ht
    · simp [innerEdge,η_core hr ht]
    have h₀ : R*ε < |t| * gap v := mul_lt_mul_of_pos_of_nonneg' ht hq.le he (abs_nonneg _)
    simp [innerEdge,hu (t,v) h₀]
  simp_rw [heq]
  rw [integral_const_mul]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hb.pos _)) (broad_nonneg he _))
    (hv (sub_pos.mp (he.trans hq)))

lemma compare (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hb : Angular b A) (hx : ∀ j, ContDiff ℝ 1 (dx b j))
    (hB : ∀ v, a2 v ≤ 1 → gradSize b v ≤ B)
    (hL : 1 ≤ L) (hl : ∀ t, slope t ≤ L) (hG : 1 ≤ G)
    (ht : ∀ t, |t| ≤ 2*R →
      |η R t| ≤ G ∧ |ts (η R) t| ≤ G ∧ |ts (ts (η R)) t| ≤ G)
    (hr : 0 < R) (hd : 0 < δ) (he : δ ≤ ε) (hu : Hollow S o (R*ε)) :
    -(2 * allowance A B L G * ε * volumeCost S o (2*R)) ≤
      ∫ p, edge S o (η R) b δ p := by
  let m := remnant S o (η R) b (low δ ε) (mid δ ε) (high δ ε)
  have hp := hd.trans_le he
  have hi := edge_int h o (η_smooth R) (η_compact hr) hb.smooth hd
  have hj := innerEdge_int h o hb hr hp
  have hz' := cancellation h hc hs hz o (η_smooth R) (ts_reg R) (η_compact hr) hb.smooth hx
    (low_rad hd he) (mid_rad hd he)
  let q := fun z : Chart => η R z.1 * b z.2 * high δ ε z.2 * W S o z
  have heq : q = fun z => (edge S o (η R) b δ z - innerEdge S o R b ε z) * (1/2:ℝ) := by
    funext z
    unfold q high edge innerEdge
    ring
  have iq : Integrable q := by rw [heq]; exact (hi.sub hj).mul_const _
  have im : Integrable m := by
    have ix := iq.sub hz'.1
    convert ix using 1
    funext z
    change m z = q z - (q z - m z)
    ring
  have hh : (∫ z, q z - m z) = 0 := hz'.2
  rw [integral_sub iq im,heq,integral_mul_const,integral_sub hi hj] at hh
  have hk : |∫ z, m z| ≤ allowance A B L G * ε * volumeCost S o (2*R) := by
    rw [← confined_mass h,← integral_const_mul]
    exact abs_integral_le_integral_abs.trans
      (integral_mono im.abs ((confined_int h o _).const_mul _)
        (remnant_bound S o hb hB hL hl hG ht hr hd he))
  linarith only [hh,(abs_le.mp hk).1,innerEdge_nonnegative h ha hb hr hp hu]

/-! Sharp order of the necessary cumulative variation. Floored denotes
a positive lower multiple of the truncation radius on the whole tail. -/

variable {κ : ℝ}

def Floored (S : Tensor) (o : Pt) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ U in atTop, c*U ≤ volumeCost S o U

theorem cap_cost (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (N : ℝ)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, N ≤ t → hard S o t v ≤ -ε) :
    Floored S o := by
  let a := max 1 (2 / (r/2)^2)
  have he : 1 ≤ a := le_max_left _ _
  have hx : 2 ≤ a*(r/2)^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  obtain ⟨L,hL,hL'⟩ := slope_cap
  have hp := cap_angular hn he hL hL'
  obtain ⟨c,hc₀,d,hd,hl⟩ := layer_mass hn he hp
  obtain ⟨B,hB,hB'⟩ := grad_cap (cap_deriv_reg n a)
  obtain ⟨G,hG,hG'⟩ := time_cap
  let m := allowance (a*L) B L G
  have hm : 0 < m := by unfold m allowance; positivity
  refine ⟨c * (ε/2) / (4*m*κ), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*N)] with U hU hN
  let R := U/2
  have hR : 0 < R := half_pos hU
  have hR' : N ≤ R := by unfold R; linarith
  obtain ⟨d',hd',hne⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hx hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let δ := min (min d d') (κ/R)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (by positivity)
  have h₁ := compare h hc hs hz ha hp (cap_deriv_reg n a) hB' hL hL' hG
    (hG' R hR) hR hδ (min_le_right _ _)
    (show Hollow S o (R*(κ/R)) by rwa [mul_div_cancel₀ _ hR.ne'])
  have h₂ := hne δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := mul_le_mul_of_nonpos_right
    (hl δ hδ ((min_le_left _ _).trans (min_le_left _ _)))
    (show -(ε/2) ≤ 0 by linarith)
  have h₄ : c*(ε/2) ≤ 2*m*(κ/R)*volumeCost S o (2*R) := by
    unfold m
    linarith only [h₁,h₂,h₃]
  rw [show 2*R = U from by unfold R; ring] at h₄
  have hrw : 2*m*(κ/R)*volumeCost S o U = 4*m*κ*volumeCost S o U / U := by
    unfold R
    ring
  rw [hrw,le_div_iff₀ hU] at h₄
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (volumeCost _ _ _)]
  exact h₄

theorem residual (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ) (hm : ¬ Floored S o) :
    IsGδ (good S o) ∧ Dense (good S o) := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  rw [good_eq]
  refine ⟨IsGδ.iInter_of_isOpen (open_patch h o),
    dense_iInter_of_isOpen_nat (open_patch h o) ?_⟩
  intro k
  rw [Metric.dense_iff]
  intro n r hr
  have he : 0 < 1 / ((k:ℝ)+1) := by positivity
  have hx : ∃ v, a2 v = 1 ∧ dist v n.val < r ∧
      ∃ t, (k:ℝ) ≤ t ∧ -(1 / ((k:ℝ)+1)) < hard S o t v := by
    by_contra! hh
    exact hm (cap_cost h hc hs hz ha hk hu (n := n.val) n.property hr he k hh)
  obtain ⟨v,hv,hd,ht⟩ := hx
  exact ⟨⟨v,hv⟩,hd,ht⟩

theorem negative_cost (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hk : 0 < κ) (hu : Hollow S o κ)
    (hn : NegativeCap S o) : Floored S o := by
  by_contra hm
  obtain ⟨A,hA,hp,hq⟩ := hn
  obtain ⟨n,hx,hg⟩ := (residual h hc hs hz ha hk hu hm).2.inter_open_nonempty A hA hp
  obtain ⟨l,hl,ht⟩ := hq n hx
  exact hl.not_ge (good_limit hg ht)

/-- Actual coordinate support suffices. No control on the exterior is used. -/
def InteriorVoid (S : Tensor) (o : Pt) (r : ℝ) :=
  ∀ (t : ℝ) (x : Vel), Real.sqrt (a2 x) + r < |t| →
    ∀ i j, S (o + Fin.cases t x) i j = 0

lemma hollow_of_void (hv : InteriorVoid S o r) : Hollow S o (2*r) := by
  intro p hp
  obtain ⟨t,z⟩ := p
  change 2*r < |t| * (1-a2 z) at hp
  have hx : |t| * Real.sqrt (a2 z) + r < |t| := by
    have hh := mul_nonneg (abs_nonneg t) (sq_nonneg (1-Real.sqrt (a2 z)))
    nlinarith only [hp,hh,congrArg (fun w => |t| * w) (Real.sq_sqrt (a2_pos z))]
  have hy : Real.sqrt (a2 (t • z)) + r < |t| := by
    rw [a2_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
    exact hx
  have he : ray o (t,z) = o + Fin.cases t (t • z) := by
    funext j
    cases j using Fin.cases <;> simp [ray,affine]
  simp [W,reading,he,hv t (t • z) hy]

theorem shell_obstruction (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hr : 0 < r) (hu : InteriorVoid S o r)
    (hn : NegativeCap S o) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ U in atTop,
      c*U ≤ ∫ t in Icc (-U) U, interiorMass S o t / |t|^3 :=
  negative_cost h hc hs hz ha (by positivity : 0 < 2*r) (hollow_of_void hu) hn

#print axioms cancellation
#print axioms compare
#print axioms residual
#print axioms shell_obstruction

/-! The lower bound forces cubic spatial mass and at least linear size
at common times with arbitrarily large absolute value. -/

lemma boxMass_int (h : C1 S) (o : Pt) (U : ℝ) :
    Integrable (boxMass S o U) ∧ (∫ t, boxMass S o U t) = volumeCost S o U := by
  have hi : Integrable (confined S o U) ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    confined_int h o U
  rw [boxMass_eq,← confined_mass h]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

lemma high_times (h : C1 S) (hf : Floored S o) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, ∃ t, N < |t| ∧ c < massChart S o t := by
  obtain ⟨m,hm,hu⟩ := hf
  refine ⟨m/4,by positivity,?_⟩
  intro N
  by_contra! hh
  obtain ⟨ih,eh⟩ := boxMass_int h o N
  obtain ⟨U,hU,h₁,h₂⟩ := (hu.and ((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop (2*volumeCost S o N/m)))).exists
  obtain ⟨iu,eu⟩ := boxMass_int h o U
  let c := fun _ : ℝ => m/4
  have ic : Integrable ((Icc (-U) U).indicator c) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hc : (∫ t, (Icc (-U) U).indicator c t) = (2*U)*(m/4) := by
    rw [integral_indicator measurableSet_Icc]
    unfold c
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
    ring
  have hl (t : ℝ) : boxMass S o U t ≤
      boxMass S o N t + (Icc (-U) U).indicator c t := by
    have hn : 0 ≤ boxMass S o N t :=
      Set.indicator_nonneg (fun _ _ => massChart_pos _ _ _) _
    by_cases ht : t ∈ Icc (-U) U
    · rw [boxMass,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
      by_cases hg : t ∈ Icc (-N) N
      · rw [boxMass,Set.indicator_of_mem hg]
        exact le_add_of_nonneg_right (by unfold c; positivity)
      exact (hh t (lt_of_not_ge (mt abs_le.mp hg))).trans (le_add_of_nonneg_left hn)
    rw [boxMass,Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,add_zero]
    exact hn
  have hi := integral_mono iu (ih.add ic) hl
  simp only [Pi.add_apply,eu,integral_add ih ic,eh,hc] at hi
  linarith only [hi,hU,(div_lt_iff₀ hm).mp h₂]

def ballWeight := {z : Vel | a2 z < 1}.indicator (fun _ => (1:ℝ))

lemma ballWeight_int : Integrable ballWeight := by
  have hi : IntegrableOn (fun _ : Vel => (1:ℝ)) {v | a2 v ≤ 1} :=
    continuous_const.continuousOn.integrableOn_compact unit_ball
  exact (hi.mono_set (fun _ hv => (show _ < (1:ℝ) from hv).le)).integrable_indicator
    (isOpen_lt a2_cont continuous_const).measurableSet

def unitSize : ℝ := ∫ z : Vel, ballWeight z

lemma unitSize_nonneg : 0 ≤ unitSize := by
  exact integral_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma inner_ball {c : ℝ} (hc : 0 < c) (z : Vel) :
    a2 (c⁻¹ • z) < 1 ↔ a2 z < c^2 := by
  rw [a2_smul,inv_pow,← div_eq_inv_mul,div_lt_one (by positivity)]

lemma ball_scaled {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : Vel => ballWeight (c⁻¹ • z)) ∧
    (∫ z : Vel, ballWeight (c⁻¹ • z)) = c^3*unitSize := by
  constructor
  · exact ballWeight_int.comp_smul (inv_ne_zero hc.ne')
  rw [Measure.integral_comp_smul volume ballWeight c⁻¹]
  have hr : Module.finrank ℝ Vel = 3 := by simp [Vel]
  rw [hr,inv_pow,inv_inv,abs_pow,abs_of_pos hc,smul_eq_mul]
  rfl

lemma void_chart (hv : InteriorVoid S o r) (ht : 0 < |t|) {c : ℝ}
    (hc : 0 < c) (he : c*|t| = |t|-r) (hz : a2 v < c^2) :
    mask S o (t,v) = 0 := by
  have hx : Real.sqrt (a2 (t • v)) + r < |t| := by
    have hi : Real.sqrt (a2 v) < c := (Real.sqrt_lt (a2_pos v) hc.le).mpr hz
    rw [a2_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
    linarith only [he,mul_lt_mul_of_pos_left hi ht]
  have hh : gross S o (t,v) = 0 := by
    rw [← spatial_shift]
    simp [spatial,hv _ _ hx]
  simp [mask,Set.indicator,hh]

lemma shell_size (h : C1 S) (hr : 0 < r) (hv : InteriorVoid S o r)
    (ht : r < |t|) {M : ℝ} (hm : 0 < M)
    (hb : ∀ v, a2 v < 1 → ∀ i j, |F S o i j (t,v)| ≤ M * |t|) :
    massChart S o t ≤ 48 * M * r * unitSize := by
  let c := (|t|-r)/|t|
  have ht' := hr.trans ht
  have hc : 0 < c := div_pos (sub_pos.mpr ht) ht'
  have he : c*|t| = |t|-r := div_mul_cancel₀ _ ht'.ne'
  have hc' : c < 1 := (div_lt_one ht').mpr (by linarith)
  have hc₂ : c^2 < 1 := by nlinarith
  obtain ⟨hi,hx⟩ := ball_scaled hc
  have hh (v : Vel) : mask S o (t,v) ≤
      (16*M*|t|) * (ballWeight v - ballWeight (c⁻¹ • v)) := by
    by_cases ha : a2 v < c^2
    · rw [void_chart hv ht' hc he ha]
      simp [ballWeight,ha,ha.trans hc₂,inner_ball hc]
    by_cases hu : a2 v < 1
    · rw [mask,Set.indicator_of_mem (show (t,v) ∈ inside from hu)]
      simp only [ballWeight,Set.indicator,mem_ofPred,inner_ball hc,hu,ha,ite_true,ite_false,
        sub_zero,mul_one]
      calc
        gross S o (t,v) ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, M*|t| :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb v hu i j
        _ = _ := by simp; ring
    rw [mask,Set.indicator_of_notMem (show (t,v) ∉ inside from hu)]
    simp [ballWeight,ha,hu,inner_ball hc]
  have hl := integral_mono (h.mask_int o t)
    ((ballWeight_int.sub hi).const_mul (16*M*|t|)) hh
  simp only [Pi.sub_apply,integral_const_mul,integral_sub ballWeight_int hi,hx] at hl
  have hz : |t| * (1-c^3) ≤ 3*r := by
    have hi' : 1-c^3 ≤ 3*(1-c) := by
      nlinarith only [mul_nonneg (sq_nonneg (1-c)) (show 0 ≤ c+2 by linarith)]
    linarith only [he,mul_le_mul_of_nonneg_left hi' ht'.le]
  refine hl.trans ?_
  change 16*M*|t| * (unitSize - c^3*unitSize) ≤ _
  have h₀ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 16*M*unitSize by have := unitSize_nonneg; positivity)
  linarith only [h₀]

def PeakCost (S : Tensor) (o : Pt) (r : ℝ) : Prop :=
  ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ N : ℝ, ∃ t : ℝ,
      N < |t| ∧ c*|t|^3 < interiorMass S o t ∧
        ∃ x : Vel, Real.sqrt (a2 x) < |t| ∧ |t| ≤ Real.sqrt (a2 x) + r ∧
          ∃ i j, b*|t| < |S (o + Fin.cases t x) i j|

theorem peaks_of_floor (h : C1 S) (hr : 0 < r) (hu : InteriorVoid S o r)
    (hf : Floored S o) : PeakCost S o r := by
  obtain ⟨c,hc₀,hw⟩ := high_times h hf
  let b := c / (48*r*(unitSize+1))
  have hs₀ := unitSize_nonneg
  have hb : 0 < b := by unfold b; positivity
  have hb' : 48*b*r*unitSize ≤ c := by
    have hh : b*(48*r*(unitSize+1)) = c :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hh,mul_pos hb hr]
  refine ⟨c,b,hc₀,hb,?_⟩
  intro N
  obtain ⟨t,ht,ht'⟩ := hw (max N r)
  have ht₁ := (le_max_right N r).trans_lt ht
  have ht₂ := hr.trans ht₁
  refine ⟨t,(le_max_left N r).trans_lt ht,?_,?_⟩
  · rw [mass_identity S o (abs_pos.mp ht₂)] at ht'
    exact (lt_div_iff₀ (by positivity)).mp ht'
  have hex : ∃ v, a2 v < 1 ∧ ∃ i j, b*|t| < |F S o i j (t,v)| := by
    by_contra! hh
    exact ht'.not_ge ((shell_size h hr hu ht₁ hb hh).trans hb')
  obtain ⟨v,hv,i,j,hij⟩ := hex
  have he : ray o (t,v) = o + Fin.cases t (t • v) := by
    funext j
    cases j using Fin.cases <;> simp [ray,affine]
  rw [F,he] at hij
  refine ⟨t • v,?_,?_,i,j,hij⟩
  · rw [a2_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
    have h₀ : Real.sqrt (a2 v) < 1 := (Real.sqrt_lt (a2_pos v) zero_le_one).mpr (by simpa using hv)
    exact mul_lt_of_lt_one_right ht₂ h₀
  by_contra! hx
  rw [hu t (t • v) hx i j,abs_zero] at hij
  exact hij.not_ge (mul_pos hb ht₂).le


/-- One dichotomy valid for hard symmetric truncations without assuming
that ordinary null line integrals exist. Both statements can hold. -/
theorem shell_threshold (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hr : 0 < r) (hu : InteriorVoid S o r) :
    (IsGδ (good S o) ∧ Dense (good S o)) ∨ (Floored S o ∧ PeakCost S o r) := by
  by_cases hf : Floored S o
  · exact Or.inr ⟨hf,peaks_of_floor h hr hu hf⟩
  exact Or.inl (residual h hc hs hz ha (by positivity : 0 < 2*r) (hollow_of_void hu) hf)

/-- In particular, if every null generator in an open cap has strictly
negative complete integral, both lower bounds hold together. -/
theorem shell_peaks (h : C1 S) (hc : Conserved S) (hs : Symmetric S) (hz : TraceFree S)
    (ha : AWEC S o) (hr : 0 < r) (hu : InteriorVoid S o r)
    (hn : NegativeCap S o) : Floored S o ∧ PeakCost S o r := by
  have hf := negative_cost h hc hs hz ha (by positivity : 0 < 2*r) (hollow_of_void hu) hn
  exact ⟨hf,peaks_of_floor h hr hu hf⟩

#print axioms high_times
#print axioms shell_size
#print axioms shell_threshold
#print axioms shell_peaks

end Gravity.QEI.Flux.Virial
