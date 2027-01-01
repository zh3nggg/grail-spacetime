import Gpt.GrailQFluxTime
import Gpt.GrailQFluxWeight
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! A smooth test concentrating on a prescribed open cap of the unit
sphere. The speed layer is normalized from below without a choice of
spherical measure. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {a C : ℝ} {ψ : Vel → ℝ}

@[simp] lemma dot_self (n : Vel) : velDot n n = a2 n := by simp [a2,velDot,pow_two]

lemma dot_smul (t : ℝ) (v n : Vel) : velDot (t • v) n = t * velDot v n := by
  simp [velDot,mul_assoc,Finset.mul_sum]

lemma a2_smul (t : ℝ) (v : Vel) : a2 (t • v) = t^2 * a2 v := by
  simp [a2,mul_pow,Finset.mul_sum]

lemma a2_sub (v n : Vel) : a2 (v-n) = a2 v+a2 n-2*velDot v n := by
  simp only [a2,velDot,Pi.sub_apply,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_le (hn : a2 n = 1) (hv : a2 v ≤ 1) : velDot v n ≤ 1 := by
  linarith only [a2_pos (v-n),a2_sub v n,hn,hv]

def cap (n : Vel) (a : ℝ) (v : Vel) := θ (1+a*(velDot v n-1))

lemma cap_smooth (n : Vel) (a : ℝ) : ContDiff ℝ 1 (cap n a) := by
  unfold cap
  apply θ_one.comp
  unfold velDot
  fun_prop

lemma cap_deriv (n : Vel) (a : ℝ) (v w : Vel) :
    D w (cap n a) v = slope (1+a*(velDot v n-1)) * (a*velDot w n) := by
  have he (r : ℝ) : velDot (v+r • w) n = velDot v n + r*velDot w n := by
    simp [velDot,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  have hd := D.path (cap_smooth n a) w v
  simp only [cap,he] at hd
  have ht := (((((hasDerivAt_id' (0:ℝ)).mul_const (velDot w n)).const_add
    (velDot v n)).sub_const 1).const_mul a).const_add 1
  refine (hd.unique ((θ_diff _).hasDerivAt.comp 0 ht)).trans ?_
  simp [slope]

lemma cap_angular (hn : a2 n = 1) (ha : 1 ≤ a)
    (hc : 1 ≤ C) (h : ∀ t, slope t ≤ C) : Angular (cap n a) (a*C) := by
  refine ⟨cap_smooth _ _,one_le_mul_of_one_le_of_one_le ha hc,
    fun _ => Real.smoothTransition.nonneg _,fun _ => Real.smoothTransition.le_one _,?_⟩
  intro v i
  rw [cap_deriv,show velDot (Pi.single i (1:ℝ)) n = n i by
    simp [velDot,Pi.single_apply,ite_mul]]
  rw [abs_mul,abs_mul,abs_of_nonneg (slope_pos _),abs_of_nonneg (zero_le_one.trans ha),mul_comm]
  exact mul_le_mul (mul_le_of_le_one_right (zero_le_one.trans ha) (coord_le hn.le i))
    (h _) (slope_pos _) (zero_le_one.trans ha)

lemma cap_near (hn : a2 n = 1) (ha : 0 < a) (hr : 0 < r) (hs : 2 ≤ a*r^2)
    (hv : a2 v ≤ 1) (h : cap n a v ≠ 0) : dist v n < r := by
  have he : 0 < 1+a*(velDot v n-1) :=
    lt_of_not_ge (fun hh => h (Real.smoothTransition.zero_of_nonpos hh))
  have hh : a2 (v-n) < r^2 := by
    rw [a2_sub,hn]
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [he,hs,mul_le_mul_of_nonneg_left hv ha.le]
  rw [dist_eq_norm,pi_norm_lt_iff hr]
  intro i
  rw [Real.norm_eq_abs]
  nlinarith only [coord_sq (v-n) i,hh,sq_abs ((v-n) i),hr]

lemma cap_positive (hn : a2 n = 1) (ha : 1 ≤ a) :
    ∃ v, a2 v < 1 ∧ 0 < D n (cap n a) v := by
  obtain ⟨s,hs,hh⟩ := slope_peak
  let c := 1+(s-1)/a
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hc : 0 < c := by
    unfold c
    have ht : -1 < (s-1)/a := (lt_div_iff₀ hp).mpr (by linarith only [ha,hs.1])
    linarith only [ht]
  have hq : c < 1 := by
    unfold c
    exact add_lt_of_neg_right _ (div_neg_of_neg_of_pos (by linarith only [hs.2]) hp)
  refine ⟨c • n,?_,?_⟩
  · rw [a2_smul,hn]
    nlinarith
  rw [cap_deriv,dot_smul,dot_self,hn,
    show 1+a*(c*1-1) = s by unfold c; field_simp; ring,hh]
  simpa using hp

#print axioms cap_angular
#print axioms cap_near
#print axioms cap_positive

end Gravity.QEI.Flux

/-! A positive speed-layer mass bound via one constant-direction
integration by parts. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {a A C : ℝ} {ψ : Vel → ℝ}

def layer (ψ : Vel → ℝ) (δ : ℝ) (v : Vel) := 2 * ψ v * K δ v

lemma layer_pos (hp : Angular ψ A) (hδ : 0 < δ) (v : Vel) : 0 ≤ layer ψ δ v :=
  mul_nonneg (mul_nonneg (by norm_num) (hp.pos _)) (K_nonneg hδ _)

lemma layer_compact (ψ : Vel → ℝ) (hδ : 0 < δ) : HasCompactSupport (layer ψ δ) :=
  (K_compact hδ).mul_left

lemma layer_int (hp : Angular ψ A) (hδ : 0 < δ) : Integrable (layer ψ δ) :=
  ((continuous_const.mul hp.smooth.continuous).mul (K_cont δ)).integrable_of_hasCompactSupport
    (layer_compact _ hδ)

lemma H_deriv_int (hp : Angular ψ A) (hδ : 0 < δ) (n : Vel) :
    Integrable (fun v => H δ v * D n ψ v) :=
  ((H_smooth δ).continuous.mul (D.cont hp.smooth n)).integrable_of_hasCompactSupport
    (H_compact hδ).mul_right

lemma layer_lower (hn : a2 n = 1) (hp : Angular ψ A) (hδ : 0 < δ) :
    (∫ v, H δ v * D n ψ v) ≤ ∫ v, layer ψ δ v := by
  let f := fun v => ψ v * H δ v
  have hf : ContDiff ℝ 1 f := hp.smooth.mul (H_smooth δ)
  have hk : HasCompactSupport f := (H_compact hδ).mul_left
  have hi := D.integrable volume hf hk n
  have he := D.zero volume hf hk n
  have hh (v : Vel) : H δ v * D n ψ v - D n f v = layer ψ δ v * velDot v n := by
    unfold f
    rw [D.mul hp.smooth (H_smooth δ),H_gradient]
    unfold layer
    ring
  have hj := H_deriv_int hp hδ n
  rw [← sub_zero (∫ v, H δ v * D n ψ v),← he,← integral_sub hj hi]
  apply integral_mono (hj.sub hi) (layer_int hp hδ)
  intro v
  rw [Pi.sub_apply,hh]
  rcases le_or_gt (a2 v) 1 with hv|hv
  · exact mul_le_of_le_one_right (layer_pos hp hδ _) (dot_le hn hv)
  simp [layer,K_off hδ hv.le]

lemma H_anti {d : ℝ} (hδ : 0 < δ) (hd : δ ≤ d) (v : Vel) : H d v ≤ H δ v := by
  rcases le_or_gt (a2 v) 1 with hv|hv
  · exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hv) hδ hd)
  rw [H_off hδ hv.le,H_off (hδ.trans_le hd) hv.le]

theorem layer_mass (hn : a2 n = 1) (ha : 1 ≤ a) (hp : Angular (cap n a) A) :
    ∃ c > (0:ℝ), ∃ d > (0:ℝ), ∀ δ, 0 < δ → δ ≤ d → c ≤ ∫ v, layer (cap n a) δ v := by
  obtain ⟨v,hv,he⟩ := cap_positive hn ha
  let d := 1-a2 v
  have hd : 0 < d := sub_pos.mpr hv
  have hu (w : Vel) : 0 ≤ D n (cap n a) w := by
    rw [cap_deriv,dot_self,hn,mul_one]
    exact mul_nonneg (slope_pos _) (zero_le_one.trans ha)
  let f := fun w => H d w * D n (cap n a) w
  have hf : Continuous f := (H_smooth d).continuous.mul (D.cont hp.smooth n)
  have hk : HasCompactSupport f := (H_compact hd).mul_right
  have hs : f v ≠ 0 := by
    unfold f
    rw [H_core hd (show a2 v ≤ 1-d by unfold d; linarith),one_mul]
    exact he.ne'
  have hg : 0 ≤ f := fun w => mul_nonneg (H_nonneg d w) (hu w)
  refine ⟨∫ w, f w,hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hk hg hs,d,hd,?_⟩
  intro δ hδ hh
  exact (integral_mono (H_deriv_int hp hd n) (H_deriv_int hp hδ n)
    (fun w => mul_le_mul_of_nonneg_right (H_anti hδ hh w) (hu w))).trans (layer_lower hn hp hδ)

#print axioms layer_lower
#print axioms layer_mass

end Gravity.QEI.Flux

/-! Compactness is used only after the finite truncation R is fixed.
It does not assert uniform integrability of the null-ray family. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {a A ε : ℝ} {ψ : Vel → ℝ}

def hard (S : Tensor) (o : Pt) (R : ℝ) (v : Vel) := primitive (fun t => W S o (t,v)) R
def soft (S : Tensor) (o : Pt) (R : ℝ) (v : Vel) := ∫ t : ℝ, η R t * W S o (t,v)

lemma C1.one_cont (h : C1 S) (o : Pt) (v : Vel) : Continuous (fun t => W S o (t,v)) :=
  (h.read_cont o).comp (continuous_id.prodMk continuous_const)

lemma C1.hard_cont (h : C1 S) (o : Pt) (R : ℝ) : Continuous (hard S o R) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (v : Vel) t => W S o (t,v)) ((h.read_cont o).comp continuous_swap) (-R) R

lemma C1.soft_cont (h : C1 S) (o : Pt) (hr : 0 < R) : Continuous (soft S o R) := by
  let f := fun (v : Vel) (t : ℝ) => η R t * W S o (t,v)
  have he (v : Vel) : soft S o R v = ∫ t in -(2*R)..(2*R), f v t := by
    refine (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
    intro t ht
    have hu : |t| < 2*R := lt_of_not_ge (fun hh => ht (by simp [η_off hr hh]))
    exact ⟨(abs_lt.mp hu).1,(abs_lt.mp hu).2.le⟩
  rw [funext he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := f) (((η_smooth R).continuous.comp continuous_snd).mul
      ((h.read_cont o).comp continuous_swap)) _ _

lemma soft_upper (h : C1 S) (hr : 0 < R)
    (hh : ∀ t, R ≤ t → hard S o t v ≤ a) : soft S o R v ≤ a :=
  taper_upper (h.one_cont o v) hr hh

lemma cap_tube {f : Vel → ℝ} (hf : Continuous f) (hr : 0 < r)
    (hε : 0 < ε) (hh : ∀ v, a2 v = 1 → dist v n < r → f v ≤ -ε) :
    ∃ d > (0:ℝ), ∀ v, 1-d < a2 v → a2 v ≤ 1 → dist v n < r/2 → f v ≤ -(ε/2) := by
  let bad := {v | a2 v ≤ 1} ∩ closedBall n (r/2) ∩ {v | -(ε/2) ≤ f v}
  have hk : IsCompact bad :=
    (unit_ball.inter_right isClosed_closedBall).inter_right (isClosed_le continuous_const hf)
  by_cases hb : bad.Nonempty
  · obtain ⟨w,hw,hm⟩ := hk.exists_isMaxOn hb a2_cont.continuousOn
    have hw' : a2 w < 1 := by
      refine lt_of_le_of_ne hw.1.1 ?_
      intro hq
      have hd : dist w n ≤ r/2 := hw.1.2
      have he := hh w hq (by linarith)
      have hl : -(ε/2) ≤ f w := hw.2
      linarith
    refine ⟨1-a2 w,by linarith,?_⟩
    intro v hv hu hd
    by_contra! hq
    have he : a2 v ≤ a2 w := hm (show v ∈ bad from ⟨⟨hu,hd.le⟩,hq.le⟩)
    linarith
  refine ⟨1,one_pos,?_⟩
  intro v _ hu hd
  by_contra! hq
  exact hb ⟨v,⟨hu,hd.le⟩,hq.le⟩

lemma layer_edge (h : C1 S) (o : Pt) (hp : Angular ψ A)
    (hr : 0 < R) (hδ : 0 < δ) :
    (∫ p, edge S o (η R) ψ δ p) = ∫ v, layer ψ δ v * soft S o R v := by
  have he := edge_int h o (η_smooth R) (η_compact hr) hp.smooth hδ
  rw [chart_integral he]
  apply integral_congr_ae
  filter_upwards with v
  rw [soft,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold edge layer
  ring

lemma near_bound (h : C1 S) (hn : a2 n = 1) (ha : 0 < a) (hp : Angular (cap n a) A)
    (hr : 0 < r) (hs : 2 ≤ a*(r/2)^2) (hε : 0 < ε) (hR : 0 < R)
    (hh : ∀ v, a2 v = 1 → dist v n < r → ∀ t, R ≤ t → hard S o t v ≤ -ε) :
    ∃ d > (0:ℝ), ∀ δ, 0 < δ → δ ≤ d →
      (∫ p, edge S o (η R) (cap n a) δ p) ≤
      (∫ v, layer (cap n a) δ v)*(-(ε/2)) := by
  obtain ⟨d,hd,he⟩ := cap_tube (h.soft_cont o hR) hr hε
    (n := n) (fun v hv hu => soft_upper h hR (hh v hv hu))
  refine ⟨d,hd,?_⟩
  intro δ hδ hu
  rw [layer_edge h o hp hR hδ,← integral_mul_const]
  have hi : Integrable (fun v => layer (cap n a) δ v * soft S o R v) :=
    (((continuous_const.mul hp.smooth.continuous).mul (K_cont δ)).mul
      (h.soft_cont o hR)).integrable_of_hasCompactSupport (layer_compact _ hδ).mul_right
  apply integral_mono hi ((layer_int hp hδ).mul_const _)
  intro v
  by_cases hx : K δ v = 0
  · simp [layer,hx]
  by_cases hy : cap n a v = 0
  · simp [layer,hy]
  obtain ⟨hl,hh'⟩ := K_inside hδ hx
  exact mul_le_mul_of_nonneg_left (he v (by linarith) hh'.le
    (cap_near hn ha (half_pos hr) hs hh'.le hy)) (layer_pos hp hδ _)

#print axioms near_bound

end Gravity.QEI.Flux

/-! No open patch of directions has a uniform negative bound for all
late symmetric truncations. The large time is chosen before the thin
speed layer. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

variable {ε L : ℝ}

theorem cap_return (h : C1 S) (hc : Conserved S) (hm : FiniteCone S o) (ha : AWEC S o)
    (hn : a2 n = 1) (hr : 0 < r) (hε : 0 < ε) (L : ℝ) :
    ∃ v, a2 v = 1 ∧ dist v n < r ∧ ∃ t, L ≤ t ∧ -ε < hard S o t v := by
  by_contra! hh
  let a := max 1 (2 / (r/2)^2)
  have he : 1 ≤ a := le_max_left _ _
  have hs : 2 ≤ a*(r/2)^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  obtain ⟨C,hC,hc'⟩ := slope_cap
  have hp := cap_angular hn he hC hc'
  obtain ⟨c,hc₀,d,hd,hl⟩ := layer_mass hn he hp
  have ht := hm.small.const_mul (errorSize (a*C) (8*C) C)
  rw [mul_zero] at ht
  obtain ⟨R,hR,hR',h₀⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop L).and
      (ht.eventually (gt_mem_nhds (show 0 < c*(ε/2) by positivity))))).exists
  obtain ⟨d',hd',hu⟩ := near_bound h hn (zero_lt_one.trans_le he) hp hr hs hε hR
    (o := o) (fun v hv hw t ht => hh v hv hw t (hR'.trans ht))
  let δ := min d d'
  have hδ : 0 < δ := lt_min hd hd'
  have h₁ := speed_bound h hc hm ha hp hC hc' hδ hR
  have h₂ := hu δ hδ (min_le_right _ _)
  have h₃ := mul_le_mul_of_nonpos_right (hl δ hδ (min_le_left _ _))
    (show -(ε/2) ≤ 0 by linarith)
  change errorSize (a*C) (8*C) C * spent S o R < c*(ε/2) at h₀
  linarith only [h₀,h₁,h₂,h₃]

#print axioms cap_return

end Gravity.QEI.Flux

/-! A residual set of directions for each fixed vertex. -/

noncomputable section
namespace Gravity.QEI.Flux

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {v n : Vel} {p : Chart} {r t δ R : ℝ}

def good (S : Tensor) (o : Pt) : Set sky :=
  {n | ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, ∃ t, L ≤ t ∧ -ε < hard S o t n.val}

def opens (S : Tensor) (o : Pt) (k : ℕ) : Set sky :=
  {n | ∃ t, (k:ℝ) ≤ t ∧ -(1/((k:ℝ)+1)) < hard S o t n.val}

lemma open_patch (h : C1 S) (o : Pt) (k : ℕ) : IsOpen (opens S o k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro n ⟨t,ht,he⟩
  have hh := ((h.hard_cont o t).comp continuous_subtypeVal).continuousAt
    (x := n) |>.eventually (lt_mem_nhds he)
  exact hh.mono (fun _ hw => ⟨t,ht,hw⟩)

lemma dense_patch (h : C1 S) (hc : Conserved S) (hm : FiniteCone S o) (ha : AWEC S o)
    (k : ℕ) : Dense (opens S o k) := by
  rw [Metric.dense_iff]
  intro n r hr
  obtain ⟨v,hv,hd,ht⟩ := cap_return h hc hm ha (n := n.val) n.property hr
    (show 0 < 1 / ((k:ℝ)+1) by positivity) k
  exact ⟨⟨v,hv⟩,hd,ht⟩

lemma good_eq (S : Tensor) (o : Pt) : good S o = ⋂ k : ℕ, opens S o k := by
  ext n
  rw [mem_iInter]
  constructor
  · intro hn k
    exact hn _ (by positivity) _
  intro hn ε hε L
  obtain ⟨k,hk⟩ := exists_nat_gt (max L (1/ε))
  obtain ⟨t,ht,he⟩ := hn k
  have hs : 1/((k:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hε).mp ((le_max_right L (1/ε)).trans_lt (hk.trans (lt_add_one _)))
  exact ⟨t,((le_max_left _ _).trans hk.le).trans ht,(neg_lt_neg hs).trans he⟩

theorem residual (h : C1 S) (hc : Conserved S) (hm : FiniteCone S o) (ha : AWEC S o) :
    IsGδ (good S o) ∧ Dense (good S o) := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  rw [good_eq]
  exact ⟨IsGδ.iInter_of_isOpen (open_patch h o),
    dense_iInter_of_isOpen_nat (open_patch h o) (dense_patch h hc hm ha)⟩

lemma good_limit {n : sky} {l : ℝ} (hn : n ∈ good S o)
    (hl : Tendsto (fun t => hard S o t n.val) atTop (𝓝 l)) : 0 ≤ l := by
  by_contra! hh
  have ht := hl.eventually (gt_mem_nhds (show l < l/2 by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.1 ht
  obtain ⟨t,ht',he⟩ := hn (-(l/2)) (by linarith) L
  have hx : hard S o t n.val < l/2 := hL t ht'
  linarith

lemma good_integral {n : sky} (hn : n ∈ good S o)
    (hi : Integrable (fun t => W S o (t,n.val))) : 0 ≤ ∫ t : ℝ, W S o (t,n.val) :=
  good_limit hn (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id)

#print axioms residual
#print axioms good_limit
#print axioms good_integral

end Gravity.QEI.Flux
