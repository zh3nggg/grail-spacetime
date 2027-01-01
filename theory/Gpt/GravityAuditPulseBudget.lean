import Gpt.GravityAuditPulseBand

/-!
Sharp monotone budgets with no a priori pointwise growth bound.
The uniform late-time cut in a small set of parallel light lines follows
from pointwise compact support and Baire category. The late mass estimate
then applies to every vertex in a smaller open set.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

variable {S : Field} {o : Event} {A B : ℝ → ℝ} {n v : Vel} {N r : ℝ}
variable {O : Set Event}

def UniformZero (S : Field) (o : Event) (n : Vel) (r N : ℝ) :=
  ∀ p : Event, dist p o < r → ∀ v, a2 v = 1 → dist v n < r →
    ∀ t : ℝ, N ≤ |t| → ∀ i j : Fin 4,
      S (Gravity.Flash.ray p (1,spatialVec v) t) (axis i) (axis j) = 0

private def cutoff (S : Field) (k : ℕ) : Set (Event × ↥sky) :=
  {z | z.1 ∉ patch} ∪ ⋂ t : ℝ, ⋂ (_ : (k : ℝ) ≤ |t|), ⋂ i : Fin 4, ⋂ j : Fin 4, {z |
    S (Gravity.Flash.ray z.1 (1,spatialVec z.2.val) t) (axis i) (axis j) = 0}

private lemma cutoff_closed (h : ShellModel S) (k : ℕ) : IsClosed (cutoff S k) := by
  apply IsClosed.union (patch_open.preimage continuous_fst).isClosed_compl
  refine isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun i => isClosed_iInter fun j => ?_
  apply isClosed_eq _ continuous_const
  apply (h.smooth (axis i) (axis j)).continuous.comp
  unfold Gravity.Flash.ray spatialVec
  fun_prop

private lemma cutoff_cover (h : ShellModel S) : ⋃ k, cutoff S k = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,v⟩
  apply mem_iUnion.mpr
  by_cases hp : p ∈ patch
  · have hv : a2 v.val = 1 := v.property
    obtain ⟨hl,_⟩ := h.light p hp (1,spatialVec v.val) one_ne_zero (by
      change ‖spatialVec v.val‖ = |(1:ℝ)|
      rw [norm_spatial,hv,Real.sqrt_one,abs_one])
    let f := fun (i j : Fin 4) t =>
      S (Gravity.Flash.ray p (1,spatialVec v.val) t) (axis i) (axis j)
    have hc (i j) : IsCompact (tsupport (f i j)) := (hl (axis i) (axis j)).1
    choose C hb using fun i j => (hc i j).exists_bound_of_continuousOn
      (continuous_id.continuousOn : ContinuousOn (fun t => t) (tsupport (f i j)))
    let M := ∑ i, ∑ j, |C i j|
    obtain ⟨k,hk⟩ := exists_nat_gt M
    refine ⟨k,Or.inr ?_⟩
    simp only [mem_iInter,mem_ofPred_eq]
    intro t ht i j
    by_contra ht'
    have h₀ : t ∈ tsupport (f i j) := subset_closure (show t ∈ Function.support (f i j) from ht')
    have h₁ : |C i j| ≤ M := by
      refine (Finset.single_le_sum (f := fun a => |C i a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans ?_
      exact Finset.single_le_sum (f := fun a => ∑ j, |C a j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h₂ : ‖t‖ ≤ C i j := hb i j t h₀
    rw [Real.norm_eq_abs] at h₂
    exact hk.not_ge (ht.trans (h₂.trans ((le_abs_self _).trans h₁)))
  exact ⟨0,Or.inl hp⟩

theorem ShellModel.tube (h : ShellModel S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∃ (n : Vel) (ρ N : ℝ), a2 n = 1 ∧ 0 < ρ ∧ 1 ≤ N ∧
        ∀ p ∈ Q, UniformZero S p n ρ N := by
  let : CompactSpace sky := isCompact_iff_compactSpace.mp sky_compact
  have hd := dense_iUnion_interior_of_closed (cutoff_closed h) (cutoff_cover h)
  have hn : ![1,0,0] ∈ sky := by
    change a2 ![1,0,0] = 1
    norm_num [a2,Fin.sum_univ_succ]
  obtain ⟨p,hp⟩ := ho
  have ht : (O ×ˢ (univ : Set ↥sky)).Nonempty :=
    ⟨(p,⟨_,hn⟩),hp,mem_univ _⟩
  obtain ⟨⟨q,v⟩,hq,hv⟩ := hd.inter_open_nonempty (O ×ˢ (univ : Set ↥sky))
    (hO.prod isOpen_univ) ht
  obtain ⟨k,hk⟩ := mem_iUnion.mp hv
  have hop : IsOpen ((O ×ˢ (univ : Set ↥sky)) ∩ interior (cutoff S k)) :=
    (hO.prod isOpen_univ).inter isOpen_interior
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hop
    (q,v) ⟨hq,hk⟩
  let Q := Metric.ball q (r/2)
  have hi {p : Event} (hp : dist p q < r) {w : ↥sky} (hw : dist w v < r) :
      p ∈ O ∧ (p,w) ∈ cutoff S k := by
    have hh : (p,w) ∈ Metric.ball (q,v) r := by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hp,hw⟩
    exact ⟨(hb hh).1.1,interior_subset (hb hh).2⟩
  have hQ : Q ⊆ O := by
    intro p hp
    exact (hi ((Metric.mem_ball.mp hp).trans (half_lt_self hr)) (w:=v)
      (by simpa using hr)).1
  refine ⟨Q,Metric.isOpen_ball,⟨q,Metric.mem_ball_self (half_pos hr)⟩,hQ,
    v.val,r/2,max (k:ℝ) 1,v.property,half_pos hr,le_max_right _ _,?_⟩
  intro o ho p hp w hw hw' t ht i j
  have hpq : dist p q < r := by
    have h₀ := Metric.mem_ball.mp ho
    linarith [dist_triangle p o q]
  obtain ⟨h₁,h₂⟩ := hi hpq (w:=⟨w,hw⟩) (hw'.trans (half_lt_self hr))
  have hs := h₂.resolve_left (fun hm => hm (hu h₁))
  simp only [mem_iInter,mem_ofPred_eq] at hs
  exact hs t ((le_max_left _ _).trans ht) i j

private lemma F_ray (S : Field) (o : Event) (t : ℝ) (v : Vel) (i j : Fin 4) :
    F (coords S o) 0 i j (t,v) =
      S (Gravity.Flash.ray o (1,spatialVec v) t) (axis i) (axis j) := by
  have he : Gravity.QEI.Flux.ray (0:Pt) (t,v) = t • driver v := by
    funext i
    simp [Gravity.QEI.Flux.ray,affine]
  rw [F,coords,he,map_smul,cart_driver]
  rfl

theorem ShellModel.zero_lines (h : ShellModel S) (o : Event) : ZeroLines (coords S o) 0 := by
  intro v hv i j
  simp_rw [F_ray]
  exact (h.time o (1,spatialVec v) (by
    change ‖spatialVec v‖ < |(1:ℝ)|
    rw [norm_spatial,abs_one,Real.sqrt_lt (a2_pos v) zero_le_one]
    simpa using hv) (axis i) (axis j)).2

private lemma radial_point (hv : a2 v < 1) (hg : gap v < 1) :
    ∃ w, a2 w = 1 ∧ dist v w ≤ gap v ∧
      ‖spatialVec v - spatialVec w‖ ≤ gap v := by
  let c := Real.sqrt (a2 v)
  have hc : 0 < c := Real.sqrt_pos.mpr (by unfold gap at hg; linarith)
  have hs : c^2 = a2 v := Real.sq_sqrt (a2_pos v)
  have hc' : c < 1 := by nlinarith
  let w := c⁻¹ • v
  have hw : a2 w = 1 := by
    unfold w
    rw [a2_smul,inv_pow,hs,inv_mul_cancel₀ (by nlinarith)]
  have he : v - w = (c-1) • w := by
    rw [sub_smul,one_smul,show c • w = v from smul_inv_smul₀ hc.ne' _]
  have hb : |c-1| ≤ gap v := by
    rw [abs_of_neg (sub_neg.mpr hc')]
    unfold gap
    nlinarith
  refine ⟨w,hw,?_,?_⟩
  · rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs]
    have hn : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
      rw [Real.norm_eq_abs]
      exact coord_le hw.le i)
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hb
  rw [show spatialVec v - spatialVec w = spatialVec (v-w) from rfl,he,
    norm_spatial,a2_smul,hw,mul_one,Real.sqrt_sq_eq_abs]
  exact hb

theorem UniformZero.clear (hz : UniformZero S o n r N) (hr : 0 < r) (hN : 1 ≤ N) :
    Clear (coords S o) 0 n (min (r/2) (1/2)) N := by
  intro t v ht hv hd hg i j
  have ha : 1 < |t| := hN.trans_lt ht
  have hb : gap v ≤ |t| * gap v := le_mul_of_one_le_left (sub_pos.mpr hv).le ha.le
  obtain ⟨w,hw,hw₁,hw₂⟩ := radial_point hv
    (hb.trans_lt ((hg.trans_le (min_le_right _ _)).trans (by norm_num)))
  have hn : dist w n < r := by
    rw [dist_comm] at hw₁
    linarith only [dist_triangle w v n,hw₁,hb,
      hg.trans_le (min_le_left _ _),hd.trans_le (min_le_left _ _)]
  let d : Event := (0, t • (spatialVec v - spatialVec w))
  have hp : dist (o+d) o < r := by
    rw [dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
    change max ‖(0:ℝ)‖ ‖t • (spatialVec v - spatialVec w)‖ < r
    rw [norm_zero,norm_smul,Real.norm_eq_abs]
    exact max_lt hr (((mul_le_mul_of_nonneg_left hw₂ (abs_nonneg _)).trans_lt
      (hg.trans_le (min_le_left _ _))).trans (half_lt_self hr))
  rw [F_ray,show Gravity.Flash.ray o (1,spatialVec v) t =
      Gravity.Flash.ray (o+d) (1,spatialVec w) t by
    simp only [Gravity.Flash.ray,d,add_assoc]
    congr 1
    apply Prod.ext
    · simp
    · simp [smul_sub]]
  exact hz _ hp w hw hn t ht.le i j

theorem UniformZero.hard (hz : UniformZero S o n r N) (hr : 0 < r) (hN : 1 ≤ N)
    (h : ShellModel S) (ho : o ∈ patch)
    (hv : a2 v = 1) (hd : dist v n < r) (t : ℝ) (ht : N ≤ t) :
    Gravity.QEI.Flux.hard (coords S o) 0 t v ≤ -4 := by
  have hp : 0 < t := zero_lt_one.trans_le (hN.trans ht)
  have he : ∀ s ∉ Ioc (-t) t, W (coords S o) 0 (s,v) = 0 := by
    intro s hs
    have hu : N ≤ |s| := ht.trans (le_of_not_gt fun hx =>
      hs ⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩)
    have hw (i j) : F (coords S o) 0 i j (s,v) = 0 := by
      rw [F_ray]
      exact hz o (by simpa using hr) v hv hd s hu i j
    unfold F at hw
    simp [W,reading,hw]
  rw [Gravity.QEI.Flux.hard,Gravity.QEI.Flux.primitive,intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero he]
  simp_rw [read_line]
  have hh := (h.light o ho (1,spatialVec v) one_ne_zero (by
    change ‖spatialVec v‖ = |(1:ℝ)|
    rw [norm_spatial,hv,Real.sqrt_one,abs_one])).2
  simpa only [abs_one,mul_one] using hh

theorem ShellModel.choice_patch (h : ShellModel S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∀ p ∈ Q, BandChoice (coords S p) 0 := by
  obtain ⟨Q,hQ,hq,hs,n,r,N,hn,hr,hN,hz⟩ := h.tube hO ho hu
  refine ⟨Q,hQ,hq,hs,?_⟩
  intro p hp
  have hp' := hu (hs hp)
  have hv := core_transfer (h.core hp')
  exact band_choice (h.regular.c1 p) (h.regular.cons p) (h.regular.symm p)
    (energy_transfer (h.energy p)) (h.zero_lines p) hv hn
    (by positivity) (show (0:ℝ) < 4 by norm_num) N ((hz p hp).clear hr hN)
    (fun _ hw hw' => (hz p hp).hard hr hN h hp' hw
      ((hw'.trans_le (min_le_left _ _)).trans (half_lt_self hr)))

theorem ShellModel.band_patch (h : ShellModel S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∀ p ∈ Q, TraceTight (coords S p) 0 →
        BandFloor (coords S p) 0 ∧ BandPeaks (coords S p) 0 := by
  obtain ⟨Q,hQ,hq,hs,hb⟩ := h.choice_patch hO ho hu
  refine ⟨Q,hQ,hq,hs,?_⟩
  intro p hp ht
  have hf := (hb p hp).tight (h.regular.c1 p) ht
  exact ⟨hf,hf.peaks (h.regular.c1 p) (core_transfer (h.core (hu (hs hp))))⟩

theorem Budget.of_band (hx : Budget S o A B) (hf : BandPeaks (coords S o) 0)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨C,hC,hbgt⟩ := hx
  obtain ⟨c,b,δ,hc,hb',hd,hU⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbgt
  refine ⟨b*δ/C,c*δ^3/C,by positivity,by positivity,?_⟩
  filter_upwards [hU,eventually_gt_atTop (N/δ),eventually_gt_atTop (0:ℝ)] with U hu hR hu'
  obtain ⟨t,h₁,h₂,hm,x,_,_,i,j,hp⟩ := hu
  have ht' : N ≤ |t| := le_trans ((div_lt_iff₀ hd).mp hR).le (by rw [mul_comm]; exact h₁.le)
  obtain ⟨hs,hi⟩ := hN |t| ht' t rfl
  have hq : b*|t| < |S (o+(t,spatialVec x)) (axis i) (axis j)| := by
    simpa only [coords,zero_add,cart_split] using hp
  have hA := ha (mem_Ici.mpr (abs_nonneg t)) (mem_Ici.mpr hu'.le) h₂
  have hB := hb (mem_Ici.mpr (abs_nonneg t)) (mem_Ici.mpr hu'.le) h₂
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_assoc,mul_comm (A U)]
    exact ((mul_le_mul_of_nonneg_left h₁.le hb'.le).trans (hq.le.trans (hs _ _ _))).trans
      (mul_le_mul_of_nonneg_left hA hC.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_assoc,← mul_pow,mul_comm (B U)]
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁.le 3) hc.le).trans
    (hm.le.trans hi)).trans (mul_le_mul_of_nonneg_left hB hC.le)


def DenseBudgets (S : Field) (A B : ℝ → ℝ) :=
  ∀ O : Set Event, IsOpen O → O.Nonempty → O ⊆ patch →
    ∃ o ∈ O, TraceTight (coords S o) 0 ∧ Budget S o A B

theorem Model.trace_tight (h : Model S) (o : Event) : TraceTight (coords S o) 0 := by
  apply trace_small_tight (h.regular.c1 o)
  intro ε he
  refine ⟨0,fun p _ _ => ?_⟩
  rw [deficit_cart,h.traceless,neg_zero,max_self]
  exact he.le

theorem ShellModel.tight_budget (h : ShellModel S) (hd : DenseBudgets S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨Q,hQ,hq,hs,hb'⟩ := h.band_patch patch_open ⟨_,patch_zero⟩ Subset.rfl
  obtain ⟨o,ho,ht,hx⟩ := hd Q hQ hq hs
  exact hx.of_band (hb' o ho ht).2 ha hb

/-- This classification does not assume a linear growth cap. The
pointwise-timelike cancellation and the open set of null data are used
even if the budgets are known only on a dense subset of that open set. -/
theorem monotone_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, Model S ∧ ∀ o ∈ patch, Budget S o A B) ↔ CoversCosts A B) ∧
    ((∃ S, Model S ∧ DenseBudgets S A B) ↔ CoversCosts A B) ∧
    ((∃ S, ShellModel S ∧ DenseBudgets S A B) ↔ CoversCosts A B) := by
  have he (hx : CoversCosts A B) : ∃ S, Model S ∧ ∀ o ∈ patch, Budget S o A B := by
    obtain ⟨S,h,_,hs⟩ := (budget_iff ha hb).mpr hx
    exact ⟨S,h,hs⟩
  have hi {T : Field} (h : Model T) (hh : ∀ o ∈ patch, Budget T o A B) :
      DenseBudgets T A B := by
    intro O _ hO hs
    obtain ⟨p,hp⟩ := hO
    exact ⟨p,hp,h.trace_tight p,hh p (hs hp)⟩
  refine ⟨⟨?_,he⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨S,h,hs⟩
    exact h.shell.tight_budget (hi h hs) ha hb
  · rintro ⟨S,h,hs⟩
    exact h.shell.tight_budget hs ha hb
  · intro hx
    obtain ⟨S,h,hs⟩ := he hx
    exact ⟨S,h,hi h hs⟩
  · rintro ⟨S,h,hs⟩
    exact h.tight_budget hs ha hb
  intro hx
  obtain ⟨S,h,hs⟩ := he hx
  exact ⟨S,h.shell,hi h hs⟩


/-- Without any restriction on the trace, a nonzero constant
component bound and area growth are necessary and sufficient. -/
def AreaCosts (A B : ℝ → ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ u in atTop, a ≤ A u ∧ b * u^2 ≤ B u

def OftenBudget (S : Field) (A B : ℝ → ℝ) :=
  ∀ O : Set Event, IsOpen O → O.Nonempty → O ⊆ patch →
    ∃ o ∈ O, Budget S o A B

theorem Budget.area (hx : Budget S o A B) (hf : BandChoice (coords S o) 0)
    (h : ShellModel S) (ho : o ∈ patch)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : AreaCosts A B := by
  obtain ⟨C,hC,hbgt⟩ := hx
  obtain ⟨c,γ,hc,hγ,hU⟩ := hf.mass_peaks (h.regular.c1 o)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbgt
  let b := c*γ/(96*(unitSize+1))
  have hs₀ := unitSize_nonneg
  have hb₀ : 0 < b := by unfold b; positivity
  have hb₁ : 96*b*unitSize ≤ c*γ := by
    have hh : b*(96*(unitSize+1)) = c*γ := div_mul_cancel₀ _ (by positivity)
    linarith
  refine ⟨b/C,c*γ^3/C,by positivity,by positivity,?_⟩
  filter_upwards [hU,eventually_gt_atTop (N/γ),eventually_gt_atTop (2/γ),
    eventually_gt_atTop (0:ℝ)] with U hu hR h₂ hU₀
  obtain ⟨t,ht,ht',hm⟩ := hu
  have h₁ : N ≤ |t| := le_trans ((div_lt_iff₀ hγ).mp hR).le (by rw [mul_comm]; exact ht.le)
  have ht₂ : 2 < |t| := lt_trans ((div_lt_iff₀ hγ).mp h₂) (by rw [mul_comm]; exact ht)
  have ht₀ := lt_trans (show (0:ℝ) < 2 by norm_num) ht₂
  obtain ⟨hs,hi⟩ := hN |t| h₁ t rfl
  have hA := ha (mem_Ici.mpr ht₀.le) (mem_Ici.mpr hU₀.le) ht'
  have hB := hb (mem_Ici.mpr ht₀.le) (mem_Ici.mpr hU₀.le) ht'
  constructor
  · rw [div_le_iff₀ hC,mul_comm (A U)]
    by_contra! hsmall
    have hs' (v : Vel) (_ : a2 v < 1) (i j : Fin 4) :
        |F (coords S o) 0 i j (t,v)| ≤ b/|t| * |t| := by
      rw [div_mul_cancel₀ _ ht₀.ne']
      let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
      have he : p.1 = t := by
        change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
        simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
      change |S (o+p) (axis i) (axis j)| ≤ _
      have hq := hs p.2 i j
      rw [← he,Prod.mk.eta,he] at hq
      exact hq.trans ((mul_le_mul_of_nonneg_left hA hC.le).trans hsmall.le)
    have hq := shell_size (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho)) ht₂
      (M:=b/|t|) (by positivity) hs'
    apply hm.not_ge
    apply hq.trans
    rw [show 48 * (b/|t|) * 2 * unitSize = 96*b*unitSize/|t| by ring]
    rw [div_le_div_iff₀ ht₀ hU₀]
    exact (mul_le_mul_of_nonneg_right hb₁ hU₀.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht.le hc.le)
  rw [mass_identity _ _ (abs_pos.mp ht₀),lt_div_iff₀ (by positivity)] at hm
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm (B U)]
  calc
    _ = c/U * (γ*U)^3 := by field_simp
    _ ≤ c/U * |t|^3 := by gcongr
    _ ≤ _ := (hm.le.trans hi).trans (mul_le_mul_of_nonneg_left hB hC.le)

theorem ShellModel.area_budget (h : ShellModel S) (hd : OftenBudget S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : AreaCosts A B := by
  obtain ⟨Q,hQ,hq,hs,hb'⟩ := h.choice_patch patch_open ⟨_,patch_zero⟩ Subset.rfl
  obtain ⟨o,ho,hx⟩ := hd Q hQ hq hs
  exact hx.area (hb' o ho) h (hs ho) ha hb

theorem Joint.area_budget (hh : Joint S o 0 2 0 2) (hc : AreaCosts A B) : Budget S o A B := by
  obtain ⟨a,b,ha,hb,hc⟩ := hc
  obtain ⟨C,hC,hx⟩ := hh.budget
  let M := max (C/a) (C/b)
  have hm : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h₁ : C ≤ M*a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have h₂ : C ≤ M*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  refine ⟨M,hm,?_⟩
  filter_upwards [hc,hx] with u hu hx'
  intro t ht
  obtain ⟨hf,hg⟩ := hx' t ht
  norm_num at hf hg
  refine ⟨fun x i j => (hf x i j).trans (h₁.trans (mul_le_mul_of_nonneg_left hu.1 hm.le)),?_⟩
  calc
    _ ≤ C*u^2 := hg
    _ ≤ M*b*u^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ ≤ M*B u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu.2 hm.le

theorem area_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, ShellModel S ∧ ∀ o ∈ patch, Budget S o A B) ↔ AreaCosts A B) ∧
    ((∃ S, ShellModel S ∧ OftenBudget S A B) ↔ AreaCosts A B) := by
  have he (hx : AreaCosts A B) : ∃ S, ShellModel S ∧ ∀ o ∈ patch, Budget S o A B := by
    obtain ⟨_,_,S,h,_,hs,_,hc⟩ := bounded_open
    have hm := bounded_shell h hs
    exact ⟨S,hm,fun _ ho =>
      (bounded_joint hm ho hc le_rfl le_rfl le_rfl le_rfl).area_budget hx⟩
  have hi {T : Field} (hh : ∀ o ∈ patch, Budget T o A B) : OftenBudget T A B := by
    intro O _ hO hs
    obtain ⟨p,hp⟩ := hO
    exact ⟨p,hp,hh p (hs hp)⟩
  refine ⟨⟨?_,he⟩,⟨?_,?_⟩⟩
  · rintro ⟨S,h,hs⟩
    exact h.area_budget (hi hs) ha hb
  · rintro ⟨S,h,hs⟩
    exact h.area_budget hs ha hb
  intro hx
  obtain ⟨S,h,hs⟩ := he hx
  exact ⟨S,h,hi hs⟩

#print axioms ShellModel.choice_patch
#print axioms Budget.area
#print axioms area_iff
#print axioms ShellModel.tube
#print axioms ShellModel.band_patch
#print axioms Budget.of_band
#print axioms ShellModel.tight_budget
#print axioms monotone_iff

end Gravity.Flash.Pulse
