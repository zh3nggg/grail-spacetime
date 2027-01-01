import Gpt.GravityAuditPulsePressure

/-!
Scalar tests for a thick null shell. Observer AWEC is tested for almost
every timelike velocity at each vertex in the patch. The only assumed
compact support on a null ray is for its own contraction. There is no
uniform bound on timelike responses and no trace assumption in the first
branch. Budget and negative-trace information may be measured at separate
vertices, independently for each end of time.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone
open Vertex
variable {S : Field} {o : Event} {A B : ℝ → ℝ} {n : Vel} {N r : ℝ} {O : Set Event}

lemma ScalarShell.choice (h : ScalarShell S) (ho : o ∈ patch)
    (hn : a2 n = 1) (hr : 0 < r) (hN : 1 ≤ N) (hz : Dark S o n r N) :
    BandChoice (coords S o) 0 := by
  obtain ⟨ρ,hρ,hh⟩ := hz.alternative h.regular hr hn hN
  rcases hh with hy|⟨σ,c,hσ,hc,hy⟩
  · exact Outer.single_cut (h.regular.c1 o) (h.regular.cons o) (h.regular.symm o)
      (h.observers o ho) (core_transfer (h.core ho)) hn hρ hy (t:=N+1)
      (by linarith) (by linarith) (hz.hard hr hn hN h ho)
  obtain ⟨a,b,ha,hb,hb',he⟩ := Pressure.column_band (h.regular.c1 o) (h.regular.cons o)
    (h.regular.symm o) hn hρ hσ hc hy
  exact ⟨a,b,ha,hb,hb',he.mono fun _ h' => Or.inl h'⟩

theorem ScalarShell.choice_patch (h : ScalarShell S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∀ p ∈ Q, BandChoice (coords S p) 0 := by
  obtain ⟨Q,hQ,hq,hs,n,r,N,hn,hr,hN,hz⟩ := h.tube hO ho hu
  exact ⟨Q,hQ,hq,hs,fun p hp => h.choice (hu (hs hp)) hn hr hN (hz p hp)⟩

theorem ScalarShell.band_patch (h : ScalarShell S) (hO : IsOpen O) (ho : O.Nonempty)
    (hu : O ⊆ patch) :
    ∃ Q : Set Event, IsOpen Q ∧ Q.Nonempty ∧ Q ⊆ O ∧
      ∀ p ∈ Q, TraceTight (coords S p) 0 →
        BandFloor (coords S p) 0 ∧ BandPeaks (coords S p) 0 := by
  obtain ⟨Q,hQ,hq,hs,hb⟩ := h.choice_patch hO ho hu
  refine ⟨Q,hQ,hq,hs,?_⟩
  intro p hp ht
  have hf := (hb p hp).tight (h.regular.c1 p) ht
  exact ⟨hf,hf.peaks (h.regular.c1 p) (core_transfer (h.core (hu (hs hp))))⟩

private theorem Budget.area_scalar (hx : Budget S o A B) (hf : BandChoice (coords S o) 0)
    (h : ScalarShell S) (ho : o ∈ patch)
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

theorem ScalarShell.area_of_split (h : ScalarShell S) (hx : Split S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : AreaCosts A B := by
  obtain ⟨q,hq,hf⟩ := hx
  let O := patch ∩ {p | Flanks (TailBudget S A B) p}
  have ho : IsOpen O := patch_open.inter (flanks_open _)
  obtain ⟨Q,_,⟨p,hp⟩,hs,hh⟩ := h.choice_patch ho ⟨q,hq,hf⟩ inter_subset_left
  obtain ⟨r,hr,hb'⟩ := shifted_budget h.regular (hs hp).2 ha hb
  exact unshift_area ha hb hr (hb'.area_scalar (hh p hp) h (hs hp).1
    (shifted_mono ha hr) (shifted_mono hb hr))

theorem ScalarShell.costs_of_split (h : ScalarShell S) (hx : SplitTight S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨q,hq,hf,ht⟩ := hx
  let O := patch ∩ ({p | Flanks (TailBudget S A B) p} ∩ {p | Flanks (TailTight S) p})
  have ho : IsOpen O := patch_open.inter ((flanks_open _).inter (flanks_open _))
  obtain ⟨Q,_,⟨p,hp⟩,hs,hh⟩ := h.band_patch ho ⟨q,hq,hf,ht⟩ inter_subset_left
  obtain ⟨r,hr,hb'⟩ := shifted_budget h.regular (hs hp).2.1 ha hb
  have hh' := (hh p hp (tight_of_flanks h.regular (hs hp).2.2)).2
  exact unshift ha hb hr (hb'.of_band hh' (shifted_mono ha hr) (shifted_mono hb hr))

theorem ScalarShell.nonnegative_cost (h : ScalarShell S) (ht : ∀ p, 0 ≤ Trace S p)
    (hx : Split S A B) (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    CoversCosts A B := by
  obtain ⟨p,hp,hf⟩ := hx
  refine h.costs_of_split ⟨p,hp,hf,flanks_of_dense ?_ hp⟩ ha hb
  intro i
  apply dense_of_all
  intro q _
  apply (tight_iff h.regular q).mp _ i
  apply trace_small_tight (h.regular.c1 q)
  intro ε he
  refine ⟨0,fun z _ _ => ?_⟩
  rw [deficit_cart,max_eq_right (neg_nonpos.mpr (ht _))]
  exact he.le

theorem Observed.costs_of_split (h : Observed S) (hx : Split S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B :=
  h.scalar.nonnegative_cost (fun p => (h.traceless p).ge) hx ha hb

theorem Observed.unrestricted (h : Observed S) (hx : OftenBudget S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B :=
  h.costs_of_split ⟨_,patch_zero,split_of_often hx patch_zero⟩ ha hb

theorem ScalarShell.separate_cost (h : ScalarShell S)
    (ht : DenseOn (fun q => TraceTight (coords S q) 0)) (hx : OftenBudget S A B)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B :=
  h.costs_of_split (split_tight_of_separate h.regular ht hx) ha hb

/-- Even the totalized integral used by the AWEC predicate is an
ordinary absolutely integrable line integral at every timelike velocity. -/
theorem ScalarShell.integrable (h : ScalarShell S) (ho : o ∈ patch)
    {v : Vel} (hv : a2 v < 1) :
    Integrable (fun t => W (coords S o) 0 (t,v)) ∧
      Integrable (fun τ => reading (coords S o) (affine 0 (observer v) τ) (observer v)) :=
  response_integrable (h.regular.c1 o) (core_transfer (h.core ho)) hv

/-- Two timelike-separated vertices are enough. Only the inward-facing
time tail from each is used, then both are moved to a common open set.
The later vertex need not itself be in the patch. -/
lemma between {p q : Event} (hp : p ∈ patch) (hl : ‖p.2-q.2‖ < q.1-p.1) :
    ∃ z ∈ patch, precedes true p z ∧ precedes false q z := by
  let O := patch ∩ {y | precedes false q y}
  have hx : IsOpen O := patch_open.inter (precedes_open_right _ _)
  have he : p ∈ O := ⟨hp,hl⟩
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hx p he
  have ha : p + (r/2,0) ∈ O := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,Prod.norm_def]
    change max ‖r/2‖ ‖(0:Space)‖ < r
    rw [norm_zero,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact max_lt (half_lt_self hr) hr
  exact ⟨_,ha.1,by simp [precedes,half_pos hr],ha.2⟩

theorem ScalarShell.area_chord (h : ScalarShell S) {p q : Event}
    (hp : p ∈ patch) (hl : ‖p.2-q.2‖ < q.1-p.1)
    (hp' : TailBudget S A B true p) (hq' : TailBudget S A B false q)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : AreaCosts A B := by
  obtain ⟨z,hz,h₁,h₂⟩ := between hp hl
  refine h.area_of_split ⟨z,hz,?_⟩ ha hb
  intro i
  cases i
  · exact ⟨q,h₂,hq'⟩
  exact ⟨p,h₁,hp'⟩

theorem ScalarShell.tight_chord (h : ScalarShell S) {p q : Event}
    (hp : p ∈ patch) (hl : ‖p.2-q.2‖ < q.1-p.1)
    (hp' : TailBudget S A B true p) (hq' : TailBudget S A B false q)
    (ht : TailTight S true p) (hu : TailTight S false q)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨z,hz,h₁,h₂⟩ := between hp hl
  refine h.costs_of_split ⟨z,hz,?_,?_⟩ ha hb
  · intro i
    cases i
    · exact ⟨q,h₂,hq'⟩
    exact ⟨p,h₁,hp'⟩
  intro i
  cases i
  · exact ⟨q,h₂,hu⟩
  exact ⟨p,h₁,ht⟩

def feasible (S : Field) (A B : ℝ → ℝ) :=
  {p | p ∈ patch ∧ Budget S p A B}

def feasibleTight (S : Field) (A B : ℝ → ℝ) :=
  {p | p ∈ feasible S A B ∧ TraceTight (coords S p) 0}

def Achronal (E : Set Event) :=
  ∀ p ∈ E, ∀ q ∈ E, |p.1-q.1| ≤ ‖p.2-q.2‖

set_option maxHeartbeats 600000 in
lemma achronal_of_forbidden {E : Set Event}
    (h : ∀ p ∈ E, ∀ q ∈ E, ¬ ‖p.2-q.2‖ < q.1-p.1) : Achronal (closure E) := by
  let C := {z : Event × Event | |z.1.1-z.2.1| ≤ ‖z.1.2-z.2.2‖}
  have ht : Continuous (fun z : Event × Event => |z.1.1-z.2.1|) :=
    ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).abs
  have hx : Continuous (fun z : Event × Event => ‖z.1.2-z.2.2‖) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm
  have hc : IsClosed C := isClosed_le ht hx
  have hs : E ×ˢ E ⊆ C := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    have h₁ := not_lt.mp (h p hp q hq)
    have h₂ := not_lt.mp (h q hq p hp)
    rw [norm_sub_rev] at h₂
    change |p.1-q.1| ≤ ‖p.2-q.2‖
    have h₃ : -(p.1-q.1) ≤ ‖p.2-q.2‖ := by rw [neg_sub]; exact h₁
    exact abs_le.mpr ⟨neg_le.mp h₃,h₂⟩
  intro p hp q hq
  have hh : (p,q) ∈ closure (E ×ˢ E) := by rw [closure_prod_eq]; exact ⟨hp,hq⟩
  have hz : closure (E ×ˢ E) ⊆ C := closure_minimal hs hc
  change (p,q) ∈ C
  exact hz hh

theorem Achronal.volume_zero {E : Set Event} (h : Achronal (closure E)) :
    volume (closure E) = 0 := by
  change (volume : Measure ℝ).prod (volume : Measure Space) (closure E) = 0
  rw [Measure.prod_apply_symm isClosed_closure.measurableSet]
  have hz (y : Space) : volume ((fun t : ℝ => (t,y)) ⁻¹' closure E) = 0 := by
    have hs : ((fun t : ℝ => (t,y)) ⁻¹' closure E).Subsingleton := by
      intro t ht u hu
      have hh := h (t,y) ht (u,y) hu
      simpa [sub_eq_zero] using hh
    exact hs.countable.measure_zero _
  simp [hz]

theorem ScalarShell.area_obstruction (h : ScalarShell S)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) (hn : ¬ AreaCosts A B) :
    Achronal (closure (feasible S A B)) ∧ volume (closure (feasible S A B)) = 0 := by
  suffices hh : Achronal (closure (feasible S A B)) from ⟨hh,hh.volume_zero⟩
  apply achronal_of_forbidden
  intro p hp q hq hl
  exact hn (h.area_chord hp.1 hl (tail_of_budget hp.2 _) (tail_of_budget hq.2 _) ha hb)

theorem ScalarShell.tight_obstruction (h : ScalarShell S)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) (hn : ¬ CoversCosts A B) :
    Achronal (closure (feasibleTight S A B)) ∧
      volume (closure (feasibleTight S A B)) = 0 := by
  suffices hh : Achronal (closure (feasibleTight S A B)) from ⟨hh,hh.volume_zero⟩
  apply achronal_of_forbidden
  intro p hp q hq hl
  exact hn (h.tight_chord hp.1.1 hl (tail_of_budget hp.1.2 _) (tail_of_budget hq.1.2 _)
    ((tight_iff h.regular p).mp hp.2 _) ((tight_iff h.regular q).mp hq.2 _) ha hb)


private lemma volume_of_patch {E : Set Event} (he : patch ⊆ E) :
    volume (closure E) ≠ 0 :=
  ((patch_open.measure_pos volume ⟨_,patch_zero⟩).trans_le
    (measure_mono (he.trans subset_closure))).ne'

theorem scalar_area_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, ScalarShell S ∧ Split S A B) ↔ AreaCosts A B) ∧
    ((∃ S, ScalarShell S ∧ volume (closure (feasible S A B)) ≠ 0) ↔ AreaCosts A B) ∧
    ((∃ S, ScalarShell S ∧ ∀ p ∈ patch, Budget S p A B) ↔ AreaCosts A B) := by
  have he (hc : AreaCosts A B) : ∃ S, ScalarShell S ∧ ∀ p ∈ patch, Budget S p A B := by
    obtain ⟨_,h,hb'⟩ := (area_iff ha hb).1.mpr hc
    exact ⟨_,h.scalar,hb'⟩
  have hs {S : Field} (h : ∀ p ∈ patch, Budget S p A B) : Split S A B :=
    ⟨_,patch_zero,split_of_often (dense_of_all (P := fun p => Budget S p A B) h) patch_zero⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,he⟩⟩
  · rintro ⟨_,h,hx⟩
    exact h.area_of_split hx ha hb
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h,hs hx⟩
  · rintro ⟨_,h,hx⟩
    exact of_not_not fun hn => hx (h.area_obstruction ha hb hn).2
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h,volume_of_patch (fun p hp => ⟨hp,hx p hp⟩)⟩
  rintro ⟨_,h,hx⟩
  exact h.area_of_split (hs hx) ha hb

theorem scalar_tight_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    ((∃ S, ScalarShell S ∧ SplitTight S A B) ↔ CoversCosts A B) ∧
    ((∃ S, ScalarShell S ∧ volume (closure (feasibleTight S A B)) ≠ 0) ↔ CoversCosts A B) ∧
    ((∃ S, ScalarShell S ∧ DenseOn (fun p => TraceTight (coords S p) 0) ∧
      OftenBudget S A B) ↔ CoversCosts A B) ∧
    ((∃ S, ScalarShell S ∧ (∀ p, 0 ≤ Trace S p) ∧ Split S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Observed S ∧ Split S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Observed S ∧ OftenBudget S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Strict S ∧ Split S A B) ↔ CoversCosts A B) ∧
    ((∃ S, Both S A B) ↔ CoversCosts A B) := by
  have he (hc : CoversCosts A B) := (monotone_iff ha hb).1.mpr hc
  have hf (hc : CoversCosts A B) : ∃ S, ScalarShell S ∧
      DenseOn (fun q => TraceTight (coords S q) 0) ∧ OftenBudget S A B := by
    obtain ⟨S,h,hh⟩ := he hc
    exact ⟨_,h.shell.scalar,dense_of_all (fun q _ => h.trace_tight q),
      dense_of_all (P := fun q => Budget S q A B) hh⟩
  have hs {S : Field} (h : ∀ p ∈ patch, Budget S p A B) : Split S A B :=
    ⟨_,patch_zero,split_of_often (dense_of_all (P := fun p => Budget S p A B) h) patch_zero⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,hf⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,
    (endpoint_iff ha hb).2.2.2.2,(observer_iff ha hb).2.2.2⟩
  · rintro ⟨_,h,hx⟩
    exact h.costs_of_split hx ha hb
  · intro hc
    obtain ⟨S,h,ht,hx⟩ := hf hc
    exact ⟨S,h,split_tight_of_separate h.regular ht hx⟩
  · rintro ⟨_,h,hx⟩
    exact of_not_not fun hn => hx (h.tight_obstruction ha hb hn).2
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h.shell.scalar,volume_of_patch (fun p hp => ⟨⟨hp,hx p hp⟩,h.trace_tight p⟩)⟩
  · rintro ⟨_,h,ht,hx⟩
    exact h.separate_cost ht hx ha hb
  · rintro ⟨_,h,ht,hx⟩
    exact h.nonnegative_cost ht hx ha hb
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h.shell.scalar,fun p => (h.traceless p).ge,hs hx⟩
  · rintro ⟨_,h,hx⟩
    exact h.costs_of_split hx ha hb
  · intro hc
    obtain ⟨_,h,hx⟩ := he hc
    exact ⟨_,h.observed,hs hx⟩
  · rintro ⟨_,h,hx⟩
    exact h.unrestricted hx ha hb
  intro hc
  obtain ⟨S,h,hx⟩ := he hc
  exact ⟨S,h.observed,dense_of_all (P := fun p => Budget S p A B) hx⟩

#print axioms ScalarShell.integrable
#print axioms ScalarShell.choice_patch
#print axioms ScalarShell.band_patch
#print axioms ScalarShell.area_of_split
#print axioms ScalarShell.costs_of_split
#print axioms Observed.unrestricted
#print axioms ScalarShell.area_chord
#print axioms ScalarShell.tight_chord
#print axioms ScalarShell.area_obstruction
#print axioms ScalarShell.tight_obstruction
#print axioms scalar_area_iff
#print axioms scalar_tight_iff

end Gravity.Flash.Pulse
