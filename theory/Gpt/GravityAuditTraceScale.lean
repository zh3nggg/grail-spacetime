import Gpt.GravityAuditPulseThreshold
import Gpt.GravityAuditTraceTail

/-!
Sharp joint exponent region for the full stress tensor and for the
negative part of the trace, with arbitrary positive trace. No temporal
component, trace, local positivity or field equation is fixed. The two
branches are attained by smooth conserved tensors with all timelike
component integrals zero and a uniform negative null gap on an open set.
-/

noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial Gravity.QEI.Cone

structure ShellModel (S : Field) : Prop where
  smooth : ∀ x y, ContDiff ℝ ∞ (fun p => S p x y)
  symm : ∀ p x y, S p x y = S p y x
  conserved : ∀ w p, fderiv ℝ (fun q => S q (1,0) w) p (1,0) =
    ∑ i : Fin 3, fderiv ℝ (fun q => S q (0,axes i) w) p (0,axes i)
  shell_support : ∀ p ∉ shell, ∀ x y, S p x y = 0
  time : ∀ p U : Event, ‖U.2‖ < |U.1| → ∀ x y,
    HasCompactSupport (fun t => S (Gravity.Flash.ray p U t) x y) ∧
    Integrable (fun t => S (Gravity.Flash.ray p U t) x y) ∧ (∫ t, S (Gravity.Flash.ray p U t) x y) = 0
  light : ∀ p ∈ patch, ∀ U : Event, U.1 ≠ 0 → ‖U.2‖ = |U.1| →
    (∀ x y, HasCompactSupport (fun t => S (Gravity.Flash.ray p U t) x y) ∧
      Integrable (fun t => S (Gravity.Flash.ray p U t) x y)) ∧
    (∫ t, S (Gravity.Flash.ray p U t) U U) ≤ -4 * |U.1|

variable {S : Field} {o : Event} {α γ β δ : ℝ}

theorem Model.shell (h : Model S) : ShellModel S := by
  refine ⟨h.smooth,h.symm,h.conserved,h.shell_support,h.time,?_⟩
  intro p hp U hu hv
  obtain ⟨hi,hj⟩ := h.light p hp U hu hv
  exact ⟨hi,hj.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

theorem bounded_shell (h : Separates S)
    (hu : ∀ p ∉ shell, ∀ u w, S p u w = 0) : ShellModel S :=
  ⟨h.smooth,h.symm,h.conserved,hu,h.time,h.light⟩

theorem ShellModel.regular (h : ShellModel S) : Regular S :=
  ⟨fun x y => (h.smooth x y).of_le (by simp),h.symm,h.conserved⟩

theorem ShellModel.energy (h : ShellModel S) (o : Event) : Energy S o :=
  fun U hU => (h.time o U hU U U).2.2.ge

theorem ShellModel.loss (h : ShellModel S) (ho : o ∈ patch) : Loss S o := by
  intro U hU hn
  obtain ⟨hi,hj⟩ := h.light o ho U hU hn
  exact ⟨(hi U U).2,hj.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (abs_pos.mpr hU))⟩

theorem ShellModel.core (h : ShellModel S) (ho : o ∈ patch) : Core S o 2 := by
  intro p hp u w
  apply h.shell_support
  intro hx
  change |o.1| + ‖o.2‖ < 1/2 at ho
  change abs (‖o.2+p.2‖ - |o.1+p.1|) ≤ 3/2 at hx
  have ht := abs_sub (o.1+p.1) o.1
  rw [add_sub_cancel_left] at ht
  linarith [(abs_le.mp hx).1,norm_add_le o.2 p.2]


theorem ShellModel.tight_cost (h : ShellModel S) (ho : o ∈ patch)
    (hz : TraceTight (coords S o) 0) :
    Floored (coords S o) 0 ∧ PeakCost (coords S o) 0 2 :=
  tight_shell_peaks (h.regular.c1 o) (h.regular.cons o) (h.regular.symm o)
    hz (energy_transfer (h.energy o)) (by norm_num) (core_transfer (h.core ho))
    (loss_transfer (h.loss ho))

theorem ShellModel.tight_frequency (h : ShellModel S) (ho : o ∈ patch)
    (hz : TraceTight (coords S o) 0) (hl : LinearBound S) :
    FrequentPeaks (coords S o) 0 2 := by
  refine frequent_of_floor (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho))
    (h.tight_cost ho hz).1 ?_
  obtain ⟨M,hm,hF⟩ := hl.frame ho
  apply ceiling_of_linear (h.regular.c1 o) (core_transfer (h.core ho)) hm
  intro t v i j
  let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
  have he : p.1 = t := by
    change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
    simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
  change |S (o+p) (axis i) (axis j)| ≤ _
  have hx := hF p.1 p.2 i j
  rw [Prod.mk.eta,he] at hx
  exact hx

def ComponentPower (S : Field) (o : Event) (α : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < |t| → ∀ x i j,
    |S (o+(t,x)) (axis i) (axis j)| ≤ C * |t|^α

def DeficitPower (S : Field) (o : Event) (β : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 < |t| → ∀ x,
    max (-Trace S (o+(t,x))) 0 ≤ C * |t|^β

/-- All four exponents refer to one and the same translated Cartesian chart.
The spatial integrals are over the open cone at t; pointwise bounds have
no such restriction. Constants may differ between the four bounds. -/
structure Joint (S : Field) (o : Event) (α γ β δ : ℝ) : Prop where
  components : ComponentPower S o α
  mass : Growth (coords S o) 0 γ
  negative : DeficitPower S o β
  negative_mass : Growth (shadow (coords S o)) 0 δ

def Region (α γ β δ : ℝ) : Prop :=
  (1 ≤ α ∧ 3 ≤ γ) ∨ (0 ≤ α ∧ 2 ≤ γ ∧ 0 ≤ β ∧ 2 ≤ δ)

theorem deficit_cart (S : Field) (o : Event) (p : Chart) :
    deficit (coords S o) 0 p =
      max (-Trace S (o + cart (Gravity.QEI.Flux.ray 0 p))) 0 := by
  simp only [deficit,skew,Trace,F,coords,axis_time,axis_space]
  congr 1
  ring

theorem negative_mass_cart (S : Field) (o : Event) (t : ℝ) :
    interiorMass (shadow (coords S o)) 0 t =
      ∫ x in {x : Vel | Gravity.QEI.Flux.a2 x < t^2},
        max (-Trace S (o+(t,spatialVec x))) 0 := by
  unfold interiorMass
  apply integral_congr_ae
  filter_upwards with x
  rw [shadow_spatial]
  simp only [coords,axis_time,axis_space,zero_add,cart_split,Trace]
  congr 1
  ring

theorem ComponentPower.negative (hh : ComponentPower S o α) : DeficitPower S o α := by
  obtain ⟨C,hC,hb⟩ := hh
  refine ⟨4*C, by positivity, ?_⟩
  intro t ht x
  have ha := (abs_le.mp (hb t ht x 0 0)).2
  have hd : (∑ _ : Fin 3, -(C * |t|^α)) ≤
      ∑ i : Fin 3, S (o+(t,x)) (axis i.succ) (axis i.succ) :=
    Finset.sum_le_sum (fun i _ => (abs_le.mp (hb t ht x i.succ i.succ)).1)
  simp only [axis_time,axis_space] at ha hd
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hd
  rw [show ((3:ℕ):ℝ) = 3 by norm_num] at hd
  apply max_le _ (by positivity)
  unfold Trace
  linarith

theorem DeficitPower.tight (h : Regular S) (hb : DeficitPower S o β) (he : β < 0) :
    TraceTight (coords S o) 0 := by
  obtain ⟨C,_,hf⟩ := hb
  apply trace_small_tight (h.c1 o)
  intro ε hp
  have hu : Tendsto (fun u : ℝ => C * u^β) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr he)).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds hp))
  refine ⟨max N 1,?_⟩
  intro p _ ht
  have hx := (le_max_right N (1:ℝ)).trans_lt ht
  let q := cart (Gravity.QEI.Flux.ray 0 p)
  have heq : q.1 = p.1 := by
    change Gravity.QEI.Flux.ray 0 p 0 = p.1
    simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
  rw [deficit_cart]
  have hw := hf p.1 hx q.2
  rw [← heq,Prod.mk.eta,heq] at hw
  exact hw.trans (hN _ ((le_max_left _ _).trans ht.le)).le

theorem shadow_growth (h : Regular S) (hg : Growth (coords S o) 0 γ) :
    Growth (shadow (coords S o)) 0 γ := by
  obtain ⟨C,hC,hb⟩ := hg
  refine ⟨C,hC,?_⟩
  intro t ht
  have hp := zero_lt_one.trans ht
  have hh := shadow_mass (h.c1 o) 0 t
  rw [mass_identity _ _ (abs_pos.mp hp),mass_identity _ _ (abs_pos.mp hp),
    div_le_div_iff_of_pos_right (by positivity)] at hh
  exact hh.trans (hb t ht)

theorem Joint.budget (hh : Joint S o α γ β δ) :
    Budget S o (fun t => t^α) (fun t => t^γ) := by
  obtain ⟨B,hB,hb⟩ := hh.components
  obtain ⟨C,_,hc⟩ := hh.mass
  refine ⟨max B C,hB.trans_le (le_max_left _ _),?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with u hU
  intro t ht
  subst u
  exact ⟨fun x i j => (hb t hU x i j).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (hc t hU).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

private theorem joint_power_lower {c C p q : ℝ} (hc : 0 < c)
    (hu : ∀ N : ℝ, ∃ t : ℝ, N < t ∧ c * t ^ p ≤ C * t ^ q) : p ≤ q := by
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop (C/c)))
  obtain ⟨t,ht,hh⟩ := hu (max N 0)
  have ht' := (le_max_right N (0:ℝ)).trans_lt ht
  have he : C/c < t^(p-q) := hN t ((le_max_left _ _).trans ht.le)
  rw [Real.rpow_sub ht',div_lt_div_iff₀ hc (Real.rpow_pos_of_pos ht' _)] at he
  exact he.not_ge (by rwa [mul_comm (t^p)])

theorem Budget.peak_powers {α β : ℝ}
    (hx : Budget S o (fun t => t^α) (fun t => t^β)) (h : PeakCost (coords S o) 0 2) :
    1 ≤ α ∧ 3 ≤ β := by
  obtain ⟨C,_,hb⟩ := hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  obtain ⟨c,b,hc,hb',hs⟩ := h
  have both (U : ℝ) :
      ∃ s : ℝ, U < s ∧ b*s^(1:ℝ) ≤ C*s^α ∧ c*s^(3:ℝ) ≤ C*s^β := by
    obtain ⟨t,ht,hm,x,_,_,i,j,hp⟩ := hs (max N U)
    obtain ⟨hx',hy'⟩ := hN |t| ((le_max_left _ _).trans ht.le) t rfl
    have hq : b*|t| < |S (o+(t,spatialVec x)) (axis i) (axis j)| := by
      simpa only [coords,zero_add,cart_split] using hp
    have h₃ : |t|^(3:ℝ) = |t|^(3:ℕ) := by norm_num
    refine ⟨|t|,(le_max_right _ _).trans_lt ht,?_,?_⟩
    · rw [Real.rpow_one]
      exact hq.le.trans (hx' _ _ _)
    rw [h₃]
    exact hm.le.trans hy'
  exact ⟨joint_power_lower (C:=C) hb' (fun U => by
    obtain ⟨s,hu,ha,_⟩ := both U
    exact ⟨s,hu,ha⟩),joint_power_lower (C:=C) hc (fun U => by
    obtain ⟨s,hu,_,ha⟩ := both U
    exact ⟨s,hu,ha⟩)⟩


theorem Joint.necessary (hh : Joint S o α γ β δ) (h : ShellModel S) (ho : o ∈ patch) :
    Region α γ β δ := by
  by_cases ht : TraceTight (coords S o) 0
  · exact Or.inl (hh.budget.peak_powers (h.tight_cost ho ht).2)
  right
  exact ⟨le_of_not_gt (fun he => ht (hh.components.negative.tight h.regular he)),
    le_of_not_gt (fun he => ht (trace_growth_tight (h.regular.c1 o)
      (shadow_growth h.regular hh.mass) he)),
    le_of_not_gt (fun he => ht (hh.negative.tight h.regular he)),
    le_of_not_gt (fun he => ht (trace_growth_tight (h.regular.c1 o) hh.negative_mass he))⟩

theorem power_order {E : Gravity.QEI.Cone.Tensor} {z : Pt}
    (h : Growth E z α) (he : α ≤ γ) : Growth E z γ := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,fun t ht => (hb t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht.le he) hC.le)⟩

theorem ComponentPower.mono (h : ComponentPower S o α) (he : α ≤ β) :
    ComponentPower S o β := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨C,hC,fun t ht x i j => (hb t ht x i j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht.le he) hC.le)⟩

theorem Model.joint (h : Model S) (hl : LinearBound S) (ho : o ∈ patch)
    (ha : 1 ≤ α) (hg : 3 ≤ γ) (β δ : ℝ) : Joint S o α γ β δ := by
  obtain ⟨M,hm,hM⟩ := hl.frame ho
  obtain ⟨N,hn,hN,_⟩ := (hl.ceiling h ho).upper (h.regular.c1 o)
  refine ⟨?_,?_,?_,?_⟩
  · apply ComponentPower.mono _ ha
    refine ⟨3*M,by positivity,?_⟩
    intro t ht x i j
    rw [Real.rpow_one]
    exact (hM t x i j).trans (by nlinarith)
  · apply power_order _ hg
    refine ⟨N,hn,?_⟩
    intro t _
    norm_num
    exact hN t
  · refine ⟨1,one_pos,?_⟩
    intro t ht x
    rw [h.traceless,neg_zero,max_self]
    positivity
  · refine ⟨1,one_pos,?_⟩
    intro t ht
    rw [negative_mass_cart]
    simp only [h.traceless,neg_zero,max_self,integral_zero]
    positivity

theorem ShellModel.bounded_area (h : ShellModel S) (ho : o ∈ patch)
    (hb : ComponentPower S o 0) : Growth (coords S o) 0 2 := by
  obtain ⟨C,hC,hc⟩ := hb
  have hp := unitSize_nonneg
  refine ⟨96*C*unitSize+1,by positivity,?_⟩
  intro t ht
  have ht' := zero_lt_one.trans ht
  have ha (v : Vel) (i j : Fin 4) : |F (coords S o) 0 i j (t,v)| ≤ C := by
    let p := cart (Gravity.QEI.Flux.ray 0 (t,v))
    have he : p.1 = t := by
      change Gravity.QEI.Flux.ray 0 (t,v) 0 = t
      simp [Gravity.QEI.Flux.ray,Gravity.QEI.Cone.affine]
    change |S (o+p) (axis i) (axis j)| ≤ _
    have hx := hc t ht p.2 i j
    rwa [Real.rpow_zero,mul_one,← he,Prod.mk.eta] at hx
  have hx : massChart (coords S o) 0 t * |t| ≤ 96*C*unitSize+1 := by
    rcases le_or_gt |t| 2 with ht₂|ht₂
    · have h₀ := small_size (h.regular.c1 o) (o:=0) (t:=t) (M:=C) (fun v _ => ha v)
      have h₁ := mul_le_mul h₀ ht₂ ht'.le (by positivity)
      linarith only [h₁,mul_nonneg hC.le hp]
    have h₀ := shell_size (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho)) ht₂
      (M:=C/|t|) (by positivity) (fun v _ i j => by
        rw [div_mul_cancel₀ _ ht'.ne']
        exact ha v i j)
    calc
      _ ≤ 48 * (C/|t|) * 2 * unitSize * |t| := mul_le_mul_of_nonneg_right h₀ ht'.le
      _ = 96 * C * unitSize := by field_simp; ring
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  rw [mass_identity _ _ (abs_pos.mp ht')] at hx
  have hy : interiorMass (coords S o) 0 t / |t|^3 * |t| =
      interiorMass (coords S o) 0 t / |t|^2 := by field_simp
  rw [hy,div_le_iff₀ (by positivity)] at hx
  norm_num
  rwa [sq_abs] at hx

theorem bounded_joint (h : ShellModel S) (ho : o ∈ patch)
    (hd : ∀ u w, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |S p u w| ≤ C)
    (ha : 0 ≤ α) (hg : 2 ≤ γ) (hb : 0 ≤ β) (hd' : 2 ≤ δ) : Joint S o α γ β δ := by
  have h₀ : ComponentPower S o 0 := by
    choose C hc hf using hd
    let M := ∑ i, ∑ j, C (axis i) (axis j)
    have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
    refine ⟨M+1,by positivity,?_⟩
    intro t ht x i j
    rw [Real.rpow_zero,mul_one]
    apply (hf _ _ _).trans
    apply le_trans _ (le_add_of_nonneg_right (a:=M) zero_le_one)
    refine (Finset.single_le_sum (f := fun a => C (axis i) (axis a))
      (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ j, C (axis a) (axis j))
      (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)
  have h₂ := h.bounded_area ho h₀
  exact ⟨h₀.mono ha,power_order h₂ hg,(h₀.mono hb).negative,
    power_order (shadow_growth h.regular h₂) hd'⟩

/-- Two explicit witnesses attain the full region. Each vertex of an open patch
works for the upper bounds; the converse tests only one such vertex. -/
theorem joint_iff (α γ β δ : ℝ) :
    ((∃ S, ShellModel S ∧ ∃ o ∈ patch, Joint S o α γ β δ) ↔ Region α γ β δ) ∧
    ((∃ S, ShellModel S ∧ ∀ o ∈ patch, Joint S o α γ β δ) ↔ Region α γ β δ) := by
  have he (hh : Region α γ β δ) : ∃ S, ShellModel S ∧ ∀ o ∈ patch, Joint S o α γ β δ := by
    rcases hh with ⟨ha,hg⟩|⟨ha,hg,hb,hd⟩
    · obtain ⟨_,_,S,h,hl,_⟩ := sharp_open
      exact ⟨S,h.shell,fun _ ho => h.joint hl ho ha hg β δ⟩
    obtain ⟨_,_,S,h,_,hs,_,hc⟩ := bounded_open
    exact ⟨S,bounded_shell h hs,fun _ ho => bounded_joint (bounded_shell h hs) ho hc ha hg hb hd⟩
  refine ⟨⟨?_,?_⟩,⟨?_,he⟩⟩
  · rintro ⟨S,h,o,ho,hx⟩
    exact hx.necessary h ho
  · intro hx
    obtain ⟨S,h,hs⟩ := he hx
    exact ⟨S,h,0,patch_zero,hs 0 patch_zero⟩
  rintro ⟨S,h,hs⟩
  exact (hs 0 patch_zero).necessary h patch_zero

#print axioms negative_mass_cart
#print axioms ShellModel.tight_frequency
#print axioms Joint.necessary
#print axioms Model.joint
#print axioms bounded_joint
#print axioms joint_iff

end Gravity.Flash.Pulse
