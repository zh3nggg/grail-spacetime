import Gpt.GravityAuditPulseModel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Sharp costs in the same Cartesian chart. For linearly bounded fields
the lower bounds hold together on sets of times of positive lower
density, including in an outer band of every sufficiently large window.
-/

noncomputable section
namespace Gravity.QEI.Flux.Virial
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone

variable {S : Tensor} {o : Pt} {r t c M U : ℝ}

def HighSlice (S : Tensor) (o : Pt) (r c b t : ℝ) :=
  c*|t|^3 < interiorMass S o t ∧
  ∃ x : Vel, Real.sqrt (a2 x) < |t| ∧ |t| ≤ Real.sqrt (a2 x) + r ∧
    ∃ i j, b*|t| < |S (o + Fin.cases t x) i j|

def FrequentPeaks (S : Tensor) (o : Pt) (r : ℝ) :=
  ∃ c b δ : ℝ, 0 < c ∧ 0 < b ∧ 0 < δ ∧
    ∀ᶠ U in atTop, ∃ E : Set ℝ, MeasurableSet E ∧ δ * U ≤ volume.real E ∧
      ∀ t ∈ E, δ * U < |t| ∧ |t| ≤ U ∧ HighSlice S o r c b t

def Ceiling (S : Tensor) (o : Pt) :=
  ∃ M : ℝ, 0 < M ∧ ∀ t, massChart S o t ≤ M

lemma high_slice (h : C1 S) (hr : 0 < r) (hu : InteriorVoid S o r) (hc₀ : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, r < |t| → c < massChart S o t → HighSlice S o r c b t := by
  let b := c / (48*r*(unitSize+1))
  have hs₀ := unitSize_nonneg
  have hb : 0 < b := by unfold b; positivity
  have hb' : 48*b*r*unitSize ≤ c := by
    have hh : b*(48*r*(unitSize+1)) = c :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hh,mul_pos hb hr]
  refine ⟨b,hb,?_⟩
  intro t ht₁ ht'
  have ht₂ := hr.trans ht₁
  constructor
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



lemma small_size (h : C1 S)
    (hb : ∀ v, a2 v < 1 → ∀ i j, |F S o i j (t,v)| ≤ M) :
    massChart S o t ≤ 16*M*unitSize := by
  have hh (v : Vel) : mask S o (t,v) ≤ 16*M * ballWeight v := by
    by_cases hu : a2 v < 1
    · rw [mask,Set.indicator_of_mem (show (t,v) ∈ inside from hu)]
      simp only [ballWeight,Set.indicator,mem_ofPred,hu,ite_true,mul_one]
      calc
        gross S o (t,v) ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, M :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb v hu i j
        _ = _ := by simp; ring
    rw [mask,Set.indicator_of_notMem (show (t,v) ∉ inside from hu)]
    simp [ballWeight,hu]
  have hl := integral_mono (h.mask_int o t) (ballWeight_int.const_mul (16*M)) hh
  rw [integral_const_mul] at hl
  exact hl

lemma ceiling_of_linear (h : C1 S) (hu : InteriorVoid S o 2)
    (hm : 0 < M) (hb : ∀ t v i j, |F S o i j (t,v)| ≤ M * (2+|t|)) :
    Ceiling S o := by
  have hv := unitSize_nonneg
  refine ⟨192*M*unitSize + 1,by positivity,?_⟩
  intro t
  rcases le_or_gt |t| 2 with ht|ht
  · have hs : massChart S o t ≤ 16*(4*M)*unitSize := small_size h (M:=4*M)
      (fun v _ i j => (hb t v i j).trans (by nlinarith))
    linarith only [hs,mul_nonneg hm.le hv]
  have hs : massChart S o t ≤ 48*(2*M)*2*unitSize :=
    shell_size h (by norm_num) hu ht (by positivity) (fun v _ i j => (hb t v i j).trans (by nlinarith))
  linarith

private def interval (U c : ℝ) := (Icc (-U) U).indicator (fun _ => c)

private theorem interval_int (U c : ℝ) : Integrable (interval U c) :=
  (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

private theorem interval_value (hU : 0 ≤ U) (c : ℝ) : (∫ t, interval U c t) = 2*U*c := by
  rw [interval,integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,max_eq_left (by linarith)]
  ring

theorem Ceiling.upper (hu : Ceiling S o) (h : C1 S) :
    ∃ M : ℝ, 0 < M ∧ (∀ t, interiorMass S o t ≤ M * |t|^3) ∧
      ∀ U : ℝ, 0 ≤ U → volumeCost S o U ≤ 2*M*U := by
  obtain ⟨M,hm,hb⟩ := hu
  refine ⟨M,hm,fun t => ?_,fun U hU => ?_⟩
  · by_cases ht : t = 0
    · have he : {x : Vel | a2 x < (0:ℝ)^2} = ∅ := by
        ext x
        simp [not_lt.mpr (a2_pos x)]
      rw [ht,interiorMass,he]; simp
    have hh := hb t
    rw [mass_identity S o ht] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  obtain ⟨hi,he⟩ := boxMass_int h o U
  have hx (t : ℝ) : boxMass S o U t ≤ interval U M t := by
    simp only [boxMass,interval,Set.indicator]
    split <;> first | exact hb t | exact le_rfl
  have hy := integral_mono hi (interval_int U M) hx
  rw [he,interval_value hU] at hy
  linarith

theorem frequent_of_floor (h : C1 S) (hr : 0 < r) (hu : InteriorVoid S o r)
    (hlo : Floored S o) (hup : Ceiling S o) : FrequentPeaks S o r := by
  obtain ⟨c,hc,hf⟩ := hlo
  obtain ⟨M,hm,hb⟩ := hup
  let δ := c/(8*M)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 8*M*δ = c := mul_div_cancel₀ _ (by positivity)
  obtain ⟨b,hb',hs⟩ := high_slice h hr hu (show 0 < c/4 by positivity)
  refine ⟨c/4,b,δ,by positivity,hb',hd,?_⟩
  filter_upwards [hf,eventually_gt_atTop (0:ℝ),eventually_gt_atTop (r/δ)] with U hU hU₀ hR
  let E := Icc (-U) U ∩ ({t : ℝ | δ*U < |t|} ∩ {t | c/4 < massChart S o t})
  have hE : MeasurableSet E :=
    measurableSet_Icc.inter ((measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun t : ℝ => |t|))).inter
      (measurableSet_lt measurable_const (h.mass_meas o).measurable))
  have hi : Integrable (E.indicator (fun _ => M)) :=
    (integrableOn_const (measure_ne_top_of_subset inter_subset_left measure_Icc_lt_top.ne)).integrable_indicator hE
  have hj : (∫ t, E.indicator (fun _ => M) t) = volume.real E * M := by
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul]
  have hl (t : ℝ) : boxMass S o U t ≤
      (interval U (c/4) + interval (δ*U) M + E.indicator (fun _ => M)) t := by
    have h₀ : 0 ≤ interval (δ*U) M t := Set.indicator_nonneg (fun _ _ => hm.le) _
    have h₁ : 0 ≤ E.indicator (fun _ => M) t := Set.indicator_nonneg (fun _ _ => hm.le) _
    simp only [Pi.add_apply,boxMass]
    by_cases ht : t ∈ Icc (-U) U
    · rw [Set.indicator_of_mem ht,interval,Set.indicator_of_mem ht]
      by_cases hg : t ∈ Icc (-(δ*U)) (δ*U)
      · rw [interval,Set.indicator_of_mem hg]
        linarith [hb t]
      rcases le_or_gt (massChart S o t) (c/4) with hw|hw
      · linarith
      have hx : t ∈ E := ⟨ht,lt_of_not_ge (mt abs_le.mp hg),hw⟩
      rw [Set.indicator_of_mem hx]
      linarith [hb t]
    rw [Set.indicator_of_notMem ht,interval,Set.indicator_of_notMem ht]
    linarith
  obtain ⟨ia,ea⟩ := boxMass_int h o U
  have ic := interval_int U (c/4)
  have id' := interval_int (δ*U) M
  have ht := integral_mono ia ((ic.add id').add hi) hl
  rw [ea,integral_add' (ic.add id') hi,integral_add' ic id',interval_value hU₀.le,
    interval_value (mul_pos hd hU₀).le,hj] at ht
  refine ⟨E,hE,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hm
    linarith only [ht,hU,congrArg (fun t => t * U) he,mul_pos hc hU₀]
  · intro t hte
    have hi' : r < δ*U := by rwa [mul_comm,← div_lt_iff₀ hd]
    exact ⟨hte.2.1,abs_le.mpr hte.1,hs t (hi'.trans hte.2.1) hte.2.2⟩

#print axioms frequent_of_floor
end Gravity.QEI.Flux.Virial


namespace Gravity.Flash.Pulse
open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
open Gravity.Flash.Virial
open Gravity.QEI.Flux Gravity.QEI.Flux.Virial

variable {S : Field} {o : Event} {A B : ℝ → ℝ}

theorem LinearBound.frame (hb : LinearBound S) (ho : o ∈ patch) :
    ∃ M : ℝ, 0 < M ∧ ∀ (t : ℝ) (x : Space) (i j : Fin 4),
      |S (o+(t,x)) (axis i) (axis j)| ≤ M * (2+|t|) := by
  choose C hc hd using hb
  let M := ∑ i, ∑ j, C (axis i) (axis j)
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
  refine ⟨M+1,by positivity,?_⟩
  intro t x i j
  have hh : C (axis i) (axis j) ≤ M := by
    refine (Finset.single_le_sum (f := fun a => C (axis i) (axis a))
      (fun a _ => hc _ _) (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun a => ∑ j, C (axis a) (axis j))
      (fun a _ => Finset.sum_nonneg fun b _ => hc _ _) (Finset.mem_univ i)
  apply (hd _ _ _).trans
  change _ * (1+|o.1+t|) ≤ _
  exact mul_le_mul (by linarith : C (axis i) (axis j) ≤ M+1)
    (by change |o.1| + ‖o.2‖ < 1/2 at ho; linarith [abs_add_le o.1 t,norm_nonneg o.2])
    (by positivity) (by positivity)

theorem LinearBound.ceiling (hb : LinearBound S) (h : Model S) (ho : o ∈ patch) :
    Ceiling (coords S o) 0 := by
  obtain ⟨M,hm,hF⟩ := hb.frame ho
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

theorem Model.frequency (h : Model S) (hb : LinearBound S) (ho : o ∈ patch) :
    FrequentPeaks (coords S o) 0 2 :=
  frequent_of_floor (h.regular.c1 o) (by norm_num) (core_transfer (h.core ho))
    (h.cost ho).1 (hb.ceiling h ho)

/-- Cartesian component and spatial mass budgets are taken in the
translated inertial frame at the vertex. The cut is the open cone. -/
def Budget (S : Field) (o : Event) (A B : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in atTop, ∀ t : ℝ, |t| = u →
    (∀ x i j, |S (o+(t,x)) (axis i) (axis j)| ≤ C * A u) ∧
    interiorMass (coords S o) 0 t ≤ C * B u

def CoversCosts (A B : ℝ → ℝ) :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ u in atTop, a * u ≤ A u ∧ b * u^3 ≤ B u

theorem Model.budget (h : Model S) (hl : LinearBound S) (ho : o ∈ patch)
    (hx : CoversCosts A B) : Budget S o A B := by
  obtain ⟨a,b,ha,hb,hc⟩ := hx
  obtain ⟨M,hm,hF⟩ := hl.frame ho
  obtain ⟨N,hn,hN,_⟩ := (hl.ceiling h ho).upper (h.regular.c1 o)
  let C := max (2*M/a) (N/b)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h₁ : 2*M ≤ C*a := (div_le_iff₀ ha).mp (le_max_left _ _)
  have h₂ : N ≤ C*b := (div_le_iff₀ hb).mp (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,eventually_ge_atTop (2:ℝ)] with u hU hu
  intro t ht
  have h₀ : 0 ≤ u := ht ▸ abs_nonneg t
  constructor
  · intro x i j
    calc
      _ ≤ M * (2+|t|) := hF _ _ _ _
      _ ≤ 2*M*u := by rw [ht]; nlinarith
      _ ≤ C*a*u := mul_le_mul_of_nonneg_right h₁ h₀
      _ ≤ C*A u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU.1 hC.le
  calc
    _ ≤ N * |t|^3 := hN t
    _ ≤ C*b*u^3 := by rw [ht]; exact mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ ≤ C*B u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hU.2 hC.le

theorem Budget.necessary (hx : Budget S o A B) (hf : FrequentPeaks (coords S o) 0 2)
    (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) : CoversCosts A B := by
  obtain ⟨C,hC,hbgt⟩ := hx
  obtain ⟨c,b,δ,hc,hb',hd,hU⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 hbgt
  refine ⟨b*δ/C,c*δ^3/C,by positivity,by positivity,?_⟩
  filter_upwards [hU,eventually_gt_atTop (N/δ),eventually_gt_atTop (0:ℝ)] with U hu hR hu'
  obtain ⟨E,_,he,hE⟩ := hu
  have he' : E.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn] at he
    simp only [measureReal_empty] at he
    exact (mul_pos hd hu').not_ge he
  obtain ⟨t,ht⟩ := he'
  obtain ⟨h₁,h₂,hm,x,_,_,i,j,hp⟩ := hE t ht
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

theorem budget_iff (ha : MonotoneOn A (Ici 0)) (hb : MonotoneOn B (Ici 0)) :
    (∃ S, Model S ∧ LinearBound S ∧ ∀ o ∈ patch, Budget S o A B) ↔ CoversCosts A B := by
  constructor
  · rintro ⟨S,h,hl,hbgt⟩
    exact (hbgt 0 patch_zero).necessary (h.frequency hl patch_zero) ha hb
  intro hx
  obtain ⟨K⟩ := mollifier_exists
  exact ⟨_,model K,linear K,fun _ ho => (model K).budget (linear K) ho hx⟩

#print axioms budget_iff

/-! Pure powers require no extra restriction on the realized field. -/

private theorem power_lower {c C p q : ℝ} (hc : 0 < c)
    (hu : ∀ N : ℝ, ∃ t : ℝ, N < t ∧ c * t ^ p ≤ C * t ^ q) : p ≤ q := by
  by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop (C/c)))
  obtain ⟨t,ht,hh⟩ := hu (max N 0)
  have ht' := (le_max_right N (0:ℝ)).trans_lt ht
  have he : C/c < t^(p-q) := hN t ((le_max_left _ _).trans ht.le)
  rw [Real.rpow_sub ht',div_lt_div_iff₀ hc (Real.rpow_pos_of_pos ht' _)] at he
  exact he.not_ge (by rwa [mul_comm (t^p)])

theorem Budget.powers {α β : ℝ}
    (hx : Budget S o (fun t => t^α) (fun t => t^β)) (h : Model S) (ho : o ∈ patch) :
    1 ≤ α ∧ 3 ≤ β := by
  obtain ⟨C,_,hb⟩ := hx
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  obtain ⟨c,b,hc,hb',hs⟩ := (h.cost ho).2.1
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
  exact ⟨power_lower (C:=C) hb' (fun U => by
    obtain ⟨s,hu,ha,_⟩ := both U
    exact ⟨s,hu,ha⟩),power_lower (C:=C) hc (fun U => by
    obtain ⟨s,hu,_,ha⟩ := both U
    exact ⟨s,hu,ha⟩)⟩

/-- Necessity tests a single vertex of any witness, without a linear cap.
Sufficiency gives one field working at every vertex of the open patch. -/
theorem power_iff (α β : ℝ) :
    ((∃ S : Field, Model S ∧ ∃ o ∈ patch, Budget S o (fun u => u^α) (fun u => u^β)) ↔
      1 ≤ α ∧ 3 ≤ β) ∧
    ((∃ S : Field, Model S ∧ ∀ o ∈ patch, Budget S o (fun u => u^α) (fun u => u^β)) ↔
      1 ≤ α ∧ 3 ≤ β) := by
  have he (hx : 1 ≤ α ∧ 3 ≤ β) :
      ∃ S : Field, Model S ∧ ∀ o ∈ patch, Budget S o (fun u => u^α) (fun u => u^β) := by
    obtain ⟨K⟩ := mollifier_exists
    refine ⟨_,model K,fun _ ho => (model K).budget (linear K) ho ?_⟩
    refine ⟨1,1,one_pos,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
    have h₁ := Real.rpow_le_rpow_of_exponent_le hu hx.1
    have h₃ := Real.rpow_le_rpow_of_exponent_le hu hx.2
    norm_num at h₁ h₃ ⊢
    exact ⟨h₁,h₃⟩
  refine ⟨⟨?_,?_⟩,⟨?_,he⟩⟩
  · rintro ⟨S,h,_,ho,hx⟩
    exact hx.powers h ho
  · intro hx
    obtain ⟨S,h,hs⟩ := he hx
    exact ⟨S,h,0,patch_zero,hs 0 patch_zero⟩
  rintro ⟨S,h,hs⟩
  exact (hs 0 patch_zero).powers h patch_zero

def ExactCost (S : Field) (o : Event) :=
  FrequentPeaks (coords S o) 0 2 ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ t, interiorMass (coords S o) 0 t ≤ C * |t|^3) ∧
    ∀ᶠ U in atTop, c*U ≤ volumeCost (coords S o) 0 U ∧ volumeCost (coords S o) 0 U ≤ 2*C*U

theorem Model.exact_cost (h : Model S) (hl : LinearBound S) (ho : o ∈ patch) : ExactCost S o := by
  obtain ⟨c,hc,h₀⟩ := (h.cost ho).1
  obtain ⟨M,hm,h₁,h₂⟩ := (hl.ceiling h ho).upper (h.regular.c1 o)
  refine ⟨h.frequency hl ho,c,M,hc,hm,h₁,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (0:ℝ)] with U hu hu'
  exact ⟨hu,h₂ U hu'⟩

/-- A common field attains each threshold simultaneously. -/
theorem sharp_open :
    IsOpen patch ∧ (0 : Event) ∈ patch ∧ ∃ S : Field, Model S ∧ LinearBound S ∧ CubicTotal S ∧
      (∀ t : ℝ, ∀ x y, HasCompactSupport (fun z : Space => S (t,z) x y)) ∧
      ∀ o ∈ patch, ExactCost S o := by
  obtain ⟨h₀,h₁,S,h,hl,hc,ht,_⟩ := realization
  exact ⟨h₀,h₁,S,h,hl,hc,ht,fun _ ho => h.exact_cost hl ho⟩

#print axioms power_iff
#print axioms Model.exact_cost
#print axioms sharp_open

end Gravity.Flash.Pulse
