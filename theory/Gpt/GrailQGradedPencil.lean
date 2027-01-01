import Gpt.GrailQGradedTables

/-! A single tested velocity and the stricter uniqueness statement
under past clearance. Here one speed means one parallel pencil,
with all spatial intercepts in that pencil. -/

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

lemma positive_pencil (h : C1 S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Tiny S 0)
    (hv : v ∈ Stable S) (ha : nonnegative S v) (a : Vel) : amount S v a = 0 := by
  have hw : Forward.Slow S 0 := ((tiny_nat (d:=0)).mp (by simpa using hw)).slow
  obtain ⟨B,A,hB,hA,hh⟩ := shell_times hv ho hp hl (span_le rest_lt)
  obtain ⟨M,hm,hb⟩ := slope_cap
  have hn (b : Vel) : 0 ≤ rayMoment S 0 v b := by
    rw [← read_power h hv 0 b]
    simpa [amount] using ha b
  let f (z : Vel) := shield 0 z * rayMoment S 0 v (a+z)
  have hc' : Continuous f :=
    (shield_smooth 0).continuous.mul ((rayMoment_smooth h hv 0).continuous.comp
      (continuous_const.add continuous_id))
  have hi := hc'.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport f from (shield_compact rest_lt).mul_right)
  have hf : 0 ≤ f := fun z => mul_nonneg (shield_nonneg _ _) (hn _)
  have hz : (∫ z, f z) = 0 := by
    apply le_antisymm _ (integral_nonneg hf)
    apply hw.close (T := max 1 (norm3 a + span 0)) (C := 144*M*(A+3)) hA
    intro R hr
    rw [pow_zero,one_mul]
    obtain ⟨hr',ha'⟩ := max_le_iff.mp hr
    have hr₀ := zero_lt_one.trans_le hr'
    have hbr := le_mul_of_one_le_left hr₀.le hB
    refine (localize h hv hn a (ha'.trans hbr)).trans ?_
    rw [← loss_identity h hc hv (hr₀.trans_le hbr)]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (hr₀.trans_le hbr).le _)).trans
      (loss_bound h ho hp hv hm hb hA hr' hbr (fun z =>
        hh R 0 z hr' (by simpa using hr₀.le)))
  have he := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hf hi).mp hz)
    hc' continuous_const
  have hj : f 0 = 0 := congrFun he 0
  have hz' : rayMoment S 0 v a = 0 := by
    simpa only [f,shield_core (z := 0) (by simp) 0,one_mul,add_zero] using hj
  rw [←read_power h hv 0 a] at hz'
  simpa only [amount,one_mul,pow_zero] using hz'



def Pencil (P : Tensor → Prop) : Prop :=
  ∀ (T : Tensor) (c L : ℝ), Outer T c L → 0 ≤ c → 0 ≤ L →
    C1 T → Symmetric T → Conserved T → P T →
      ∀ u ∈ Stable T, nonnegative T u → ∀ b, amount T u b = 0

def BandPencil (P : Tensor → Prop) : Prop :=
  ∀ (T : Tensor) (L : ℝ), Width T L → C1 T → Symmetric T → Conserved T → P T →
      ∀ u ∈ Stable T, nonnegative T u → ∀ b, amount T u b = 0

lemma pencil_patch {P : Tensor → Prop} (ht : Pencil P) : Expanding P 0 := by
  intro T c L ho hp hl h hs hc hw u hu b k hk
  obtain rfl : k=0 := by omega
  simpa only [amount,M,pow_zero,one_mul] using
    ht T c L ho hp hl h hs hc hw u hu.1 (interior_subset hu.2) b

lemma band_pencil_patch {P : Tensor → Prop} (ht : BandPencil P) : Initial P 0 := by
  intro T L ho h hs hc hw u hu b k hk
  obtain rfl : k=0 := by omega
  simpa only [amount,M,pow_zero,one_mul] using
    ht T L ho h hs hc hw u hu.1 (interior_subset hu.2) b

theorem single_outside :
    0 ∈ Stable (front 1) ∧ (∀ b, 0 < amount (front 1) 0 b) ∧ 0 ∉ Patch (front 1) := by
  refine ⟨front_stable _,single one_pos le_rfl,fun hv => ?_⟩
  have hz := (Border.bounded_iff 0 0).mpr (by omega) _ _ _ (front_outer 1)
    (by norm_num) le_rfl (front_c1 _) (front_symm _) (front_conserved _) single_order
    0 hv 0 0 le_rfl
  exact (single one_pos le_rfl 0).ne' (by simpa only [amount,M,pow_zero,one_mul] using hz)

theorem pencil_bound_iff (σ : ℝ) : Pencil (fun T => Bound T σ) ↔ 0 < σ := by
  constructor
  · intro ht
    by_contra! hσ
    have hu : Bound (front 1) 0 := by
      simpa using (bound_nat.mpr single_order)
    exact (single one_pos le_rfl 0).ne'
      (ht _ _ _ (front_outer 1) (by norm_num) le_rfl (front_c1 _) (front_symm _)
        (front_conserved _) (hu.mono hσ) 0 (front_stable _)
        (fun b => (single one_pos le_rfl b).le) 0)
  intro hσ T c L ho hp hl h _ hc hw
  exact fun _ => positive_pencil h hc ho hp hl ((hw.long h ho hp).tiny h ho hp hσ)

theorem pencil_long_iff (σ : ℝ) : Pencil (fun T => Long T σ) ↔ 0 < σ := by
  constructor
  · intro ht
    apply (pencil_bound_iff _).mp
    intro T c L ho hp hl h hs hc hw
    exact ht T c L ho hp hl h hs hc (hw.long h ho hp)
  intro hσ T c L ho hp hl h _ hc hw
  exact fun _ => positive_pencil h hc ho hp hl (hw.tiny h ho hp hσ)

theorem pencil_tiny_iff (σ : ℝ) : Pencil (fun T => Tiny T σ) ↔ 0 ≤ σ := by
  constructor
  · intro ht
    exact ((expanding_tiny_iff _ _).mp (pencil_patch ht)).1
  intro hσ T c L ho hp hl h _ hc hw
  exact fun _ => positive_pencil h hc ho hp hl (hw.mono hσ)

theorem pencil_free_iff (σ : ℝ) : Pencil (fun T => Free T σ) ↔ 0 ≤ σ := by
  constructor
  · intro ht
    exact ((expanding_free_iff _ _).mp (pencil_patch ht)).1
  intro hσ T c L ho hp hl h _ hc hw
  exact fun _ => positive_pencil h hc ho hp hl ((hw.tiny h ho hp).mono hσ)

end Gravity.QEI.Graded

noncomputable section
namespace Gravity.QEI.Graded

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β γ σ κ y : ℝ} {I J : Fin 4}
open Gravity.QEI.Band (Lamp bulb lamp)
open Gravity.QEI.Band

theorem band_pencil_bound_iff (σ : ℝ) : BandPencil (fun T => Bound T σ) ↔ -1 < σ := by
  constructor
  · intro ht
    exact ((initial_bound_iff _ _).mp (band_pencil_patch ht)).1
  intro hσ T L hw h _ hc ho _ hv
  exact one_speed hw h hc
    ((ho.long h hw.outer zero_le_one).tiny h hw.outer zero_le_one hσ) hv.1

theorem band_pencil_long_iff (σ : ℝ) : BandPencil (fun T => Long T σ) ↔ -1 < σ := by
  constructor
  · intro ht
    exact ((initial_long_iff _ _).mp (band_pencil_patch ht)).1
  intro hσ T L hw h _ hc ho _ hv
  exact one_speed hw h hc (ho.tiny h hw.outer zero_le_one hσ) hv.1

theorem band_pencil_tiny_iff (σ : ℝ) : BandPencil (fun T => Tiny T σ) ↔ -1 ≤ σ := by
  constructor
  · intro ht
    exact ((initial_tiny_iff _ _).mp (band_pencil_patch ht)).1
  intro hσ T L hw h _ hc ho _ hv
  exact one_speed hw h hc (ho.mono hσ) hv.1

theorem band_pencil_free_iff (σ : ℝ) : BandPencil (fun T => Free T σ) ↔ -1 ≤ σ := by
  constructor
  · intro ht
    exact ((initial_free_iff _ _).mp (band_pencil_patch ht)).1
  intro hσ T L hw h _ hc ho _ hv
  exact one_speed hw h hc ((ho.tiny h hw.outer zero_le_one).mono hσ) hv.1

lemma Long.slow (hh : Long S σ) (hσ : 0 ≤ σ)
    (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) : Forward.Slow S 1 := by
  intro A hA ε hε T
  have he := hh.tiny h ho hp (show -1 < σ by linarith)
  obtain ⟨R,hR,ht⟩ := ((he A hA ε hε).and_eventually
    ((eventually_ge_atTop T).and (eventually_gt_atTop (0:ℝ)))).exists
  rw [Real.rpow_neg_one,inv_mul_lt_iff₀ ht.2] at hR
  exact ⟨R,ht.1,by simpa only [pow_one,mul_comm R ε] using hR⟩

theorem visibility (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hσ : 0 ≤ σ) (hh : Long S σ)
    (ha : Forward.Enough S (Patch S)) (hn : (Patch S).Nonempty) : S = 0 := by
  apply Forward.visibility h hs hc ho hp hl (m:=1)
    (Or.inl (hh.slow hσ h ho hp)) (patch_open _) inter_subset_left ha hn
  intro v hv b
  simpa only [M,amount,pow_zero,one_mul] using
    (expanding_long_iff σ 0).mpr ⟨hσ,Nat.zero_le _⟩ S c L ho hp hl h hs hc hh v hv b 0 le_rfl

theorem front_future (β : ℝ) : Forward.Future (front β) := by
  refine ⟨0,le_rfl,fun p hp => ?_⟩
  by_contra hn
  linarith [(front_annulus hn).1]

def Uniqueness (P : Tensor → Prop) : Prop :=
  ∀ (T : Tensor) (c L : ℝ), Outer T c L → 0 ≤ c → 0 ≤ L →
    C1 T → Symmetric T → Conserved T → P T →
      Forward.Future T → (Patch T).Nonempty → T = 0

theorem one_sided (σ : ℝ) {P : Tensor → Prop}
    (hu : ∀ (T : Tensor) (c L : ℝ), C1 T → Outer T c L → 0 ≤ c → Tiny T σ → Bound T σ → P T)
    (hl : ∀ (T : Tensor) (c L : ℝ), C1 T → Outer T c L → 0 ≤ c → P T → Long T σ) :
    Uniqueness P ↔ 0 ≤ σ := by
  constructor
  · intro h
    by_contra! hσ
    obtain ⟨β,hb,hβ,hw,hh,hp,_⟩ := opening hσ
    have hz := h _ _ _ (front_outer _) (by norm_num) le_rfl (front_c1 _)
      (front_symm _) (front_conserved _) (hu _ _ _ (front_c1 _) (front_outer β) (by norm_num) hh hw) (front_future β) ⟨0,hp⟩
    have he := single hb hβ.le 0
    simp [hz,amount,line,reading] at he
  intro hσ T c L ho hp hL h hs hc hh hf hn
  exact visibility h hs hc ho hp hL hσ (hl T _ _ h ho hp hh) (Forward.future_enough hf _) hn

theorem future_iff (σ : ℝ) :
    (Uniqueness (fun T => Long T σ) ↔ 0 ≤ σ) ∧
    (Uniqueness (fun T => Free T σ) ↔ 0 ≤ σ) ∧
    (Uniqueness (fun T => Bound T σ) ↔ 0 ≤ σ) ∧
    (Uniqueness (fun T => Tiny T σ) ↔ 0 ≤ σ) := by
  exact ⟨one_sided σ (fun _ _ _ h ho hp _ hw => hw.long h ho hp) (fun _ _ _ _ _ _ hw => hw),
    one_sided σ (fun _ _ _ h ho hp hw _ => hw.free h ho hp) (fun _ _ _ _ _ _ hw => hw.long),
    one_sided σ (fun _ _ _ _ _ _ _ hw => hw) (fun _ _ _ h ho hp hw => hw.long h ho hp),
    one_sided σ (fun _ _ _ _ _ _ hw _ => hw) (fun _ _ _ h ho hp hw => (hw.free h ho hp).long)⟩

end Gravity.QEI.Graded
