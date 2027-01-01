import Gpt.GrailQGradedPencil

/-! A compact time derivative of a Hessian-type stress.
This controls the first moment obstruction for one velocity, even
with every real-power budget and with a fixed-width support condition. -/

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

def flicker (m n : ℕ) (p : Pt) :=
  iteratedDeriv m bulb (p 0) * iteratedDeriv n bulb (p 1) * bulb (p 2) * bulb (p 3)

def sample : Tensor := fun p i j =>
  if i.val+j.val ≤ 2 ∧ i.val ≤ 1 ∧ j.val ≤ 1 then
    flicker (1+i.val+j.val) (2-(i.val+j.val)) p else 0

lemma flicker_smooth (m n : ℕ) : ContDiff ℝ ∞ (flicker m n) := by
  have hc (i : Fin 4) : ContDiff ℝ ∞ (fun p : Pt => p i) := by fun_prop
  exact ((((lamp.all m).smooth.comp (hc 0)).mul
    ((lamp.all n).smooth.comp (hc 1))).mul (lamp.smooth.comp (hc 2))).mul
      (lamp.smooth.comp (hc 3))

theorem sample_smooth : Smooth sample := by
  intro i j
  unfold sample
  split
  · exact flicker_smooth _ _
  exact contDiff_const

theorem sample_symm : Symmetric sample := by
  intro p i j
  unfold sample
  split_ifs with h h' h'
  · congr 1 <;> omega
  · omega
  · omega
  rfl

lemma flicker_t (p : Pt) (m n : ℕ) :
    deriv (fun s => flicker m n (Function.update p 0 s)) (p 0) =
      flicker (m+1) n p := by
  simp [flicker,iteratedDeriv_succ]

lemma flicker_x (p : Pt) (m n : ℕ) :
    deriv (fun s => flicker m n (Function.update p 1 s)) (p 1) =
      flicker m (n+1) p := by
  simp [flicker,iteratedDeriv_succ]

theorem sample_conserved : Conserved sample := by
  intro p j
  have h₂ : partialAt sample p 2 2 j = 0 := by
    simp [partialAt,sample]
  have h₃ : partialAt sample p 3 3 j = 0 := by
    simp [partialAt,sample]
  rw [Fin.sum_univ_three]
  change -partialAt sample p 0 0 j +
    (partialAt sample p 1 1 j+partialAt sample p 2 2 j+partialAt sample p 3 3 j) = 0
  rw [h₂,h₃]
  fin_cases j <;> norm_num [partialAt,sample,flicker_t,flicker_x]

lemma sample_site (hp : sample p ≠ 0) : ∀ i, p i ∈ Icc (1:ℝ) 2 := by
  have hh : ∃ m n, flicker m n p ≠ 0 := by
    by_contra! h
    exact hp (by ext; simp [sample,h])
  obtain ⟨m,n,hh⟩ := hh
  intro i
  fin_cases i
  · exact (lamp.all m).site (p 0) (fun h => hh (by simp [flicker,h]))
  · exact (lamp.all n).site (p 1) (fun h => hh (by simp [flicker,h]))
  · exact lamp.site (p 2) (fun h => hh (by simp [flicker,h]))
  exact lamp.site (p 3) (fun h => hh (by simp [flicker,h]))

theorem sample_width : Width sample 4 := by
  refine ⟨by norm_num,fun p hp => ?_⟩
  have ht := sample_site hp 0
  have hx : a2 (spatialPart p) ≤ 12 := by
    have hh (i : Fin 3) : (spatialPart p i)^2 ≤ 4 := by
      obtain ⟨hl,hu⟩ := sample_site hp i.succ
      unfold spatialPart
      nlinarith
    rw [a2,Fin.sum_univ_three]
    linarith [hh 0,hh 1,hh 2]
  rw [abs_of_pos (by linarith [ht.1] : 0 < p 0)]
  have he := norm3_sq (spatialPart p)
  exact abs_le.mpr ⟨by linarith [norm3_nonneg (spatialPart p),ht.2],by nlinarith [ht.1]⟩

lemma sample_window (hR : 2 < R) (A : ℝ) : window sample A R = 0 := by
  suffices hh : bill sample A R = 0 by simp [window,hh]
  ext t
  by_cases ht : t ∈ zone A R
  · rw [bill,indicator_of_mem ht,totalMass]
    have hn (z : Vel) : sample (flat (t,z)) = 0 := by
      by_contra hx
      have hh : t ∈ Icc (1:ℝ) 2 := sample_site hx 0
      have hl := ht.1
      rw [abs_of_pos (zero_lt_one.trans_le hh.1)] at hl
      linarith [hh.2]
    have hz : spatial sample 0 t = 0 := by
      ext z
      rw [spatial,zero_add]
      change (∑ i, ∑ j, |sample (flat (t,z)) i j|) = 0
      simp [hn]
    simp [hz]
  simp [bill,ht]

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

lemma sample_price (σ : ℝ) :
    Bound sample σ ∧ Tiny sample σ ∧ Long sample σ ∧ Free sample σ := by
  have hb : Bound sample σ := by
    intro A _
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_gt_atTop (2:ℝ)] with R hR
    rw [sample_window hR,mul_zero]
    exact zero_le_one
  have ht : Tiny sample σ := by
    intro A _ ε hε
    exact ((eventually_gt_atTop (2:ℝ)).mono fun R hR => by
      rw [sample_window hR,mul_zero]; exact hε).frequently
  have hf := ht.free (C1.smooth sample_smooth) sample_width.outer zero_le_one
  exact ⟨hb,ht,hf.long,hf⟩

lemma lamp_jet {H : ℝ → ℝ} (hh : Lamp H) (hd : ∀ x, deriv H x = 0) : ∀ x, H x = 0 :=
  fun x => (is_const_of_deriv_eq_zero (hh.smooth.differentiable (by simp)) hd x 0).trans
    (hh.zero (by norm_num))

lemma bulb_second : ∃ x, deriv (deriv bulb) x ≠ 0 := by
  by_contra! h
  have hh := lamp_jet lamp (lamp_jet lamp.next h)
  exact Band.bulb_pos.ne' (by simp [hh])

lemma bulb_int : (∫ t, deriv bulb t) = 0 := by
  exact D.zero volume (lamp.smooth.of_le (by simp)) lamp.compact 1

lemma first_int : (∫ t, t*deriv bulb t) = -(∫ t, bulb t) := by
  let f := fun t => t * bulb t
  have hf : ContDiff ℝ 1 f := contDiff_id.mul (lamp.smooth.of_le (by simp))
  have hk : HasCompactSupport f := lamp.compact.mul_left
  have hh (t : ℝ) : D 1 f t = bulb t + t*deriv bulb t := by
    change deriv f t = _
    refine ((hasDerivAt_id' t).mul (lamp.diff t)).deriv.trans ?_
    ring
  have he := D.zero volume hf hk 1
  simp_rw [hh] at he
  have hi : Integrable (fun x : ℝ => x * deriv bulb x) :=
    (continuous_id'.mul lamp.next.cont).integrable_of_hasCompactSupport lamp.next.compact.mul_left
  rw [integral_add (lamp.cont.integrable_of_hasCompactSupport lamp.compact) hi] at he
  linarith

def sectionAt (b : Vel) := deriv (deriv bulb) (b 0) * bulb (b 1) * bulb (b 2)

lemma sample_line (b : Vel) (t : ℝ) : line sample 0 b t = deriv bulb t * sectionAt b := by
  simp [line,shear,reading,Fin.sum_univ_succ,sample,flicker,sectionAt,flat,
    iteratedDeriv_succ,mul_assoc]
  exact Or.inl rfl

theorem sample_moments (b : Vel) :
    amount sample 0 b = 0 ∧ M sample 1 0 b = -(∫ t, bulb t)*sectionAt b := by
  constructor
  · simp only [amount,sample_line,integral_mul_const,bulb_int,zero_mul]
  simp only [M,pow_one,sample_line,←mul_assoc,integral_mul_const,first_int]

theorem probe :
    Width sample 4 ∧ Smooth sample ∧ Symmetric sample ∧ Conserved sample ∧
    (∀ σ : ℝ, Bound sample σ ∧ Tiny sample σ ∧ Long sample σ ∧ Free sample σ) ∧
    0 ∈ Stable sample ∧ (∀ b, amount sample 0 b = 0) ∧
    ∃ b, M sample 1 0 b ≠ 0 := by
  refine ⟨sample_width,sample_smooth,sample_symm,sample_conserved,sample_price,
    sample_width.stable (by norm_num [a2]),fun b => (sample_moments b).1,?_⟩
  obtain ⟨x,hx⟩ := bulb_second
  obtain ⟨t,_,ht⟩ := slope_peak
  have hh : bulb (t+1) = 1 := by simp [bulb,ht]
  refine ⟨![x,t+1,t+1],?_⟩
  rw [(sample_moments _).2]
  apply mul_ne_zero (neg_ne_zero.mpr Band.bulb_pos.ne')
  simpa [sectionAt,hh] using hx

end Gravity.QEI.Graded
