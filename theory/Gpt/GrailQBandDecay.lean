import Gpt.GrailQBandMix
import Gpt.GrailQBandValues

/-! Uniform pointwise decay after compact time averaging. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma hop_dir (p : Pt) (s : ℝ) (i : Fin 4) :
    dir (hop p s) i = dir p i - s * pulse0 i := by
  by_cases hx : i = 0
  · subst i
    have hh : hop p s 1 = 0+p 1 := rfl
    simp [dir,pulse0,hh]
  by_cases hy : i = 1 <;> simp [dir,pulse0,hx,hy]
  ring

lemma hop_strand (m : ℕ) (p : Pt) (s : ℝ) : strand m (hop p s) =
    tail m 0 (-a2 (spatialPart p)) (p 0-s) := by
  simp [strand,tau,tail,bead,show ∀ x y : ℝ, -x+y=y-x by intros;ring]

def means (G : ℝ → ℝ) (m : ℕ) (p : Pt) := val G m 0 (-a2 (spatialPart p)) (p 0)

lemma mixed_formula (m : ℕ) (p : Pt) (i j : Fin 4) :
    mixed m p i j = 4*((dir p i*dir p j) * means bulb (m+2) p -
      (dir p i*pulse0 j+pulse0 i*dir p j)*means (weigh 1 bulb) (m+2) p +
      (pulse0 i*pulse0 j)*means (weigh 2 bulb) (m+2) p) +
      coeff2 i j * means bulb (m+1) p := by
  let e := -a2 (spatialPart p)
  have he : e ≤ 0 := neg_nonpos.mpr (a2_pos _)
  have hu := (val_int lamp (m+2) 0 he (p 0)).const_mul (dir p i*dir p j)
  have hv := (val_int (lamp.weighted 1) (m+2) 0 he (p 0)).const_mul
    (dir p i*pulse0 j+pulse0 i*dir p j)
  have hw := (val_int (lamp.weighted 2) (m+2) 0 he (p 0)).const_mul (pulse0 i*pulse0 j)
  have hx := (val_int lamp (m+1) 0 he (p 0)).const_mul (coeff2 i j)
  have hh := integral_add ((plus_int (hu.sub' hv) hw).const_mul 4) hx
  rw [integral_const_mul,integral_add (hu.sub' hv) hw,integral_sub hu hv,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [layer,core,hop_dir,hop_strand,weigh,e]
  ring

lemma dir_bound (ht : 4 ≤ |p 0|) (hn : mixed m p ≠ 0) (i : Fin 4) :
    |dir p i| ≤ 2*|p 0| := by
  have hh := (abs_le.mp ((mixed_width m).band p hn)).2
  have he : |p 1| ≤ norm3 (spatialPart p) := by
    apply le_of_sq_le_sq _ (norm3_nonneg _)
    rw [sq_abs,norm3_sq]
    exact coord_sq (spatialPart p) 0
  unfold dir
  split_ifs
  · linarith
  · rw [abs_neg]
    linarith
  rw [abs_zero]
  linarith

lemma pulse_bound (i : Fin 4) : |pulse0 i| ≤ 1 := by
  unfold pulse0
  split <;> norm_num

lemma coeff_bound (i j : Fin 4) : |coeff2 i j| ≤ 2 := by
  unfold coeff2
  split_ifs <;> norm_num

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma pair_bound {α β y : ℝ} (hα : |α| ≤ 2*t) (hβ : |β| ≤ 2*t) (ht : 0 ≤ t)
    (hy : t^(m+2+1)*|y| ≤ B) :
    t^(m+1)*|(α*β)*y| ≤ 4*B := by
  rw [abs_mul,abs_mul]
  calc
    _ ≤ t^(m+1)*((2*t*(2*t))*|y|) := by gcongr
    _ = 4*(t^(m+2+1)*|y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by norm_num)

lemma mixed_rate (m : ℕ) :
    ∃ B, 0 < B ∧ ∀ p : Pt, 4 ≤ |p 0| → ∀ i j, |p 0|^(m+1)*|mixed m p i j| ≤ B := by
  obtain ⟨A,hA,h₁⟩ := plain_bound lamp (m+2)
  obtain ⟨B,hB,h₂⟩ := plain_bound (lamp.weighted 1) (m+2)
  obtain ⟨C,hC,h₃⟩ := plain_bound (lamp.weighted 2) (m+2)
  obtain ⟨D,hD,h₄⟩ := plain_bound lamp (m+1)
  refine ⟨4*((4*A+(4*B+4*B))+4*C)+2*D,by positivity,fun p ht i j => ?_⟩
  by_cases hn : mixed m p = 0
  · simp only [hn,Pi.zero_apply,abs_zero,mul_zero]
    positivity
  let T := |p 0|
  have ht' : 0 ≤ T := abs_nonneg _
  have hp (k) : |pulse0 k| ≤ 2*T := (pulse_bound k).trans (by unfold T;linarith)
  have he (k) : |dir p k| ≤ 2*T := dir_bound ht hn k
  have ha := pair_bound (he i) (he j) ht' (h₁ p ht)
  have hb₁ := pair_bound (he i) (hp j) ht' (h₂ p ht)
  have hb₂ := pair_bound (hp i) (he j) ht' (h₂ p ht)
  have hc := pair_bound (hp i) (hp j) ht' (h₃ p ht)
  have hd : T^(m+1)*|coeff2 i j * means bulb (m+1) p| ≤ 2*D := by
    rw [abs_mul,mul_left_comm]
    have hh : T^(m+1)*|means bulb (m+1) p| ≤ D :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by unfold T;linarith : 1 ≤ T)
        (Nat.le_succ (m+1))) (abs_nonneg _)).trans (h₄ p ht)
    exact mul_le_mul (coeff_bound i j) hh (by positivity) (by norm_num)
  rw [mixed_formula,add_mul (dir p i*pulse0 j)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),mul_left_comm _ (4:ℝ)]
  apply add_le_add _ hd
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add _ hc
  refine (mul_le_mul_of_nonneg_left (abs_sub ..) (by positivity)).trans ?_
  rw [mul_add]
  apply add_le_add ha
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add hb₁ hb₂

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

/-- A uniform pointwise bound on every inertial slice, in the chosen coordinates. -/
def Rapid (S : Tensor) (m : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, ∀ x : Vel, ∀ i j,
    (max |t| 1)^(m+1) * |S (flat (t,x)) i j| ≤ K

theorem mixed_rapid (m : ℕ) : Rapid (mixed m) m := by
  obtain ⟨C,hC,hc⟩ := mixed_rate m
  let K := (Icc (-4:ℝ) 4).prod (closedBall (0:Vel) 8)
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let f := fun (i j : Fin 4) (z : Chart) =>
    (max |z.1| 1)^(m+1) * |mixed m (flat z) i j|
  have hf (i j) : Continuous (f i j) :=
    (((continuous_fst.abs).max continuous_const).pow _).mul
      (((mixed_smooth m i j).continuous.comp flat_cont).abs)
  choose D hD using fun i j => hk.exists_bound_of_continuousOn (hf i j).continuousOn
  let R := ∑ i, ∑ j, |D i j|
  have hr : 0 ≤ R := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨C+R,by positivity,fun t x i j => ?_⟩
  rcases le_total 4 |t| with ht|ht
  · rw [max_eq_left (by linarith : 1 ≤ |t|)]
    exact (hc (flat (t,x)) ht i j).trans (le_add_of_nonneg_right hr)
  by_cases hn : mixed m (flat (t,x)) = 0
  · simp only [hn,Pi.zero_apply,abs_zero,mul_zero]
    positivity
  have hz : (t,x) ∈ K := by
    refine ⟨abs_le.mp ht,?_⟩
    rw [mem_closedBall,dist_zero_right]
    have hn' : norm3 x ≤ 1*|t|+4 := (mixed_width m).outer _ hn
    exact (norm3_sup _).trans (by linarith)
  have hh := hD i j (t,x) hz
  rw [Real.norm_eq_abs] at hh
  refine ((le_abs_self _).trans hh).trans (le_trans ?_ (le_add_of_nonneg_left hC.le))
  refine (le_abs_self _).trans ?_
  exact (Finset.single_le_sum (f := fun b => |D i b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, |D a b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end Gravity.QEI.Band
