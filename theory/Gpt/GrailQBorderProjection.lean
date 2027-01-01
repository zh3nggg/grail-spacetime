import Gpt.GrailQBorderChart
import Gpt.GrailQBorderDifference

/-! Regularized angular projections. In an arbitrary finite family of
directions only one direction can be bad at a given point of the compact
space. This substitutes for an unjustified interchange of limits. -/

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def ContinuousOff (F : Vel → ℝ) : Prop := ∀ y ≠ 0, ContinuousAt F y

def Hom (F : Vel → ℝ) : Prop :=
  ∀ y ≠ 0, ∀ t : ℝ, t ≠ 0 → F (t • y) = F y

lemma a2_strict (hz : z ≠ 0) : 0 < a2 z := by
  by_contra! hh
  apply hz
  funext i
  change z i = 0
  nlinarith [coord_sq z i]

def pole (k : Fin 3) (w y : Vel) := a2 (w k • y - y k • w)
def ell (y : Vel) := log (a2 y)
def cover (k : Fin 3) (w : Vel) (ε : ℝ) (y : Vel) := log (max (pole k w y) (ε*a2 y))

@[fun_prop] lemma pole_cont (k : Fin 3) (w : Vel) : Continuous (pole k w) :=
  a2_cont.comp (show Continuous (fun y : Vel => w k • y - y k • w) by fun_prop)

lemma ell_cont : ContinuousOff ell := fun _ hz =>
  a2_cont.continuousAt.log (a2_strict hz).ne'

lemma cover_cont (k : Fin 3) (w : Vel) (he : 0 < x) : ContinuousOff (cover k w x) := by
  intro z hz
  exact ((pole_cont k w).max (continuous_const.mul a2_cont)).continuousAt.log
    (lt_max_of_lt_right (mul_pos he (a2_strict hz))).ne'

lemma pole_step (k : Fin 3) (w z : Vel) (t : ℝ) :
    pole k w (z+t • w) = pole k w z := by
  unfold pole
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  module

lemma pole_move (k : Fin 3) (w z : Vel) (t : ℝ) :
    pole k w (t • z) = t^2 * pole k w z := by
  rw [pole,pole,← a2_smul]
  simp only [Pi.smul_apply,smul_eq_mul]
  congr 1
  module

lemma cover_hom (k : Fin 3) (w : Vel) (he : 0 < x) :
    Hom (fun y => cover k w x y-ell y) := by
  intro y hy t ht
  have hh := sq_pos_of_ne_zero ht
  have hp : 0 < max (pole k w y) (x*a2 y) := lt_max_of_lt_right (mul_pos he (a2_strict hy))
  simp only [cover,ell]
  rw [pole_move,a2_smul,mul_left_comm x,← mul_max_of_nonneg _ _ hh.le,
    Real.log_mul hh.ne' hp.ne',Real.log_mul hh.ne' (a2_strict hy).ne']
  ring

lemma cover_lip (he : 0 < x) (hu : u ≠ 0) (hv : v ≠ 0)
    (hp : pole k w u = pole k w v) :
    |cover k w x u-cover k w x v| ≤ |ell u-ell v| := by
  have ha (z : Vel) (hz : z ≠ 0) :
      cover k w x z = max (log (pole k w z)) (log x + ell z) ∨ pole k w z = 0 := by
    rcases (a2_pos (w k • z-z k • w)).eq_or_lt with hh|hh
    · exact Or.inr hh.symm
    left
    unfold cover ell
    rw [←Real.log_mul he.ne' (a2_strict hz).ne']
    change 0 < pole k w z at hh
    rcases le_total (pole k w z) (x*a2 z) with hb|hb
    · rw [max_eq_right hb,max_eq_right (Real.log_le_log hh hb)]
    rw [max_eq_left hb,max_eq_left (Real.log_le_log (mul_pos he (a2_strict hz)) hb)]
  by_cases hn : pole k w v = 0
  · rw [cover,cover,hp,hn,max_eq_right (mul_pos he (a2_strict hu)).le,
      max_eq_right (mul_pos he (a2_strict hv)).le,Real.log_mul he.ne' (a2_strict hu).ne',
      Real.log_mul he.ne' (a2_strict hv).ne',add_sub_add_left_eq_sub]
    exact le_rfl
  rw [(ha u hu).resolve_right (hp ▸ hn),(ha v hv).resolve_right hn,hp]
  have hx := abs_max_sub_max_le_abs (log x+ell u) (log x+ell v) (log (pole k w v))
  simpa only [add_sub_add_left_eq_sub,max_comm] using hx

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma pole_separate (hw : w k ≠ 0) (hv : v k = w k) (hh : w ≠ v) (hz : z ≠ 0) :
    0 < pole k w z ∨ 0 < pole k v z := by
  by_contra! h
  have he : w k • z-z k • w = 0 := Classical.byContradiction fun ht =>
    (a2_strict ht).not_ge h.1
  have hf : v k • z-z k • v = 0 := Classical.byContradiction fun ht =>
    (a2_strict ht).not_ge h.2
  rw [hv] at hf
  have hk : z k ≠ 0 := by
    intro ht
    rw [ht,zero_smul,sub_zero] at he
    exact (smul_ne_zero hw hz) he
  exact hh (smul_right_injective Vel hk ((sub_eq_zero.mp he).symm.trans (sub_eq_zero.mp hf)))

lemma varied (w : Vel) (hw : w ≠ 0) {U : Vel → Prop} (hu : ∀ᶠ v in 𝓝 w, U v) (N : ℕ) :
    ∃ (k : Fin 3) (f : Fin N → Vel), (∀ i, U (f i)) ∧
      ∀ i j, i ≠ j → ∀ z ≠ 0, 0 < pole k (f i) z ∨ 0 < pole k (f j) z := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! hz
    exact hw (funext hz)
  obtain ⟨l,hl⟩ := exists_ne k
  let f := fun t : ℝ => w+t • ek l
  have hf : Continuous f := by unfold f;fun_prop
  have h₀ : f 0 = w := by simp [f]
  have hh := hf.tendsto 0
  rw [h₀] at hh
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin N, U (f (t*i.val)) := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun t : ℝ => t*i.val) (𝓝 0) (𝓝 0) :=
      by simpa using (show Continuous (fun t : ℝ => t*i.val) by fun_prop).tendsto 0
    exact ht.eventually (hh.eventually hu)
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have hfix (s : ℝ) : f s k = w k := by simp [f,ek,Ne.symm hl]
  refine ⟨k,fun i => f (t*i.val),hu,fun i j hij z hz =>
    pole_separate (by simpa only [hfix] using hk) (by simp only [hfix]) ?_ hz⟩
  intro he'
  have ha := congrFun he' l
  simp [f,ek] at ha
  exact hij (Fin.ext (ha.resolve_right ht.ne'))

lemma no_pack (W : C(X,ℝ) →L[ℝ] ℝ) (hα : 0 < α) (hB : 0 ≤ B)
    (hn : ‖W‖ * B / α < n) (E : Fin n → ℝ → C(X,ℝ))
    (h₁ : ∀ i, ∀ ε > 0, α ≤ W (E i ε))
    (h₂ : ∀ i, ∀ ε > 0, ∀ z, |E i ε z| ≤ B)
    (h₃ : ∀ z : X, ∀ i j, i ≠ j → ∀ᶠ p : ℝ × X in 𝓝 (0,z),
      0 < p.1 → E i p.1 p.2 = 0 ∨ E j p.1 p.2 = 0) : False := by
  have hh : ∀ᶠ ε : ℝ in 𝓝 0, ∀ z : X, ∀ i j, i ≠ j →
      0 < ε → E i ε z = 0 ∨ E j ε z = 0 := by
    apply tube (p := fun p : ℝ × X => ∀ i j, i ≠ j →
      0 < p.1 → E i p.1 p.2 = 0 ∨ E j p.1 p.2 = 0)
    intro z
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    exact (h₃ z i j hij).mono fun _ hh _ => hh
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  let G := ∑ i, E i ε
  have hg : ‖G‖ ≤ B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro z
    unfold G
    rw [sum_apply,Real.norm_eq_abs]
    by_cases ht : ∀ i, E i ε z = 0
    · simp [ht,hB]
    push Not at ht
    obtain ⟨i,hi⟩ := ht
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => (he z j i hj hε).resolve_right hi)]
    exact h₂ i ε hε z
  have hl : n * α ≤ W G := by
    unfold G
    rw [map_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i ε hε)
  rw [div_lt_iff₀ hα] at hn
  exact hn.not_ge (hl.trans ((le_abs_self _).trans ((W.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))))

end Gravity.QEI.Border
