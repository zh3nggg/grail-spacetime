import Gpt.GrailQEnvelope

/-! The reference tensor is zero for the first completion and constant
for the traceless completion. Each deviation is uniformly O((1+|u|)⁻¹). -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}

def background (d : ℝ) : Axis → Axis → ℝ :=
  ![![0,d,0,0],![d,0,0,0],![0,0,d,0],![0,0,0,d]]

def Rate (S : Tensor) (d A : ℝ) : Prop :=
  ∀ p : Space, ∀ i j : Axis, (1+|p 0|)*|S p i j-background d i j| ≤ A

def Decays (S : Tensor) (d : ℝ) : Prop :=
  ∃ A > 0, Rate S d A

def Small (S : Tensor) (A : ℝ) : Prop :=
  ∀ p : Space, ∀ i j : Axis, |S p i j| ≤ A

def Bounded (S : Tensor) : Prop :=
  ∃ A > 0, ∀ p : Space, ∀ i j : Axis, |S p i j| ≤ A

lemma Rate.small {S : Tensor} {A : ℝ} (h : Rate S C A) : Small S (A+|C|) := by
  have he (i j : Axis) : |background C i j| ≤ |C| := by
    fin_cases i <;> fin_cases j <;> simp [background]
  intro p i j
  have hh := abs_add_le (S p i j-background C i j) (background C i j)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add
    ((le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans (h p i j)) (he i j))

lemma Decays.bounded {S : Tensor} (h : Decays S C) : Bounded S := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A+|C|,by positivity,h.small⟩

lemma Small.mono {S : Tensor} {A B : ℝ} (h : Small S A) (he : A ≤ B) :
    Small S B := fun p i j => (h p i j).trans he

lemma plate_decay {U V J : Space → ℝ} (hc : 0 < C) (hξ : |ξ| ≤ 1) (d : ℝ)
    (hu : ∀ p, (1+|p 0|)*|U p| ≤ C)
    (hv : ∀ p, (1+|p 0|)*|V p| ≤ C)
    (hj : ∀ p, (1+|p 0|)*|J p| ≤ C) :
    Rate (plate U V J d ξ) (ξ*d) C := by
  have he (p : Space) : (1+|p 0|)*|ξ*(d-J p)-ξ*d| ≤ C := by
    rw [mul_sub,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hξ)
      (by positivity)).trans (hj p)
  intro p i j
  fin_cases i <;> fin_cases j <;> simp [plate,background,hc.le,hu,hv,hj,he]

theorem Input.rate (h : Input T F q C) (hl : Width F q L) (hx : |ξ| ≤ 1) :
    Rate (shell F (roof C) q L (3*C) ξ) (ξ*(3*C)) (11*C) := by
  have hp := h.budget
  refine plate_decay (C := 11*C) (by positivity) hx _ (h.face_decay hl) ?_ ?_
  · intro p
    have hh := mul_le_mul_of_nonneg_left (side_abs hl p) (by positivity : 0 ≤ 1+|p 0|)
    linarith only [hh,h.bound (p 0),hp]
  intro p
  have hh := pressure_range hl p
  rw [abs_of_pos ((h.pos _).trans_le hh.1)]
  linarith only [mul_le_mul_of_nonneg_left hh.2 (by positivity : 0 ≤ 1+|p 0|),
    h.bound (p 0),hp]

theorem Input.decays (h : Input T F q C) (hl : Width F q L) (hx : |ξ| ≤ 1) :
    Decays (shell F (roof C) q L (3*C) ξ) (ξ*(3*C)) :=
  ⟨11*C,mul_pos (by norm_num) h.budget,h.rate hl hx⟩

def Transverse (S : Tensor) (F : Profile) : Prop :=
  ∀ u v v' x y : ℝ, |S ![u,v,x,y] 0 0 - S ![u,v',x,y] 0 0| ≤ |F u v-F u v'|

lemma shell_transverse (F : Profile) (B q L : ℝ → ℝ) (C ξ : ℝ) :
    Transverse (shell F B q L C ξ) F := by
  intro u v v' x y
  simp only [shell_uu]
  change |(B u + (F u v-B u)*high (x/L u)) - (B u + (F u v'-B u)*high (x/L u))| ≤ _
  rw [add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (high_abs _)

#print axioms Decays.bounded
#print axioms Input.decays
#print axioms shell_transverse

end Tube
end Gravity.QEI
