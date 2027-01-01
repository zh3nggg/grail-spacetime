import Gpt.GravityAuditPlaneRegular

/-!
The complete Brinkmann curvature tensor. In these coordinates the
covariant components follow from R_{i u j u} = D_{ij} by the two
antisymmetries. All coordinate differentiations are genuine for C² D.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n}

theorem symmetric_rate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (t : ℝ) :
    (deriv D t).IsSymm := by
  ext i j
  change deriv D t j i = deriv D t i j
  have he : (fun s => D s j i) = (fun s => D s i j) :=
    funext fun s => congrFun (congrFun (hs s).eq i) j
  have hu := entry_deriv (hd t).hasDerivAt j i
  rw [he] at hu
  exact hu.unique (entry_deriv (hd t).hasDerivAt i j)

theorem dcoord_force_u (hd : Differentiable ℝ D) (p : Point n) (i : Fin n) :
    dcoord u (fun z => (D (z u) *ᵥ trans z) i) p = (deriv D (p u) *ᵥ trans p) i := by
  have hh := product_deriv (hd (p u)).hasDerivAt (hasDerivAt_const (p u) (trans p))
  simpa [dcoord,trans_update_u] using (hasDerivAt_pi.mp hh i).deriv

theorem dcoord_force_w (D : ℝ → Mat n) (p : Point n) (i j : Fin n) :
    dcoord (w j) (fun z => (D (z u) *ᵥ trans z) i) p = D (p u) i j := by
  simpa [dcoord] using (hasDerivAt_pi.mp (trans_product_deriv p j (D (p u))) i).deriv

theorem dcoord_rate_w (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i : Fin n) :
    dcoord (w i) (fun z => -profile (deriv D) z / 2) p =
      (deriv D (p u) *ᵥ trans p) i := by
  have he : trans p ⬝ᵥ (deriv D (p u)).col i = (deriv D (p u) *ᵥ trans p) i := by
    change ((trans p) ᵥ* deriv D (p u)) i = _
    rw [← Matrix.mulVec_transpose,(symmetric_rate hd hs _).eq]
  simp only [dcoord,profile,neg_neg,Function.update_of_ne (show (u:Axis n) ≠ w i by simp)]
  rw [((trans_quad_deriv p i (deriv D (p u))).div_const 2).deriv,he]
  ring

theorem dcoord_force_v (D : ℝ → Mat n) (p : Point n) (i : Fin n) :
    dcoord v (fun z => (D (z u) *ᵥ trans z) i) p = 0 := by
  simp [dcoord,trans_update_v]

theorem dcoord_rate_v (D : ℝ → Mat n) (p : Point n) :
    dcoord v (fun z => -profile (deriv D) z / 2) p = 0 := by
  simp [dcoord,profile,trans_update_v]

theorem dcoord_zero (i : Axis n) (p : Point n) :
    dcoord i (fun _ => 0) p = 0 := by simp [dcoord]

theorem product_cancel (D : ℝ → Mat n) (p : Point n) (i j b d l : Axis n) :
    coefficients D p i b l * coefficients D p l d j -
    coefficients D p i d l * coefficients D p l b j = 0 := by
  cases l with
  | u => have hh (a c : Axis n) : coefficients D p u a c = 0 := by
           cases a <;> cases c <;> rfl
         simp [hh]
  | v => have hh (a c : Axis n) : coefficients D p a c v = 0 := by
           cases a <;> cases c <;> rfl
         simp [hh]
  | w l =>
    have h₁ (z : Axis n) (hz : z ≠ u) : coefficients D p i z (w l) = 0 := by
      cases z <;> cases i <;> first | rfl | contradiction
    have h₂ (z : Axis n) (hz : z ≠ u) : coefficients D p (w l) z j = 0 := by
      cases z <;> cases j <;> first | rfl | contradiction
    by_cases h : b = u
    · by_cases h' : d = u
      · simp [h,h']
      · simp [h₁ d h',h₂ d h']
    · simp [h₁ b h,h₂ b h]

def mixedPattern (M : Mat n) : Axis n → Axis n → Axis n → Axis n → ℝ
  | w i,u,w j,u | v,w i,w j,u => M i j
  | w i,u,u,w j | v,w i,u,w j => -M i j
  | _,_,_,_ => 0

set_option maxHeartbeats 800000 in
theorem riemann_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (i j b d : Axis n) :
    riemann (g D) (inverse D) p i j b d = mixedPattern (D (p u)) i j b d := by
  simp only [riemann,gamma_profile hd hs,product_cancel,sumN,
    Finset.sum_const_zero,add_zero]
  cases i <;> cases j <;> cases b <;> cases d <;>
    simp [coefficients,mixedPattern,dcoord_zero,dcoord_force_u hd,dcoord_force_w,
      dcoord_force_v,dcoord_rate_v,dcoord_rate_w hd hs]
  rename_i a b
  exact sub_eq_zero.mpr (congrFun (congrFun (hs _).eq a) b)

def covPattern (M : Mat n) : Axis n → Axis n → Axis n → Axis n → ℝ
  | w i,u,w j,u | u,w i,u,w j => M i j
  | w i,u,u,w j | u,w i,w j,u => -M i j
  | _,_,_,_ => 0

set_option maxHeartbeats 800000 in
theorem cov_riemann_profile (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (a j b d : Axis n) :
    covRiemann (g D) (inverse D) p a j b d = covPattern (D (p u)) a j b d := by
  cases a <;> cases j <;> cases b <;> cases d <;>
    simp [covRiemann,sumN,g,riemann_profile hd hs,mixedPattern,covPattern,ite_mul]

end Gravity.Plane
