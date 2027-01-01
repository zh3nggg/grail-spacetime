import Grail.Order.Jacobi

/-!
# The Brinkmann metric, time orientation and absolutely continuous reachability
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel
open scoped Matrix.Norms.Operator ContDiff

inductive Axis (n : ℕ) where
  | u | v | w (i : Fin n)
  deriving DecidableEq, Fintype
open Axis

abbrev Point (n : ℕ) := Axis n → ℝ
abbrev MetricField (n : ℕ) := Point n → Axis n → Axis n → ℝ
variable {n : ℕ} {D : ℝ → Mat n}

def co (a b : ℝ) (x : Fin n → ℝ) : Point n
  | u => a
  | v => b
  | w i => x i

def trans (p : Point n) : Fin n → ℝ := fun i => p (w i)

theorem trans_co (a b : ℝ) (x : Fin n → ℝ) : trans (co a b x) = x := rfl

def axis (n : ℕ) (s : ℝ) : Point n := co s 0 0
def sumN (f : Axis n → ℝ) := f u + f v + ∑ i, f (w i)

theorem sumN_eq_sum (f : Axis n → ℝ) : sumN f = ∑ i, f i := by
  have he : (Finset.univ : Finset (Axis n)) =
      insert u (insert v (Finset.univ.image w)) := by
    ext x
    cases x <;> simp
  rw [he,Finset.sum_insert (by simp),Finset.sum_insert (by simp),
    Finset.sum_image (by intro i _ j _ h; exact Axis.w.inj h)]
  exact add_assoc _ _ _

def profile (D : ℝ → Mat n) (p : Point n) := -(trans p ⬝ᵥ (D (p u) *ᵥ trans p))

def g (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → ℝ
  | u,u => profile D p
  | u,v | v,u => -1
  | w i,w j => if i = j then 1 else 0
  | _,_ => 0

def inverse (D : ℝ → Mat n) (p : Point n) : Axis n → Axis n → ℝ
  | v,v => -profile D p
  | u,v | v,u => -1
  | w i,w j => if i = j then 1 else 0
  | _,_ => 0

def pair (G : MetricField n) (p a b : Point n) :=
  sumN fun i => sumN fun j => G p i j * a i * b j

def frame (D : ℝ → Mat n) (p : Point n) : Point n ≃ₗ[ℝ] Point n where
  toFun z := co (z u + z v) ((z u - z v + profile D p * (z u + z v)) / 2) (trans z)
  invFun z := co (z v + (1 - profile D p) * z u / 2)
    ((1 + profile D p) * z u / 2 - z v) (trans z)
  left_inv z := by funext i; cases i <;> simp [co,trans] <;> ring
  right_inv z := by funext i; cases i <;> simp [co,trans] <;> ring
  map_add' a b := by funext i; cases i <;> simp [co,trans] <;> ring
  map_smul' c z := by funext i; cases i <;> simp [co,trans] <;> ring

theorem pair_formula (D : ℝ → Mat n) (p a b : Point n) :
    pair (g D) p a b = profile D p * a u * b u - a u * b v - a v * b u +
      trans a ⬝ᵥ trans b := by
  simp [pair,sumN,g,trans,dotProduct,ite_mul]
  ring

theorem signature (D : ℝ → Mat n) (p a b : Point n) :
    pair (g D) p (frame D p a) (frame D p b) =
      -(a u * b u) + a v * b v + trans a ⬝ᵥ trans b := by
  rw [pair_formula]
  simp [frame,co,trans_co]
  ring

theorem symmetric (D : ℝ → Mat n) (p : Point n) (i j : Axis n) :
    g D p i j = g D p j i := by
  cases i <;> cases j <;> simp [g,eq_comm]

theorem inverse_check (D : ℝ → Mat n) (p : Point n) (i j : Axis n) :
    (∑ l, g D p i l * inverse D p l j) = if i = j then 1 else 0 := by
  rw [← sumN_eq_sum]
  cases i <;> cases j <;> simp [sumN,g,inverse,mul_ite]

set_option maxHeartbeats 600000 in
theorem profile_smooth (hd : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (profile D) := by
  have he (i j : Fin n) : ContDiff ℝ ∞ (fun p : Point n => D (p u) i j) :=
    (eval i j).toContinuousLinearMap.contDiff.comp (hd.comp (show ContDiff ℝ ∞ (fun p : Point n => p u) by fun_prop))
  unfold profile
  simp only [trans,Matrix.mulVec,dotProduct]
  refine (ContDiff.neg (ContDiff.sum (fun i _ => ContDiff.mul ?_ (ContDiff.sum (fun j _ => (he i j).mul ?_)))))
  all_goals exact contDiff_apply ℝ (fun _ : Axis n => ℝ) _

theorem metric_smooth (hd : ContDiff ℝ ∞ D) (i j : Axis n) :
    ContDiff ℝ ∞ (fun p => g D p i j) := by
  cases i <;> cases j <;> simp only [g] <;> first | exact profile_smooth hd | exact contDiff_const

theorem inverse_smooth (hd : ContDiff ℝ ∞ D) (i j : Axis n) :
    ContDiff ℝ ∞ (fun p => inverse D p i j) := by
  cases i <;> cases j <;> simp only [inverse] <;>
    first | exact (profile_smooth hd).neg | exact contDiff_const

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {t : ℝ}

theorem co_trans (p : Point n) : co (p u) (p v) (trans p) = p := by
  ext i
  cases i <;> rfl

theorem point_rate_iff {p : Point n} : HasDerivAt P p t ↔
    HasDerivAt (fun s => P s u) (p u) t ∧ HasDerivAt (fun s => P s v) (p v) t ∧
    HasDerivAt (fun s => trans (P s)) (trans p) t := by
  simp only [hasDerivAt_pi]
  exact ⟨fun h => ⟨h u,h v,fun i => h (w i)⟩,fun h i => by
    cases i with
    | u => exact h.1
    | v => exact h.2.1
    | w i => exact h.2.2 i⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {G : MetricField n} {p q k : Point n}

def future (G : MetricField n) (p k : Point n) : Prop :=
  0 ≤ k u ∧ pair G p k k ≤ 0 ∧ (k u = 0 → 0 ≤ k v)

def orientation (D : ℝ → Mat n) (p : Point n) : Point n :=
  co 1 ((1 + profile D p)/2) 0

theorem unit_timelike (D : ℝ → Mat n) (p : Point n) :
    pair (g D) p (orientation D p) (orientation D p) = -1 := by
  simp only [pair_formula,orientation,co,trans_co,dotProduct_zero]
  ring

theorem future_iff_time (D : ℝ → Mat n) (p k : Point n) :
    future (g D) p k ↔
      pair (g D) p k k ≤ 0 ∧ pair (g D) p k (orientation D p) ≤ 0 := by
  have he : 2 * k u * pair (g D) p k (orientation D p) =
      pair (g D) p k k - (k u)^2 - trans k ⬝ᵥ trans k := by
    simp only [pair_formula,orientation,co,trans_co,dotProduct_zero]
    ring
  have hx := self_nonneg (trans k)
  constructor
  · rintro ⟨hu,hg,hv⟩
    refine ⟨hg,?_⟩
    rcases hu.eq_or_lt with h|h
    · simp [pair_formula,orientation,h.symm,co,trans_co,hv h.symm]
    · apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * k u by positivity)
      rw [he]
      linarith [sq_nonneg (k u)]
  · rintro ⟨hg,ht⟩
    refine ⟨?_,hg,?_⟩
    · by_contra! h
      have hh := mul_nonneg_of_nonpos_of_nonpos (show 2 * k u ≤ 0 by linarith) ht
      linarith [sq_pos_of_ne_zero h.ne]
    · intro h
      simpa [pair_formula,orientation,co,trans_co,h] using ht

theorem future.vertical (h : future (g D) p k) (hu : k u = 0) : trans k = 0 := by
  have hg := h.2.1
  simp [pair_formula,hu] at hg
  exact dotProduct_self_eq_zero.mp (le_antisymm hg (self_nonneg _))

def Reach (G : MetricField n) (p q : Point n) : Prop :=
  ∃ (a b : ℝ) (P : ℝ → Point n), a ≤ b ∧ P a = p ∧ P b = q ∧
    AbsolutelyContinuousOnInterval P a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), ∃ k, HasDerivAt P k t ∧ future G (P t) k

def diamond (G : MetricField n) (p q : Point n) : Set (Point n) :=
  {z | Reach G p z ∧ Reach G z q}

def CompactDiamonds (G : MetricField n) : Prop :=
  ∀ p q, IsCompact (diamond G p q)

def CausalOrder (G : MetricField n) : Prop :=
  (∀ p, Reach G p p) ∧ (∀ p q z, Reach G p q → Reach G q z → Reach G p z) ∧
    ∀ p q, Reach G p q → Reach G q p → p = q

theorem Reach.nondec (h : Reach G p q) {f : Point n → ℝ} (hf : ContDiff ℝ 1 f)
    (hr : ∀ {P : ℝ → Point n} {t : ℝ} {w : Point n}, HasDerivAt P w t →
      future G (P t) w → ∃ d : ℝ, HasDerivAt (f ∘ P) d t ∧ 0 ≤ d) :
    f p ≤ f q := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hf.locallyLipschitz.locallyLipschitzOn
  have he := hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP
  change (f ∘ P) a ≤ (f ∘ P) b
  rw [← sub_nonneg,← he.integral_deriv_eq_sub]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hab
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  obtain ⟨d,hd,h₀⟩ := hr hk hv
  rw [hd.deriv]
  exact h₀

theorem Reach.u_le (h : Reach G p q) : p u ≤ q u :=
  h.nondec (f := fun z => z u) (contDiff_apply ℝ _ u)
    fun hp hk => ⟨_,hasDerivAt_pi.mp hp u,hk.1⟩

theorem reach_of_curve {a b : ℝ} {P : ℝ → Point n} (hab : a ≤ b)
    (hp : ContDiff ℝ 1 P) (h : ∀ t, ∃ k, HasDerivAt P k t ∧ future G (P t) k) :
    Reach G (P a) (P b) :=
  ⟨a,b,P,hab,rfl,rfl,hp.contDiffOn.absolutelyContinuousOnInterval,Eventually.of_forall h⟩

end Gravity.Plane
end
