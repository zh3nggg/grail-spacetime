import Gpt.GravityAuditReverse
import Gpt.GravitySpectralBase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
Picone's identity on a regular Riccati chart. A single conjugate
pair excludes every sufficiently long chart. This also distinguishes
the fixed-window conclusion from an independent strengthening.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b L t : ℝ} {D B : ℝ → Mat n} {y z : ℝ → FieldVec n}

theorem dot_deriv {u v : FieldVec n} (hy : HasDerivAt y u t)
    (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => y s ⬝ᵥ z s) (u ⬝ᵥ z t + y t ⬝ᵥ v) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hy i).mul (hasDerivAt_pi.mp hz i)

theorem product_deriv {M : Mat n} {u : FieldVec n} (hB : HasDerivAt B M t)
    (hy : HasDerivAt y u t) :
    HasDerivAt (fun s => B s *ᵥ y s) (M *ᵥ y t + B t *ᵥ u) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (entry_deriv hB i j).mul (hasDerivAt_pi.mp hy j)

def residual (B : ℝ → Mat n) (y : ℝ → FieldVec n) (s : ℝ) :=
  deriv y s - B s *ᵥ y s

theorem residual_deriv (hy : GlobalField D y) (hb : Beam L B D) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (residual B y) (-(B t *ᵥ residual B y t)) t := by
  have hd := (hy.1.differentiable (by norm_num) t).hasDerivAt
  have h := (hy.2 t).fun_sub (product_deriv (hb t ht).2 hd)
  apply h.congr_deriv
  rw [residual, Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  abel

theorem picone (hy : GlobalField D y) (hb : Beam L B D) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (fun s => y s ⬝ᵥ residual B y s)
      (residual B y t ⬝ᵥ residual B y t) t := by
  have hd := (hy.1.differentiable (by norm_num) t).hasDerivAt
  apply (dot_deriv hd (residual_deriv hy hb ht)).congr_deriv
  rw [dotProduct_neg, Matrix.dotProduct_mulVec (y t) (B t), ← Matrix.mulVec_transpose,
    (hb t ht).1.eq, ← sub_eq_add_neg, ← sub_dotProduct]
  rfl

theorem endpoint_vanish {f g : ℝ → ℝ} (hab : a < b)
    (h : ∀ s ∈ Icc a b, HasDerivAt f (g s) s)
    (hp : ∀ s ∈ Icc a b, 0 ≤ g s) (ha : f a = 0) (hb : f b = 0) : g a = 0 := by
  have hm : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(h s (interior_subset hs)).deriv]
    exact hp s (interior_subset hs)
  have ia := left_mem_Icc.mpr hab.le
  have ib := right_mem_Icc.mpr hab.le
  have he : EqOn f (fun _ => 0) (Icc a b) := by
    intro s hs
    exact le_antisymm ((hm hs ib hs.2).trans_eq hb) (ha.symm.trans_le (hm ia hs hs.1))
  have hz : HasDerivWithinAt f 0 (Icc a b) a :=
    (hasDerivAt_const a (0:ℝ)).hasDerivWithinAt.congr he (he ia)
  have hu := uniqueDiffOn_Icc hab a ia
  exact ((h a ia).hasDerivWithinAt.derivWithin hu).symm.trans (hz.derivWithin hu)

theorem Beam.excludes (hb : Beam L B D) (hD : Continuous D)
    (hl : -L ≤ a) (hr : b ≤ L) : ¬ Conjugate D a b := by
  intro hc
  obtain ⟨hab,y,hy,ha,he,hn⟩ := (conjugate_iff_global hD).mp hc
  have hz := endpoint_vanish (g := fun s => residual B y s ⬝ᵥ residual B y s) hab
    (fun s hs => picone hy hb (Icc_subset_Icc hl hr hs))
    (fun _ _ => self_nonneg _) (by simp [ha]) (by simp [he])
  have hw : residual B y a = 0 := by
    by_contra h
    exact (self_pos h).ne' hz
  have h' : deriv y a = 0 := by simpa [residual, ha] using hw
  exact hn (hy.vanish hD ha h')

theorem conjugate_iff_not_long (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    (∃ a b, Conjugate D a b) ↔ ¬ Long D := by
  constructor
  · rintro ⟨a,b,hab⟩ hl
    obtain ⟨L,hL,B,hb⟩ := hl (max (-a) b)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hL
    exact hb.excludes hD (by linarith : -L ≤ a) h₂ hab
  · exact fun h => (target_of_not_long hD hs h).exists_pair

end Gravity.Parallel
