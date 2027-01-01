import Gpt.RootMarkKernel

/-!
Mollification preserves a uniform positive lower bound on the derivative
and leaves all marked increments unchanged when the left germs agree.
-/
noncomputable section
namespace Gravity.Windows.Marks
open Set MeasureTheory
open scoped ContDiff

def Rising (r : ℝ) (F : ℝ → ℝ) := ∀ a b, a ≤ b → r*(b-a) ≤ F b - F a

def Realizes {ι : Type*} (T : Tests) (X Y : ι → ℝ) :=
  ∃ f, Density T f ∧ ContDiff ℝ ∞ f ∧ (∀ t, 0 < f t) ∧
    ∀ i j, (∫ t in X j..X i, f t) = Y i - Y j

variable {F G : ℝ → ℝ} {d r : ℝ} {T : Tests}

theorem Rising.mono (h : Rising r F) (hr : 0 ≤ r) : Monotone F := by
  intro a b hab
  exact sub_nonneg.mp ((mul_nonneg hr (sub_nonneg.mpr hab)).trans (h a b hab))

namespace Kernel
variable (K : Kernel d)

theorem fits (p : Fits T F) : Fits T (K.avg F) := by
  constructor
  · intro a b hab
    simpa only [add_zero] using K.compare (x:=a) (y:=b) (c:=0) p.1 p.1
      (fun t _ => by simpa only [add_zero] using p.1 (sub_le_sub_right hab t))
  intro h c w x
  apply K.compare p.1 p.1
  intro t _
  rw [show x+h-t = x-t+h by ring]
  exact p.2 w (x-t)

theorem slope (p : Monotone F) (h : Rising r F) (x : ℝ) : r ≤ deriv (K.avg F) x := by
  have hm : Monotone (fun u => K.avg F u - r*u) := by
    intro a b hab
    have hu := K.compare (x:=a) (y:=b) (c:=r*(a-b)) p p (fun t _ => by
      linarith [h (a-t) (b-t) (sub_le_sub_right hab t)])
    dsimp
    linarith
  have hd : HasDerivAt (fun u => K.avg F u - r*u) (deriv (K.avg F) x-r*1) x :=
    ((K.regular p).differentiable (by simp) x).hasDerivAt.sub
      ((hasDerivAt_id' x).const_mul r)
  have he : 0 ≤ deriv (fun u => K.avg F u - r*u) x := hm.deriv_nonneg
  exact sub_nonneg.mp (by simpa only [hd.deriv,mul_one] using he)

theorem density (p : Fits T F) (h : Rising r F) (hr : 0 < r) :
    Density T (deriv (K.avg F)) ∧ ContDiff ℝ ∞ (deriv (K.avg F)) ∧
      ∀ t, 0 < deriv (K.avg F) t := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp (K.regular p.1)
  have hp (t : ℝ) := hr.trans_le (K.slope p.1 h t)
  refine ⟨⟨hc.continuous,fun t => (hp t).le,?_⟩,hc,hp⟩
  intro l c w x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hd t).hasDerivAt)
    (hc.continuous.intervalIntegrable _ _)]
  exact sub_le_iff_le_add'.mpr ((K.fits p).2 w x)

theorem interpolate {ι : Type*} {X Y : ι → ℝ} (hd : 0 < d) (hr : 0 < r)
    (p : Fits T F) (h : Rising r F)
    (germs : ∀ i j, ∀ t ∈ Icc 0 d, F (X i-t) = F (X j-t) + (Y i-Y j)) :
    Realizes T X Y := by
  obtain ⟨K⟩ := kernel_exists hd
  obtain ⟨g,hg,hp⟩ := K.density p h hr
  refine ⟨_,g,hg,hp,fun i j => ?_⟩
  have hc := (K.regular p.1).differentiable (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hc t).hasDerivAt)
    (g.1.intervalIntegrable _ _),K.offset p.1 p.1 (germs i j)]
  ring

#print axioms density
#print axioms interpolate
end Kernel
end Gravity.Windows.Marks
