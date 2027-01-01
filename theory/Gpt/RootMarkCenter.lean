import Gpt.RootMarkSmooth

/-!
Preservation of distinct affine germs by recentering a smooth positive
convolution kernel. No symmetry assumption on the kernel is needed.
-/
noncomputable section
namespace Gravity.Windows.Marks.Kernel
open Set MeasureTheory
open scoped ContDiff

variable {ι : Type*} {F : ℝ → ℝ} {d r : ℝ} {T : Tests}
variable (K : Kernel d)

def center := -K.avg id 0

theorem bounds : K.center ∈ Icc 0 d := by
  let z := fun _ : ℝ => (0:ℝ)
  have hz : Monotone z := monotone_const
  have eq : K.avg z 0 = 0 := by simp [z,avg]
  have hu := K.compare (x:=0) (y:=0) (c:=0) monotone_id hz
    (fun t ht => by change 0-t ≤ 0+0;linarith [ht.1])
  have hl := K.compare (x:=0) (y:=0) (c:=d) hz monotone_id
    (fun t ht => by change 0 ≤ 0-t+d;linarith [ht.2])
  unfold center
  constructor <;> linarith

theorem linear {v : ℝ} : K.avg (fun x => v*x) K.center = 0 := by
  have he := K.offset (x:=K.center) (y:=0) (c:=K.center) monotone_id monotone_id
    (fun t _ => by simp only [id_eq];ring)
  have hc : K.avg id K.center = 0 := by rw [he];unfold center;ring
  unfold avg
  simp_rw [show ∀ t, K.k t*(v*(K.center-t)) = v*(K.k t*(K.center-t)) from fun t => by ring]
  rw [integral_const_mul]
  change v * K.avg id K.center = 0
  rw [hc,mul_zero]

theorem affine_interpolate {X Y V : ι → ℝ} (hd : 0 < d) (hr : 0 < r)
    (p : Fits T F) (h : Rising r F) (hv : ∀ i, 0 ≤ V i)
    (germs : ∀ i, ∀ t ∈ Icc (-d) d, F (X i+t) = Y i+V i*t) :
    Realizes T X Y := by
  obtain ⟨J⟩ := kernel_exists hd
  let G := fun x => F (x+J.center)
  have pg : Fits T G := by
    refine ⟨fun a b hab => p.1 (show a+J.center ≤ b+J.center by linarith),?_⟩
    intro l c w x
    unfold G
    rw [show x+l+J.center = x+J.center+l by ring]
    exact p.2 w _
  have hg : Rising r G := by
    intro a b hab
    simpa [G] using h (a+J.center) (b+J.center) (by linarith)
  have value (i : ι) : J.avg G (X i) = Y i := by
    have hm : Monotone (fun u => V i*u) :=
      fun _ _ hab => mul_le_mul_of_nonneg_left hab (hv i)
    have ht (t : ℝ) (hs : t ∈ Icc 0 d) : G (X i-t) = V i*(J.center-t)+Y i := by
      unfold G
      rw [show X i-t+J.center = X i+(J.center-t) by ring,germs i _ (show J.center-t ∈ Icc (-d) d from
        ⟨by linarith [hs.2,J.bounds.1],by linarith [hs.1,J.bounds.2]⟩),add_comm]
    rw [J.offset (x:=X i) (y:=J.center) (c:=Y i) pg.1 hm ht,J.linear,zero_add]
  obtain ⟨g,hs,hp⟩ := J.density pg hg hr
  refine ⟨_,g,hs,hp,fun i j => ?_⟩
  have hc := (J.regular pg.1).differentiable (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hc t).hasDerivAt)
    (g.1.intervalIntegrable _ _),value,value]

#print axioms affine_interpolate
end Gravity.Windows.Marks.Kernel
