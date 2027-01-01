import Gpt.RootFlashSecond

/-!
For any smooth scalar on four-dimensional Minkowski space we form a
purely spatial tensor by subtracting the spatial trace of the Hessian.
Derivatives and conservation are evaluated on spacetime. The light
contraction is a screenProj trace, even without choosing a frame on
the celestial sphere.
-/
noncomputable section
namespace Gravity.Flash
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

abbrev axes : OrthonormalBasis (Fin 3) ℝ Space :=
  EuclideanSpace.basisFun (Fin 3) ℝ

def lap (P : Event → ℝ) (p : Event) :=
  ∑ i : Fin 3, spatial (axes i) (axes i) P p

def stress (P : Event → ℝ) (a b : Space) (p : Event) :=
  spatial a b P p - ⟪a,b⟫ * lap P p

variable {P : Event → ℝ} {a b v : Space} {R : ℝ}

theorem lap_smooth (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (lap P) :=
  ContDiff.sum (fun i _ => spatial_smooth h (axes i) (axes i))

theorem stress_smooth (h : ContDiff ℝ ∞ P) (a b : Space) :
    ContDiff ℝ ∞ (stress P a b) :=
  (spatial_smooth h a b).sub (contDiff_const.mul (lap_smooth h))

theorem stress_symm (h : ContDiff ℝ ∞ P) (a b : Space) : stress P a b = stress P b a := by
  funext p
  rw [stress,stress,spatial_symm h a b,real_inner_comm a b]

theorem stress_add (P : Event → ℝ) (a b c : Space) (p : Event) :
    stress P (a+b) c p = stress P a c p + stress P b c p := by
  have ha : ((0,a+b):Event) = (0,a)+(0,b) := by simp
  unfold stress spatial grad
  rw [ha,map_add,inner_add_left]
  ring

theorem stress_mul (P : Event → ℝ) (r : ℝ) (a b : Space) (p : Event) :
    stress P (r • a) b p = r * stress P a b p := by
  have ha : ((0,r • a):Event) = r • ((0,a):Event) := by simp
  unfold stress spatial grad
  rw [ha,map_smul,smul_eq_mul,real_inner_smul_left]
  ring

def tensor {P : Event → ℝ} (h : ContDiff ℝ ∞ P) (p : Event) :
    Event →ₗ[ℝ] Event →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y : Event => stress P x.2 y.2 p)
    (fun x y z => stress_add P x.2 y.2 z.2 p)
    (fun r x y => stress_mul P r x.2 y.2 p)
    (fun x y z => by
      change stress P x.2 (y.2+z.2) p = _
      rw [stress_symm h x.2,stress_add,stress_symm h y.2,stress_symm h z.2])
    (fun r x y => by
      change stress P x.2 (r • y.2) p = _
      rw [stress_symm h x.2,stress_mul,stress_symm h y.2]
      rfl)

theorem contract_grad (P : Event → ℝ) (v : Space) (p : Event) :
    ∑ i : Fin 3, ⟪axes i,v⟫ * grad (axes i) P p = grad v P p := by
  let L : Space →L[ℝ] ℝ := (fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ ℝ Space)
  change ∑ i : Fin 3, ⟪axes i,v⟫ * L (axes i) = L v
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L (axes.sum_repr' v)

theorem lap_grad (h : ContDiff ℝ ∞ P) (v : Space) (p : Event) :
    ∑ i : Fin 3, grad v (spatial (axes i) (axes i) P) p = grad v (lap P) p := by
  have hd (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      DifferentiableAt ℝ (spatial (axes i) (axes i) P) p :=
    (spatial_smooth h _ _).differentiable (by simp) p
  unfold lap grad
  rw [fderiv_fun_sum hd]
  simp only [Fin.sum_univ_three]
  rfl

theorem div_step (h : ContDiff ℝ ∞ P) (u v : Space) (p : Event) :
    grad u (stress P u v) p =
      grad v (spatial u u P) p - ⟪u,v⟫ * grad u (lap P) p := by
  have hL := (lap_smooth h).differentiable (by simp) p
  have hH := (spatial_smooth h u v).differentiable (by simp) p
  have e : grad u (spatial u v P) = grad v (spatial u u P) := by
    rw [spatial_symm h u v]
    exact spatial_symm (grad_smooth h u) u v
  rw [← e]
  unfold stress grad
  rw [fderiv_fun_sub hH (hL.const_mul _),fderiv_const_mul hL]
  rfl

theorem divergence (h : ContDiff ℝ ∞ P) (v : Space) (p : Event) :
    ∑ i : Fin 3, grad (axes i) (stress P (axes i) v) p = 0 := by
  simp only [div_step h,Finset.sum_sub_distrib,lap_grad h,contract_grad,sub_self]

theorem conservation (h : ContDiff ℝ ∞ P) (w p : Event) :
    fderiv ℝ (fun q => tensor h q (1,0) w) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (fun q => tensor h q (0,axes i) w) p (0,axes i) := by
  change fderiv ℝ (stress P 0 w.2) p (1,0) =
    ∑ i : Fin 3, grad (axes i) (stress P (axes i) w.2) p
  rw [divergence h]
  have zero : stress P 0 w.2 = fun _ => 0 := by
    funext x
    simp only [stress,spatial,grad,show ((0,0):Event) = 0 from rfl,map_zero,inner_zero_left,zero_mul,sub_zero]
  rw [zero]
  simp

def screenProj (u v : Space) := u - ⟪u,v⟫ • v

theorem screenProj_orth (hv : ‖v‖ = 1) (u : Space) : ⟪screenProj u v,v⟫ = 0 := by
  simp [screenProj,inner_sub_left,real_inner_smul_left,hv]

theorem coord_sq (hv : ‖v‖ = 1) :
    ∑ i : Fin 3, ⟪axes i,v⟫^2 = 1 := by
  calc
    _ = ∑ i : Fin 3, ⟪v,axes i⟫ * ⟪axes i,v⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm v (axes i),pow_two]
    _ = 1 := by rw [axes.sum_inner_mul_inner,real_inner_self_eq_norm_sq,hv,one_pow]

theorem screenProj_mass (hv : ‖v‖ = 1) :
    ∑ i : Fin 3, ‖screenProj (axes i) v‖^2 = 2 := by
  have H (i : Fin 3) : ‖screenProj (axes i) v‖^2 = 1-⟪axes i,v⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h₀ := screenProj_orth hv (axes i)
    calc
      _ = ⟪screenProj (axes i) v, axes i⟫ := by
        change ⟪screenProj (axes i) v,axes i-⟪axes i,v⟫ • v⟫ = _
        rw [inner_sub_right,real_inner_smul_right,h₀,mul_zero,sub_zero]
      _ = _ := by
        rw [screenProj,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
          axes.norm_eq_one,real_inner_comm v (axes i)]
        ring
  simp only [H,Finset.sum_sub_distrib,coord_sq hv]
  norm_num

theorem project_hessian (h : ContDiff ℝ ∞ P) (u v : Space) (p : Event) :
    spatial (screenProj u v) (screenProj u v) P p =
      spatial u u P p - 2*⟪u,v⟫*spatial u v P p + ⟪u,v⟫^2*spatial v v P p := by
  have e : ((0,screenProj u v):Event) = (0,u)-⟪u,v⟫ • ((0,v):Event) := by
    simp [screenProj]
  have sub (w : Space) : spatial (screenProj u v) w P p =
      spatial u w P p - ⟪u,v⟫ * spatial v w P p := by
    change fderiv ℝ (grad w P) p (0,screenProj u v) = _
    rw [e,map_sub,map_smul,smul_eq_mul]
    rfl
  rw [sub,spatial_symm h u (screenProj u v),spatial_symm h v (screenProj u v),
    sub,sub,spatial_symm h v u]
  ring

theorem light_trace (h : ContDiff ℝ ∞ P) (hv : ‖v‖ = 1) (p : Event) :
    stress P v v p = -∑ i : Fin 3, spatial (screenProj (axes i) v) (screenProj (axes i) v) P p := by
  have H : ∑ i : Fin 3, ⟪axes i,v⟫ * spatial (axes i) v P p = spatial v v P p :=
    contract_grad (grad v P) v p
  have A : ∑ i : Fin 3, 2 * ⟪axes i,v⟫ * spatial (axes i) v P p = 2*spatial v v P p := by
    simp only [mul_assoc,← Finset.mul_sum,H]
  simp only [project_hessian h,Finset.sum_add_distrib,Finset.sum_sub_distrib,A,
    ← Finset.sum_mul,coord_sq hv]
  rw [stress,real_inner_self_eq_norm_sq,hv,lap]
  ring

#print axioms conservation
#print axioms light_trace
end Gravity.Flash
