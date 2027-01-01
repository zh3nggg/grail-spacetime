import Gpt.GrailQHollowThreshold
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Locally compact parameter integrals, with no bound on a
derivative at large times. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

section Fiber

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {f : E → H → ℝ} {a : E}

def Local (f : E → H → ℝ) (a : E) :=
  ∃ K : Set H, IsCompact K ∧ ∀ᶠ b in 𝓝 a, ∀ t ∉ K, f b t = 0

omit [NormedSpace ℝ E] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
lemma Local.compact (hk : Local f a) : HasCompactSupport (f a) := by
  obtain ⟨K,hK,hs⟩ := hk
  exact HasCompactSupport.of_support_subset_isCompact hK
    (fun t ht => Classical.byContradiction fun h => ht (hs.self_of_nhds t h))

omit [MeasurableSpace H] [BorelSpace H] in
lemma param_cont (hf : ContDiff ℝ 1 f.uncurry) :
    Continuous (fun z : E × H => fderiv ℝ (fun x => f x z.2) z.1) := by
  have hs : ContDiffOn ℝ 1 f.uncurry (univ ×ˢ univ) := hf.contDiffOn
  have hc := (hs.fderiv_left isOpen_univ (n := 0)).continuousOn
  simpa only [univ_prod_univ,continuousOn_univ] using hc

variable (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

lemma Local.smooth (hk : Local f a) (hf : ContDiff ℝ 1 f.uncurry) :
    ContDiffAt ℝ 1 (fun b => ∫ t, f b t ∂μ) a := by
  obtain ⟨K,hK,hs⟩ := hk
  have hh : ContDiff ℝ 1 (fun b => ∫ t in K, f b t ∂μ) :=
    ContDiff.parametric_integral (n := 1) hK Subset.rfl hK.measure_lt_top.ne hf
  apply hh.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hs] with b hb
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hb).symm

lemma Local.derive (hk : Local f a) (hf : ContDiff ℝ 1 f.uncurry) (e : E) :
    D e (fun b => ∫ t, f b t ∂μ) a = ∫ t, D e (fun b => f b t) a ∂μ := by
  obtain ⟨K,hK,hs⟩ := hk
  have he : (fun b => ∫ t, f b t ∂μ) =ᶠ[𝓝 a] fun b => ∫ t in K, f b t ∂μ := by
    filter_upwards [hs] with b hb
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hb).symm
  have hi : IntegrableOn (fun t => fderiv ℝ (fun b => f b t) a) K μ :=
    ((param_cont hf).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  have hd := hasFDerivAt_integral_of_contDiffOn (f := f) (μ := μ) (x₀ := a)
    (u := univ) (s := K) (Filter.univ_mem) hK hK.measure_lt_top.ne Subset.rfl hf.contDiffOn
  unfold D
  rw [he.fderiv_eq,hd.fderiv,ContinuousLinearMap.integral_apply hi]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have he' : (fun b => f b t) =ᶠ[𝓝 a] fun _ => (0:ℝ) :=
    hs.mono fun _ h => h t ht
  rw [he'.fderiv_eq,fderiv_const_apply]
  rfl

lemma Local.int_D (hk : Local f a) (hf : ContDiff ℝ 1 f.uncurry) (e : E) :
    Integrable (fun t => D e (fun b => f b t) a) μ := by
  have hc : Continuous (fun t => D e (fun b => f b t) a) :=
    ((param_cont hf).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  obtain ⟨K,hK,hs⟩ := hk
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro t ht
  by_contra hn
  have he' : (fun b => f b t) =ᶠ[𝓝 a] fun _ => (0:ℝ) :=
    hs.mono fun _ h => h t hn
  apply ht
  change (fderiv ℝ (fun b => f b t) a) e = 0
  rw [he'.fderiv_eq,fderiv_const_apply]
  rfl

end Fiber

end Gravity.QEI.Near

/-! A stable velocity admits a neighborhood on which the fiber over
each bounded set of intercepts has uniformly bounded times. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

def Stable (S : Tensor) : Set Vel :=
  {v | a2 v < 1 ∧ ∃ r : ℝ, 0 < r ∧ ∃ N : ℝ, EmptyAt S v r N}

lemma stable_open (S : Tensor) : IsOpen (Stable S) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro v ⟨hv,r,hr,N,he⟩
  have hc : Continuous (fun w : Vel => norm3 (w-v)) :=
    norm3_cont.comp (continuous_id.sub continuous_const)
  have ht : norm3 (v-v) < r/2 := by simpa using half_pos hr
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht),
    a2_cont.continuousAt.eventually (gt_mem_nhds hv)] with w hw hw'
  refine ⟨hw',r/2,half_pos hr,N,?_⟩
  intro u hu
  apply he
  rw [show u-v = (u-w)+(w-v) by abel]
  exact (norm3_add _ _).trans_lt (by linarith only [hu,show norm3 (w-v) < r/2 from hw])

lemma stable_tail (hv : v ∈ Stable S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 v, ∀ (b : Vel) (t : ℝ),
      C*(1+norm3 b) ≤ |t| → S (chart b u t) = 0 := by
  obtain ⟨_,r,hr,N,he⟩ := hv
  obtain ⟨C,hC⟩ := exists_gt (max N (2/r))
  obtain ⟨hn,hc⟩ := max_lt_iff.mp hC
  have hp := (by positivity : 0 < 2/r).trans hc
  have hu : Continuous (fun w : Vel => norm3 (w-v)) :=
    norm3_cont.comp (continuous_id.sub continuous_const)
  have ht : norm3 (v-v) < r/2 := by simpa using half_pos hr
  refine ⟨C,hp,?_⟩
  filter_upwards [hu.continuousAt.eventually (gt_mem_nhds ht)] with u h b t hx
  have hb := norm3_nonneg b
  have hh : C+C*norm3 b ≤ |t| := by linarith only [hx]
  have hg := (le_add_of_nonneg_right (a := C) (mul_nonneg hp.le hb)).trans hh
  have hf : norm3 (t⁻¹ • b) ≤ r/2 := by
    rw [norm3_mul,abs_inv,← div_eq_inv_mul,div_le_div_iff₀ (hp.trans_le hg) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hh hr.le,
      mul_le_mul_of_nonneg_right (div_lt_iff₀ hr |>.mp hc).le hb, mul_nonneg hp.le hr.le]
  have hw : norm3 (t⁻¹ • b+u-v) < r := by
    rw [add_sub_assoc]
    exact (norm3_add _ _).trans_lt (by linarith only [hf,show norm3 (u-v) < r/2 from h])
  have he' : b+t • u = t • (t⁻¹ • b+u) := by
    rw [smul_add,smul_inv_smul₀ (abs_pos.mp (hp.trans_le hg))]
  change S (flat (t,b+t • u)) = 0
  rw [he']
  exact he _ hw t (hn.le.trans hg)

def entry (S : Tensor) (n : ℕ) (i j : Fin 4) (v b : Vel) (t : ℝ) :=
  t^n*S (chart b v t) i j

def mom (S : Tensor) (n : ℕ) (i j : Fin 4) (v b : Vel) := ∫ t : ℝ, entry S n i j v b t

def ek (i : Fin 3) : Vel := Pi.single i 1

@[fun_prop] lemma chart_smooth : ContDiff ℝ 1 (fun z : Vel × Vel × ℝ =>
    chart z.2.1 z.1 z.2.2) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases <;> simp only [chart_time,chart_space] <;> fun_prop

@[fun_prop] lemma entry_smooth (h : C1 S) (n : ℕ) (i j : Fin 4) :
    ContDiff ℝ 1 (fun z : Vel × Vel × ℝ => entry S n i j z.1 z.2.1 z.2.2) :=
  ((contDiff_snd.comp contDiff_snd).pow n).mul ((h i j).comp chart_smooth)

lemma entry_space (h : C1 S) (n : ℕ) (i j : Fin 4) (v : Vel) :
    ContDiff ℝ 1 (entry S n i j v).uncurry :=
  (entry_smooth h n i j).comp (contDiff_const.prodMk contDiff_id)

lemma entry_speed (h : C1 S) (n : ℕ) (i j : Fin 4) (b : Vel) :
    ContDiff ℝ 1 (Function.uncurry (fun u => entry S n i j u b)) :=
  (entry_smooth h n i j).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

lemma entry_time (h : C1 S) (n : ℕ) (i j : Fin 4) (v b : Vel) :
    ContDiff ℝ 1 (entry S n i j v b) :=
  (entry_space h n i j v).comp (contDiff_const.prodMk contDiff_id)

lemma local_space (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4) (b : Vel) :
    Local (entry S n i j v) b := by
  obtain ⟨C,hC,hh⟩ := stable_tail hv
  let T := C * (1+(norm3 b+1))
  refine ⟨Icc (-T) T,isCompact_Icc,?_⟩
  filter_upwards [norm3_cont.continuousAt.eventually (gt_mem_nhds
    (by linarith : norm3 b < norm3 b+1))] with a ha t ht
  have he := hh.self_of_nhds a t ((mul_le_mul_of_nonneg_left
    (add_le_add_right (show norm3 a ≤ norm3 b+1 from ha.le) 1) hC.le).trans
      (not_le.mp (mt abs_le.mp ht)).le)
  simp [entry,he]

lemma local_speed (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4) (b : Vel) :
    Local (fun u => entry S n i j u b) v := by
  obtain ⟨C,_,hh⟩ := stable_tail hv
  let T := C * (1+norm3 b)
  refine ⟨Icc (-T) T,isCompact_Icc,?_⟩
  filter_upwards [hh] with u hu t ht
  have he := hu b t (not_le.mp (mt abs_le.mp ht)).le
  simp [entry,he]

lemma entry_int (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4) (b : Vel) :
    Integrable (entry S n i j v b) :=
  (entry_time h n i j v b).continuous.integrable_of_hasCompactSupport
    (local_space hv n i j b).compact

lemma mom_smooth (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4) :
    ContDiff ℝ 1 (mom S n i j v) :=
  contDiff_iff_contDiffAt.mpr fun b =>
    (local_space hv n i j b).smooth volume (entry_space h n i j v)

lemma mom_speed (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4) (b : Vel) :
    DifferentiableAt ℝ (fun u => mom S n i j u b) v :=
  ((local_speed hv n i j b).smooth volume (entry_speed h n i j b)).differentiableAt one_ne_zero

end Gravity.QEI.Near

/-! The momentum ray transform in intercept coordinates. The velocity
derivative raises its moment order. Conservation lowers it by one. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

lemma shift_entry (h : C1 S) (n : ℕ) (i j : Fin 4) (v b : Vel) (t : ℝ) (k : Fin 3) :
    D (ek k) (fun u => entry S n i j u b t) v =
    D (ek k) (fun a => entry S (n+1) i j v a t) b := by
  have hc : ContDiff ℝ 1 (fun u => entry S n i j u b t) :=
    (entry_speed h n i j b).comp (contDiff_id.prodMk contDiff_const)
  have hc' : ContDiff ℝ 1 (fun a => entry S (n+1) i j v a t) :=
    (entry_space h (n+1) i j v).comp (contDiff_id.prodMk contDiff_const)
  have hx (r : ℝ) : chart b (v+r • ek k) t = chart (b+r • (t • ek k)) v t := by
    ext a
    cases a using Fin.cases <;> simp only [chart_time,chart_space,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    ring
  have hy : ContDiff ℝ 1 (fun a => entry S n i j v a t) :=
    (entry_space h n i j v).comp (contDiff_id.prodMk contDiff_const)
  have hz := D.path hc (ek k) v
  simp only [entry,hx] at hz
  have h₁ := hz.unique (D.path hy (t • ek k) b)
  have h₂ := D.path hc' (ek k) b
  refine h₁.trans ?_
  rw [D,map_smul,smul_eq_mul]
  symm
  have h₃ := (D.path hy (ek k) b).const_mul t
  simp only [entry,pow_succ',mul_assoc] at h₂ h₃ ⊢
  exact h₂.unique h₃

lemma raise_moment (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i j : Fin 4)
    (b : Vel) (k : Fin 3) :
    D (ek k) (fun u => mom S n i j u b) v =
      D (ek k) (mom S (n+1) i j v) b := by
  exact ((local_speed hv n i j b).derive volume (entry_speed h n i j b) (ek k)).trans
    ((integral_congr_ae (Eventually.of_forall fun t => shift_entry h n i j v b t k)).trans
      ((local_space hv (n+1) i j b).derive volume
        (entry_space h (n+1) i j v) (ek k)).symm)

def fieldD (S : Tensor) (n : ℕ) (i j : Fin 4) (v b : Vel) (k : Fin 3) (t : ℝ) :=
  D (ek k) (fun a => entry S n i j v a t) b

lemma entry_space_d (h : C1 S) (n : ℕ) (i j : Fin 4) (v b : Vel) (k : Fin 3) (t : ℝ) :
    fieldD S n i j v b k t = t^n*partialAt S (chart b v t) k.succ i j := by
  let e : Pt := Pi.single k.succ 1
  have he (r : ℝ) : chart (b+r • ek k) v t = chart b v t + r • e := by
    funext a
    cases a using Fin.cases with
    | zero => simp [e]
    | succ a => simp [e,ek,Pi.single_apply]; ring
  have hy : ContDiff ℝ 1 (fun a => entry S n i j v a t) :=
    (entry_space h n i j v).comp (contDiff_id.prodMk contDiff_const)
  have hd := D.path hy (ek k) b
  simp only [entry,he] at hd
  refine (hd.unique ((D.path (h i j) e (chart b v t)).const_mul (t^n))).trans ?_
  rw [D]
  exact congrArg (fun q => t^n*q) (h.actual _ _ _ _)

lemma drift (h : C1 S) (hc : Conserved S) (j : Fin 4) (v b : Vel) (t : ℝ) :
    HasDerivAt (fun s => S (chart b v s) 0 j)
      (∑ k : Fin 3, (partialAt S (chart b v t) k.succ k.succ j +
        v k*partialAt S (chart b v t) k.succ 0 j)) t := by
  have hy : HasDerivAt (Shell.chart b v) (driver v) t := by
    rw [hasDerivAt_pi]
    intro a
    cases a using Fin.cases with
    | zero => exact hasDerivAt_id' t
    | succ i =>
      simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (b i)
  refine (((h 0 j).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv ?_
  rw [direction_split,map_add,map_sum,h.actual]
  simp only [map_smul,h.actual,smul_eq_mul,Finset.sum_add_distrib]
  linarith only [hc (chart b v t) j]

lemma drift_weight (h : C1 S) (hc : Conserved S) (n : ℕ) (j : Fin 4) (v b : Vel) (t : ℝ) :
    D 1 (entry S n 0 j v b) t = (n:ℝ)*entry S (n-1) 0 j v b t +
      ∑ k : Fin 3, (fieldD S n k.succ j v b k t+v k*fieldD S n 0 j v b k t) := by
  have hh := ((hasDerivAt_id' t).pow n).mul (drift h hc j v b t)
  rw [show D 1 (entry S n 0 j v b) t = deriv (entry S n 0 j v b) t from rfl,show entry S n 0 j v b =
    ((fun s : ℝ => s)^n) * (fun s => S (chart b v s) 0 j) from rfl,hh.deriv]
  simp only [entry_space_d h,entry,Pi.pow_apply,mul_one,Finset.mul_sum,mul_add]
  rw [mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma lower_moment (h : C1 S) (hc : Conserved S) (hv : v ∈ Stable S)
    (n : ℕ) (j : Fin 4) (b : Vel) :
    (∑ k : Fin 3, (D (ek k) (mom S n k.succ j v) b +
      v k*D (ek k) (mom S n 0 j v) b)) = -(n:ℝ)*mom S (n-1) 0 j v b := by
  have hi (i : Fin 4) (k : Fin 3) : Integrable (fieldD S n i j v b k) :=
    (local_space hv n i j b).int_D volume (entry_space h n i j v) (ek k)
  have he (i : Fin 4) (k : Fin 3) :
      (∫ t, fieldD S n i j v b k t) = D (ek k) (mom S n i j v) b :=
    ((local_space hv n i j b).derive volume (entry_space h n i j v) (ek k)).symm
  have hh (k : Fin 3) (_ : k ∈ Finset.univ) : Integrable
      (fun t => fieldD S n k.succ j v b k t + v k*fieldD S n 0 j v b k t) :=
    (hi k.succ k).add ((hi 0 k).const_mul (v k))
  have hz := D.zero volume (entry_time h n 0 j v b) (local_space hv n 0 j b).compact 1
  simp_rw [drift_weight h hc] at hz
  rw [integral_add ((entry_int h hv (n-1) 0 j b).const_mul _) (integrable_finsetSum _ hh),
    integral_const_mul,integral_finsetSum _ hh] at hz
  simp_rw [integral_add (hi _ _) ((hi 0 _).const_mul _),integral_const_mul,he] at hz
  unfold mom at hz ⊢
  linarith only [hz]

end Gravity.QEI.Near

/-! Projected current identities. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

def row (S : Tensor) (n : ℕ) (v : Vel) (i : Fin 4) (b : Vel) :=
  ∑ j : Fin 4, mom S n i j v b * driver v j

def rayMoment (S : Tensor) (n : ℕ) (v b : Vel) :=
  ∑ i : Fin 4, driver v i * row S n v i b

def current (S : Tensor) (n : ℕ) (v : Vel) (k : Fin 3) (b : Vel) :=
  row S n v k.succ b + v k*row S n v 0 b

def dot (a b : Vel) := ∑ k, a k*b k
def lower (S : Tensor) (n : ℕ) (v b : Vel) : Vel := fun k => row S n v k.succ b

lemma dot_value (S : Tensor) (n : ℕ) (v b : Vel) :
    rayMoment S n v b = row S n v 0 b + dot v (lower S n v b) := by
  simp [rayMoment,dot,lower,Fin.sum_univ_succ (n := 3)]

lemma row_smooth (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i : Fin 4) :
    ContDiff ℝ 1 (row S n v i) := by
  unfold row
  exact ContDiff.sum fun j _ => (mom_smooth h hv n i j).mul contDiff_const

lemma current_smooth (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (k : Fin 3) :
    ContDiff ℝ 1 (current S n v k) :=
  (row_smooth h hv n _).add (contDiff_const.mul (row_smooth h hv n _))

lemma rayMoment_smooth (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) :
    ContDiff ℝ 1 (rayMoment S n v) :=
  ContDiff.sum fun i _ => contDiff_const.mul (row_smooth h hv n i)

lemma Dconst (c : ℝ) (u v : Vel) : D u (fun _ : Vel => c) v = 0 := by
  rw [D,fderiv_const_apply]
  rfl

lemma row_space (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i : Fin 4) (k : Fin 3) (b : Vel) :
    D (ek k) (row S n v i) b =
      ∑ j : Fin 4, D (ek k) (mom S n i j v) b * driver v j := by
  unfold row
  rw [D.sum (h := fun j y => mom S n i j v y * driver v j)
    (fun j => (mom_smooth h hv n i j).mul contDiff_const)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [D.mul (mom_smooth h hv n i j) contDiff_const,Dconst,mul_zero,zero_add]

lemma div_current (h : C1 S) (hc : Conserved S) (hv : v ∈ Stable S) (n : ℕ) (b : Vel) :
    ∑ k, D (ek k) (current S n v k) b = -(n:ℝ)*row S (n-1) v 0 b := by
  have he (k : Fin 3) : D (ek k) (current S n v k) b =
      ∑ j, (D (ek k) (mom S n k.succ j v) b+v k*D (ek k) (mom S n 0 j v) b)*driver v j := by
    unfold current
    rw [D.add (row_smooth h hv n _) (contDiff_const.mul (row_smooth h hv n _)),
      D.mul contDiff_const (row_smooth h hv n _),Dconst,zero_mul,add_zero,
      row_space h hv,row_space h hv,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [Finset.sum_comm,row,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul,lower_moment h hc hv,mul_assoc]

lemma driver_d (k : Fin 3) (i : Fin 4) (v : Vel) :
    D (ek k) (fun u => driver u i) v = if i=k.succ then 1 else 0 := by
  have hh := D.path (contDiff_pi.mp driver_smooth i) (ek k) v
  cases i using Fin.cases with
  | zero =>
    simp only [driver_time] at hh
    exact (hh.unique (hasDerivAt_const _ _)).trans (by simp [Ne.symm (Fin.succ_ne_zero k)])
  | succ i =>
    simp only [driver_space,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    refine (hh.unique (((hasDerivAt_id' (0:ℝ)).mul_const (ek k i)).const_add (v i))).trans ?_
    simp [ek,Pi.single_apply]

section Dlocal
variable {f g : Vel → ℝ}

lemma times (hf : DifferentiableAt ℝ f v) (hg : DifferentiableAt ℝ g v) (u : Vel) :
    D u (fun w => f w * g w) v = f v*D u g v + D u f v * g v := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm]

lemma combine {ι : Type*} [Fintype ι] {f : ι → Vel → ℝ}
    (hh : ∀ i, DifferentiableAt ℝ (f i) v) (u : Vel) :
    D u (fun w => ∑ i, f i w) v = ∑ i, D u (f i) v := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => hh i)]
  simp

end Dlocal

lemma driver_reg (v : Vel) (i : Fin 4) :
    DifferentiableAt ℝ (fun u => driver u i) v :=
  (contDiff_pi.mp driver_smooth i).differentiable one_ne_zero v

lemma row_diff (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i : Fin 4) (b : Vel) :
    DifferentiableAt ℝ (fun u => row S n u i b) v :=
  DifferentiableAt.fun_sum fun j _ => (mom_speed h hv n i j b).mul (driver_reg v j)

lemma row_speed (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (i : Fin 4) (b : Vel) (k : Fin 3) :
    D (ek k) (fun u => row S n u i b) v =
    mom S n i k.succ v b + D (ek k) (row S (n+1) v i) b := by
  rw [row_space h hv]
  unfold row
  rw [combine (f := fun j u => mom S n i j u b * driver u j)
    (fun j => (mom_speed h hv n i j b).mul (driver_reg v j))]
  simp_rw [times (mom_speed h hv n i _ b) (driver_reg v _),
    driver_d,raise_moment h hv,Finset.sum_add_distrib]
  simp [mul_ite]

lemma mom_symm (hs : Symmetric S) (n : ℕ) (v b : Vel) (i j : Fin 4) :
    mom S n i j v b = mom S n j i v b := by
  exact integral_congr_ae (Eventually.of_forall fun t => by unfold entry; rw [hs _ i j])

lemma motion (h : C1 S) (hs : Symmetric S) (hv : v ∈ Stable S) (n : ℕ) (b : Vel) (k : Fin 3) :
    D (ek k) (fun u => rayMoment S n u b) v =
      D (ek k) (rayMoment S (n+1) v) b + 2*row S n v k.succ b := by
  unfold rayMoment
  rw [combine (f := fun i u => driver u i * row S n u i b)
    (fun i => (driver_reg v i).mul (row_diff h hv n i b)),
    D.sum (h := fun i a => driver v i * row S (n+1) v i a)
      (fun i => contDiff_const.mul (row_smooth h hv _ i))]
  simp_rw [times (driver_reg v _) (row_diff h hv n _ b),driver_d,row_speed h hv,
    D.mul contDiff_const (row_smooth h hv _ _),Dconst,zero_mul,add_zero,mul_add,
    Finset.sum_add_distrib]
  have he : (∑ i, driver v i * mom S n i k.succ v b) = row S n v k.succ b :=
    Finset.sum_congr rfl fun i _ => by rw [mom_symm hs n v b i,mul_comm]
  rw [he]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

end Gravity.QEI.Near
