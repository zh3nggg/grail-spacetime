import Gpt.GrailQNearFiber

/-! Elliptical shells adapted to the defect of a timelike velocity. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def defect (v : Vel) := 1-a2 v
def oval (v z : Vel) := defect v*a2 z + (dot v z)^2
def shield (v z : Vel) := 1-θ (oval v z - 1)
def rim (v z : Vel) := Flux.slope (oval v z - 1)
def span (v : Vel) := 1+2/defect v

lemma dot_norm (v z : Vel) : |dot v z| ≤ norm3 v * norm3 z := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm3_nonneg _) (norm3_nonneg _))
  rw [sq_abs,mul_pow,norm3_sq,norm3_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z

lemma dot_comm (v z : Vel) : dot v z = dot z v := by
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_self (v : Vel) : dot v v = a2 v := by simp [dot,a2,pow_two]

lemma dot_smooth (v : Vel) : ContDiff ℝ 1 (dot v) := by
  unfold dot
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_apply ℝ _ _)

lemma dot_path (v z u : Vel) :
    HasDerivAt (fun t : ℝ => dot v (z+t • u)) (dot v u) 0 := by
  unfold dot
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (u i)).const_add (z i)).const_mul (v i)

lemma dot_d (v z : Vel) (k : Fin 3) : D (ek k) (dot v) z = v k := by
  refine ((D.path (dot_smooth v) (ek k) z).unique (dot_path v z (ek k))).trans ?_
  simp [dot,ek,Pi.single_apply]

lemma oval_smooth (v : Vel) : ContDiff ℝ 1 (oval v) :=
  (contDiff_const.mul (a2_smooth.of_le (by simp))).add ((dot_smooth v).pow 2)

lemma rim_smooth (v : Vel) : ContDiff ℝ 1 (rim v) :=
  (smooth_slope.of_le (by simp)).comp ((oval_smooth v).sub contDiff_const)

lemma shield_smooth (v : Vel) : ContDiff ℝ 1 (shield v) :=
  contDiff_const.sub (θ_one.comp ((oval_smooth v).sub contDiff_const))

lemma shield_d (v z : Vel) (k : Fin 3) :
    D (ek k) (shield v) z =
    -2*rim v z * (defect v*z k + dot v z * v k) := by
  have he := ((a2_path z (ek k)).const_mul (defect v)).add ((dot_path v z (ek k)).pow 2)
  have hd := ((θ_diff _).hasDerivAt.comp 0 (he.sub_const 1)).const_sub 1
  refine ((D.path (shield_smooth v) (ek k) z).unique hd).trans ?_
  have h₁ : velDot z (ek k) = z k := by simp [velDot,ek,Pi.single_apply]
  have h₂ : dot v (ek k) = v k := by simp [dot,ek,Pi.single_apply]
  simp only [rim,Flux.slope,oval,Pi.add_apply,Pi.pow_apply,zero_smul,add_zero,h₁,h₂]
  ring

lemma oval_le (v z : Vel) : oval v z ≤ a2 z := by
  have h : (dot v z)^2 ≤ a2 v*a2 z :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v z
  unfold oval defect
  nlinarith

lemma shield_nonneg (v z : Vel) : 0 ≤ shield v z :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma shield_core (hz : norm3 z ≤ 1) (v : Vel) : shield v z = 1 := by
  have h : oval v z ≤ 1 := (oval_le v z).trans (by
    rw [← norm3_sq]; nlinarith [norm3_nonneg z])
  unfold shield θ
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),sub_zero]

lemma rim_nonneg (v z : Vel) : 0 ≤ rim v z := slope_pos _

lemma defect_pos (hv : a2 v < 1) : 0 < defect v := sub_pos.mpr hv

lemma span_le (hv : a2 v < 1) : 1 ≤ span v :=
  le_add_of_nonneg_right (div_nonneg (by norm_num) (defect_pos hv).le)

lemma oval_bound (hv : a2 v < 1) (hz : oval v z ≤ 2) : norm3 z ≤ span v := by
  have hd := defect_pos hv
  have hh : a2 z ≤ 2/defect v := by
    rw [le_div_iff₀ hd,mul_comm]
    unfold oval at hz
    linarith [sq_nonneg (dot v z)]
  unfold span
  nlinarith [norm3_sq z,sq_nonneg (norm3 z-1)]

lemma rim_bounds (hv : a2 v < 1) (hz : rim v z ≠ 0) :
    1 ≤ norm3 z ∧ norm3 z ≤ span v := by
  have hu : oval v z < 2 := lt_of_not_ge fun h => hz (slope_right (t := oval v z-1) (by linarith))
  refine ⟨le_of_not_gt fun h => ?_,oval_bound hv hu.le⟩
  apply hz
  exact slope_left (sub_nonpos.mpr ((oval_le v z).trans ((norm3_small _).mp h).le))

lemma rim_compact (hv : a2 v < 1) : HasCompactSupport (rim v) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (span v))
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (norm3_sup z).trans (rim_bounds hv hz).2

lemma shield_compact (hv : a2 v < 1) : HasCompactSupport (shield v) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Vel) (span v))
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  apply (norm3_sup z).trans
  apply oval_bound hv
  by_contra! h
  apply hz
  unfold shield θ
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ oval v z-1),sub_self]

lemma rim_total (hv : a2 v < 1) : 0 < ∫ z, rim v z := by
  have hi := (rim_smooth v).continuous.integrable_of_hasCompactSupport
    (μ := volume) (rim_compact hv)
  by_contra! hh
  have hz := (integral_eq_zero_iff_of_nonneg (rim_nonneg v) hi).mp
    (le_antisymm hh (integral_nonneg (rim_nonneg v)))
  have he := Measure.eq_of_ae_eq hz (rim_smooth v).continuous continuous_const
  obtain ⟨t,ht,ht'⟩ := slope_peak
  let c := defect v+(v 0)^2
  have hc : 0 < c := add_pos_of_pos_of_nonneg (defect_pos hv) (sq_nonneg _)
  let r := Real.sqrt ((t+1)/c)
  have hr : r^2 = (t+1)/c := Real.sq_sqrt (div_nonneg (by linarith [ht.1]) hc.le)
  let z := r • ek 0
  have h₁ : a2 z = r^2 := by simp [z,a2,ek,Pi.single_apply,ite_pow]
  have h₂ : dot v z = v 0*r := by simp [z,dot,ek,Pi.single_apply]
  have hq : oval v z - 1 = t := by
    rw [oval,h₁,h₂,mul_pow,← add_mul,show defect v+v 0 ^2 = c from rfl,hr,mul_div_cancel₀ _ hc.ne']
    ring
  have he' : rim v z = 0 := congrFun he z
  rw [rim,hq,ht'] at he'
  norm_num at he'

end Gravity.QEI.Near

/-! Compact tests at an arbitrary scale. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def stretch (a : Vel) (r : ℝ) (z : Vel) := a + r • z

lemma stretch_smooth (a : Vel) (r : ℝ) : ContDiff ℝ 1 (stretch a r) :=
  by unfold stretch; fun_prop

lemma stretch_int (f : Vel → ℝ) (a : Vel) (hr : 0 < r) :
    r^3*(∫ z, f (stretch a r z)) = ∫ y, f y := by
  unfold stretch
  rw [Measure.integral_comp_smul volume (fun z => f (a+z)) r,integral_add_left_eq_self f a,
    show Module.finrank ℝ Vel = 3 by simp [Vel],abs_inv,abs_pow,smul_eq_mul,abs_of_pos hr,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

lemma stretch_d {f : Vel → ℝ} (hf : ContDiff ℝ 1 f) (a : Vel) (r : ℝ) (k : Fin 3) (z : Vel) :
    D (ek k) (fun u => f (stretch a r u)) z = r * D (ek k) f (stretch a r z) := by
  have he (t : ℝ) : stretch a r (z+t • ek k) = stretch a r z + t • (r • ek k) := by
    rw [stretch,smul_add,smul_comm r t,← add_assoc,stretch]
  have hd := D.path (hf.comp (stretch_smooth a r)) (ek k) z
  simp only [Function.comp_def,he] at hd
  refine (hd.unique (D.path hf (r • ek k) _)).trans ?_
  rw [D,map_smul,smul_eq_mul]
  rfl

def action (S : Tensor) (n : ℕ) (v : Vel) (φ : Vel → ℝ) (z b : Vel) :=
  ∑ k, D (ek k) φ z * current S n v k b

lemma action_int (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) {φ : Vel → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (a : Vel) (r : ℝ) :
    Integrable (fun z => action S n v φ z (stretch a r z)) := by
  apply integrable_finsetSum
  intro k _
  exact ((D.cont hφ _).mul ((current_smooth h hv n k).continuous.comp
    (stretch_smooth a r).continuous)).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ (ek k)).mul_right

lemma test_flux (h : C1 S) (hc : Conserved S) (hv : v ∈ Stable S) (n : ℕ)
    {φ : Vel → ℝ} (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (a : Vel) (r : ℝ) :
    (∫ z, action S n v φ z (stretch a r z)) =
    ∫ z, r*φ z*((n:ℝ)*row S (n-1) v 0 (stretch a r z)) := by
  let f (k : Fin 3) (z : Vel) := φ z * current S n v k (stretch a r z)
  have hf (k : Fin 3) : ContDiff ℝ 1 (f k) :=
    hφ.mul ((current_smooth h hv n k).comp (stretch_smooth a r))
  have hs (k : Fin 3) : HasCompactSupport (f k) := hk.mul_right
  have hz : (∫ z, ∑ k, D (ek k) (f k) z) = 0 := by
    rw [integral_finsetSum _ (fun k _ => D.integrable volume (hf k) (hs k) _)]
    simp_rw [D.zero volume (hf _) (hs _),Finset.sum_const_zero]
  have he (z : Vel) : ∑ k, D (ek k) (f k) z = action S n v φ z (stretch a r z) -
      r*φ z*((n:ℝ)*row S (n-1) v 0 (stretch a r z)) := by
    have hh (k : Fin 3) : D (ek k) (f k) z = D (ek k) φ z * current S n v k (stretch a r z) +
        r*φ z*D (ek k) (current S n v k) (stretch a r z) := by
      unfold f
      have hu : ContDiff ℝ 1 (fun z => current S n v k (stretch a r z)) :=
        (current_smooth h hv n k).comp (stretch_smooth a r)
      rw [D.mul hφ hu,stretch_d (current_smooth h hv n k)]
      ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,div_current h hc hv,action]
    ring
  have hi : Integrable (fun z => r*φ z*((n:ℝ)*row S (n-1) v 0 (stretch a r z))) :=
    ((continuous_const.mul hφ.continuous).mul (continuous_const.mul
      ((row_smooth h hv (n-1) _).continuous.comp (stretch_smooth a r).continuous))).integrable_of_hasCompactSupport hk.mul_left.mul_right
  simp_rw [he] at hz
  rw [integral_sub (action_int h hv n hφ hk a r) hi] at hz
  exact sub_eq_zero.mp hz

lemma expand_D (z : Vel) (f : Vel → ℝ) (b : Vel) :
    D z f b = ∑ k, z k * D (ek k) f b := by
  have he : z = ∑ k, z k • ek k := by
    ext i
    simp [Finset.sum_apply,ek,Pi.single_apply]
  unfold D
  conv_lhs => rw [he,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul,smul_eq_mul]

end Gravity.QEI.Near

/-! No appeal to elliptic regularity. At each moment order the
preceding equation gives a conserved current. Its vanishing flux
through the adapted shells yields an exact mean-value formula. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def Patch (S : Tensor) : Set Vel := Stable S ∩ interior {v | nonnegative S v}

lemma patch_open (S : Tensor) : IsOpen (Patch S) := (stable_open S).inter isOpen_interior

def ZeroRay (S : Tensor) (n : ℕ) :=
  ∀ v ∈ Patch S, ∀ b, rayMoment S n v b = 0

def Spent (S : Tensor) (n : ℕ) :=
  ∀ v ∈ Patch S, ∀ b, (n:ℝ)*row S (n-1) v 0 b = 0

lemma ZeroRay.gradient (hn : ZeroRay S n) (h : C1 S) (hs : Symmetric S)
    (hv : v ∈ Patch S) (b : Vel) (k : Fin 3) :
    D (ek k) (rayMoment S (n+1) v) b = -2 * row S n v k.succ b := by
  have he : (fun u => rayMoment S n u b) =ᶠ[𝓝 v] fun _ => (0:ℝ) :=
    by filter_upwards [(patch_open S).mem_nhds hv] with u hu using hn u hu b
  have hd := motion h hs hv.1 n b k
  have hz : D (ek k) (fun u => rayMoment S n u b) v = 0 := by
    unfold D
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  linarith

lemma ZeroRay.spent (hn : ZeroRay S n) (hn' : ZeroRay S (n+1)) (h : C1 S)
    (hs : Symmetric S) : Spent S (n+1) := by
  intro v hv b
  have hz : rayMoment S (n+1) v = fun _ => (0:ℝ) := funext (hn' v hv)
  have he (k : Fin 3) : row S n v k.succ b = 0 := by
    have hg := hn.gradient h hs hv b k
    rw [hz,Dconst] at hg
    linarith
  have h₀ := hn v hv b
  simp [dot_value,dot,lower,he] at h₀
  simp [h₀]

lemma z_current (S : Tensor) (n : ℕ) (v b z : Vel) :
    ∑ k, z k * current S n v k b =
    dot z (lower S n v b) + dot v z * row S n v 0 b := by
  unfold current
  rw [dot_comm v z]
  simp only [dot,lower,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

lemma v_current (S : Tensor) (n : ℕ) (v b : Vel) :
    ∑ k, v k * current S n v k b =
    rayMoment S n v b - defect v*row S n v 0 b := by
  rw [z_current,dot_self,dot_value,defect]
  ring

lemma ZeroRay.action_eq (hn : ZeroRay S n) (h : C1 S) (hs : Symmetric S)
    (hv : v ∈ Patch S) (z b : Vel) :
    action S n v (shield v) z b = defect v*(rim v z * D z (rayMoment S (n+1) v) b) := by
  have h₁ : D z (rayMoment S (n+1) v) b = -2 * dot z (lower S n v b) := by
    rw [expand_D,dot,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hn.gradient h hs hv,lower]; ring
  have h₂ : action S n v (shield v) z b =
      -2 * rim v z * (defect v * (∑ k, z k * current S n v k b) +
        dot v z * (∑ k, v k * current S n v k b)) := by
    rw [action,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [shield_d]; ring
  rw [h₂,v_current,z_current,hn v hv,h₁]
  ring

def sample (S : Tensor) (n : ℕ) (v a : Vel) (r : ℝ) (z : Vel) :=
  rim v z * rayMoment S n v (stretch a r z)

def mean (S : Tensor) (n : ℕ) (v a : Vel) (r : ℝ) :=
  ∫ z, sample S n v a r z

lemma sample_smooth (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a : Vel) :
    ContDiff ℝ 1 (sample S n v a).uncurry :=
  ((rim_smooth v).comp contDiff_snd).mul ((rayMoment_smooth h hv n).comp
    (contDiff_const.add (contDiff_fst.smul contDiff_snd)))

lemma sample_local (hv : v ∈ Stable S) (n : ℕ) (a : Vel) (r : ℝ) :
    Local (sample S n v a) r := by
  refine ⟨tsupport (rim v),rim_compact hv.1,Eventually.of_forall fun x z hz => ?_⟩
  have he : rim v z = 0 := by
    by_contra ht
    exact hz (subset_tsupport _ ht)
  rw [sample,he,zero_mul]

lemma sample_slope (h : C1 S) (hv : v ∈ Stable S) (n : ℕ) (a z : Vel) (r : ℝ) :
    D 1 (fun s => sample S n v a s z) r =
      rim v z * D z (rayMoment S n v) (stretch a r z) := by
  have hs : HasDerivAt (fun s => stretch a s z) z r := by
    simpa [stretch] using ((hasDerivAt_id' r).smul_const z).const_add a
  have hh := (((rayMoment_smooth h hv n).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt
    r hs).const_mul (rim v z)
  exact hh.deriv

lemma mean_slope (hn : ZeroRay S n) (hp : Spent S n) (h : C1 S) (hs : Symmetric S)
    (hc : Conserved S) (hv : v ∈ Patch S) (a : Vel) (r : ℝ) :
    deriv (mean S (n+1) v a) r = 0 := by
  have hh := test_flux h hc hv.1 n (shield_smooth v) (shield_compact hv.1.1) a r
  have he (z : Vel) : action S n v (shield v) z (stretch a r z) =
      defect v * D 1 (fun s => sample S (n+1) v a s z) r := by
    rw [hn.action_eq h hs hv,sample_slope h hv.1]
  simp_rw [he,hp v hv,mul_zero] at hh
  rw [integral_const_mul,integral_zero] at hh
  change D 1 (fun r => ∫ z, sample S (n+1) v a r z) r = 0
  rw [(sample_local hv.1 (n+1) a r).derive volume (sample_smooth h hv.1 _ _)]
  exact (mul_eq_zero.mp hh).resolve_left (defect_pos hv.1.1).ne'

lemma mean_value (hn : ZeroRay S n) (hp : Spent S n) (h : C1 S) (hs : Symmetric S)
    (hc : Conserved S) (hv : v ∈ Patch S) (a : Vel) (r : ℝ) :
    mean S (n+1) v a r = (∫ z, rim v z) * rayMoment S (n+1) v a := by
  have hd : Differentiable ℝ (mean S (n+1) v a) :=
    fun s => ((sample_local hv.1 _ a s).smooth volume (sample_smooth h hv.1 _ _)).differentiableAt one_ne_zero
  rw [is_const_of_deriv_eq_zero hd (mean_slope hn hp h hs hc hv a) r 0]
  simp [mean,sample,stretch,integral_mul_const]

end Gravity.QEI.Near

/-! The zeroth moment in a ball is the sum of two fluxes through
a fixed-width annulus after rescaling. This is the only order at
which the sign assumption will enter. -/

noncomputable section
namespace Gravity.QEI.Near

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}


def budget (S : Tensor) (v : Vel) (r : ℝ) (z : Vel) :=
  shield 0 z * rayMoment S 0 v (stretch 0 r z)

def loss (S : Tensor) (v : Vel) (r : ℝ) (z : Vel) :=
  defect v/r * action S 1 v (shield 0) z (stretch 0 r z) -
  dot v z * action S 0 v (shield 0) z (stretch 0 r z)

lemma rest_lt : a2 0 < 1 := by simp [a2]

lemma action_dot (S : Tensor) (v z b : Vel) :
    action S 0 v (fun z => shield 0 z * dot v z) z b =
    dot v z * action S 0 v (shield 0) z b +
    shield 0 z * (rayMoment S 0 v b - defect v*row S 0 v 0 b) := by
  rw [← v_current,action,action,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [D.mul (shield_smooth 0) (dot_smooth v),dot_d]
    ring

lemma budget_int (h : C1 S) (hv : v ∈ Stable S) (r : ℝ) : Integrable (budget S v r) :=
  ((shield_smooth 0).continuous.mul ((rayMoment_smooth h hv 0).continuous.comp
    (stretch_smooth 0 r).continuous)).integrable_of_hasCompactSupport
      (shield_compact rest_lt).mul_right

lemma loss_identity (h : C1 S) (hc : Conserved S) (hv : v ∈ Stable S) (hr : 0 < r) :
    (∫ z, loss S v r z) = ∫ z, budget S v r z := by
  let ψ := fun z => shield 0 z * dot v z
  let g := fun z => action S 0 v ψ z (stretch 0 r z)
  let f := fun z => action S 1 v (shield 0) z (stretch 0 r z)
  let j := fun z => r*shield 0 z*row S 0 v 0 (stretch 0 r z)
  have hψ : ContDiff ℝ 1 ψ := (shield_smooth 0).mul (dot_smooth v)
  have hk : HasCompactSupport ψ := (shield_compact rest_lt).mul_right
  have hg : (∫ z, g z) = 0 := by
    simpa [g] using test_flux h hc hv 0 hψ hk 0 r
  have hf : (∫ z, f z) = ∫ z, j z := by
    simpa [f,j] using test_flux h hc hv 1 (shield_smooth 0) (shield_compact rest_lt) 0 r
  have ig : Integrable g := action_int h hv _ hψ hk _ _
  have if' : Integrable f := action_int h hv _ (shield_smooth 0) (shield_compact rest_lt) _ _
  have ij : Integrable j :=
    ((continuous_const.mul (shield_smooth 0).continuous).mul
      ((row_smooth h hv 0 0).continuous.comp (stretch_smooth 0 r).continuous)).integrable_of_hasCompactSupport
        (shield_compact rest_lt).mul_left.mul_right
  have he (z : Vel) :
      loss S v r z = budget S v r z + (defect v/r * (f z-j z) - g z) := by
    unfold loss budget f j g ψ
    rw [action_dot]
    field_simp
    ring
  simp_rw [he]
  have ip : Integrable (fun z => defect v/r * (f z-j z)) :=
    (if'.sub ij).const_mul _
  have is : Integrable (fun z => defect v/r * (f z-j z) - g z) := ip.sub ig
  rw [integral_add (budget_int h hv r) is,integral_sub ip ig,integral_const_mul,
    integral_sub if' ij,hf,hg]
  ring

lemma shield_bound (v z : Vel) : shield v z ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

lemma localize (h : C1 S) (hv : v ∈ Stable S)
    (hp : ∀ b, 0 ≤ rayMoment S 0 v b) (a : Vel)
    (hr : norm3 a + span 0 ≤ r) :
    (∫ z, shield 0 z * rayMoment S 0 v (a+z)) ≤ r^3*(∫ z, budget S v r z) := by
  have hr' : 0 < r := by linarith [span_le rest_lt,norm3_nonneg a]
  let f := fun y : Vel => shield 0 (r⁻¹ • y) * rayMoment S 0 v y
  have he (z : Vel) : budget S v r z = f (stretch 0 r z) := by
    simp [f,budget,stretch,hr'.ne']
  have hi : Integrable f := by
    apply (integrable_comp_smul_iff volume f hr'.ne').mp
    have hu := budget_int h hv r
    simp_rw [show budget S v r = fun z => f (stretch 0 r z) from funext he,stretch,zero_add] at hu
    exact hu
  have hj : Integrable (fun z => shield 0 z * rayMoment S 0 v (a+z)) :=
    ((shield_smooth 0).continuous.mul ((rayMoment_smooth h hv 0).continuous.comp
      (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        (shield_compact rest_lt).mul_right
  simp_rw [he]
  rw [stretch_int f 0 hr',← integral_add_left_eq_self f a]
  apply integral_mono hj (hi.comp_add_left a)
  intro z
  change _ ≤ f (a+z)
  unfold f
  apply mul_le_mul_of_nonneg_right _ (hp (a+z))
  by_cases hh : shield 0 z = 0
  · rw [hh]
    exact shield_nonneg _ _
  have hu : oval 0 z ≤ 2 := by
    by_contra! h'
    apply hh
    unfold shield θ
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ oval 0 z-1),sub_self]
  have hw : norm3 (r⁻¹ • (a+z)) ≤ 1 := by
    rw [norm3_mul,abs_inv,abs_of_pos hr',inv_mul_le_iff₀ hr',mul_one]
    exact (norm3_add a z).trans ((add_le_add_right (oval_bound rest_lt hu) _).trans hr)
  exact (shield_bound _ _).trans_eq (shield_core hw _).symm

end Gravity.QEI.Near
