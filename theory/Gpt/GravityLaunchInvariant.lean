import Gpt.GravityLaunchGauge
import Gpt.GravityAuditPlaneQuad
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
The transverse-radial curvature endomorphism factors through the
screen. Both traces are therefore computed without choosing
a preferred tangent vector in a proposed isometry.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}

def project (k : Point n) : Point n →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := wedgeU x k
  map_add' x y := by funext i; simp [wedgeU,trans]; ring
  map_smul' c x := by funext i; simp [wedgeU,trans]; ring

def raise (k : Point n) : (Fin n → ℝ) →ₗ[ℝ] Point n where
  toFun y := co 0 (trans k ⬝ᵥ y) (k u • y)
  map_add' x y := by funext i; cases i <;> simp [co,dotProduct_add,mul_add]
  map_smul' c x := by funext i; cases i <;> simp [co,dotProduct_smul]; ring

def radial (M : Mat n) (k : Point n) : Module.End ℝ (Point n) :=
  (raise k).comp (M.mulVecLin.comp (project k))

theorem pair_separates (D : ℝ → Mat n) (p : Point n) (a b : Point n)
    (h : ∀ x, pair (g D) p x a = pair (g D) p x b) : a = b := by
  have hu := h (co 0 1 0)
  have hv := h (co 1 0 0)
  simp [pair_formula,trans_co,co] at hu hv
  funext i
  cases i with
  | u => linarith
  | v => rw [hu] at hv; linarith
  | w i =>
    have hh := h (co 0 0 (Pi.single i 1))
    simpa [pair_formula,trans_co,co,trans] using hh

theorem radial_pair (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k x y : Point n) :
    pair (g D) p x (radial (D (p u)) k y) =
      curvatureForm (g D) (inverse D) p x k y k := by
  rw [curvature_form hd hs,pair_formula]
  let z := D (p u) *ᵥ wedgeU y k
  change _ * x u * 0 - x u * (trans k ⬝ᵥ z) - x v * 0 + trans x ⬝ᵥ (k u • z) =
    (k u • trans x - x u • trans k) ⬝ᵥ z
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem commute (k : Point n) (M : Mat n) :
    (M.mulVecLin.comp (project k)).comp (raise k) = (k u)^2 • M.mulVecLin := by
  apply LinearMap.ext
  intro x
  change M *ᵥ (k u • (k u • x) - (0:ℝ) • trans k) = (k u)^2 • (M *ᵥ x)
  rw [zero_smul,sub_zero,smul_smul,← sq,mulVec_smul]

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}

theorem trace_radial (M : Mat n) (k : Point n) :
    LinearMap.trace ℝ _ (radial M k) = (k u)^2 * M.trace := by
  rw [radial,LinearMap.trace_comp_comm',commute,map_smul,smul_eq_mul,trace_mulVecLin_eq]

theorem square_radial (M : Mat n) (k : Point n) :
    (radial M k).comp (radial M k) = (k u)^2 • radial (M*M) k := by
  apply LinearMap.ext
  intro z
  have hh : project k (raise k (M *ᵥ project k z)) = (k u)^2 • (M *ᵥ project k z) := by
    change k u • (k u • (M *ᵥ project k z)) - (0:ℝ) • trans k = _
    rw [zero_smul,sub_zero,smul_smul,sq]
  simp only [radial,LinearMap.comp_apply,Matrix.mulVecLin_apply,LinearMap.smul_apply,hh,
    map_smul,Matrix.mulVec_mulVec]

theorem trace_square (M : Mat n) (k : Point n) :
    LinearMap.trace ℝ _ ((radial M k).comp (radial M k)) = (k u)^4 * (M*M).trace := by
  rw [square_radial,map_smul,smul_eq_mul,trace_radial]
  ring

def density (D : ℝ → Mat n) (p k : Point n) :=
  pair (fun p i j => ricci (g D) (inverse D) p i j) p k k

theorem trace_density (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm) (p k : Point n) :
    LinearMap.trace ℝ _ (radial (D (p u)) k) = density D p k := by
  have he : (fun p i j => ricci (g D) (inverse D) p i j) =
      radiation (fun t => (D t).trace) := by
    funext p i j
    exact ricci_profile hd hs p i j
  rw [trace_radial,density,he,radiation_pair]
  ring

def index (M : Mat n) : ℝ := (M*M).trace / (M.trace)^2

theorem normalized_trace (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (p k : Point n) (hp : density D p k ≠ 0) :
    LinearMap.trace ℝ _ ((radial (D (p u)) k).comp (radial (D (p u)) k)) /
      (density D p k)^2 = index (D (p u)) := by
  rw [← trace_density hd hs,trace_radial] at hp
  have hh := left_ne_zero_of_mul hp
  have h₀ : k u ≠ 0 := fun h => hh (by rw [h]; norm_num)
  have ht := right_ne_zero_of_mul hp
  rw [trace_square,← trace_density hd hs,trace_radial,index]
  field_simp

def Equivalent (D E : ℝ → Mat n) (p q : Point n) : Prop :=
  ∃ e : Point n ≃ₗ[ℝ] Point n,
    (∀ x y, pair (g D) p x y = pair (g E) q (e x) (e y)) ∧
    ∀ x y z t, curvatureForm (g D) (inverse D) p x y z t =
      curvatureForm (g E) (inverse E) q (e x) (e y) (e z) (e t)

theorem conjugate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (he : Differentiable ℝ E) (ht : ∀ t, (E t).IsSymm)
    (e : Point n ≃ₗ[ℝ] Point n)
    (hg : ∀ x y, pair (g D) p x y = pair (g E) q (e x) (e y))
    (hr : ∀ x y z t, curvatureForm (g D) (inverse D) p x y z t =
      curvatureForm (g E) (inverse E) q (e x) (e y) (e z) (e t))
    (k : Point n) : e.conj (radial (D (p u)) k) = radial (E (q u)) (e k) := by
  apply LinearMap.ext
  intro y
  obtain ⟨y,rfl⟩ := e.surjective y
  apply pair_separates E q
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  rw [← hg,radial_pair hd hs,radial_pair he ht,hr]

set_option maxHeartbeats 450000 in
theorem Equivalent.index_eq (h : Equivalent D E p q)
    (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (he : Differentiable ℝ E) (ht : ∀ t, (E t).IsSymm)
    (hp : (D (p u)).trace ≠ 0) : index (D (p u)) = index (E (q u)) := by
  obtain ⟨e,hg,hr⟩ := h
  let k := Plane.tangent n
  let A := radial (D (p u)) k
  let B := radial (E (q u)) (e k)
  have h₁ : e.conj A = B := conjugate hd hs he ht e hg hr k
  have h₂ : e.conj (A.comp A) = B.comp B := by
    rw [← h₁]
    apply LinearMap.ext
    intro x
    simp [LinearEquiv.conj_apply]
  have hi : density D p k ≠ 0 := by
    rw [← trace_density hd hs,trace_radial]
    simpa [k,Plane.tangent,co] using hp
  have hj : density E q (e k) = density D p k := by
    rw [← trace_density he ht,← trace_density hd hs]
    change LinearMap.trace ℝ _ B = LinearMap.trace ℝ _ A
    rw [← h₁,LinearMap.trace_conj']
  have hu : density E q (e k) ≠ 0 := by rwa [hj]
  rw [← normalized_trace hd hs p k hi,← normalized_trace he ht q (e k) hu]
  change LinearMap.trace ℝ _ (A.comp A) / _ = LinearMap.trace ℝ _ (B.comp B) / _
  rw [hj,← h₂,LinearMap.trace_conj']

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {M : Mat 2} {t s κ ε : ℝ} {S : Set (FieldVec 2)} {f : ℝ → ℝ} {p q : Point 2}

theorem trace_split (M : Mat 2) :
    (M*M).trace = (freePart M * freePart M).trace + M.trace^2/2 := by
  rw [freePart_apply,halfTrace_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,Matrix.one_mul]
  simp [trace_sub,trace_smul,trace_one]
  ring

theorem index_offset (M : Mat 2) (t : ℝ) (hp : 0 < 2+t*M.trace) :
    index (Seventh.offset M t) = 1/2 + (t/(2+t*M.trace))^2*(freePart M*freePart M).trace := by
  rw [index,trace_split,offset_free,offset_trace,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

theorem trace_nonzero (hs : M.IsSymm) (hw : freePart M ≠ 0) :
    (freePart M * freePart M).trace ≠ 0 := by
  have he : (freePart M)ᴴ = freePart M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,(free_symm hs).eq]
  intro hh
  apply hw
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rwa [he])

theorem reciprocal (hs : M.IsSymm) (hw : freePart M ≠ 0)
    (ht : 0 < t) (hu : 0 ≤ s)
    (hp : 0 < 2+t*M.trace) (hq : 0 < 2+(-s)*M.trace)
    (h : index (Seventh.offset M t) = index (Seventh.offset M (-s))) :
    0 < s ∧ 1/s = 1/t + M.trace := by
  rw [index_offset M t hp,index_offset M (-s) hq,neg_div,neg_sq] at h
  have he := mul_right_cancel₀ (trace_nonzero hs hw) (add_left_cancel h)
  have heq : t/(2+t*M.trace) = s/(2+(-s)*M.trace) :=
    (sq_eq_sq₀ (by positivity) (div_nonneg hu hq.le)).mp he
  have hu' : 0 < s := (div_pos_iff_of_pos_right hq).mp (heq ▸ div_pos ht hp)
  rw [div_eq_div_iff hp.ne' hq.ne'] at heq
  refine ⟨hu',?_⟩
  field_simp
  linear_combination heq/2

theorem constant_distinct (hs : M.IsSymm) (hw : freePart M ≠ 0) (hn : M.trace ≠ 0)
    (ht : 0 < t) (hp : |t*M.trace| < 1) (p q : Point 2) :
    ¬ Equivalent (fun _ => Seventh.offset M t) (fun _ => Seventh.offset M (-t)) p q := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
  have h₃ : 0 < 2+t*M.trace := by linarith
  have h₄ : 0 < 2+(-t)*M.trace := by linarith
  intro hx
  have hh := hx.index_eq (differentiable_const _) (fun _ => offset_symm hs _)
    (differentiable_const _) (fun _ => offset_symm hs _)
    (by rw [offset_trace]; exact h₃.ne')
  exact hn (left_eq_add.mp (reciprocal hs hw ht ht.le h₃ h₄ hh).2)

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {M : Mat 2} {t s κ ε : ℝ} {S : Set (FieldVec 2)} {f : ℝ → ℝ} {p q : Point 2}

/-- No map of base points need be chosen coherently. -/
def SameCurvatureTypes (D E : Tide) : Prop :=
  (∀ p, ∃ q, Equivalent D E p q) ∧ (∀ q, ∃ p, Equivalent D E p q)

theorem excludes_shift {U : Set ℝ} (hn : U.Nonempty) (hp : ∀ t ∈ U, 0 < t)
    (ht : 0 < s) (h : ∀ t ∈ U, t-s ∈ U) : False := by
  have hb : BddBelow U := ⟨0,fun _ hu => (hp _ hu).le⟩
  obtain ⟨x,hx,hx'⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right (sInf U) ht)
  linarith [csInf_le hb (h x hx)]

set_option maxHeartbeats 480000 in
theorem index_distinct (hs : M.IsSymm) (hw : freePart M ≠ 0) (hn : M.trace ≠ 0)
    (ht : ∀ t, 0 ≤ f t)
    (hp : ∀ t, |f t*M.trace| < 1) (hx : ∃ t, 0 < f t) :
    ¬ ((∀ x, ∃ y, index (Seventh.offset M (f x)) = index (Seventh.offset M (-f y))) ∧
      (∀ y, ∃ x, index (Seventh.offset M (f x)) = index (Seventh.offset M (-f y)))) := by
  let U := {r : ℝ | ∃ t, 0 < f t ∧ r = 1/f t}
  have hU : U.Nonempty := by
    obtain ⟨t,hu⟩ := hx
    exact ⟨_,t,hu,rfl⟩
  have hu : ∀ r ∈ U, 0 < r := by
    rintro r ⟨t,hi,rfl⟩
    exact one_div_pos.mpr hi
  have h₁ (x : ℝ) : 0 < 2+f x*M.trace := by linarith [(abs_lt.mp (hp x)).1]
  have h₂ (x : ℝ) : 0 < 2+(-f x)*M.trace := by linarith [(abs_lt.mp (hp x)).2]
  rintro ⟨hl,hr⟩
  rcases hn.lt_or_gt with hneg|hpos
  · apply excludes_shift hU hu (neg_pos.mpr hneg)
    rintro r ⟨t,hx',rfl⟩
    obtain ⟨q,hq⟩ := hl t
    obtain ⟨hq',hv⟩ := reciprocal hs hw hx' (ht q) (h₁ _) (h₂ _) hq
    exact ⟨q,hq',by linarith⟩
  apply excludes_shift hU hu hpos
  rintro r ⟨t,hx',rfl⟩
  obtain ⟨p,hp'⟩ := hr t
  have heq : index (Seventh.offset M (f p)) = index (Seventh.offset M (-f t)) := hp'
  have hv : 0 < f p := by
    by_contra! h
    have hz := le_antisymm h (ht _)
    rw [index_offset M _ (h₁ _),index_offset M _ (h₂ _)] at heq
    have hi' := mul_right_cancel₀ (trace_nonzero hs hw) (add_left_cancel heq)
    rw [hz,zero_div,zero_pow (by decide : 2 ≠ 0)] at hi'
    exact pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr hx'.ne') (h₂ t).ne') hi'.symm
  obtain ⟨_,hv'⟩ := reciprocal hs hw hv hx'.le (h₁ _) (h₂ _) heq
  exact ⟨p,hv,by linarith⟩

set_option maxHeartbeats 480000 in
theorem global_distinct (hs : M.IsSymm) (hw : freePart M ≠ 0) (hn : M.trace ≠ 0)
    (hf : Differentiable ℝ f) (ht : ∀ t, 0 ≤ f t)
    (hp : ∀ t, |f t*M.trace| < 1) (hx : ∃ t, 0 < f t) :
    ¬ SameCurvatureTypes (perturb M f) (perturb M (-f)) := by
  have hd : Differentiable ℝ (perturb M f) := differentiable_const _ |>.add
    (hf.smul (differentiable_const _))
  have he : Differentiable ℝ (perturb M (-f)) := differentiable_const _ |>.add
    (hf.neg.smul (differentiable_const _))
  have hi {p q : Point 2} (heq : Equivalent (perturb M f) (perturb M (-f)) p q) :
      index (Seventh.offset M (f (p u))) = index (Seventh.offset M (-f (q u))) :=
    heq.index_eq hd (fun _ => offset_symm hs _) he (fun _ => offset_symm hs _)
      (by rw [perturb,offset_trace]; exact (show 0 < 2+f (p u)*M.trace by linarith [(abs_lt.mp (hp (p u))).1]).ne')
  rintro ⟨hl,hr⟩
  apply index_distinct hs hw hn ht hp hx
  constructor
  · intro x
    obtain ⟨q,hq⟩ := hl (axis 2 x)
    refine ⟨q u,?_⟩
    simpa only [axis,co] using hi (p := axis 2 x) (q := q) hq
  intro y
  obtain ⟨p,hp'⟩ := hr (axis 2 y)
  refine ⟨p u,?_⟩
  simpa only [axis,co] using hi (p := p) (q := axis 2 y) hp'

end Gravity.Plane.Invariant
end

/-!
Coordinate proof of the required metric naturality. The profile is
the only variable component of the metric. Only the transverse second
derivative contributes to the antisymmetrized derivative of the
connection of the first kind.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}

def line (p x : Point n) (t : ℝ) : Point n := p + t • x

@[simp] theorem line_zero (p x : Point n) : line p x 0 = p := by simp [line]

theorem line_derivative (p x : Point n) : HasDerivAt (line p x) x 0 := by
  have he := ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add p
  rw [one_smul] at he
  exact he

theorem along {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {J : Point n → X} (h : DifferentiableAt ℝ J p) (x : Point n) :
    HasDerivAt (fun t => J (line p x t)) (fderiv ℝ J p x) 0 :=
  (show HasFDerivAt J (fderiv ℝ J p) (line p x 0) by rw [line_zero]; exact h.hasFDerivAt)
    |>.comp_hasDerivAt 0 (line_derivative p x)

abbrev gradient (D : ℝ → Mat n) := fderiv ℝ (profile D)
abbrev hessian (D : ℝ → Mat n) := fderiv ℝ (gradient D)

theorem gradient_trans (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (ha : a u = 0) :
    gradient D p a = -2 * (trans p ⬝ᵥ (D (p u) *ᵥ trans a)) := by
  have hh := along ((profile_smooth hd).differentiable (by simp) p) a
  let v₀ := trans p ⬝ᵥ (D (p u) *ᵥ trans a)
  let v₁ := trans a ⬝ᵥ (D (p u) *ᵥ trans a)
  have he : (fun t => profile D (line p a t)) =
      (fun t : ℝ => profile D p - 2*t*v₀ - t^2*v₁) := by
    funext t
    have hu : line p a t u = p u := by simp [line,ha]
    have hz : trans (line p a t) = trans p + t • trans a := rfl
    simp only [profile,hu,hz,mulVec_add,mulVec_smul,dotProduct_add,add_dotProduct,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,v₀,v₁]
    rw [symm_dot (hs (p u)) (trans a) (trans p),
      dotProduct_comm (D (p u) *ᵥ trans a) (trans p)]
    ring
  rw [he] at hh
  have hi := hasDerivAt_id' (0:ℝ)
  have ht := ((hasDerivAt_const (0:ℝ) (profile D p)).sub
    ((hi.const_mul 2).mul_const v₀)).sub ((hi.pow 2).mul_const v₁)
  change fderiv ℝ (profile D) p a = -2*v₀
  exact (hh.unique ht).trans (by ring)

theorem hessian_trans (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (p : Point n) (ha : a u = 0) (hb : b u = 0) :
    hessian D p a b = -2 * (trans a ⬝ᵥ (D (p u) *ᵥ trans b)) := by
  have hh := along (((profile_smooth hd).fderiv_right (m := 1) (by simp)).differentiable
    (by simp) p) a
  have hi := hh.clm_apply (hasDerivAt_const (0:ℝ) b)
  simp only [map_zero,add_zero] at hi
  let v₀ := trans p ⬝ᵥ (D (p u) *ᵥ trans b)
  let v₁ := trans a ⬝ᵥ (D (p u) *ᵥ trans b)
  have he : (fun t => gradient D (line p a t) b) =
      fun t : ℝ => -2 * (v₀ + t*v₁) := by
    funext t
    rw [gradient_trans hd hs _ hb,show line p a t u = p u by simp [line,ha],
      show trans (line p a t) = trans p + t • trans a by rfl,add_dotProduct,smul_dotProduct]
    rfl
  change HasDerivAt (fun t => gradient D (line p a t) b) (hessian D p a b) 0 at hi
  rw [he] at hi
  have ht := ((((hasDerivAt_id' (0:ℝ)).mul_const v₁).const_add v₀).const_mul (-2))
  exact (hi.unique ht).trans (by ring)

def kos (D : ℝ → Mat n) (p a b c : Point n) :=
  ((gradient D p a*b u + gradient D p b*a u)*c u - gradient D p c*a u*b u)/2

def partialKos (D : ℝ → Mat n) (p d a b c : Point n) :=
  ((hessian D p d a*b u + hessian D p d b*a u)*c u - hessian D p d c*a u*b u)/2

theorem partial_curvature (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (p a b c d : Point n) :
    partialKos D p d a b c - partialKos D p a d b c =
      curvatureForm (g D) (inverse D) p c b d a := by
  have hd' := hd.differentiable (by simp)
  have he : hessian D p d a = hessian D p a d :=
    (profile_smooth hd).contDiffAt.isSymmSndFDerivAt (by simp) d a
  let x := a u • d - d u • a
  let y := c u • b - b u • c
  have hx : x u = 0 := by simp [x,mul_comm]
  have hy : y u = 0 := by simp [y,mul_comm]
  have hi := hessian_trans hd hs p hx hy
  rw [show trans x = wedgeU d a by rfl,show trans y = -wedgeU c b by
    rw [wedgeU,neg_sub]; rfl,mulVec_neg,dotProduct_neg,
    symm_dot (hs _) (wedgeU d a) (wedgeU c b),dotProduct_comm] at hi
  simp only [x,y,map_sub,map_smul,smul_eq_mul] at hi
  change c u * (a u * hessian D p d b - d u * hessian D p a b) -
      b u * (a u * hessian D p d c - d u * hessian D p a c) = _ at hi
  rw [curvature_form hd' hs,partialKos,partialKos,he]
  linear_combination hi/2

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}

theorem trans_add' (x y : Point n) : trans (x+y) = trans x + trans y := rfl
theorem trans_sub' (x y : Point n) : trans (x-y) = trans x - trans y := rfl
theorem trans_smul' (r : ℝ) (x : Point n) : trans (r • x) = r • trans x := rfl

theorem flip (D : ℝ → Mat n) (p x y : Point n) :
    pair (g D) p x y = pair (g D) p y x := by
  rw [pair_formula,pair_formula,dotProduct_comm]
  ring

theorem plus_left (D : ℝ → Mat n) (p x y z : Point n) :
    pair (g D) p (x+y) z = pair (g D) p x z + pair (g D) p y z := by
  simp only [pair_formula,trans_add',Pi.add_apply,add_dotProduct]
  ring

theorem plus_right (D : ℝ → Mat n) (p x y z : Point n) :
    pair (g D) p x (y+z) = pair (g D) p x y + pair (g D) p x z := by
  simp only [pair_formula,trans_add',Pi.add_apply,dotProduct_add]
  ring

theorem kos_flip (D : ℝ → Mat n) (p x y z : Point n) :
    kos D p x y z = kos D p y x z := by unfold kos; ring

def christ (D : ℝ → Mat n) (p a b : Point n) :=
  co 0 (-(gradient D p a*b u + gradient D p b*a u -
    gradient D p (Plane.tangent n)*a u*b u)/2)
    ((a u*b u) • (D (p u) *ᵥ trans p))

theorem lower (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm) (p a b c : Point n) :
    pair (g D) p (christ D p a b) c = kos D p a b c := by
  have hc : (c - c u • Plane.tangent n) u = 0 := by simp [Plane.tangent,co]
  have hi := gradient_trans hd hs p hc
  rw [map_sub,map_smul,smul_eq_mul,trans_sub',trans_smul',
    show trans (Plane.tangent n) = 0 by rfl,smul_zero,sub_zero,
    symm_dot (hs _)] at hi
  rw [pair_formula,kos]
  simp only [christ,trans_co,co,smul_dotProduct,smul_eq_mul]
  linear_combination a u*b u*hi/2

theorem squared (D : ℝ → Mat n) (p a b c d : Point n) :
    pair (g D) p (christ D p a b) (christ D p d c) =
    pair (g D) p (christ D p d b) (christ D p a c) := by
  simp only [pair_formula,christ,trans_co,co,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem compat (D : ℝ → Mat n) (p a b c : Point n) :
    gradient D p a * b u * c u = kos D p a b c + kos D p a c b := by
  unfold kos
  ring

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}

variable {X Y Z P : ℝ → Point n} {x y z : Point n}

theorem trans_rate (hx : HasDerivAt X x 0) :
    HasDerivAt (fun t => trans (X t)) (trans x) 0 :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp hx (w i)

theorem pair_rate (hd : ContDiff ℝ ∞ D) (hp : HasDerivAt P p 0)
    (hx : HasDerivAt X x 0) (hy : HasDerivAt Y y 0) :
    HasDerivAt (fun t => pair (g D) (P t) (X t) (Y t))
      (gradient D (P 0) p * X 0 u * Y 0 u +
        pair (g D) (P 0) x (Y 0) + pair (g D) (P 0) (X 0) y) 0 := by
  have hh : HasDerivAt (fun t => profile D (P t)) (gradient D (P 0) p) 0 :=
    ((profile_smooth hd).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hp
  have ux := hasDerivAt_pi.mp hx u
  have uy := hasDerivAt_pi.mp hy u
  have vx := hasDerivAt_pi.mp hx v
  have vy := hasDerivAt_pi.mp hy v
  simp only [pair_formula]
  apply (((((hh.fun_mul ux).fun_mul uy).fun_sub (ux.fun_mul vy)).fun_sub
    (vx.fun_mul uy)).fun_add (dot_deriv (trans_rate hx) (trans_rate hy))).congr_deriv
  ring

theorem kos_rate (hd : ContDiff ℝ ∞ D) (hp : HasDerivAt P p 0)
    (hx : HasDerivAt X x 0) (hy : HasDerivAt Y y 0) (hz : HasDerivAt Z z 0) :
    HasDerivAt (fun t => kos D (P t) (X t) (Y t) (Z t))
      (partialKos D (P 0) p (X 0) (Y 0) (Z 0) +
        kos D (P 0) x (Y 0) (Z 0) + kos D (P 0) (X 0) y (Z 0) +
        kos D (P 0) (X 0) (Y 0) z) 0 := by
  have hh : HasDerivAt (fun t => gradient D (P t)) (hessian D (P 0) p) 0 :=
    (((profile_smooth hd).fderiv_right (m := 1) (by simp)).differentiable
      (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hp
  have ux := hasDerivAt_pi.mp hx u
  have uy := hasDerivAt_pi.mp hy u
  have uz := hasDerivAt_pi.mp hz u
  unfold kos partialKos
  apply ((((((hh.clm_apply hx).fun_mul uy).fun_add
    ((hh.clm_apply hy).fun_mul ux)).fun_mul uz).fun_sub
      (((hh.clm_apply hz).fun_mul ux).fun_mul uy)).div_const 2).congr_deriv
  ring

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}

abbrev first (F : Point n → Point n) := fderiv ℝ F
abbrev second (F : Point n → Point n) := fderiv ℝ (first F)
abbrev third (F : Point n → Point n) := fderiv ℝ (second F)

def Pullback (D E : ℝ → Mat n) (F : Point n → Point n) (p : Point n) : Prop :=
  ∀ x y, pair (g D) p x y = pair (g E) (F p) (first F p x) (first F p y)

/-- No prior curvature identity, smooth inverse or injectivity is imposed. -/
def Local (D E : ℝ → Mat n) (F : Point n → Point n) (p : Point n) : Prop :=
  ContDiffAt ℝ 3 F p ∧ ∀ᶠ q in 𝓝 p, Pullback D E F q

theorem Local.eventual (h : Local D E F p) : ∀ᶠ q in 𝓝 p, Local D E F q :=
  (h.1.eventually (by simp)).and (eventually_eventually_nhds.mpr h.2)

theorem Local.here (h : Local D E F p) : Pullback D E F p := h.2.self_of_nhds

theorem Pullback.bijective (h : Pullback D E F p) : Function.Bijective (first F p) := by
  have hi : Function.Injective (first F p).toLinearMap := by
    intro x y he
    apply pair_separates D p
    intro z
    rw [h z x,h z y]
    exact congrArg (pair (g E) (F p) (first F p z)) he
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem Local.second_symm (h : Local D E F p) (a b : Point n) :
    second F p a b = second F p b a := h.1.isSymmSndFDerivAt (by norm_num) a b

theorem Local.third_symm (h : Local D E F p) (a b c : Point n) :
    third F p a b c = third F p b a c := by
  have hh : ContDiffAt ℝ 2 (first F) p := h.1.fderiv_right (by norm_num)
  exact congrArg (fun L => L c) (hh.isSymmSndFDerivAt (by simp) a b)

theorem Local.path (h : Local D E F p) (a : Point n) :
    HasDerivAt (fun t => F (line p a t)) (first F p a) 0 :=
  along (h.1.differentiableAt (by simp)) a

theorem Local.tangent_path (h : Local D E F p) (a b : Point n) :
    HasDerivAt (fun t => first F (line p a t) b) (second F p a b) 0 := by
  have hh : ContDiffAt ℝ 2 (first F) p := h.1.fderiv_right (by norm_num)
  have he := (along (hh.differentiableAt (by simp)) a).clm_apply (hasDerivAt_const (0:ℝ) b)
  rw [map_zero,add_zero] at he
  exact he

theorem Local.second_path (h : Local D E F p) (a b c : Point n) :
    HasDerivAt (fun t => second F (line p a t) b c) (third F p a b c) 0 := by
  have hh : ContDiffAt ℝ 2 (first F) p := h.1.fderiv_right (by norm_num)
  have hi : ContDiffAt ℝ 1 (second F) p := hh.fderiv_right (by norm_num)
  have he := ((along (hi.differentiableAt (by simp)) a).clm_apply
    (hasDerivAt_const (0:ℝ) b)).clm_apply (hasDerivAt_const (0:ℝ) c)
  simp only [map_zero,add_zero] at he
  exact he

theorem metric_partial (hd : ContDiff ℝ ∞ D) (p a b c : Point n) :
    HasDerivAt (fun t => pair (g D) (line p a t) b c)
      (gradient D p a * b u * c u) 0 := by
  have hh := pair_rate hd (line_derivative p a) (hasDerivAt_const (0:ℝ) b)
    (hasDerivAt_const (0:ℝ) c)
  apply hh.congr_deriv
  simp [pair_formula,show trans (0 : Point n) = 0 by rfl]

theorem Local.metric (h : Local D E F p) (hd : ContDiff ℝ ∞ D)
    (he : ContDiff ℝ ∞ E) (a b c : Point n) :
    gradient D p a * b u * c u =
    gradient E (F p) (first F p a) * first F p b u * first F p c u +
      pair (g E) (F p) (second F p a b) (first F p c) +
      pair (g E) (F p) (first F p b) (second F p a c) := by
  have hu : Tendsto (line p a) (𝓝 0) (𝓝 p) := by
    simpa only [line_zero] using (line_derivative p a).continuousAt.tendsto
  have hv := pair_rate he (h.path a) (h.tangent_path a b) (h.tangent_path a c)
  simp only [line_zero] at hv
  apply (metric_partial hd p a b c).unique (hv.congr_of_eventuallyEq _)
  filter_upwards [hu.eventually h.2] with t ht
  exact ht b c

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


set_option maxHeartbeats 450000 in
theorem Local.kos_rule (h : Local D E F p) (hd : ContDiff ℝ ∞ D)
    (he : ContDiff ℝ ∞ E) (a b c : Point n) :
    kos D p a b c =
      kos E (F p) (first F p a) (first F p b) (first F p c) +
      pair (g E) (F p) (second F p a b) (first F p c) := by
  have h₁ := h.metric hd he a b c
  have h₂ := h.metric hd he b a c
  have h₃ := h.metric hd he c a b
  rw [flip E _ (first F p b) (second F p a c)] at h₁
  rw [h.second_symm b a,flip E _ (first F p a) (second F p b c)] at h₂
  rw [h.second_symm c a,h.second_symm c b,flip E _ (first F p a) (second F p b c)] at h₃
  unfold kos
  linear_combination (h₁ + h₂ - h₃)/2

theorem Local.christ_rule (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (a b : Point n) :
    first F p (christ D p a b) =
      christ E (F p) (first F p a) (first F p b) + second F p a b := by
  apply pair_separates E (F p)
  intro z
  obtain ⟨c,rfl⟩ := h.here.bijective.2 z
  rw [← h.here,flip D,lower hd hs,h.kos_rule hd he,
    flip E _ (first F p c),plus_left,lower he ht]

set_option maxHeartbeats 750000 in
theorem Local.cross (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (a b c d : Point n) :
    kos E (F p) (first F p a) (first F p b) (second F p d c) +
      kos E (F p) (first F p d) (first F p c) (second F p a b) +
      pair (g E) (F p) (second F p a b) (second F p d c) =
    kos E (F p) (first F p d) (first F p b) (second F p a c) +
      kos E (F p) (first F p a) (first F p c) (second F p d b) +
      pair (g E) (F p) (second F p d b) (second F p a c) := by
  have eq := squared D p a b c d
  rw [h.here _ _,h.here _ _] at eq
  simp only [h.christ_rule hd hs he ht,plus_left,plus_right] at eq
  rw [squared E,flip E _ (second F p a b) (christ _ _ _ _),
    flip E _ (second F p d b) (christ _ _ _ _)] at eq
  simp only [lower he ht] at eq
  linear_combination eq

theorem kos_partial (hd : ContDiff ℝ ∞ D) (p d a b c : Point n) :
    HasDerivAt (fun t => kos D (line p d t) a b c) (partialKos D p d a b c) 0 := by
  have hh := kos_rate hd (line_derivative p d) (hasDerivAt_const (0:ℝ) a)
    (hasDerivAt_const (0:ℝ) b) (hasDerivAt_const (0:ℝ) c)
  apply hh.congr_deriv
  simp [kos]

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


set_option maxHeartbeats 600000 in
theorem Local.partial_rule (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (he : ContDiff ℝ ∞ E) (d a b c : Point n) :
    partialKos D p d a b c =
      partialKos E (F p) (first F p d) (first F p a) (first F p b) (first F p c) +
      kos E (F p) (second F p d a) (first F p b) (first F p c) +
      kos E (F p) (first F p a) (second F p d b) (first F p c) +
      kos E (F p) (first F p a) (first F p b) (second F p d c) +
      (kos E (F p) (first F p d) (second F p a b) (first F p c) +
       kos E (F p) (first F p d) (first F p c) (second F p a b) +
       pair (g E) (F p) (third F p d a b) (first F p c) +
       pair (g E) (F p) (second F p a b) (second F p d c)) := by
  have hu : Tendsto (line p d) (𝓝 0) (𝓝 p) := by
    simpa only [line_zero] using (line_derivative p d).continuousAt.tendsto
  have hk := kos_rate he (h.path d) (h.tangent_path d a) (h.tangent_path d b)
    (h.tangent_path d c)
  have hg := pair_rate he (h.path d) (h.second_path d a b) (h.tangent_path d c)
  have hv := hk.fun_add hg
  simp only [line_zero] at hv
  rw [compat E] at hv
  apply (kos_partial hd p d a b c).unique (hv.congr_of_eventuallyEq _)
  filter_upwards [hu.eventually h.eventual] with t ht
  exact ht.kos_rule hd he a b c

set_option maxHeartbeats 850000 in
/-- Curvature naturality, from the metric identity alone on a neighborhood.
Third derivatives cancel before using the algebraic curvature formula. -/
theorem Local.curvature (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (c b d a : Point n) :
    curvatureForm (g D) (inverse D) p c b d a =
      curvatureForm (g E) (inverse E) (F p)
        (first F p c) (first F p b) (first F p d) (first F p a) := by
  rw [← partial_curvature hd hs,← partial_curvature he ht]
  have h₁ := h.partial_rule hd he d a b c
  have h₂ := h.partial_rule hd he a d b c
  rw [h.second_symm d a,h.third_symm d a b] at h₁
  linear_combination h₁ - h₂ + h.cross hd hs he ht a b c d

theorem Local.equivalent (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) : Equivalent D E p (F p) :=
  ⟨LinearEquiv.ofBijective (first F p).toLinearMap h.here.bijective,
    h.here,h.curvature hd hs he ht⟩

theorem Local.index_eq (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hp : (D (p u)).trace ≠ 0) : index (D (p u)) = index (E (F p u)) :=
  (h.equivalent hd hs he ht).index_eq (hd.differentiable (by simp)) hs
    (he.differentiable (by simp)) ht hp

theorem Local.identity (D : ℝ → Mat n) (p : Point n) :
    Local D D id p := by
  refine ⟨contDiffAt_id,Eventually.of_forall ?_⟩
  intro q x y
  simp [first]

end Gravity.Plane.Invariant
end

/-!
Arbitrary full-chart isometries. In the obstructions, even a
surjective local metric map in one direction is ruled out.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


def MapsOnto (D E : ℝ → Mat n) : Prop :=
  ∃ F : Point n → Point n, Function.Surjective F ∧ ∀ p, Local D E F p

def Isometric (D E : ℝ → Mat n) : Prop :=
  ∃ e : Point n ≃ Point n, (∀ p, Local D E e p) ∧ ∀ q, Local E D e.symm q

theorem Isometric.refl (D : ℝ → Mat n) : Isometric D D :=
  ⟨Equiv.refl _,Local.identity D,Local.identity D⟩

theorem Isometric.onto (h : Isometric D E) : MapsOnto D E := by
  obtain ⟨e,he,_⟩ := h
  exact ⟨e,e.surjective,he⟩

theorem MapsOnto.types {D E : Tide} (h : MapsOnto D E)
    (hd : RegularTide ∞ D) (he : RegularTide ∞ E) :
    SameCurvatureTypes D E := by
  obtain ⟨F,hF,h⟩ := h
  have hh (p) := (h p).equivalent hd.1 hd.2 he.1 he.2
  refine ⟨fun p => ⟨F p,hh p⟩,?_⟩
  intro q
  obtain ⟨p,rfl⟩ := hF q
  exact ⟨p,hh p⟩

theorem eq_of_directional_zero {g : Point n → ℝ}
    (h : ∀ p a, HasDerivAt (fun t => g (line p a t)) 0 0) (p q : Point n) :
    g p = g q := by
  let a := q-p
  have hh (s : ℝ) : HasDerivAt (fun t => g (line p a t)) 0 s := by
    have hu := h (line p a s) a
    conv at hu => rhs; rw [← sub_self s]
    apply (HasDerivAt.comp_sub_const s s hu).congr_of_eventuallyEq
    filter_upwards with t
    change g (line p a t) = g (line (line p a s) a (t-s))
    congr 1
    simp only [line,sub_smul]
    module
  have he := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 0 1
  simpa [line,a] using he

def vert (n : ℕ) : Point n := co 0 1 0

theorem christ_right (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm) (p a : Point n) :
    christ D p a (vert n) = 0 := by
  have hg := gradient_trans hd hs p (show vert n u = 0 by rfl)
  rw [show trans (vert n) = 0 by rfl,mulVec_zero,dotProduct_zero,mul_zero] at hg
  funext i
  cases i <;> simp [christ,hg,show vert n u = 0 by rfl,co]

theorem vert_rate (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (a : Point n) :
    second F p a (vert n) u = 0 := by
  have hh := congrFun (h.christ_rule hd hs he ht a (vert n)) u
  rw [christ_right hd hs,map_zero,Pi.add_apply,show christ E _ _ _ u = 0 by rfl,zero_add] at hh
  exact hh.symm

theorem vert_constant (h : ∀ p, Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (p q : Point n) :
    first F p (vert n) u = first F q (vert n) u := by
  refine eq_of_directional_zero (g := fun z => first F z (vert n) u) ?_ p q
  intro z a
  exact (hasDerivAt_pi.mp ((h z).tangent_path a (vert n)) u).congr_deriv
    (vert_rate (h z) hd hs he ht a)

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


theorem Local.vert_nullity (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hn : E (F p u) ≠ 0) : first F p (vert n) u = 0 := by
  by_contra hh
  apply hn
  ext i j
  obtain ⟨x,hx⟩ := h.here.bijective.2 (co 0 0 (Pi.single i 1))
  obtain ⟨y,hy⟩ := h.here.bijective.2 (co 0 0 (Pi.single j 1))
  have hr := h.curvature hd hs he ht x (vert n) y (vert n)
  rw [hx,hy,curvature_transverse (he.differentiable (by simp)) ht,
      curvature_form (hd.differentiable (by simp)) hs] at hr
  have hw (z : Point n) : wedgeU z (vert n) = 0 := by
    rw [wedgeU,show vert n u = 0 by rfl,show trans (vert n) = 0 by rfl]
    simp
  rw [hw,zero_dotProduct] at hr
  have hv := (mul_eq_zero.mp hr.symm).resolve_left (pow_ne_zero _ hh)
  simpa using hv

theorem aligned_vert (h : ∀ p, Local D E F p) (hF : Function.Surjective F)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (hn : E ≠ 0) (p : Point n) :
    first F p (vert n) u = 0 := by
  obtain ⟨t,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨q,hq⟩ := hF (axis n t)
  rw [vert_constant h hd hs he ht p q]
  exact (h q).vert_nullity hd hs he ht (by rw [hq]; exact hx)

theorem Pullback.vert_trans (h : Pullback D E F p) (hv : first F p (vert n) u = 0) :
    trans (first F p (vert n)) = 0 := by
  apply dotProduct_self_eq_zero.mp
  have hh := h (vert n) (vert n)
  simpa [pair_formula,hv,show vert n u = 0 by rfl,show trans (vert n) = 0 by rfl]
    using hh.symm

theorem Pullback.null_pair (h : Pullback D E F p) (hv : first F p (vert n) u = 0)
    (x : Point n) : first F p (vert n) v * first F p x u = x u := by
  have hh := h (vert n) x
  rw [pair_formula,pair_formula,hv,h.vert_trans hv,
    show vert n u = 0 by rfl,show vert n v = 1 by rfl,
    show trans (vert n) = 0 by rfl,zero_dotProduct] at hh
  simp at hh
  linarith

theorem Pullback.null_phase (h : Pullback D E F p) (hv : first F p (vert n) u = 0)
    (x : Point n) : first F p x u = first F p (Plane.tangent n) u*x u := by
  have hh : first F p (vert n) v * first F p (Plane.tangent n) u = 1 :=
    h.null_pair hv _
  calc
    _ = (first F p (vert n) v * first F p (Plane.tangent n) u)*first F p x u := by rw [hh,one_mul]
    _ = first F p (Plane.tangent n) u*x u := by
      linear_combination first F p (Plane.tangent n) u * h.null_pair hv x

theorem Pullback.null_ne (h : Pullback D E F p) (hv : first F p (vert n) u = 0) :
    first F p (Plane.tangent n) u ≠ 0 :=
  right_ne_zero_of_mul (show first F p (vert n) v * first F p (Plane.tangent n) u ≠ 0 by
    rw [h.null_pair hv]
    exact one_ne_zero)

theorem Pullback.slice (h : Pullback D E F p) (hv : first F p (vert n) u = 0)
    {x : Point n} (hx : x u = 0) : first F p x u = 0 := by
  rw [h.null_phase hv,hx,mul_zero]

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


theorem Local.phase_rate (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hv : first F p (vert n) u = 0) (a b : Point n) :
    second F p a b u = 0 := by
  have hh := congrFun (h.christ_rule hd hs he ht a b) u
  rw [h.here.slice hv (show christ D p a b u = 0 by rfl),Pi.add_apply,
    show christ E (F p) (first F p a) (first F p b) u = 0 by rfl,zero_add] at hh
  exact hh.symm

theorem Local.trans_rate (h : Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hv : first F p (vert n) u = 0) (a : Point n) (hb : b u = 0) :
    trans (second F p a b) = 0 := by
  have hx : christ D p a b = christ D p a b v • vert n := by
    funext j
    cases j <;> simp [christ,vert,co,hb]
  have hy : trans (christ E (F p) (first F p a) (first F p b)) = 0 := by
    rw [christ,trans_co,h.here.slice hv hb,mul_zero,zero_smul]
  have hh := congrArg trans (h.christ_rule hd hs he ht a b)
  rw [hx,map_smul,trans_smul',h.here.vert_trans hv,smul_zero,
    trans_add',hy,zero_add] at hh
  exact hh.symm

theorem phase_affine (h : ∀ p, Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hv : ∀ p, first F p (vert n) u = 0) :
    ∃ c d : ℝ, c ≠ 0 ∧ (∀ p, F p u = c * p u + d) ∧
      ∀ p x, first F p x u = c * x u := by
  let c := first F 0 (Plane.tangent n) u
  have hi (p : Point n) : first F p (Plane.tangent n) u = c := by
    refine eq_of_directional_zero (g := fun z => first F z (Plane.tangent n) u) ?_ p 0
    intro z a
    exact (hasDerivAt_pi.mp ((h z).tangent_path a (Plane.tangent n)) u).congr_deriv
      ((h z).phase_rate hd hs he ht (hv z) a (Plane.tangent n))
  have hj (p x : Point n) : first F p x u = c * x u := by
    rw [(h p).here.null_phase (hv p),hi]
  refine ⟨c,F 0 u,(h 0).here.null_ne (hv 0),?_,hj⟩
  intro p
  have hh (q a : Point n) :
      HasDerivAt (fun t => F (line q a t) u - c * line q a t u) 0 0 := by
    have hu := (hasDerivAt_pi.mp ((h q).path a) u).fun_sub
      ((hasDerivAt_pi.mp (line_derivative q a) u).const_mul c)
    exact hu.congr_deriv (sub_eq_zero.mpr (hj q a))
  have hz := eq_of_directional_zero (g := fun z => F z u - c * z u) hh p 0
  rw [Pi.zero_apply,mul_zero,sub_zero] at hz
  linarith

theorem slice_constant (h : ∀ p, Local D E F p)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm)
    (hv : ∀ p, first F p (vert n) u = 0) (hb : b u = 0) (p : Point n) :
    trans (first F p b) = trans (first F 0 b) := by
  funext i
  refine eq_of_directional_zero (g := fun z => first F z b (w i)) ?_ p 0
  intro z a
  exact (hasDerivAt_pi.mp ((h z).tangent_path a b) (w i)).congr_deriv
    (congrFun ((h z).trans_rate hd hs he ht (hv z) a hb) i)

end Gravity.Plane.Invariant
end

noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}
variable {F : Point n → Point n} {a b c d : Point n}


def rotate (c : ℝ) (R : Mat n) : Mat n →ₗ[ℝ] Mat n where
  toFun M := (c^2)⁻¹ • (R * M * Rᵀ)
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' t X := by
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]
    rfl

theorem rotate_apply (c : ℝ) (R M : Mat n) (i j : Fin n) :
    rotate c R M i j = (R i ⬝ᵥ (M *ᵥ R j)) / (c^2) := by
  change ((c^2)⁻¹ • (R * M * Rᵀ)) i j = _
  rw [Matrix.mul_assoc,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

set_option maxHeartbeats 750000 in
theorem MapsOnto.profile (h : MapsOnto D E)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) (hn : E ≠ 0) :
    ∃ (c d : ℝ) (R : Mat n), c ≠ 0 ∧ R * Rᵀ = 1 ∧
      ∀ t, E t = rotate c R (D ((t-d)/c)) := by
  obtain ⟨F,hF,h⟩ := h
  have hv := aligned_vert h hF hd hs he ht hn
  obtain ⟨c,d,hc,hu,hj⟩ := phase_affine h hd hs he ht hv
  choose x hx using (fun i : Fin n =>
    (h 0).here.bijective.2 (co 0 0 (Pi.single i (1:ℝ))))
  have hx' (i) : x i u = 0 := by
    have hh := hj 0 (x i)
    rw [hx] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hc
  let R : Mat n := fun i => trans (x i)
  have hy (p : Point n) (i) : trans (first F p (x i)) = Pi.single i 1 :=
    (slice_constant h hd hs he ht hv (hx' i) p).trans
      (by rw [hx,trans_co])
  refine ⟨c,d,R,hc,?_,?_⟩
  · ext i j
    have hh := (h 0).here (x i) (x j)
    rw [hx,hx] at hh
    have ht' : (R * Rᵀ) i j = trans (x i) ⬝ᵥ trans (x j) := rfl
    rw [ht']
    simpa [pair_formula,hx',co,trans_co,Matrix.one_apply,Pi.single_apply,eq_comm] using hh
  intro t
  let p := axis n ((t-d)/c)
  have hp : F p u = t := by
    rw [hu]
    change c * ((t-d)/c) + d = t
    field_simp
    ring
  ext i j
  have hh := (h p).curvature hd hs he ht (x i) (Plane.tangent n) (x j) (Plane.tangent n)
  rw [curvature_form (hd.differentiable (by simp)) hs,
    curvature_form (he.differentiable (by simp)) ht,hp] at hh
  have h₁ (i) : wedgeU (x i) (Plane.tangent n) = R i := by
    rw [wedgeU,hx',zero_smul,sub_zero,show Plane.tangent n u = 1 by rfl,one_smul]
  have h₂ (i) : wedgeU (first F p (x i)) (first F p (Plane.tangent n)) =
      c • Pi.single i (1:ℝ) := by
    rw [wedgeU,hj,hj,hx',mul_zero,zero_smul,sub_zero,hy,
      show Plane.tangent n u = 1 by rfl,mul_one]
  rw [h₁,h₁,h₂,h₂,mulVec_smul,smul_dotProduct,dotProduct_smul] at hh
  simp at hh
  rw [rotate_apply,eq_div_iff (pow_ne_zero _ hc)]
  change _ = R i ⬝ᵥ (D (p u) *ᵥ R j)
  rw [hh]
  ring

theorem MapsOnto.linear (h : MapsOnto D E)
    (hd : ContDiff ℝ ∞ D) (hs : ∀ t, (D t).IsSymm)
    (he : ContDiff ℝ ∞ E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (U : ℝ → ℝ) (L : Mat n →ₗ[ℝ] Mat n), ∀ t, E t = L (D (U t)) := by
  by_cases hn : E = 0
  · exact ⟨id,0,fun _ => by simp [hn]⟩
  obtain ⟨c,d,R,_,_,hh⟩ := h.profile hd hs he ht hn
  exact ⟨fun t => (t-d)/c,rotate c R,hh⟩

end Gravity.Plane.Invariant
end

/-!
For the constant seventh-order pair the obstruction is at every point.
For a nonzero nonnegative pulse it is global, as it must be when the
two metrics coincide outside a bounded interval.
-/
noncomputable section
namespace Gravity.Plane.Invariant
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {M : Mat 2} {t s κ ε : ℝ} {S : Set (FieldVec 2)} {f : ℝ → ℝ} {p q : Point 2}

theorem seventh_distinct (h : Seventh.Resolving S) (hn : ¬ QuadraticSites S)
    (hk : 0 < κ) (hp : 0 < ε) :
    ∃ (D E : Tide) (A B : MetricField 2) (d : ℝ),
      EnergySolution κ D A ∧ EnergySolution κ E B ∧
      0 < |d| ∧ |d| < ε ∧
      (∀ a, 0 < (D a).trace ∧ 0 < (E a).trace ∧ (D a).trace ≠ (E a).trace ∧
        a ∈ WeylActive D ∧ a ∈ WeylActive E) ∧
      (∀ a, Covered ε D E S a ∧ Covered ε E D S a) ∧
      (∀ p q, ¬ Equivalent D E p q) ∧
      (∀ (F : Point 2 → Point 2) p, ¬ Local D E F p) ∧
      ∀ a F, Matched D E S a F → Tendsto (lapse 6 a) F (𝓝 d) := by
  obtain ⟨M,L,hs,hi,hw,ht,hl⟩ := invisible_axis h hn
  have hd : M.det ≠ 0 := by
    intro he
    exact ht (by rw [h.2.2 M hs hi he,trace_zero])
  obtain ⟨t,ht',_,ha,hb⟩ := scale_exists M hp
  have hd₁ : RegularTide ∞ (fun _ => Seventh.offset M t) := ⟨contDiff_const,fun _ => offset_symm hs _⟩
  have hd₂ : RegularTide ∞ (fun _ => Seventh.offset M (-t)) := ⟨contDiff_const,fun _ => offset_symm hs _⟩
  have h₁ : 0 < (Seventh.offset M t).trace := by rw [offset_trace]; linarith [(abs_lt.mp ha).1]
  have h₂ : 0 < (Seventh.offset M (-t)).trace := by rw [offset_trace]; linarith [(abs_lt.mp ha).2]
  obtain ⟨A,hA⟩ := hd₁.energy (fun _ => h₁.le) hk
  obtain ⟨B,hB⟩ := hd₂.energy (fun _ => h₂.le) hk
  refine ⟨_,_,A,B,skew M t,hA,hB,?_,hb,?_,?_,constant_distinct hs hw ht ht' ha,
    fun F p hg => constant_distinct hs hw ht ht' ha p (F p)
      (hg.equivalent hd₁.1 hd₁.2 hd₂.1 hd₂.2),
    fun a F hu => mirrored_drift hs hi hl hu⟩
  · rw [abs_pos,skew_value]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht'.ne')) ht) hd
  · intro a
    refine ⟨h₁,h₂,?_,?_,?_⟩
    · rw [offset_trace,offset_trace]
      intro he
      exact mul_ne_zero ht'.ne' ht (by linarith)
    · rw [weyl_active_eq hA.tide]
      change freePart (Seventh.offset M t) ≠ 0
      rw [offset_free]
      exact smul_ne_zero ht'.ne' hw
    · rw [weyl_active_eq hB.tide]
      change freePart (Seventh.offset M (-t)) ≠ 0
      rw [offset_free]
      exact smul_ne_zero (neg_ne_zero.mpr ht'.ne') hw
  intro a
  refine ⟨Covered.from_drift (mirrored_cover hs hi hw hl _ _)
    (fun _ hu => mirrored_drift hs hi hl hu) hb,?_⟩
  have hg : |skew M (-t)| < ε := by
    rw [show skew M (-t) = -(skew M t) by rw [skew_value,skew_value]; ring,abs_neg]
    exact hb
  have hh := Covered.from_drift (mirrored_cover hs hi hw hl (-t) a)
    (fun _ hu => mirrored_drift hs hi hl hu) hg
  simpa only [neg_neg] using hh


theorem localized_distinct (hs : M.IsSymm) (hw : freePart M ≠ 0) (hn : M.trace ≠ 0)
    (hf : ContDiff ℝ ∞ f) (ht : ∀ t, 0 ≤ f t)
    (hp : ∀ t, |f t*M.trace| < 1) (hx : ∃ t, 0 < f t) :
    ¬ MapsOnto (perturb M f) (perturb M (-f)) := fun h =>
  global_distinct hs hw hn (hf.differentiable (by simp)) ht hp hx
    (h.types (perturb_reg hs hf) (perturb_reg hs hf.neg))

end Gravity.Plane.Invariant
end
