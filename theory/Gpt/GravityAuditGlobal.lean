import Gpt.GravityConjugate
import Gpt.GravityIVP
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
Extending finite Jacobi fields to all real times. No bounds at
infinity and no symmetry hypothesis on the coefficient are needed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology NNReal ENat

variable {n : ℕ} {a b s : ℝ} {D : ℝ → Mat n}

abbrev FieldVec (n : ℕ) := Fin n → ℝ
abbrev FieldState (n : ℕ) := FieldVec n × FieldVec n

def fieldSystem (D : ℝ → Mat n) (t : ℝ) (z : FieldState n) : FieldState n :=
  (z.2, -(D t *ᵥ z.1))

def GlobalField (D : ℝ → Mat n) (y : ℝ → FieldVec n) : Prop :=
  ContDiff ℝ 2 y ∧ ∀ t : ℝ, HasDerivAt (deriv y) (-(D t *ᵥ y t)) t

def GlobalConjugate (D : ℝ → Mat n) (a b : ℝ) : Prop :=
  a < b ∧ ∃ y : ℝ → FieldVec n, GlobalField D y ∧ y a = 0 ∧ y b = 0 ∧ y ≠ 0

private theorem field_along (hD : Continuous D) : IVP.Along (fieldSystem D) := by
  intro z hz
  exact hz.snd.prodMk (hD.matrix_mulVec hz.fst).neg

private theorem field_bound (hD : Continuous D) (hab : a ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Icc a b, ∀ u v,
      ‖fieldSystem D t u - fieldSystem D t v‖ ≤ K * ‖u-v‖ := by
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    hD.norm.continuousOn
  let K := max 1 ‖D s‖
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K, zero_lt_one.trans_le hk, fun t ht u v => ?_⟩
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (u-v)).trans (le_mul_of_one_le_left (norm_nonneg _) hk)
  · change ‖-(D t *ᵥ u.1) - -(D t *ᵥ v.1)‖ ≤ _
    rw [neg_sub_neg, norm_sub_rev, ← Matrix.mulVec_sub]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul ((hs ht).trans (le_max_right _ _)) (norm_fst_le (u-v))
        (norm_nonneg _) (zero_le_one.trans hk))

private theorem field_lip (hD : Continuous D) (hab : a ≤ b) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzOnWith K (fieldSystem D t) univ := by
  obtain ⟨K,hK,hl⟩ := field_bound hD hab
  refine ⟨⟨K,hK.le⟩, fun t ht => LipschitzWith.lipschitzOnWith
    (LipschitzWith.of_dist_le_mul fun x y => ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hl t ht x y

private theorem state_unique (hD : Continuous D) (hs : s ∈ Ioo a b)
    {f g : ℝ → FieldState n}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (fieldSystem D t (f t)) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (fieldSystem D t (g t)) t) (he : f s = g s) :
    EqOn f g (Ioo a b) := by
  obtain ⟨K,hK⟩ := field_lip hD (hs.1.trans hs.2).le
  exact ODE_solution_unique_of_mem_Ioo (v := fieldSystem D) (s := fun _ => univ)
    (fun t ht => hK t (Ioo_subset_Icc_self ht)) hs (fun t ht => ⟨hf t ht, trivial⟩)
    (fun t ht => ⟨hg t ht, trivial⟩) he

private theorem state_unique_right (hD : Continuous D) (hab : a ≤ b)
    {f g : ℝ → FieldState n}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (fieldSystem D t (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (fieldSystem D t (g t)) t) (he : f a = g a) :
    EqOn f g (Icc a b) := by
  obtain ⟨K,hK⟩ := field_lip hD hab
  exact ODE_solution_unique_of_mem_Icc_right (v := fieldSystem D) (s := fun _ => univ)
    (fun t ht => hK t (Ico_subset_Icc_self ht))
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => trivial) he

/-- Run backwards to set the initial data at the left endpoint, then
run forward across the entire segment. Uniqueness fixes the value at s. -/
private theorem state_local (hD : Continuous D) (hs : s ∈ Icc a b) (x : FieldState n) :
    ∃ z : ℝ → FieldState n, z s = x ∧
      ∀ t ∈ Icc a b, HasDerivAt z (fieldSystem D t (z t)) t := by
  obtain ⟨K,hK,hl⟩ := field_bound hD (hs.1.trans hs.2)
  let R (t : ℝ) (u : FieldState n) := -fieldSystem D (-t) u
  have hr : IVP.Along R := by
    intro z hz
    exact (hz.snd.prodMk ((hD.comp continuous_id'.neg).matrix_mulVec hz.fst).neg).neg
  have hback : ∀ t ∈ Icc (-s) (-a), ∀ u v, ‖R t u - R t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    intro t ht u v
    unfold R
    rw [neg_sub_neg, norm_sub_rev, show 2*K/2 = K by ring]
    exact hl (-t) ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩ u v
  obtain ⟨g,hg,hg'⟩ := IVP.exists_solution (neg_le_neg hs.1) (by linarith : 0 < 2*K)
    hr x hback
  let f (t : ℝ) := g (-t)
  have hf : ∀ t ∈ Icc a s, HasDerivAt f (fieldSystem D t (f t)) t := by
    intro t ht
    have hh := (hg' (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩).scomp t (hasDerivAt_neg t)
    simpa [R, f, Function.comp_def] using! hh
  have hfor : ∀ t ∈ Icc a b, ∀ u v,
      ‖fieldSystem D t u - fieldSystem D t v‖ ≤ (2*K/2) * ‖u-v‖ := by
    rw [show 2*K/2 = K by ring]
    exact hl
  obtain ⟨z,hz,hz'⟩ := IVP.exists_solution (hs.1.trans hs.2) (by linarith : 0 < 2*K)
    (field_along hD) (f a) hfor
  have hh : EqOn z f (Icc a s) := state_unique_right hD hs.1
    (fun t ht => hz' t (Icc_subset_Icc_right hs.2 ht)) hf hz
  exact ⟨z, (hh (right_mem_Icc.mpr hs.1)).trans hg, hz'⟩

private def LocalValue (D : ℝ → Mat n) (s : ℝ) (x : FieldState n)
    (t : ℝ) (y : FieldState n) : Prop :=
  ∃ a b : ℝ, ∃ f : ℝ → FieldState n, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ f s = x ∧ f t = y ∧
    ∀ q ∈ Ioo a b, HasDerivAt f (fieldSystem D q (f q)) q

private theorem LocalValue.unique (hD : Continuous D) {t : ℝ} {x y z : FieldState n}
    (hy : LocalValue D s x t y) (hz : LocalValue D s x t z) : y = z := by
  obtain ⟨a,b,f,fs,ft,hf,hft,hf'⟩ := hy
  obtain ⟨c,d,g,gs,gt,hg,hgt,hg'⟩ := hz
  have hs : s ∈ Ioo (max a c) (min b d) := ⟨max_lt fs.1 gs.1, lt_min fs.2 gs.2⟩
  have ht : t ∈ Ioo (max a c) (min b d) := ⟨max_lt ft.1 gt.1, lt_min ft.2 gt.2⟩
  have hh : EqOn f g (Ioo (max a c) (min b d)) := state_unique hD hs
    (fun q hq => hf' q (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _) hq))
    (fun q hq => hg' q (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _) hq))
    (hf.trans hg.symm)
  exact hft.symm.trans ((hh ht).trans hgt)

theorem exists_global_state (hD : Continuous D) (s : ℝ) (x : FieldState n) :
    ∃ z : ℝ → FieldState n, z s = x ∧ ∀ t, HasDerivAt z (fieldSystem D t (z t)) t := by
  have hex : ∀ t, ∃ y, LocalValue D s x t y := by
    intro t
    let a := min s t - 1
    let b := max s t + 1
    have hs : s ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left s t],
      by unfold b; linarith [le_max_left s t]⟩
    have ht : t ∈ Ioo a b := ⟨by unfold a; linarith [min_le_right s t],
      by unfold b; linarith [le_max_right s t]⟩
    obtain ⟨z,hz,hz'⟩ := state_local hD (Ioo_subset_Icc_self hs) x
    exact ⟨z t, a, b, z, hs, ht, hz, rfl, fun q hq => hz' q (Ioo_subset_Icc_self hq)⟩
  choose z hz using hex
  refine ⟨z, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := hz s
    exact h₂.symm.trans h₁
  · intro t
    obtain ⟨a,b,f,hs,ht,hf,hft,hf'⟩ := hz t
    have hh := hf' t ht
    rw [hft] at hh
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with q hq
    exact LocalValue.unique hD (hz q) ⟨a,b,f,hs,hq,hf,rfl,hf'⟩

theorem globalField_of_state (hD : Continuous D) {z : ℝ → FieldState n}
    (h : ∀ t, HasDerivAt z (fieldSystem D t (z t)) t) :
    GlobalField D (fun t => (z t).1) := by
  let y (t : ℝ) := (z t).1
  let v (t : ℝ) := (z t).2
  have dy : ∀ t, HasDerivAt y (v t) t := fun t =>
    (ContinuousLinearMap.fst ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (h t)
  have dv : ∀ t, HasDerivAt v (-(D t *ᵥ y t)) t := fun t =>
    (ContinuousLinearMap.snd ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt t (h t)
  have hy : Differentiable ℝ y := fun t => (dy t).differentiableAt
  have hv : Differentiable ℝ v := fun t => (dv t).differentiableAt
  have hd : deriv y = v := funext fun t => (dy t).deriv
  have hdd : deriv v = fun t => -(D t *ᵥ y t) := funext fun t => (dv t).deriv
  change GlobalField D y
  refine ⟨?_, by rw [hd]; exact dv⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv, hd]
  refine ⟨hy, by simp, contDiff_one_iff_deriv.mpr ⟨hv, ?_⟩⟩
  rw [hdd]
  exact (hD.matrix_mulVec hy.continuous).neg

/-- Component fields need only be continuous at the endpoints. The
extension agrees with the given data on the whole closed segment. -/
theorem Field.extend {Y : Fin n → ℝ → ℝ} (h : Field D Y a b) (hD : Continuous D)
    (hab : a < b) :
    ∃ y : ℝ → FieldVec n, GlobalField D y ∧ ∀ t ∈ Icc a b, ∀ i, y t i = Y i t := by
  obtain ⟨s,has,hsb⟩ := exists_between hab
  let w (t : ℝ) : FieldState n := (fun i => Y i t, fun i => deriv (Y i) t)
  have hw : ∀ t ∈ Ioo a b, HasDerivAt w (fieldSystem D t (w t)) t := by
    intro t ht
    have d₁ : HasDerivAt (fun q i => Y i q) (w t).2 t :=
      hasDerivAt_pi.mpr fun i => ((h i).2 t ht).1.hasDerivAt
    have d₂ : HasDerivAt (fun q i => deriv (Y i) q) (-(D t *ᵥ (w t).1)) t :=
      hasDerivAt_pi.mpr fun i => ((h i).2 t ht).2
    exact d₁.prodMk d₂
  obtain ⟨z,hz,hz'⟩ := exists_global_state hD s (w s)
  have he : EqOn z w (Ioo a b) := state_unique hD ⟨has,hsb⟩ (fun t _ => hz' t) hw hz
  have hg := globalField_of_state hD hz'
  have hei : EqOn (fun t => (z t).1) (fun t i => Y i t) (Ioo a b) :=
    fun t ht => congrArg Prod.fst (he ht)
  have hec := hei.of_subset_closure hg.1.continuous.continuousOn
    (continuousOn_pi.mpr fun i => (h i).1) Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])
  exact ⟨_,hg,fun t ht i => congrFun (hec ht) i⟩

theorem GlobalField.field {y : ℝ → FieldVec n} (h : GlobalField D y) (a b : ℝ) :
    Field D (fun i t => y t i) a b := by
  intro i
  have hd := h.1.differentiable (by norm_num)
  have hi : ∀ t, HasDerivAt (fun q => y q i) (deriv y t i) t :=
    fun t => hasDerivAt_pi.mp (hd t).hasDerivAt i
  have he : deriv (fun q => y q i) = fun q => deriv y q i :=
    funext fun q => (hi q).deriv
  refine ⟨(continuous_apply i |>.comp h.1.continuous).continuousOn, ?_⟩
  intro t _
  refine ⟨(hi t).differentiableAt, ?_⟩
  rw [he]
  exact hasDerivAt_pi.mp (h.2 t) i

theorem GlobalField.vanish {y : ℝ → FieldVec n} (h : GlobalField D y) (hD : Continuous D)
    (hs : y s = 0) (hs' : deriv y s = 0) : y = 0 := by
  let z (t : ℝ) : FieldState n := (y t, deriv y t)
  have hz : ∀ t, HasDerivAt z (fieldSystem D t (z t)) t :=
    fun t => ((h.1.differentiable (by norm_num) t).hasDerivAt).prodMk (h.2 t)
  have hzero : ∀ t, HasDerivAt (fun _ => (0 : FieldState n)) (fieldSystem D t 0) t := by
    intro t
    simpa [fieldSystem] using! hasDerivAt_const t (0 : FieldState n)
  funext t
  let a := min s t - 1
  let b := max s t + 1
  have hsI : s ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left s t],
    by unfold b; linarith [le_max_left s t]⟩
  have htI : t ∈ Ioo a b := ⟨by unfold a; linarith [min_le_right s t],
    by unfold b; linarith [le_max_right s t]⟩
  have hinit : z s = 0 := Prod.ext hs hs'
  have hh : EqOn z (fun _ => (0 : FieldState n)) (Ioo a b) := state_unique hD hsI
    (fun q _ => hz q) (fun q _ => hzero q) hinit
  exact congrArg Prod.fst (hh htI)

theorem conjugate_iff_global (hD : Continuous D) :
    Conjugate D a b ↔ GlobalConjugate D a b := by
  constructor
  · rintro ⟨hab,Y,h,ha,hb,i,t,ht,hne⟩
    obtain ⟨y,hy,he⟩ := h.extend hD hab
    refine ⟨hab,y,hy,funext (fun j => (he a (left_mem_Icc.mpr hab.le) j).trans (ha j)),
      funext (fun j => (he b (right_mem_Icc.mpr hab.le) j).trans (hb j)), ?_⟩
    intro heq
    apply hne
    rw [← he t ht i, heq]
    rfl
  · rintro ⟨hab,y,h,ha,hb,hne⟩
    refine ⟨hab,_,h.field a b,fun i => congrFun ha i,fun i => congrFun hb i,?_⟩
    by_contra! hzero
    obtain ⟨s,has,hsb⟩ := exists_between hab
    have hs : s ∈ Ioo a b := ⟨has,hsb⟩
    have hh : y =ᶠ[𝓝 s] (fun _ => (0 : FieldVec n)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact funext fun i => hzero i t (Ioo_subset_Icc_self ht)
    apply hne
    exact h.vanish hD hh.eq_of_nhds (hh.deriv_eq.trans (hasDerivAt_const s (0 : FieldVec n)).deriv)

/-- The nontrivial first-order solution in Došlý (1990), p. 89,
with the specialization B = I and C = D in section 4. We specify
both fields on all of ℝ. -/
theorem conjugate_iff_system (hD : Continuous D) :
    Conjugate D a b ↔ a < b ∧ ∃ y z : ℝ → FieldVec n,
      (∀ t, HasDerivAt y (z t) t ∧ HasDerivAt z (-(D t *ᵥ y t)) t) ∧
        y a = 0 ∧ y b = 0 ∧ (y ≠ 0 ∨ z ≠ 0) := by
  rw [conjugate_iff_global hD]
  constructor
  · rintro ⟨hab,y,hy,ha,hb,hne⟩
    exact ⟨hab, y, deriv y, fun t => ⟨(hy.1.differentiable (by norm_num) t).hasDerivAt,
      hy.2 t⟩, ha, hb, Or.inl hne⟩
  · rintro ⟨hab,y,z,h,ha,hb,hne⟩
    have hg : GlobalField D y :=
      globalField_of_state (z := fun t => (y t, z t)) hD (fun t => (h t).1.prodMk (h t).2)
    refine ⟨hab,y,hg,ha,hb,?_⟩
    intro hy
    apply hne.resolve_left (not_not.mpr hy)
    funext t
    rw [← (h t).1.deriv, hy]
    exact (hasDerivAt_const t (0 : FieldVec n)).deriv

end Gravity.Parallel

