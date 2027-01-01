import Gpt.GravityLaunchVolterra
import Gpt.GravityAuditEmission

/-!
Scalar mean values account for the small mismatch between receiver
phases. There is no common affine map on the receiving side.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε : ℝ} {M N : Mat 2} {D E G H X : Tide} {n : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)}

theorem Slope.point (h : Slope a H) (L : Mat 2 →ₗ[ℝ] ℝ) (b c : ℝ) :
    ∃ z ∈ uIcc b c, a < b → a < c →
      L (H c) - L (H b) = (c-b) * L (deriv H z) := by
  have hh (r s : ℝ) (hr : a < r) (hrs : r < s) :
      ∃ z ∈ Ioo r s, L (deriv H z) = (L (H s)-L (H r))/(s-r) := by
    have hu (t : ℝ) (ht : a < t) :
        HasDerivAt (fun x => L (H x)) (L (deriv H t)) t :=
      L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h.1 t ht).hasDerivAt
    exact exists_hasDerivAt_eq_slope (fun x => L (H x)) (fun x => L (deriv H x)) hrs
      (fun t ht => (hu t (hr.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hu t (hr.trans ht.1))
  by_cases hb : a < b
  · by_cases hc : a < c
    · rcases lt_trichotomy b c with hbc|rfl|hbc
      · obtain ⟨z,hz,hq⟩ := hh _ _ hb hbc
        refine ⟨z,by rw [uIcc_of_le hbc.le]; exact Ioo_subset_Icc_self hz,fun _ _ => ?_⟩
        rw [hq,mul_div_cancel₀ _ (sub_pos.mpr hbc).ne']
      · exact ⟨b,left_mem_uIcc,by simp⟩
      obtain ⟨z,hz,hq⟩ := hh _ _ hc hbc
      refine ⟨z,by rw [uIcc_of_ge hbc.le]; exact Ioo_subset_Icc_self hz,fun _ _ => ?_⟩
      have hh' := (eq_div_iff (sub_pos.mpr hbc).ne').mp hq
      linarith
    exact ⟨b,left_mem_uIcc,fun _ h' => (hc h').elim⟩
  exact ⟨b,left_mem_uIcc,fun h' _ => (hb h').elim⟩

theorem interior_ratio (h : Matched D E S a F) (hr : relative a F)
    {z : ℝ × ℝ → ℝ} (hz : ∀ p, z p ∈ uIcc p.1 p.2) :
    Tendsto z F (𝓝[>] a) ∧ Tendsto (fun p => (z p-a)/(p.1-a)) F (𝓝 1) := by
  constructor
  · refine tendsto_def.mpr fun U hU => ?_
    have ht := tendsto_smallSets_iff.mp (h.2.1.uIcc h.2.2.1) U hU
    exact Eventually.mono ht fun p hp => hp (hz p)
  unfold relative at hr
  have hm := (tendsto_const_nhds (x := (1:ℝ))).min hr
  have hn := (tendsto_const_nhds (x := (1:ℝ))).max hr
  rw [min_self] at hm
  rw [max_self] at hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hn
  · filter_upwards [h.positive] with p hp
    have hu := sub_pos.mpr hp.1
    change min 1 ((p.2-a)/(p.1-a)) ≤ (z p-a)/(p.1-a)
    rcases (le_total p.1 p.2) with hx|hx
    · exact min_le_of_left_le ((one_le_div hu).mpr (sub_le_sub (show p.1 ≤ z p from (le_min le_rfl hx).trans (hz p).1) le_rfl))
    exact min_le_of_right_le (div_le_div_of_nonneg_right
      (sub_le_sub (show p.2 ≤ z p from (le_min hx le_rfl).trans (hz p).1) le_rfl) hu.le)
  filter_upwards [h.positive] with p hp
  have hu := sub_pos.mpr hp.1
  change (z p-a)/(p.1-a) ≤ max 1 ((p.2-a)/(p.1-a))
  rcases le_total p.1 p.2 with hx|hx
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (sub_le_sub (show z p ≤ p.2 from (hz p).2.trans (max_le hx le_rfl)) le_rfl) hu.le)
  exact le_max_of_le_left ((div_le_one hu).mpr
    (sub_le_sub (show z p ≤ p.1 from (hz p).2.trans (max_le le_rfl hx)) le_rfl))

def lapse (n : ℕ) (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.2-p.1)/(p.1-a)^(n+1)

def slow : Rule := fun a F => Tendsto (lapse 6 a) F (𝓝 0)
def tolerance (ε : ℝ) : Rule := fun a F => ∀ᶠ p in F, |p.2-p.1| ≤ ε*(p.1-a)^7

theorem short_lapse (h : Matched D E S a F) (hs : slow a F) (hn : n ≤ 6) :
    Tendsto (lapse n a) F (𝓝 0) := by
  unfold slow at hs
  have hh := (h.left.pow (6-n)).mul hs
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [h.positive] with p hp
  have hx := (sub_pos.mpr hp.1).ne'
  change (p.1-a)^(6-n)*((p.2-p.1)/(p.1-a)^(6+1)) = (p.2-p.1)/(p.1-a)^(n+1)
  rw [← mul_div_assoc,div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx),
    mul_right_comm,← pow_add,show 6-n+(n+1)=6+1 by omega,mul_comm]

theorem quotient (h : Matched D E S a F) (hr : relative a F)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hv : Slope a H)
    (hn : ∀ y ∈ invisible S, L y = 0)
    (hs : Near a (invisible S) X)
    (hx : Lead a n (normalized a G-normalized a H-X) M) :
    ∃ q : ℝ × ℝ → ℝ, Tendsto q F (𝓝 (-(L 1))) ∧
      Tendsto (fun p => lapse n a p * q p) F (𝓝 (L M)) := by
  choose z hz hu using fun p : ℝ × ℝ => hv.point L p.1 p.2
  obtain ⟨ht,hd⟩ := interior_ratio h hr hz
  let q (p : ℝ × ℝ) := (p.1-a)^2 * L (deriv H (z p))
  have hl := L.continuous_of_finiteDimensional
  refine ⟨q,?_,?_⟩
  · have hi := ((hl.tendsto _).comp (hv.2.comp ht)).div (hd.pow 2) (by simp)
    rw [map_neg,one_pow,div_one] at hi
    apply hi.congr'
    filter_upwards [h.positive,ht.eventually self_mem_nhdsWithin] with p hp ht'
    have h₁ := (sub_pos.mpr hp.1).ne'
    have h₂ := (sub_pos.mpr (show a < z p from ht')).ne'
    simp only [Function.comp_apply,Pi.div_apply,map_smul,smul_eq_mul,q]
    field_simp
  have hi := (hl.tendsto _).comp (Tendsto.comp hx h.2.1)
  apply hi.congr'
  filter_upwards [h.positive,h.gap hg hh,
    (h.2.1.mono_right nhdsWithin_le_nhds).eventually hs] with p hp he hf
  have he' := hn _ he
  rw [map_sub,sub_eq_zero] at he'
  have hu' := hu p hp.1 hp.2
  have hx' := hn _ hf
  have h₁ := (sub_pos.mpr hp.1).ne'
  simp only [Function.comp_apply,Pi.sub_apply,normalized,map_smul,smul_eq_mul,map_sub,
    he',hx',sub_zero,sub_sub_sub_cancel_right,← mul_sub,hu',q,lapse]
  field_simp
  ring

end Gravity.Plane.Seventh
end

/-!
Shared arrival cuts with relative errors o(h^7) force successively
more powers of the tide into the affine ambiguity subspace.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε : ℝ} {M N : Mat 2} {D E G H X Y J V : Tide} {n : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)}

theorem exact_moment (h : Matched D E S a F) (ht : relative a F)
    (hr : Tendsto (lapse n a) F (𝓝 0))
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hv : Slope a H)
    (hs : Near a (invisible S) X)
    (hx : Lead a n (normalized a G-normalized a H-X) (d • M)) (hd : d ≠ 0) :
    M ∈ invisible S := by
  let : F.NeBot := h.1
  by_contra hn
  obtain ⟨A,ha,ho⟩ := dual_separate hn
  obtain ⟨q,hq,hw⟩ := quotient h ht hg hh hv ho hs hx
  have he := tendsto_nhds_unique hw (hr.mul hq)
  rw [map_smul,ha,smul_eq_mul,mul_one,zero_mul] at he
  exact hd he

theorem Lead.compare (h : Lead a n (normalized a G-X) (d • M))
    (k : Lead a n (normalized a H-Y) (d • N)) :
    Lead a n (normalized a G-normalized a H-(X-Y)) (d • (M-N)) := by
  rw [sub_sub_sub_comm,smul_sub]
  exact h.sub k

theorem first_moment (h : Matched D E S a F) (hr : bias 0 a F)
    (hg : Rich D a G) (hh : Rich E a H) : D a - E a ∈ invisible S := by
  obtain ⟨J,hj,_,hj₁,_,_⟩ := hg.2.2
  obtain ⟨V,hv,_,hv₁,_,_⟩ := hh.2.2
  have hp := hj₁.sub hv₁
  rw [hj.eq_of_nhds,hv.eq_of_nhds,← smul_sub] at hp
  exact exact_moment h (h.bias_relative hr) (n := 2) hr hg.1 hh.1 hh.2.1
    (X := 0) (Eventually.of_forall fun _ => (invisible S).zero_mem)
    (by rw [sub_zero]; exact hp) (by norm_num : (-(1/3):ℝ) ≠ 0)

theorem second_moment (h : Matched D E S a F) (hr : slow a F)
    (hg : Rich D a G) (hh : Rich E a H) (hn : Near a (invisible S) (D-E)) :
    D a * D a - E a * E a ∈ invisible S := by
  obtain ⟨J,hj,hc,_,hj₂,_⟩ := hg.2.2
  obtain ⟨V,hv,hd,_,hv₂,_⟩ := hh.2.2
  have hi : Near a (invisible S) (J-V) := by
    filter_upwards [hj,hv,hn] with t hp hq hu
    simpa only [Pi.sub_apply,hp,hq] using hu
  have hp := hj₂.compare hv₂
  rw [hj.eq_of_nhds,hv.eq_of_nhds] at hp
  exact exact_moment h (h.bias_relative (show bias 0 a F from short_lapse h hr (n:=2) (by decide)))
    (n := 4) (short_lapse h hr (by decide)) hg.1 hh.1 hh.2.1 (first_near hc hd hi)
    hp (by norm_num)

theorem third_moment (hg : Rich D a G) (hh : Rich E a H)
    (hn : Near a (invisible S) (D-E)) (hs : Near a scalar (D+E)) :
    ∃ Z : Tide, Near a (invisible S) Z ∧
      Lead a 6 (normalized a G-normalized a H-Z)
        ((-(2/945):ℝ) • (D a * D a * D a - E a * E a * E a)) := by
  obtain ⟨J,hj,hc,_,_,hj₃⟩ := hg.2.2
  obtain ⟨V,hv,hd,_,_,hv₃⟩ := hh.2.2
  have hi : Near a (invisible S) (J-V) := by
    filter_upwards [hj,hv,hn] with t hp hq hu
    simpa only [Pi.sub_apply,hp,hq] using hu
  have ht : Near a scalar (J+V) := by
    filter_upwards [hj,hv,hs] with t hp hq hu
    simpa only [Pi.add_apply,hp,hq] using hu
  rw [← sub_add_eq_sub_sub] at hj₃ hv₃
  have hp := hj₃.compare hv₃
  rw [hj.eq_of_nhds,hv.eq_of_nhds] at hp
  refine ⟨_,?_,hp⟩
  have h1 := first_near hc hd hi
  have h2 := second_near hc hd hi ht
  filter_upwards [h1,h2] with t hu hw
  simp only [Pi.sub_apply,Pi.add_apply] at hu hw ⊢
  rw [add_sub_add_comm]
  exact (invisible S).add_mem hu hw

theorem drift (h : Matched D E S a F) (hg : Rich D a G) (hh : Rich E a H)
    (hn : Near a (invisible S) (D-E)) (hs : Near a scalar (D+E))
    (hl : Radial S L) :
    Tendsto (lapse 6 a) F (𝓝 ((2/945:ℝ)*L (D a * D a * D a - E a * E a * E a))) := by
  obtain ⟨Z,hz,he⟩ := third_moment hg hh hn hs
  have hr := h.bias_relative (h.drift hg.1 hh.1 hl)
  obtain ⟨q,hq,hw⟩ := quotient h hr hg.1 hh.1 hh.2.1 hl.2 hz he
  rw [hl.1] at hq
  have hi := hw.div hq (by norm_num)
  rw [map_smul,smul_eq_mul,neg_mul,div_neg,div_one,neg_neg] at hi
  apply hi.congr'
  filter_upwards [hq.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with p hp
  exact mul_div_cancel_right₀ _ (ne_of_lt hp)

end Gravity.Plane.Seventh
end

/-!
For a symmetric two by two matrix X with nonzero trace and determinant,
a vanishing anticommutator forces the other matrix to be zero.
The algebraic argument avoids differentiating any eigenvalue.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {M N A B X Y : Mat 2} {c : ℝ} {S : Set (FieldVec 2)}
    {L : Mat 2 →ₗ[ℝ] ℝ}

theorem square_formula (X : Mat 2) :
    X * X = X.trace • X - X.det • (1 : Mat 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,trace_fin_two,det_fin_two,
    Fin.sum_univ_two] <;> ring

theorem cube_formula (X : Mat 2) :
    X * X * X = (X.trace^2-X.det) • X - (X.trace*X.det) • (1 : Mat 2) := by
  rw [square_formula,sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,square_formula]
  module

theorem no_anticommuting (ht : X.trace ≠ 0) (hd : X.det ≠ 0)
    (h : A*X+X*A=0) : A=0 := by
  have he := eq_neg_of_add_eq_zero_left h
  have hh : A*(X*X) = X*X*A := by
    rw [← Matrix.mul_assoc,he,neg_mul,Matrix.mul_assoc,he,mul_neg,neg_neg,Matrix.mul_assoc]
  rw [square_formula,mul_sub,sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul,one_mul,mul_one] at hh
  have hx : A*X = X*A := smul_right_injective _ ht (sub_left_inj.mp hh)
  have hz : (2:ℝ) • (A*X) = 0 := by rw [← hx] at h; rw [two_smul,h]
  have hu := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [← mul_nonsing_inv_cancel_right X A (isUnit_iff_ne_zero.mpr hd),hu,zero_mul]

theorem square_forces_scalar (ht : (A-B).trace ≠ 0) (hd : (A-B).det ≠ 0)
    (h : A*A-B*B=c • (A-B)) : A+B = c • (1 : Mat 2) := by
  apply sub_eq_zero.mp
  apply no_anticommuting ht hd
  calc
    _ = (2:ℝ) • (A*A-B*B-c • (A-B)) := by
      simp only [sub_mul,mul_sub,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,
        one_mul,mul_one]
      module
    _ = 0 := by rw [h,sub_self,smul_zero]

theorem cubic_identity (h : A+B=c • (1 : Mat 2)) :
    A*A*A-B*B*B = (1/4:ℝ) • ((A-B)*(A-B)*(A-B)) + (3*c^2/4) • (A-B) := by
  have hb : B = c • (1 : Mat 2) - A := eq_sub_of_add_eq' h
  rw [hb]
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]
  module

theorem exposed (hl : Radial S L) (hx : A-B ∈ invisible S) (hs : A+B ∈ scalar) :
    L (A*A*A-B*B*B) = -((A-B).trace*(A-B).det)/4 := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hs
  rw [cubic_identity hc.symm,cube_formula,map_add,map_smul,map_smul,map_sub,
    map_smul,map_smul,hl.2 _ hx,hl.1]
  simp only [smul_eq_mul]
  ring

def Resolving (S : Set (FieldVec 2)) : Prop :=
  HarmonicSites S ∧ ¬ Cocircular S ∧
  ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M → M.det = 0 → M = 0

theorem Resolving.data (h : Resolving S) (ha : A.IsSymm) (hb : B.IsSymm)
    (hne : A ≠ B) (hx : A-B ∈ invisible S) (hy : A*A-B*B ∈ invisible S) :
    (A-B).trace ≠ 0 ∧ (A-B).det ≠ 0 ∧ A+B ∈ scalar := by
  have hz := sub_ne_zero.mpr hne
  have hs := ha.sub hb
  have ht : (A-B).trace ≠ 0 := fun h' => hz (h.1 _ hs h' hx)
  have hd : (A-B).det ≠ 0 := fun h' => hz (h.2.2 _ hs hx h')
  refine ⟨ht,hd,?_⟩
  let c := (A*A-B*B).trace / (A-B).trace
  have he : A*A-B*B = c • (A-B) := by
    apply sub_eq_zero.mp
    apply h.1
    · change (A*A-B*B-c • (A-B))ᵀ = A*A-B*B-c • (A-B)
      rw [transpose_sub,transpose_sub,transpose_smul,transpose_mul,transpose_mul,
        ha.eq,hb.eq,hs.eq]
    · rw [trace_sub,trace_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ ht).symm
    exact (invisible S).sub_mem hy ((invisible S).smul_mem _ hx)
  exact Submodule.mem_span_singleton.mpr ⟨c,(square_forces_scalar ht hd he).symm⟩

end Gravity.Plane.Seventh
end

/-!
The identified object is a continuous symmetric Brinkmann profile.
No differentiability or absence of distant caustics is assumed in
this part.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N : Mat 2} {D E G H X : Tide} {n : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ} {R K : Rule}

def Compare (R : Rule) (S : Set (FieldVec 2)) (T : Set ℝ) (D E : Tide) : Prop :=
  ∀ a ∈ T, ∃ F, Matched D E S a F ∧ R a F

def Determines (R : Rule) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → Compare R S T D E → D = E

def DeterminesEnergy (κ : ℝ) (R : Rule) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Compare R S T D E → D = E ∧ A = B

theorem Determines.energy (h : Determines R S T) (hk : 0 < κ) : DeterminesEnergy κ R S T := by
  intro D E A B hd he hh
  have hx := h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh
  refine ⟨hx,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hx]

theorem Resolving.determines (h : Resolving S) (ht : Dense T) : Determines slow S T := by
  intro D E hd hs he hu hh
  have hdense (X : Tide) (hc : Continuous X) (hx : ∀ a ∈ T, X a ∈ invisible S) :
      ∀ a, X a ∈ invisible S :=
    fun a => ((invisible S).isClosed_of_finiteDimensional.preimage hc).closure_subset_iff.mpr
      (show T ⊆ X ⁻¹' (invisible S : Set (Mat 2)) from fun b hb => hx b hb) (ht a)
  have he₁ : ∀ a, D a - E a ∈ invisible S := by
    refine hdense (D-E) (hd.sub he) ?_
    intro a ha
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨F,hF,hr⟩ := hh a ha
    exact first_moment hF (short_lapse hF hr (n:=2) (by decide)) hG hH
  have hx (a : ℝ) : Near a (invisible S) (D-E) := Eventually.of_forall he₁
  have he₂ : ∀ a, D a*D a - E a*E a ∈ invisible S := by
    refine hdense (D*D-E*E) ((hd.mul hd).sub (he.mul he)) ?_
    intro a ha
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨F,hF,hr⟩ := hh a ha
    exact second_moment hF hr hG hH (hx a)
  obtain ⟨L,hL⟩ := radial_exists (fun hv => h.2.1 ((cocircular_iff _).mpr hv))
  have eq : EqOn D E T := by
    intro a ha
    by_contra hn
    obtain ⟨ht',hd',_⟩ := h.data (hs a) (hu a) hn (he₁ a) (he₂ a)
    have hv : Near a scalar (D+E) := by
      filter_upwards [(isClosed_eq hd he).isOpen_compl.mem_nhds hn] with b hb
      exact (h.data (hs b) (hu b) hb (he₁ b) (he₂ b)).2.2
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨F,hF,hr⟩ := hh a ha
    let : F.NeBot := hF.1
    have hc := tendsto_nhds_unique (drift hF hG hH (hx a) hv hL) hr
    rw [exposed hL (he₁ a) hv.self_of_nhds] at hc
    exact (mul_ne_zero (by norm_num) (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht' hd'))
      (by norm_num))) hc
  exact funext fun a => (isClosed_eq hd he).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

theorem precise (h : Matched D E S a F) (hr : tolerance ε a F) :
    bias 0 a F := by
  have hh := (h.left.pow 4).const_mul ε
  rw [show (0:ℝ)^4 = 0 by norm_num,mul_zero] at hh
  unfold bias
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hh
  filter_upwards [h.positive,hr] with p ha hq
  have hu := sub_pos.mpr ha.1
  simp only [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos hu 3)]
  rw [div_le_iff₀ (pow_pos hu 3)]
  exact hq.trans_eq (by ring)

theorem quadratic_determines (h : QuadraticSites S) (ht : Dense T) :
    Determines (bias 0) S T := by
  intro D E hd hs he hu hh
  have eq : EqOn D E T := by
    intro a ha
    obtain ⟨G,hG⟩ := rich hd hs a
    obtain ⟨H,hH⟩ := rich he hu a
    obtain ⟨F,hF,hr⟩ := hh a ha
    obtain ⟨k,v,hv⟩ := (show VanishesModuloAffine S (D a-E a) from first_moment hF hr hG hH)
    exact sub_eq_zero.mp (h _ _ _ ((hs a).sub (hu a)) hv).1
  exact funext fun a => (isClosed_eq hd he).closure_subset_iff.mpr
    (show T ⊆ {t | D t = E t} from fun _ h' => eq h') (ht a)

theorem Determines.weaken (h : Determines R S T)
    (hi : ∀ {D E a F}, Matched D E S a F → K a F → R a F) : Determines K S T := by
  intro D E hd hs he hu hh
  apply h _ _ hd hs he hu
  intro a ha
  obtain ⟨F,hF,hk⟩ := hh a ha
  exact ⟨F,hF,hi hF hk⟩

theorem DeterminesEnergy.weaken (h : DeterminesEnergy κ R S T)
    (hi : ∀ {D E a F}, Matched D E S a F → K a F → R a F) :
    DeterminesEnergy κ K S T := by
  intro D E A B hd he hh
  apply h _ _ _ _ hd he
  intro a ha
  obtain ⟨F,hF,hk⟩ := hh a ha
  exact ⟨F,hF,hi hF hk⟩

end Gravity.Plane.Seventh
end

/-!
Degenerate five-line configurations. In the rank-one case the
whole short-time signal in the blind direction is lost, even with
perfectly paired receiver phases.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B K : Mat 2} {D E G H X Y J V C W : Tide}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ}

theorem projected_straight (h : MatrixField D X Y)
    (hk : ∀ᶠ t in 𝓝 a, K * D t = 0) :
    ∀ᶠ t in 𝓝 a, K*X t = K*X a + (t-a) • (K*Y a) := by
  obtain ⟨l,r,ht,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hk
  have he (t : ℝ) (hr : t ∈ Ioo l r) :
      HasDerivAt (fun s => K*Y s) 0 t := by
    apply ((h t).2.const_mul K).congr_deriv
    rw [mul_neg,← Matrix.mul_assoc,hu hr,zero_mul,neg_zero]
  have hv (t : ℝ) (hr : t ∈ Ioo l r) : K*Y t = K*Y a :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (show DifferentiableOn ℝ (fun s => K*Y s) (Ioo l r) from
        fun x hx => (he x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (he x hx).deriv) hr ht
  let f (s : ℝ) := K*X s - (s-a) • (K*Y a)
  have hf (t : ℝ) (hr : t ∈ Ioo l r) : HasDerivAt f 0 t := by
    apply (((h t).1.const_mul K).sub
      (((hasDerivAt_id' t).sub_const a).smul (hasDerivAt_const t (K*Y a)))).congr_deriv
    simp [hv t hr]
  filter_upwards [isOpen_Ioo.mem_nhds ht] with b hb
  have hh := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (show DifferentiableOn ℝ f (Ioo l r) from
      fun t ht' => (hf t ht').differentiableAt.differentiableWithinAt)
    (fun t ht' => (hf t ht').deriv) hb ht
  apply sub_eq_iff_eq_add.mp
  simpa [f] using hh

theorem killed_signal (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hk : ∀ᶠ t in 𝓝 a, K * D t = 0) :
    ∀ᶠ b in 𝓝[>] a, ∃ A, Signal D a b A ∧ K * (A - (b-a)⁻¹ • 1) = 0 := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs a
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he a
  have hz : ∀ᶠ t in 𝓝 a, K*E t = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,hk] with t hv hw
    rwa [← hi hv]
  filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩,
    (projected_straight h.1 hz).filter_mono nhdsWithin_le_nhds,
    (projected_straight h.2.2.2.1 hz).filter_mono nhdsWithin_le_nhds] with b hb hj hc
  obtain ⟨P,hP⟩ := receiver_coordinates he hu ha hb.1
  obtain ⟨h₁,h₂⟩ := h.source he hu ha hb.1
  have heq := hi.mono (Icc_subset_Ioo ht.1 hb.2)
  refine ⟨sourceMatrix J C b,⟨h₁,fun z => ?_,P,fun p z v => ?_⟩,?_⟩
  · rw [flight_replace heq,h₂]
  · rw [reach_eq_on (p := co a v z) (q := co b p.2 p.1) heq,latest_iff he hu ha hb.1,hP,h₂]
  rw [h.2.1,h.2.2.1,mul_zero,mul_one,zero_add] at hj
  rw [h.2.2.2.2.1,h.2.2.2.2.2,mul_one,mul_zero,smul_zero,add_zero] at hc
  have hh : (b-a) • (K * sourceMatrix J C b) = K := by
    rw [← Matrix.smul_mul,← hj,Matrix.mul_assoc,sourceMatrix,
      mul_nonsing_inv_cancel_left _ _ (h.regular ha hb.1),hc]
  rw [mul_sub,Matrix.mul_smul,mul_one,sub_eq_zero]
  exact ((inv_smul_smul₀ (sub_pos.mpr hb.1).ne' _).symm.trans
    (congrArg (fun Z => (b-a)⁻¹ • Z) hh))

theorem sandwich (M A : Mat 2) (hd : M.det = 0) : M*A*M = (M*A).trace • M := by
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,trace_fin_two,Fin.sum_univ_two]
  · linear_combination -(A 1 1)*hd
  · linear_combination (A 0 1)*hd
  · linear_combination (A 1 0)*hd
  · linear_combination -(A 0 0)*hd

theorem rank_one (hm : M.IsSymm) (ha : A.IsSymm) (hd : M.det = 0)
    (ht : M.trace ≠ 0) (hk : (M-M.trace • (1:Mat 2))*A=0) :
    A ∈ Submodule.span ℝ ({M} : Set (Mat 2)) := by
  rw [sub_mul,Matrix.smul_mul,one_mul,sub_eq_zero] at hk
  have hr := congrArg Matrix.transpose hk
  rw [transpose_mul,hm.eq,ha.eq,transpose_smul,ha.eq] at hr
  have hn := mul_ne_zero ht ht
  refine Submodule.mem_span_singleton.mpr ⟨(M.trace*M.trace)⁻¹ * (M*A).trace,?_⟩
  rw [← smul_smul,← sandwich M A hd,hk,Matrix.smul_mul,hr,smul_smul M.trace,
    inv_smul_smul₀ hn]

theorem singular_catalogues (hm : M.IsSymm) (ht : M.trace ≠ 0) (hd : M.det = 0)
    (hv : M ∈ invisible S) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, Catalogue (fun _ => M) 0 S a b b := by
  let K := M - M.trace • (1:Mat 2)
  have hk : K * M = 0 := by
    unfold K
    rw [sub_mul,Matrix.smul_mul,one_mul,square_formula,
      hd,zero_smul,sub_zero,sub_self]
  have h₁ := killed_signal (D := fun _ => M) (a := a) continuous_const (fun _ => hm)
    (K := K) (Eventually.of_forall fun _ => hk)
  have h₂ := killed_signal (D := 0) (a := a) continuous_const (fun _ => Matrix.isSymm_zero)
    (K := 1) (Eventually.of_forall fun _ => by simp)
  filter_upwards [h₁,h₂] with b ha hb
  obtain ⟨A,hA,hX⟩ := ha
  obtain ⟨B,hB,hY⟩ := hb
  rw [one_mul,sub_eq_zero] at hY
  rw [← hY] at hX
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (rank_one hm (hA.1.sub hB.1) hd ht hX)
  apply hA.catalogue hB
  rw [← hc]
  exact (invisible S).smul_mem _ hv

theorem radial_catalogues (hv : (1 : Mat 2) ∈ invisible S) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, Catalogue 1 0 S a b b := by
  have hs : ∀ t, ((1:Tide) t).IsSymm := fun _ => Matrix.isSymm_one
  have ht : ∀ t, ((0:Tide) t).IsSymm := fun _ => Matrix.isSymm_zero
  obtain ⟨G,hG⟩ := signal_curve (D := 1) continuous_const hs a
  obtain ⟨H,hH⟩ := signal_curve (D := 0) continuous_const ht a
  have h₁ := hG.radial_near hs (Eventually.of_forall fun _ => by simp)
  have h₂ := hH.radial_near ht (Eventually.of_forall fun _ => by simp)
  filter_upwards [h₁,h₂] with b ha hb
  apply ha.1.catalogue hb.1
  have hh := free_split (G b - H b)
  rw [map_sub,ha.2,hb.2,sub_zero,zero_add] at hh
  rw [← hh]
  exact (invisible S).smul_mem _ hv

def Synchronized (κ : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    (∀ a ∈ T, ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b) → D = E ∧ A = B

theorem Synchronized.flat (h : Synchronized κ S T) (hk : 0 < κ)
    (hm : M.IsSymm) (hp : 0 ≤ M.trace)
    (hc : ∀ a, ∀ᶠ b in 𝓝[>] a, Catalogue (fun _ => M) 0 S a b b) : M = 0 := by
  have hd : RegularTide ∞ (fun _ => M) := ⟨contDiff_const,fun _ => hm⟩
  have he : RegularTide ∞ 0 := ⟨contDiff_const,fun _ => Matrix.isSymm_zero⟩
  obtain ⟨A,hA⟩ := hd.energy (fun _ => hp) hk
  obtain ⟨B,hB⟩ := he.energy (fun _ => by simp) hk
  exact congrFun (h _ _ _ _ hA hB (fun a _ => hc a)).1 0

theorem Synchronized.necessary (h : Synchronized κ S T) (hk : 0 < κ) :
    Resolving S ∧ Dense T := by
  have hh : VacuumCatalogueRecovery S T := by
    intro D E hd he hh
    exact (h _ _ _ _ (hd.energy hk) (he.energy hk) hh).1
  obtain ⟨hf,ht⟩ := (vacuum_sampling_iff S T).2.mp hh
  refine ⟨⟨hf,?_,?_⟩,ht⟩
  · intro hn
    exact one_ne_zero (h.flat hk Matrix.isSymm_one (by norm_num [trace_fin_two])
      (radial_catalogues ((cocircular_iff S).mp hn)))
  intro M hm hv hd
  by_cases hn : M.trace = 0
  · exact hf _ hm hn hv
  have hb : (M.trace • M).IsSymm := by
    change (M.trace • M)ᵀ = _
    rw [transpose_smul,hm.eq]
  have hc : (M.trace • M).trace = M.trace^2 := by rw [trace_smul,smul_eq_mul,pow_two]
  have hx : (M.trace • M).det = 0 := by simp [hd]
  have hz := h.flat hk hb (hc.symm ▸ sq_nonneg M.trace)
    (singular_catalogues hb (by rw [hc]; exact pow_ne_zero _ hn) hx
      ((invisible S).smul_mem _ hv))
  exact (smul_eq_zero.mp hz).resolve_left hn

end Gravity.Plane.Seventh
end

/-!
Sharpness will match the entire receiver catalogue in both directions
at every short launch window. The matching bijection may depend on the
window. The positive direction only requires a shared pair of readings.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {R : Rule}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ}

def Covered (ε : ℝ) (D E : Tide) (S : Set (FieldVec 2)) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝[>] a, ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U, Catalogue D E S a b c ∧ |c-b| ≤ ε*(b-a)^7

def PairedDirectories (κ ε : ℝ) (S : Set (FieldVec 2)) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    (∀ a ∈ T, Covered ε D E S a ∧ Covered ε E D S a) → D = E ∧ A = B

theorem diagonal (h : SharedGerm D E S a) :
    ∃ F, Matched D E S a F ∧ slow a F := by
  let J := 𝓝[>] a ⊓ 𝓟 {b | SharedReading D E S a b b}
  let : J.NeBot := frequently_iff_neBot.mp h
  have hu : Tendsto id J (𝓝[>] a) := tendsto_id.mono_left inf_le_left
  refine ⟨J.map (fun b => (b,b)),⟨inferInstance,tendsto_map'_iff.mpr hu,
    tendsto_map'_iff.mpr hu,eventually_map.mpr ?_⟩,?_⟩
  · exact eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')
  apply tendsto_map'_iff.mpr
  simp [Function.comp_def,lapse]

theorem determines_sync (h : DeterminesEnergy κ slow S T) : Synchronized κ S T := by
  intro D E A B hd he hh
  exact h _ _ _ _ hd he fun a ha =>
    diagonal ((hh a ha).mono fun _ hb => hb.shared).frequently

theorem Covered.sync (hp : 0 < ε) (h : ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b) :
    Covered ε D E S a := by
  intro U hU
  filter_upwards [h,hU,self_mem_nhdsWithin] with b hb hu ht
  have hx := sub_pos.mpr (show a < b from ht)
  exact ⟨b,hu,hb,by rw [sub_self,abs_zero]; positivity⟩

theorem PairedDirectories.sync (h : PairedDirectories κ ε S T) (hp : 0 < ε) :
    Synchronized κ S T := by
  intro D E A B hd he hh
  exact h _ _ _ _ hd he fun a ha =>
    ⟨Covered.sync hp (hh a ha),Covered.sync hp ((hh a ha).mono fun _ h' => h'.symm)⟩

theorem Covered.test (h : Covered ε D E S a) :
    ∃ F, Matched D E S a F ∧ tolerance ε a F := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2 ∧
    |p.2-p.1| ≤ ε*(p.1-a)^7}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  have hn : ∃ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), p ∈ Q := by
    intro hh
    obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp hh
    obtain ⟨b,hb,c,hc,hc',hv⟩ := (hp.and (h {c | q c} hq)).exists
    exact hl hb hc ⟨hc'.shared,hv⟩
  have hi : ∀ᶠ p in J, p ∈ Q :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')
  exact ⟨J,⟨frequently_iff_neBot.mp hn,tendsto_fst.mono_left inf_le_left,
    tendsto_snd.mono_left inf_le_left,hi.mono fun _ h' => h'.1⟩,hi.mono fun _ h' => h'.2⟩

theorem determines_paired (h : DeterminesEnergy κ (tolerance ε) S T) :
    PairedDirectories κ ε S T := by
  intro D E A B hd he hh
  exact h _ _ _ _ hd he fun a ha => (hh a ha).1.test

theorem Covered.from_drift (h : CoversShort D E S a)
    (hd : ∀ F, Matched D E S a F → Tendsto (lapse 6 a) F (𝓝 d)) (he : |d| < ε) :
    Covered ε D E S a := by
  let Q : Set (ℝ × ℝ) := {p | SharedReading D E S a p.1 p.2}
  let J := (𝓝[>] a ×ˢ 𝓝[>] a) ⊓ 𝓟 Q
  have hm : Matched D E S a J :=
    ⟨frequently_iff_neBot.mp h.asynchronous,tendsto_fst.mono_left inf_le_left,
      tendsto_snd.mono_left inf_le_left,
      eventually_inf_principal.mpr (Eventually.of_forall fun _ h' => h')⟩
  have hv : tolerance ε a J := by
    filter_upwards [hm.positive,(hd J hm).abs.eventually (gt_mem_nhds he)] with p hp hl
    change |(p.2-p.1)/(p.1-a)^7| < ε at hl
    rw [abs_div,abs_of_pos (pow_pos (sub_pos.mpr hp.1) 7),
      div_lt_iff₀ (pow_pos (sub_pos.mpr hp.1) 7)] at hl
    exact hl.le
  unfold tolerance J at hv
  obtain ⟨p,hp,q,hq,hr⟩ := eventually_prod_iff.mp (eventually_inf_principal.mp hv)
  intro U hU
  filter_upwards [hp,h (U ∩ {c | q c}) (inter_mem hU hq)] with b hb hc
  obtain ⟨c,⟨hn,hs⟩,hl⟩ := hc
  exact ⟨c,hn,hl,hr hb hs hl.shared⟩

end Gravity.Plane.Seventh
end

/-!
Sharp nonvacuum comparison. Two constant Einstein profiles differ by
a multiple of the hidden symmetric form and have scalar sum. Their
Weyl curvatures can be nonzero everywhere, with two distinct strictly
positive radiation densities.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {R : Rule}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ}

theorem shadow (hs : M.IsSymm) (hv : M ∈ invisible S) (hw : freePart M ≠ 0)
    (hl : Radial S L) : Shadow S (freePart M) L := by
  refine ⟨free_symm hs,free_trace M,hw,Or.inl hl.1,?_⟩
  rintro A ⟨c,hc⟩ hz
  have he : A = c • M := by
    have hu := free_split A
    have hi := free_split M
    have hr : halfTrace A = c*halfTrace M := by
      have ha := congrArg L hu
      have hb := congrArg L hi
      rw [map_add,map_smul,hl.1,smul_eq_mul,mul_one,hl.2 _ hv] at hb
      rw [map_add,hc,map_smul,map_smul,hl.1,smul_eq_mul,smul_eq_mul,mul_one,hz] at ha
      linear_combination ha - c*hb
    calc
      _ = _ := hu.symm
      _ = c • (freePart M + halfTrace M • (1:Mat 2)) := by rw [hc,hr,smul_add,smul_smul]
      _ = _ := by rw [hi]
  rw [he]
  exact (invisible S).smul_mem _ hv

def offset (M : Mat 2) (t : ℝ) : Mat 2 := 1 + t • M

theorem offset_symm (hs : M.IsSymm) (t : ℝ) : (offset M t).IsSymm := by
  unfold offset
  change (1+t • M)ᵀ = _
  rw [transpose_add,transpose_smul,transpose_one,hs.eq]

theorem offset_trace (M : Mat 2) (t : ℝ) : (offset M t).trace = 2+t*M.trace := by
  rw [offset,trace_add,trace_smul,smul_eq_mul]
  simp [trace_one]

theorem offset_free (M : Mat 2) (t : ℝ) : freePart (offset M t) = t • freePart M := by
  rw [offset,map_add,map_smul,freePart_one,zero_add]

theorem offset_biased (M : Mat 2) (t : ℝ) :
    (fun _ : ℝ => offset M t) =
      biased (freePart M) (fun _ => t) (fun _ => 1+t*halfTrace M) := by
  ext1 s
  rw [biased,add_smul,one_smul,← smul_smul,add_comm 1,← add_assoc,← smul_add,free_split]
  exact add_comm _ _

theorem mirrored_cover (hs : M.IsSymm) (hv : M ∈ invisible S) (hw : freePart M ≠ 0)
    (hl : Radial S L) (t a : ℝ) :
    CoversShort (fun _ => offset M t) (fun _ => offset M (-t)) S a := by
  rw [offset_biased M t,offset_biased M (-t)]
  exact (shadow hs hv hw hl).covers_biased continuous_const continuous_const
    continuous_const continuous_const (Or.inl hl.1)

def skew (M : Mat 2) (t : ℝ) : ℝ :=
  let Z := offset M t - offset M (-t)
  (2/945:ℝ) * (-(Z.trace * Z.det)/4)

theorem skew_value (M : Mat 2) (t : ℝ) :
    skew M t = -(4/945:ℝ)*t^3*M.trace*M.det := by
  have he : offset M t - offset M (-t) = (2*t) • M := by unfold offset; module
  dsimp only [skew]
  rw [he,trace_smul,smul_eq_mul,Matrix.det_smul,Fintype.card_fin]
  ring

theorem mirrored_drift (hs : M.IsSymm) (hv : M ∈ invisible S) (hl : Radial S L)
    (h : Matched (fun _ => offset M t) (fun _ => offset M (-t)) S a F) :
    Tendsto (lapse 6 a) F (𝓝 (skew M t)) := by
  obtain ⟨G,hG⟩ := rich (D := fun _ => offset M t) continuous_const (fun _ => offset_symm hs _) a
  obtain ⟨H,hH⟩ := rich (D := fun _ => offset M (-t)) continuous_const (fun _ => offset_symm hs _) a
  have hx : offset M t-offset M (-t) ∈ invisible S := by
    rw [show offset M t-offset M (-t) = (2*t) • M by unfold offset; module]
    exact (invisible S).smul_mem _ hv
  have hy : offset M t+offset M (-t) ∈ scalar := by
    refine Submodule.mem_span_singleton.mpr ⟨2,?_⟩
    unfold offset
    module
  have hh := drift h hG hH (Eventually.of_forall fun _ => hx)
    (Eventually.of_forall fun _ => hy) hl
  rw [exposed hl hx hy] at hh
  exact hh

theorem scale_exists (M : Mat 2) (hp : 0 < ε) :
    ∃ t, 0 < t ∧ t < ε ∧ |t*M.trace| < 1 ∧ |skew M t| < ε := by
  have hc : Continuous (skew M) := by
    simp_rw [show skew M = fun t => -(4/945:ℝ)*t^3*M.trace*M.det from funext (skew_value M)]
    fun_prop
  have hs : |skew M 0| < ε := by simpa [skew_value] using hp
  have ht : Tendsto (fun t : ℝ => |t*M.trace|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (ht₀.mul_const M.trace).abs
  have hh : Tendsto (fun t => |skew M t|) (𝓝[>] (0:ℝ)) (𝓝 |skew M 0|) :=
    hc.abs.continuousWithinAt
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < ε ∧ |t*M.trace| < 1 ∧ |skew M t| < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp),
      ht.eventually (gt_mem_nhds zero_lt_one),hh.eventually (gt_mem_nhds hs)]
      with t h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  exact he.exists

theorem Resolving.hidden (h : Resolving S) (hn : ¬ QuadraticSites S)
    (hk : 0 < κ) (hp : 0 < ε) :
    ∃ (D E : Tide) (A B : MetricField 2) (d : ℝ),
      EnergySolution κ D A ∧ EnergySolution κ E B ∧
      0 < |d| ∧ |d| < ε ∧
      (∀ a, 0 < (D a).trace ∧ 0 < (E a).trace ∧ (D a).trace ≠ (E a).trace ∧
        a ∈ WeylActive D ∧ a ∈ WeylActive E) ∧
      (∀ a, Covered ε D E S a ∧ Covered ε E D S a) ∧
      ∀ a F, Matched D E S a F → Tendsto (lapse 6 a) F (𝓝 d) := by
  obtain ⟨M,k,v,hs,hm,hv⟩ := invisible_quadratic 0 hn
  have hi : M ∈ invisible S := (show VanishesModuloAffine S M from ⟨k,v,hv⟩)
  have ht : M.trace ≠ 0 := fun hh => hm (h.1 M hs hh hi)
  have hd : M.det ≠ 0 := fun hh => hm (h.2.2 M hs hi hh)
  have hw : freePart M ≠ 0 := by
    intro hh
    have hu := free_split M
    rw [hh,zero_add] at hu
    have hc : halfTrace M ≠ 0 := fun he => hm (by rw [← hu,he,zero_smul])
    apply h.2.1
    apply (cocircular_iff _).mpr
    have hm' := (invisible S).smul_mem (halfTrace M)⁻¹ hi
    rw [show (halfTrace M)⁻¹ • M = (1:Mat 2) from
      (congrArg (fun N => (halfTrace M)⁻¹ • N) hu.symm).trans (inv_smul_smul₀ hc _)] at hm'
    exact hm'
  obtain ⟨L,hl⟩ := radial_exists (fun hv => h.2.1 ((cocircular_iff _).mpr hv))
  obtain ⟨t,ht',_,ha,hb⟩ := scale_exists M hp
  have hd₁ : RegularTide ∞ (fun _ => offset M t) := ⟨contDiff_const,fun _ => offset_symm hs _⟩
  have hd₂ : RegularTide ∞ (fun _ => offset M (-t)) := ⟨contDiff_const,fun _ => offset_symm hs _⟩
  have h₁ : 0 < (offset M t).trace := by rw [offset_trace]; linarith [(abs_lt.mp ha).1]
  have h₂ : 0 < (offset M (-t)).trace := by rw [offset_trace]; linarith [(abs_lt.mp ha).2]
  obtain ⟨A,hA⟩ := hd₁.energy (fun _ => h₁.le) hk
  obtain ⟨B,hB⟩ := hd₂.energy (fun _ => h₂.le) hk
  refine ⟨_,_,A,B,skew M t,hA,hB,?_,hb,?_,?_,fun a F hu => mirrored_drift hs hi hl hu⟩
  · rw [abs_pos,skew_value]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht'.ne')) ht) hd
  · intro a
    refine ⟨h₁,h₂,?_,?_,?_⟩
    · rw [offset_trace,offset_trace]
      intro he
      exact mul_ne_zero ht'.ne' ht (by linarith)
    · rw [weyl_active_eq hA.tide]
      change freePart (offset M t) ≠ 0
      rw [offset_free]
      exact smul_ne_zero ht'.ne' hw
    · rw [weyl_active_eq hB.tide]
      change freePart (offset M (-t)) ≠ 0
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

end Gravity.Plane.Seventh
end

/-!
Sharp timing theorem and explicit arrays. Source null generators are
calibrated. Time uncertainty concerns only the receiving event. The
positive result allows continuous symmetric tides. Every obstruction
can already occur for smooth solutions with nonnegative null energy.
-/
noncomputable section
namespace Gravity.Plane.Seventh
open Matrix Gravity.Parallel Axis Timing Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a t d ε κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {R : Rule}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set (FieldVec 2)} {T : Set ℝ}

theorem PairedDirectories.necessary (h : PairedDirectories κ ε S T)
    (hk : 0 < κ) (hp : 0 < ε) : QuadraticSites S ∧ Dense T := by
  obtain ⟨hs,ht⟩ := (h.sync hp).necessary hk
  refine ⟨?_,ht⟩
  by_contra hn
  obtain ⟨D,E,A,B,d,hd,he,_,_,hv,hc,_⟩ := hs.hidden hn hk hp
  have hh := (h D E A B hd he (fun a _ => hc a)).1
  exact (hv 0).2.2.1 (by rw [hh])

theorem seventh_power (hk : 0 < κ) (hp : 0 < ε) (S : Set (FieldVec 2)) (T : Set ℝ) :
    (Determines slow S T ↔ Resolving S ∧ Dense T) ∧
    (DeterminesEnergy κ slow S T ↔ Resolving S ∧ Dense T) ∧
    (Synchronized κ S T ↔ Resolving S ∧ Dense T) ∧
    (Determines (tolerance ε) S T ↔ QuadraticSites S ∧ Dense T) ∧
    (DeterminesEnergy κ (tolerance ε) S T ↔ QuadraticSites S ∧ Dense T) ∧
    (PairedDirectories κ ε S T ↔ QuadraticSites S ∧ Dense T) ∧
    (Determines (bias 0) S T ↔ QuadraticSites S ∧ Dense T) ∧
    (DeterminesEnergy κ (bias 0) S T ↔ QuadraticSites S ∧ Dense T) := by
  have f : Resolving S ∧ Dense T → Determines slow S T := fun h => h.1.determines h.2
  have g : DeterminesEnergy κ slow S T → Resolving S ∧ Dense T :=
    fun h => (determines_sync h).necessary hk
  have i : QuadraticSites S ∧ Dense T → Determines (bias 0) S T :=
    fun h => quadratic_determines h.1 h.2
  have j : DeterminesEnergy κ (tolerance ε) S T → QuadraticSites S ∧ Dense T :=
    fun h => (determines_paired h).necessary hk hp
  have l : QuadraticSites S ∧ Dense T → Determines (tolerance ε) S T :=
    fun h => (i h).weaken (fun h' => precise h')
  have m : DeterminesEnergy κ (bias 0) S T → QuadraticSites S ∧ Dense T :=
    fun h => j (h.weaken (fun h' => precise h'))
  exact ⟨⟨fun h => g (h.energy hk),f⟩,
    ⟨g,fun h => (f h).energy hk⟩,
    ⟨fun h => h.necessary hk,fun h => determines_sync ((f h).energy hk)⟩,
    ⟨fun h => j (h.energy hk),l⟩,
    ⟨j,fun h => (l h).energy hk⟩,
    ⟨fun h => h.necessary hk hp,fun h => determines_paired ((l h).energy hk)⟩,
    ⟨fun h => m (h.energy hk),i⟩,
    ⟨m,fun h => (i h).energy hk⟩⟩

def oblique : Set (FieldVec 2) := {![0,0],![1,0],![-1,0],![0,1],![1,2]}

theorem oblique_equations (hs : M.IsSymm) (hv : VanishesModuloAffine oblique M) :
    M 0 0 = 0 ∧ M 1 1 = -2*M 0 1 ∧ M 1 0 = M 0 1 := by
  obtain ⟨k,v,h⟩ := hv
  have e₀ := h ![0,0] (by simp [oblique])
  have e₁ := h ![1,0] (by simp [oblique])
  have e₂ := h ![-1,0] (by simp [oblique])
  have e₃ := h ![0,1] (by simp [oblique])
  have e₄ := h ![1,2] (by simp [oblique])
  have h₀ : M 1 0 = M 0 1 := hs.apply 0 1
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two,h₀] at e₀ e₁ e₂ e₃ e₄
  exact ⟨by linarith,by linarith,h₀⟩

theorem oblique_resolves : Resolving oblique := by
  have hh (M : Mat 2) (hs : M.IsSymm) (hv : VanishesModuloAffine oblique M)
      (hz : M.trace = 0 ∨ M.det = 0) : M = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := oblique_equations hs hv
    have hu : M 0 1 = 0 := by
      rcases hz with h|h
      · rw [trace_fin_two,h₁,h₂] at h
        linarith
      rw [det_fin_two,h₁,h₃] at h
      simpa using h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃,hu]
  refine ⟨fun M hs hz hv => hh M hs hv (Or.inl hz),?_,fun M hs hv hz => hh M hs hv (Or.inr hz)⟩
  intro hc
  have hv := (oblique_equations Matrix.isSymm_one ((cocircular_iff _).mp hc)).1
  simp at hv

theorem oblique_count : oblique.encard = 5 := by
  refine le_antisymm ?_ oblique_resolves.1.minimum
  unfold oblique
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1) 1
    _ = _ := by rw [encard_singleton]; norm_num

theorem seventh_optimum (hk : 0 < κ) (hp : 0 < ε) (ht : Dense T) :
    oblique.encard = 5 ∧ DeterminesEnergy κ slow oblique T ∧
    (∀ S, Synchronized κ S T → 5 ≤ S.encard) ∧
    (sumSites 2).encard = 6 ∧ DeterminesEnergy κ (bias 0) (sumSites 2) T ∧
    (∀ S, PairedDirectories κ ε S T → 6 ≤ S.encard) := by
  refine ⟨oblique_count,(oblique_resolves.determines ht).energy hk,
    fun _ h => (h.necessary hk).1.1.minimum,?_,(quadratic_determines (sum_quadratic 2) ht).energy hk,
    fun _ h => ?_⟩
  · rw [sum_count]
    norm_num [Nat.choose]
  simpa [Nat.choose] using (h.necessary hk hp).1.minimum

theorem opposite_arrays (hk : 0 < κ) (hp : 0 < ε) (ht : Dense T) :
    roundSites.encard = 5 ∧ Recovers relative roundSites T ∧ ¬ Synchronized κ roundSites T ∧
    oblique.encard = 5 ∧ ¬ Recovers (bounded ε) oblique T ∧ DeterminesEnergy κ slow oblique T ∧
    ¬ PairedDirectories κ ε oblique T := by
  refine ⟨round_count,(five_iff hp ht round_count).2.1.mpr round_circle,
    fun h => (h.necessary hk).1.2.1 round_circle,
    oblique_count,fun h => oblique_resolves.2.1 ((five_iff hp ht oblique_count).1.mp h),
    (oblique_resolves.determines ht).energy hk,?_⟩
  intro h
  have hh := (seventh_optimum hk hp ht).2.2.2.2.2 oblique h
  rw [oblique_count] at hh
  norm_num at hh

end Gravity.Plane.Seventh
end
