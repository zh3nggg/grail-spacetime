import Gpt.GravityCausalOrder

/-!
A uniform bound on the transverse part of a causal diamond. Use
the open cover of a compact interval times the unit sphere by
the directions distinguished by global residual solutions.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {p q : Point n} {y : ℝ → FieldVec n}

def conePatch (B : ℝ → Mat n) (p q : Point n) (y : ℝ → FieldVec n) (R : ℝ) :
    Set (ℝ × FieldVec n) :=
  {z | 1 < 2 * (z.2 ⬝ᵥ residual B y z.1) ∧
    height B q - barrier B y p + y z.1 ⬝ᵥ residual B y z.1 < R}

theorem patch_open (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D y) (R : ℝ) :
    IsOpen (conePatch B p q y R) := by
  have hw : Continuous (fun z : ℝ × FieldVec n => residual B y z.1) :=
    (residual_C1 hd hb hy).continuous.comp continuous_fst
  exact (isOpen_lt (continuous_const (y := 1))
    ((continuous_const (y := (2:ℝ))).mul (continuous_snd.dotProduct hw))).inter
    (isOpen_lt ((continuous_const (y := height B q - barrier B y p)).add
      ((hy.1.continuous.comp continuous_fst).dotProduct hw)) (continuous_const (y := R)))

theorem uniform_patch (hd : Continuous D) (hb : WholeBeam B D) (p q : Point n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (p u) (q u), ∀ x : FieldVec n, ‖x‖ = 1 →
      ∃ y, GlobalField D y ∧ (t,x) ∈ conePatch B p q y R := by
  let S := {y : ℝ → FieldVec n // GlobalField D y}
  let U (R : ℝ) := ⋃ y : S, conePatch B p q y.1 R
  let K := Icc (p u) (q u) ×ˢ Metric.sphere (0 : FieldVec n) 1
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have ho : ∀ R, IsOpen (U R) := fun R =>
    isOpen_iUnion fun y => patch_open hd hb y.2 R
  have hm : Monotone U := by
    intro a b hab z hz
    obtain ⟨y,hz⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨y,hz.1,hz.2.trans_le hab⟩
  have hc : K ⊆ ⋃ R, U R := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    have hh : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hn : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
    have hpos : x ⬝ᵥ x ≠ 0 := mt dotProduct_self_eq_zero.mp hn
    obtain ⟨y,hy,h₀,h₁⟩ := field_initial hd t 0 ((x ⬝ᵥ x)⁻¹ • x)
    refine mem_iUnion.mpr ⟨height B q - barrier B y p + 1,
      mem_iUnion.mpr ⟨⟨y,hy⟩,?_⟩⟩
    change (t,x) ∈ conePatch B p q y _
    simp [conePatch,Parallel.residual,h₀,h₁,dotProduct_smul,hpos]
  obtain ⟨R,hR⟩ := hK.elim_directed_cover U ho hc hm.directed_le
  refine ⟨max R 0,le_max_right _ _,fun t ht x hx => ?_⟩
  have hk : (t,x) ∈ K := ⟨ht,by simpa [Metric.mem_sphere] using hx⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hm (le_max_left R 0) (hR hk))
  exact ⟨y,y.2,hy⟩

theorem transverse_bound (hd : Continuous D) (hb : WholeBeam B D) (p q : Point n) :
    ∃ R : ℝ, ∀ z ∈ diamond (g D) p q, ‖trans z‖ ≤ R := by
  obtain ⟨R,hR,hr⟩ := uniform_patch hd hb p q
  refine ⟨R,?_⟩
  rintro z ⟨hp,hq⟩
  by_cases hn : trans z = 0
  · simpa [hn] using hR
  have hpos := norm_pos_iff.mpr hn
  obtain ⟨y,hy,h₀,h₁⟩ := hr (z u) ⟨hp.u_le,hq.u_le⟩ (‖trans z‖⁻¹ • trans z)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])
  simp only [smul_dotProduct,smul_eq_mul] at h₀
  have h₂ : ‖trans z‖ < 2 * (trans z ⬝ᵥ residual B y (z u)) := by
    rw [← div_eq_inv_mul,← mul_div_assoc,one_lt_div hpos] at h₀
    exact h₀
  have h₃ := hp.barrier_le hd hb hy
  unfold barrier at h₃
  change height B q - barrier B y p + y (z u) ⬝ᵥ residual B y (z u) < R at h₁
  unfold barrier at h₁
  linarith [hq.height_le hd hb]

def unheight (B : ℝ → Mat n) (z : ℝ × ℝ × FieldVec n) : Point n :=
  co z.1 ((z.2.1 + z.2.2 ⬝ᵥ (B z.1 *ᵥ z.2.2))/2) z.2.2

theorem unheight_cont (hb : WholeBeam B D) : Continuous (unheight B) := by
  apply continuous_pi
  intro i
  cases i with
  | u => exact continuous_fst
  | v =>
    have hx : Continuous (fun z : ℝ × ℝ × FieldVec n => z.2.2) :=
      continuous_snd.snd
    exact (continuous_snd.fst.add (hx.dotProduct
      ((hb.cont.comp continuous_fst).matrix_mulVec hx))).div_const 2
  | w i => exact (continuous_apply i).comp continuous_snd.snd

theorem compact_of_beam (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    CompactDiamonds (g D) := by
  intro p q
  obtain ⟨R,hr⟩ := transverse_bound hd hb p q
  let K := Icc (p u) (q u) ×ˢ Icc (height B p) (height B q) ×ˢ
    Metric.closedBall (0 : FieldVec n) R
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine (hk.image (unheight_cont hb)).of_isClosed_subset (diamond_closed hd hb ha p q) ?_
  rintro z ⟨hp,hq⟩
  refine ⟨(z u,height B z,trans z),⟨⟨hp.u_le,hq.u_le⟩,
    ⟨hp.height_le hd hb,hq.height_le hd hb⟩,?_⟩,?_⟩
  · simpa [Metric.mem_closedBall] using hr z ⟨hp,hq⟩
  · simp only [unheight,height]
    rw [sub_add_cancel,mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num),co_trans]

end Gravity.Plane
