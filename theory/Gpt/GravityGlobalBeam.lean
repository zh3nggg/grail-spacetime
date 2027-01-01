import Gpt.GravityChartLimit
import Gpt.GravityPicone

/-!
Existence of a single global Riccati chart from disconjugacy.
No asymptotic or bounded-geometry condition is imposed.
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n}

def WholeBeam (B D : ℝ → Mat n) : Prop :=
  ∀ t, (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t

theorem WholeBeam.beam (h : WholeBeam B D) (L : ℝ) : Beam L B D :=
  fun t _ => h t

theorem WholeBeam.cont (h : WholeBeam B D) : Continuous B :=
  continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt

theorem Long.whole (h : Long D) (hD : Continuous D) :
    ∃ B, WholeBeam B D := by
  choose L hL F hF using h
  let l := Ultrafilter.of (atTop : Filter ℝ)
  have he : (l : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have ea (a : ℝ) : ∀ᶠ i in l, a ≤ L i :=
    ((eventually_ge_atTop a).filter_mono he).mono fun i hi => hi.trans (hL i)
  have hC : ∀ a : ℝ, ∃ C K : ℝ, ∀ᶠ i in l,
      (∀ s ∈ Icc (-a) a, ‖F i s‖ ≤ C) ∧
        ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖F i t - F i s‖ ≤ K * ‖t-s‖ := by
    intro a
    obtain ⟨C,K,hh⟩ := uniform_tube hD a
    exact ⟨C,K,(ea (a+1)).mono fun i hi => hh hi (hF i)⟩
  let _ : ProperSpace (Mat n) := FiniteDimensional.proper ℝ (Mat n)
  obtain ⟨G, cG, hG, hj⟩ := compact_chart_limit hC
  refine ⟨G, ?_⟩
  intro t
  constructor
  · have hc : Continuous (fun X : Mat n => Xᵀ) := (flipLinear n).continuous_of_finiteDimensional
    have h₁ := (hc.tendsto (G t)).comp (hG t)
    have h₂ : (fun i => (F i t)ᵀ) =ᶠ[l] (fun i => F i t) := by
      filter_upwards [ea |t|] with i hi
      exact (hF i t ⟨(neg_le_neg hi).trans (neg_abs_le t), (le_abs_self t).trans hi⟩).1.eq
    exact tendsto_nhds_unique (h₁.congr' h₂) (hG t)
  · let Q (A : ℝ → Mat n) (s : ℝ) := -(A s * A s + D s)
    have hq : TendstoUniformlyOnFilter (fun i => Q (F i)) (Q G) l (𝓝 t) := by
      rw [tendstoUniformlyOnFilter_iff_tendsto]
      have h₁ : Tendsto (fun p : ℝ × ℝ => Q G p.2)
          ((l : Filter ℝ) ×ˢ 𝓝 t) (𝓝 (Q G t)) :=
        ((((cG.mul cG).add hD).neg).tendsto t).comp tendsto_snd
      have h₂ : Tendsto (fun p : ℝ × ℝ => Q (F p.1) p.2)
          ((l : Filter ℝ) ×ˢ 𝓝 t) (𝓝 (Q G t)) :=
        (((hj t).mul (hj t)).add ((hD.tendsto t).comp tendsto_snd)).neg
      exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
    refine hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (g := G) hq ?_
      (Eventually.of_forall hG)
    have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hh : ∀ᶠ s in 𝓝 t, s ∈ Icc (-(|t|+1)) (|t|+1) :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    exact eventually_prod_iff.mpr ⟨_,ea (|t|+1),_,hh, fun {i} hi {s} hs =>
      (hF i s (Icc_subset_Icc (neg_le_neg hi) hi hs)).2⟩

theorem whole_iff_disconjugate (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    (∃ B, WholeBeam B D) ↔ ∀ a b, ¬ Conjugate D a b := by
  constructor
  · rintro ⟨B,h⟩ a b hc
    exact (conjugate_iff_not_long hD hs).mp ⟨a,b,hc⟩ (fun L => ⟨L,le_rfl,B,h.beam L⟩)
  · intro h
    apply Long.whole _ hD
    by_contra hl
    obtain ⟨a,b,hab⟩ := (conjugate_iff_not_long hD hs).mpr hl
    exact h a b hab

end Gravity.Parallel
