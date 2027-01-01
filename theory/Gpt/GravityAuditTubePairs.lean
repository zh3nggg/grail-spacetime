import Gpt.GravityAuditTubeWidth

/-!
A formula involving only the aperture values at pairs of points.
It includes nonsymmetric, nonmonotone widths. The half-sized slope
turns the simultaneous nonstrict bounds into a strict fit.
-/
noncomputable section
namespace Gravity.Tube
open Set

variable {W : ℝ → ℝ} {β δ R : ℝ}

def PairTest (W : ℝ → ℝ) : Prop :=
  ∀ K > 0, ∃ R ≥ 1, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
    K * |t-s| ≤ (W t + W s) * R^3

theorem Fits.pair (hf : Fits W β δ R) (hd : 0 < δ)
    {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
    δ * |t-s| < W t + W s := by
  calc
    _ = |(β+δ*t)-(β+δ*s)| := by
      rw [show β+δ*t-(β+δ*s) = δ*(t-s) by ring,abs_mul,abs_of_pos hd]
    _ ≤ _ := abs_sub _ _
    _ < _ := add_lt_add (hf _ ht) (hf _ hs)

theorem fit_of_pairs (hw : ∀ t, 0 < W t) (hr : 0 ≤ R) (hd : 0 < δ)
    (hp : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, δ * |t-s| ≤ W t + W s) :
    ∃ β, Fits W β (δ/2) R := by
  let A := (fun s => -W s - δ*s) '' Icc (-R) R
  have hn : A.Nonempty := (nonempty_Icc.mpr (neg_le_self hr)).image _
  have hu (t : ℝ) (ht : t ∈ Icc (-R) R) : W t - δ*t ∈ upperBounds A := by
    rintro _ ⟨s,hs,rfl⟩
    linarith [hp s hs t ht,mul_le_mul_of_nonneg_left (le_abs_self (t-s)) hd.le]
  have hb : BddAbove A := ⟨_,hu R (right_mem_Icc.mpr (neg_le_self hr))⟩
  refine ⟨sSup A / 2,fun t ht => ?_⟩
  have hl : -W t - δ*t ≤ sSup A := le_csSup hb (mem_image_of_mem _ ht)
  have he : sSup A ≤ W t - δ*t := csSup_le hn (hu t ht)
  exact abs_lt.mpr ⟨by linarith [hw t],by linarith [hw t]⟩

theorem wide_iff_pairs (hW : ∀ t, 0 < W t) : Wide W ↔ PairTest W := by
  constructor
  · intro h K hK
    obtain ⟨R,hr,δ,hd,β,hb,hf⟩ := h K hK
    have hu : 0 < R := zero_lt_one.trans_le hr
    refine ⟨R,hr,fun s hs t ht => ?_⟩
    calc
      _ ≤ δ*R^3*|t-s| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ = δ*|t-s| * R^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf.pair hd hs ht).le (by positivity)
  · intro h K hK
    obtain ⟨R,hr,hp⟩ := h (2*K) (by positivity)
    have hu : 0 < R := zero_lt_one.trans_le hr
    let δ := (2*K)/R^3
    have hδ : 0 < δ := by unfold δ; positivity
    have hh (s : ℝ) (hs : s ∈ Icc (-R) R) (t : ℝ) (ht : t ∈ Icc (-R) R) :
        δ * |t-s| ≤ W t + W s := by
      rw [show δ * |t-s| = (2*K*|t-s|)/R^3 by unfold δ; ring]
      exact (div_le_iff₀ (by positivity)).mpr (hp s hs t ht)
    obtain ⟨β,hf⟩ := fit_of_pairs hW hu.le hδ hh
    exact ⟨R,hr,δ/2,by positivity,β,by unfold δ; field_simp; exact le_rfl,hf⟩

end Gravity.Tube
