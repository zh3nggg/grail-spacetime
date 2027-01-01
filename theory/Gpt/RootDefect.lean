import Gpt.RootSpread

/-!
Any short-interval loss on each tail is charged once. This upgrades
a detection statement (some arbitrarily remote pair) to a bound at
*every* sufficiently remote pair, without choosing a sampling relation.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set

variable {m L P : ℝ} {θ Q R : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem Optical.uniform_cut (h : Optical m θ Q R) (hs : TailLoss R L P)
    (a b : ℝ) (hb : L + P - cost Q a < b) :
    ∃ r : ℝ, ∀ u v : ℝ, r < u → r < v → cut R u v < b := by
  let c := (b - L - P + cost Q a) / 3
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨A,B,hA,hB,ma,mb,cov⟩ := h.strip_bound a hc hc
  obtain ⟨d,hd,s,H⟩ := hs.spread h.ric hc
  obtain ⟨r₁,hr₁⟩ := eventually_avoids_strip hA.measurableSet
    (lt_of_le_of_lt ma ENNReal.ofReal_lt_top).ne hd
  obtain ⟨r₂,hr₂⟩ := eventually_avoids_strip hB.measurableSet
    (lt_of_le_of_lt mb ENNReal.ofReal_lt_top).ne hd
  refine ⟨max (max a s) (max r₁ r₂),?_⟩
  intro u v hu hv
  obtain ⟨hus,hur⟩ := max_lt_iff.mp hu
  obtain ⟨hvs,hvr⟩ := max_lt_iff.mp hv
  obtain ⟨hau,hsu⟩ := max_lt_iff.mp hus
  obtain ⟨hav,hsv⟩ := max_lt_iff.mp hvs
  obtain ⟨x,hx,hxa⟩ := hr₁ u (max_lt_iff.mp hur).1
  obtain ⟨y,hy,hyb⟩ := hr₂ v (max_lt_iff.mp hvr).2
  have hupp : cut R x y < c + c - cost Q a := by
    exact lt_of_not_ge fun he =>
      (cov x y (hau.le.trans hx.1) (hav.le.trans hy.1) he).elim hxa hyb
  have hlow := H u v hsu hsv x hx y hy
  unfold c at hupp hlow
  linarith

theorem Optical.loss_budget (h : Optical m θ Q R) (hs : TailLoss R L P)
    (hp : FarPairs R) (a : ℝ) : cost Q a ≤ L + P := by
  by_contra! hbig
  let ε := (cost Q a - L - P)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨r, hr⟩ := h.uniform_cut hs a (-ε) (by unfold ε; linarith)
  obtain ⟨u,v,hu,hv,hh⟩ := hp ε hε r
  exact (hr u v hu hv).not_ge hh

theorem Optical.universal_rigidity (h : Optical m θ Q R) (hs : TailLoss R 0 0)
    (hg : Cofinal Γ) (ha : SampledANCC Γ R) :
    (∀ t, Q t = 0) ∧ (∀ t, θ t = 0) ∧ (∀ t, R t = 0) := by
  refine h.rigid_of_uniformWidth (FarPairs.uniform_of_tail_lower ?_ h.ric hs)
  intro ε hε r
  obtain ⟨s,H⟩ := ha ε hε
  obtain ⟨u,v,huv,hu,hv⟩ := hg (max s (r+1))
  obtain ⟨hsu,hru⟩ := max_le_iff.mp hu
  obtain ⟨hsv,hrv⟩ := max_le_iff.mp hv
  exact ⟨u,v,by linarith,by linarith,H u v ⟨huv,hsu,hsv⟩⟩

#print axioms Optical.uniform_cut
#print axioms Optical.loss_budget
#print axioms Optical.universal_rigidity
end Gravity
