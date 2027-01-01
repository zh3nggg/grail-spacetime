import Gpt.GravityAuditFiniteLimit

/-!
Sharp-cut integrals of complete optical data have a canonical
extended limit when closed sets of finite length can be discarded
independently at the two ends. No convergence or bounded curvature
along the ordinary endpoint filter is required.
-/
noncomputable section
namespace Gravity
open Filter Set MeasureTheory Parallel
open scoped Topology

def deficit (Q : ℝ → ℝ) : EReal :=
  ⨅ a : Ici (0:ℝ), ((-cost Q a : ℝ) : EReal)

variable {m : ℝ} {θ Q R : ℝ → ℝ} {Γ : ℝ → ℝ → Prop}

theorem deficit_le (Q : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    deficit Q ≤ ((-cost Q a : ℝ) : EReal) :=
  iInf_le (fun t : Ici (0:ℝ) => ((-cost Q t : ℝ) : EReal)) ⟨a,ha⟩

theorem deficit_nonpos (Q : ℝ → ℝ) : deficit Q ≤ 0 := by
  simpa [cost, cut] using deficit_le Q le_rfl

theorem Optical.deficit_zero (h : Optical m θ Q R) :
    deficit Q = 0 ↔ ∀ s, Q s = 0 := by
  constructor
  · intro he
    by_contra! hn
    obtain ⟨a,ha,hp⟩ := h.nonzero_cost hn
    have hh := deficit_le Q ha.le
    rw [he] at hh
    exact (by simpa using hp : ((-cost Q a : ℝ) : EReal) < 0).not_ge hh
  · intro hz
    have he : Q = fun _ => 0 := funext hz
    simp [he,deficit,cost,cut]

theorem Optical.deficit_upper (h : Optical m θ Q R) {p : EReal} (hp : deficit Q < p) :
    ∀ᶠ z : ℝ × ℝ in affineEnd ×ˢ affineEnd, (cut R z.1 z.2 : EReal) < p := by
  obtain ⟨b,hb,hp'⟩ := EReal.exists_between_coe_real hp
  obtain ⟨a,ha⟩ := iInf_lt_iff.mp hb
  have he : -cost Q a < b := EReal.coe_lt_coe_iff.mp ha
  have hc : 0 < (b + cost Q a)/2 := by linarith
  obtain ⟨A,B,hA,hB,ma,mb,hw⟩ := h.strip_bound a hc hc
  have ea : ∀ᶠ u in affineEnd, (a : ℝ) ≤ u ∧ u ∉ A :=
    eventually_affineEnd.mpr ⟨a,A,hA,(lt_of_le_of_lt ma ENNReal.ofReal_lt_top).ne,
      fun _ hu hu' => ⟨hu,hu'⟩⟩
  have eb : ∀ᶠ v in affineEnd, (a : ℝ) ≤ v ∧ v ∉ B :=
    eventually_affineEnd.mpr ⟨a,B,hB,(lt_of_le_of_lt mb ENNReal.ofReal_lt_top).ne,
      fun _ hv hv' => ⟨hv,hv'⟩⟩
  refine eventually_prod_iff.mpr ⟨_,ea,_,eb,?_⟩
  intro u hu v hv
  refine lt_trans (EReal.coe_lt_coe_iff.mpr ?_) hp'
  by_contra! hh
  exact (hw u v hu.1 hv.1 (by linarith)).elim hu.2 hv.2

theorem Optical.ends (h : Optical m θ Q R) {b : ℝ} (hb : (b : EReal) ≤ deficit Q) :
    Tendsto (fun u => θ (-u)) affineEnd (𝓝 0) ∧ Tendsto θ affineEnd (𝓝 0) := by
  have hh (L : ℝ) (hl : 0 ≤ L) : cost Q L ≤ -b := by
    have hw : b ≤ -cost Q L := EReal.coe_le_coe_iff.mp (hb.trans (deficit_le Q hl))
    linarith
  constructor
  · apply tendsto_affineEnd (C := -b) h.dim (h.bulk.comp continuous_neg)
      (h.expansion.comp continuous_neg) (fun t _ => h.trace (-t)) (fun t _ => h.nonneg (-t))
    intro L hl
    simp only [Function.comp_def, intervalIntegral.integral_comp_neg, neg_zero]
    exact (subcost h.bulk h.nonneg le_rfl (by linarith) hl).trans (hh L hl)
  · apply tendsto_affineEnd (C := -b) h.dim h.bulk h.expansion
      (fun t _ => h.trace t) (fun t _ => h.nonneg t)
    intro L hl
    exact (subcost h.bulk h.nonneg (by linarith) hl le_rfl).trans (hh L hl)

theorem Optical.deficit_lower (h : Optical m θ Q R) {p : EReal} (hp : p < deficit Q) :
    ∀ᶠ z : ℝ × ℝ in affineEnd ×ˢ affineEnd, p < (cut R z.1 z.2 : EReal) := by
  obtain ⟨b,hb,hp'⟩ := EReal.exists_between_coe_real hp
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hp'
  have he : b < c := EReal.coe_lt_coe_iff.mp hc
  obtain ⟨hm,hp⟩ := h.ends hc'.le
  have eu := (eventually_ge_atTop (0:ℝ)).filter_mono affineEnd_le_atTop
  have em := eu.and (hm.eventually (lt_mem_nhds (show (b-c)/2 < 0 by linarith)))
  have ep := eu.and (hp.eventually (gt_mem_nhds (show 0 < (c-b)/2 by linarith)))
  refine eventually_prod_iff.mpr ⟨_,em,_,ep,?_⟩
  intro u hu v hv
  have h₁ : (b-c)/2 < θ (-u) := hu.2
  have h₂ : θ v < (c-b)/2 := hv.2
  have hs : cut Q u v ≤ cost Q (max u v) :=
    subcost h.bulk h.nonneg (neg_le_neg (le_max_left u v)) (by linarith [hu.1,hv.1])
      (le_max_right u v)
  have hc₁ : c ≤ -cost Q (max u v) :=
    EReal.coe_le_coe_iff.mp (hc'.le.trans (deficit_le _ (hu.1.trans (le_max_left _ _))))
  apply hb.trans
  rw [EReal.coe_lt_coe_iff, h.cut_formula]
  linarith

theorem Optical.affine_limit (h : Optical m θ Q R) :
    Tendsto (fun z : ℝ × ℝ => (cut R z.1 z.2 : EReal)) (affineEnd ×ˢ affineEnd)
      (𝓝 (deficit Q)) :=
  tendsto_order.mpr ⟨fun _ hp => h.deficit_lower hp, fun _ hp => h.deficit_upper hp⟩

theorem Optical.sampled_limit (h : Optical m θ Q R) (hΓ : ∀ r, ¬ ClosedStrip (Tail Γ r)) :
    NeBot (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) ∧
    Tendsto (fun z : ℝ × ℝ => (cut R z.1 z.2 : EReal))
      (cutFilter Γ ⊓ (affineEnd ×ˢ affineEnd)) (𝓝 (deficit Q)) :=
  ⟨(cut_affineEnd_neBot_iff Γ).mpr hΓ,h.affine_limit.mono_left inf_le_right⟩

theorem Optical.same_deficit (h : Optical m θ Q R) {m' : ℝ} {θ' Q' : ℝ → ℝ}
    (h' : Optical m' θ' Q' R) : deficit Q = deficit Q' :=
  tendsto_nhds_unique h.affine_limit h'.affine_limit

end Gravity
