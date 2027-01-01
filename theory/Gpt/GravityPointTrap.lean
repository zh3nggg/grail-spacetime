import Gpt.GravityPointSequence
import Gpt.GravityPointDiamond

/-!
The relation alone defines neighborhoods. Three links suffice to
let two endpoints move, retaining one short link with a positive
allowance in the middle. At the target these links are collapsed
only inside a regular local comparison slab.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

def ThreeLinks {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  ∃ a b, R x a ∧ R a b ∧ R b y

def orderBox {X : Type*} (R : X → X → Prop) (a b : X) : Set X :=
  {z | ThreeLinks R a z ∧ ThreeLinks R z b}

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}
  {l r M : ℝ}

theorem ThreeLinks.phase (h : ThreeLinks (observedOrder D) x y) : mu x ≤ mu y := by
  obtain ⟨_,_,ha,hb,hc⟩ := h
  exact ha.phase.trans (hb.phase.trans hc.phase)

theorem ThreeLinks.collapse (h : ThreeLinks (observedOrder D) x y)
    (hi : EqOn D E (Icc (mu x) (mu y))) (hc : CausalOrder (g E)) :
    observedOrder E x y := by
  obtain ⟨a,b,ha,hb,hr⟩ := h
  have he {s t : Record S} (h : observedOrder D s t) (hs : mu x ≤ mu s) (ht : mu t ≤ mu y) :
      observedOrder E s t := (observedOrder.eq_on (hi.mono (Icc_subset_Icc hs ht))).mp h
  exact hc.2.1 _ _ _ (he ha le_rfl (hb.phase.trans hr.phase))
    (hc.2.1 _ _ _ (he hb ha.phase hr.phase) (he hr (ha.phase.trans hb.phase) le_rfl))

theorem orderBox_collapse (hi : EqOn D E (Icc (mu x) (mu y))) (hc : CausalOrder (g E)) :
    orderBox (observedOrder D) x y ⊆ event ⁻¹' diamond (g E) (event x) (event y) := by
  rintro z ⟨h₁,h₂⟩
  exact ⟨h₁.collapse (hi.mono (Icc_subset_Icc le_rfl h₂.phase)) hc,
    h₂.collapse (hi.mono (Icc_subset_Icc h₁.phase le_rfl)) hc⟩

theorem has_small_box (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (x : Record S)
    {V : Set (Point n)} (hv : IsOpen V) (hx : event x ∈ V) :
    ∃ a b, RichBefore (observedOrder D) a x ∧ RichAfter (observedOrder D) x b ∧
      orderBox (observedOrder D) a b ⊆ event ⁻¹' V := by
  obtain ⟨l,r,E,hr,he,ht,hf,hi⟩ := patch_model hd hs (mu x)
  obtain ⟨A,hl,hu,ha,hb,hL⟩ := local_line hd hs x
  obtain ⟨B,hB⟩ := (whole_iff_disconjugate he ht).mpr hf
  have hc := reach_order he hB hf
  obtain ⟨s,h₁,h₂⟩ := exists_between (max_lt hr.1 ha)
  obtain ⟨t,h₃,h₄⟩ := exists_between (lt_min hr.2 hb)
  let L (w : ℝ) := fixedLine x A w
  have hm (a b : ℝ) (ha : s ≤ a) (hb : b ≤ t) (hab : a < b) :
      observedOrder E (L a) (L b) := by
    have hh := max_lt_iff.mp h₁
    have hw := lt_min_iff.mp h₄
    have hp : EqOn D E (Icc (mu (L a)) (mu (L b))) :=
      hi.mono (Icc_subset_Ioo (hh.1.trans_le ha) (hb.trans_lt hw.1))
    exact (observedOrder.eq_on hp).mp (hL a b (hh.2.trans_le ha) hab (hb.trans_lt hw.2)).1
  have hk := shrinking_diamonds he ht hf hv hx (event (L s)) (event (L t))
  have hl : Tendsto (fun w : Label => (event (L w.1),event (L w.2)))
      ((𝓝[<] (mu x)) ×ˢ (𝓝[>] (mu x))) (𝓝 (event x,event x)) := by
    have hh := (fixedLine_cont x A).continuousAt (x := mu x) |>.tendsto
    rw [fixedLine_self] at hh
    exact (hh.mono_left nhdsWithin_le_nhds |>.comp tendsto_fst).prodMk_nhds
      (hh.mono_left nhdsWithin_le_nhds |>.comp tendsto_snd)
  obtain ⟨h₅,h₆⟩ := rich_around ha hb hL
  have hu : ∀ᶠ a in 𝓝[<] (mu x), s < a ∧ a < mu x :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₂)) self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] (mu x), mu x < b ∧ b < t :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₃))
  obtain ⟨⟨a,b⟩,hK,⟨hₐ,hₐ'⟩,⟨hᵦ,hᵦ'⟩⟩ :=
    ((hl.eventually hk).and ((tendsto_fst.eventually (hu.and h₅)).and
      (tendsto_snd.eventually (hv.and h₆)))).exists
  have h₇ := hm s a le_rfl (hₐ.2.trans h₃).le hₐ.1
  have h₈ := hm b t (h₂.trans hᵦ.1).le le_rfl hᵦ.2
  have hi' : EqOn D E (Icc (mu (L a)) (mu (L b))) :=
    hi.mono (Icc_subset_Ioo ((max_lt_iff.mp h₁).1.trans hₐ.1)
      (hᵦ.2.trans (lt_min_iff.mp h₄).1))
  exact ⟨L a,L b,hₐ',hᵦ',(orderBox_collapse hi' hc).trans
    (preimage_mono (hK h₇ h₈))⟩

end Gravity.Plane
