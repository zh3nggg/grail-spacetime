import Gpt.GravityLinePhase

/-!
For a hyperplane of measured sites there is exactly one missing
line of transverse data at any earlier phase. If the full past
resolves all targets, any prescribed first phase can be completed
by just two senders at one other phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n} {L : Set (Sender n)}

def twoLaunch (S : Set (FieldVec n)) (a c : ℝ) (s : FieldVec n) : Set (Sender n) :=
  launch a S ∪ {(c,0),(c,s)}

theorem before_two (hab : a < b) (hcb : c < b) : BeforePhase (twoLaunch S a c z) b := by
  rintro l (hl|rfl|rfl)
  · exact BeforePhase.launch hab l hl
  · exact hcb
  · exact hcb

theorem from_two (h₀ : 0 ∈ S) (hz : z ∈ S) : FromSites (twoLaunch S a c z) S := by
  rintro l (hl|rfl|rfl)
  · exact FromSites.launch _ _ l hl
  · exact h₀
  · exact hz

theorem Reads.normal_line (h : Reads D L b x y v w) (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hl : launch a S ⊆ L)
    (hy : GlobalField D Y) (h₁ : Y a = 0) (h₂ : deriv Y a = e) :
    ∃ r : ℝ, x-y = r • Y b := by
  obtain ⟨Z,hZ,h₃,h₄⟩ := field_endpoints hd hab (ha _ _) 0 (x-y)
  have he (s : FieldVec n) (hx : s ∈ S) : s ⬝ᵥ deriv Z a = 0 := by
    have hh := h.silent hd hs hb ha hab (hl ⟨0,hf.1,rfl⟩) (hl ⟨s,hx,rfl⟩)
    rwa [cross_initial hd hs hb ha hZ hab h₃ h₄,neg_eq_zero] at hh
  obtain ⟨r,hr⟩ := (hf.2.2 _).mp he
  refine ⟨r,coupler_injective hd hs hb ha hab ?_⟩
  dsimp only
  rw [coupler_initial hd hs hb ha hZ hab h₃ h₄,mulVec_smul,
    coupler_initial hd hs hb ha hy hab h₁ rfl,h₂,hr,smul_neg]

theorem resolving_two_of_cross (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hcb : c < b)
    (hy : GlobalField D Y) (h₁ : Y a = 0) (h₂ : deriv Y a = e)
    (hh : crossDelay (flight (Reach (g D))) z (Y b) c b ≠ 0) :
    Resolving D (twoLaunch S a c z) b := by
  intro x y v w h
  obtain ⟨r,hr⟩ := h.normal_line hf hd hs hb ha hab subset_union_left hy h₁ h₂
  have he := h.silent hd hs hb ha hcb (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  obtain ⟨Z,hZ,h₃,h₄⟩ := field_endpoints hd hcb (ha _ _) z 0
  rw [hr,cross_velocity hd hs hb ha hZ hcb h₃ h₄,smul_dotProduct,smul_eq_mul,
    ← cross_velocity hd hs hb ha hZ hcb h₃ h₄] at he
  rw [(mul_eq_zero.mp he).resolve_right hh,zero_smul,sub_eq_zero] at hr
  subst y
  exact ⟨rfl,h.vertical hd hb ha (l := (c,0)) (Or.inr (Or.inl rfl)) hcb⟩

theorem resolving_two_iff_cross (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hcb : c < b)
    (hy : GlobalField D Y) (h₁ : Y a = 0) (h₂ : deriv Y a = e) :
    Resolving D (twoLaunch S a c z) b ↔
      crossDelay (flight (Reach (g D))) z (Y b) c b ≠ 0 := by
  refine ⟨?_,resolving_two_of_cross hf hd hs hb ha hab hcb hy h₁ h₂⟩
  intro h hh
  obtain ⟨hn,hr⟩ := normal_alias hd hs hb ha hab hy h₁ h₂ hf.2.1
    (S := S) (fun _ hx => hf.perp hx)
  rw [neg_zero] at hr
  have he (s : FieldVec n) (hs' : s = 0 ∨ s = z) :
      ∀ r, Reach (g D) (co c r s) (co b 0 (Y b)) ↔
        Reach (g D) (co c r s) (co b 0 (-(Y b))) := by
    have hc : crossDelay (flight (Reach (g D))) s (Y b) c b = 0 := by
      rcases hs' with rfl|rfl
      · unfold crossDelay
        ring
      · exact hh
    obtain ⟨Z,hZ,h₃,h₄⟩ := field_endpoints hd hcb (ha _ _) s 0
    have ht := reads_midpoint hd hs hb ha hcb hZ h₃ h₄ (Y b) 0 0
    rw [zero_add,zero_sub,← cross_velocity hd hs hb ha hZ hcb h₃ h₄,hc] at ht
    exact ht.mpr (by ring)
  have heq : Y b = -(Y b) := by
    apply (h _ _ 0 0 ?_).1
    rintro l (hl|rfl|rfl)
    · exact hr l hl
    · exact he _ (Or.inl rfl)
    · exact he _ (Or.inr rfl)
  have h₃ : (2 : ℝ) • Y b = 0 := by rw [two_smul,← sub_neg_eq_add,← heq,sub_self]
  exact hn ((smul_eq_zero.mp h₃).resolve_left two_ne_zero)

theorem second_phase_iff (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) :
    ResolvesAt D S b ↔ ∃ c < b, c ≠ a ∧ ∃ s ∈ S, s ≠ 0 ∧ Resolving D (twoLaunch S a c s) b := by
  constructor
  · intro h
    obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
    obtain ⟨Y,hy,h₁,h₂⟩ := field_initial hd a 0 e
    have hn := (normal_alias hd hs hb ha hab hy h₁ h₂ hf.2.1
      (S := S) (fun _ hx => hf.perp hx)).1
    have hn' : ¬ Blind D S b (Y b) := fun h₃ => hn ((resolvesAt_iff hf.1 hd hs ha b).mp h _ h₃)
    unfold Blind at hn'
    push Not at hn'
    obtain ⟨c,hcb,s,hs',hh⟩ := hn'
    refine ⟨c,hcb,?_,s,hs',?_,resolving_two_of_cross hf hd hs hb ha hab hcb hy h₁ h₂ hh⟩
    · rintro rfl
      exact hh (by rw [cross_initial hd hs hb ha hy hab h₁ rfl,h₂,hf.perp hs',neg_zero])
    · rintro rfl
      exact hh (by unfold crossDelay; ring)
  · rintro ⟨c,_,_,s,hs',_,h⟩
    exact h.full (from_two hf.1 hs')

end Gravity.Plane
