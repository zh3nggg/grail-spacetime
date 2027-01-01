import Gpt.GravityAuditStationWindow
import Gpt.GravityAuditFiberAll
import Gpt.GravityCausalPatch

/-!
Only arbitrarily short intervals are used. Focusing farther away
does not affect the answer. No differentiability or numerical clock
is assumed for the permutations of marked fibers.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D E : ℝ → Mat n} {a s b r : ℝ}
  {x : FieldVec n} {R T : Point n → Point n → Prop}
  {P : ↥S → ℝ ≃ ℝ} {W : ↥S → ℝ → ℝ ≃ ℝ}

def RelayGerm (R : Point n → Point n → Prop) (x : FieldVec n) (r : ℝ) : Prop :=
  ∀ l h : ℝ, l < r → r < h →
    ∃ a b : ℝ, l < a ∧ a < r ∧ r < b ∧ b < h ∧ RelayWindow R x a b

theorem relay_window_replace (he : EqOn D E (Icc a b)) (x : FieldVec n) :
    RelayWindow (Reach (g D)) x a b ↔ RelayWindow (Reach (g E)) x a b := by
  unfold RelayWindow
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  have h₁ : EqOn D E (Icc a s) := he.mono (Icc_subset_Icc le_rfl hs.2.le)
  have h₂ : EqOn D E (Icc s b) := he.mono (Icc_subset_Icc hs.1.le le_rfl)
  have hh (v w : ℝ) : Reach (g D) (co a v x) (co b w x) ↔
      Reach (g E) (co a v x) (co b w x) := reach_eq_on he
  have hh' (v w : ℝ) : Reach (g D) (co a v x) (co s w x) ↔
      Reach (g E) (co a v x) (co s w x) := reach_eq_on h₁
  have hh'' (v w : ℝ) : Reach (g D) (co s v x) (co b w x) ↔
      Reach (g E) (co s v x) (co b w x) := reach_eq_on h₂
  simp only [Via,hh,hh',hh'']

theorem short_window (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ l h : ℝ, l < r ∧ r < h ∧ ∀ a b, l < a → a < b → b < h →
      ∀ x : FieldVec n, RelayWindow (Reach (g D)) x a b ↔
        ∀ t ∈ Ioo a b, D t *ᵥ x = 0 := by
  obtain ⟨E,hc,he,ha,hh⟩ := local_disconjugate hd hs r
  obtain ⟨l,h,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  refine ⟨l,h,hr.1,hr.2,?_⟩
  intro a b h₁ hab h₂ x
  have hw : EqOn D E (Icc a b) := fun _ ht => hsub ⟨h₁.trans_le ht.1,ht.2.trans_lt h₂⟩
  rw [relay_window_replace hw,relay_window_iff hc he ha hab]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [hw (Ioo_subset_Icc_self ht)]

theorem relay_germ_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (x : FieldVec n) (r : ℝ) :
    RelayGerm (Reach (g D)) x r ↔ ∀ᶠ t in 𝓝 r, D t *ᵥ x = 0 := by
  obtain ⟨l,h,hl,hh,hw⟩ := short_window hd hs r
  constructor
  · intro hg
    obtain ⟨a,b,h₁,h₂,h₃,h₄,he⟩ := hg l h hl hh
    filter_upwards [Ioo_mem_nhds h₂ h₃] with t ht
    exact (hw a b h₁ (h₂.trans h₃) h₄ x).mp he t ht
  · intro hz l' h' hl' hh'
    obtain ⟨u,v,hr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hz
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (max_lt hl hl') hr.1)
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (lt_min hh hh') hr.2)
    obtain ⟨⟨hl₁,hl₂⟩,hl₃⟩ := (show (l < a ∧ l' < a) ∧ u < a by simpa [max_lt_iff] using ha)
    obtain ⟨⟨hh₁,hh₂⟩,hh₃⟩ := (show (b < h ∧ b < h') ∧ b < v by simpa [lt_min_iff] using hb')
    refine ⟨a,b,hl₂,ha',hb,hh₂,(hw a b hl₁ (ha'.trans hb) hh₁ x).mpr ?_⟩
    exact fun _ ht => hsub ⟨hl₃.trans ht.1,ht.2.trans hh₃⟩

theorem RelayGerm.transfer (φ : ℝ ≃o ℝ) (A : ℝ → ℝ ≃o ℝ)
    (ht : ∀ s t v w, R (co s v x) (co t w x) ↔
      T (co (φ s) (A s v) x) (co (φ t) (A t w) x)) :
    RelayGerm R x r ↔ RelayGerm T x (φ r) := by
  constructor
  · intro hg l h hl hh
    obtain ⟨l,rfl⟩ := φ.surjective l
    obtain ⟨h,rfl⟩ := φ.surjective h
    obtain ⟨a,b,h₁,h₂,h₃,h₄,he⟩ := hg l h (φ.lt_iff_lt.mp hl) (φ.lt_iff_lt.mp hh)
    exact ⟨φ a,φ b,φ.strictMono h₁,φ.strictMono h₂,φ.strictMono h₃,φ.strictMono h₄,
      (RelayWindow.transfer φ A ht).mp he⟩
  · intro hg l h hl hh
    obtain ⟨a,b,h₁,h₂,h₃,h₄,he⟩ := hg _ _ (φ.strictMono hl) (φ.strictMono hh)
    obtain ⟨a,rfl⟩ := φ.surjective a
    obtain ⟨b,rfl⟩ := φ.surjective b
    exact ⟨a,b,φ.lt_iff_lt.mp h₁,φ.lt_iff_lt.mp h₂,φ.lt_iff_lt.mp h₃,φ.lt_iff_lt.mp h₄,
      (RelayWindow.transfer φ A ht).mpr he⟩

theorem FiberMatch.germ (h : FiberMatch S D E P W)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (x : ↥S) (r : ℝ) :
    (∀ᶠ t in 𝓝 r, D t *ᵥ x.val = 0) ↔ ∀ᶠ t in 𝓝 (P x r), E t *ᵥ x.val = 0 := by
  obtain ⟨φ,A,hp,_,hr⟩ := h.ordered_all ⟨x.val,x.property⟩ hd he
  rw [hp,← relay_germ_iff hd hs,← relay_germ_iff he ht]
  exact RelayGerm.transfer φ (A x) (hr x x)

theorem FiberMatch.kernel_all (h : FiberMatch S D E P W)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hx : x ∈ S) :
    x ∈ common D ↔ x ∈ common E := by
  let z : ↥S := ⟨x,hx⟩
  change (∀ t, D t *ᵥ x = 0) ↔ ∀ t, E t *ᵥ x = 0
  constructor
  · intro h₁ r
    obtain ⟨r,rfl⟩ := (P z).surjective r
    exact ((h.germ hd hs he ht z r).mp (Eventually.of_forall h₁)).self_of_nhds
  · intro h₁ r
    exact ((h.germ hd hs he ht z r).mpr (Eventually.of_forall h₁)).self_of_nhds

end Gravity.Plane
