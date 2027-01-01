import Gpt.GravityPointOrigin
import Gpt.GravitySheetStraight
import Gpt.GravitySheetFlat

/-!
Comparison between two families of arbitrary transverse positions,
indexed by the same set. A single central marker anchors the global
choice of phase direction. The two screen dimensions can differ.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m}
  {U : ι → FieldVec n} {V : ι → FieldVec m} {A : ι → Label ≃ Label}
  {φ ψ : ℝ ≃o ℝ} {o : ι}

def Alignment (D : ℝ → Mat n) (E : ℝ → Mat m) (U : ι → FieldVec n)
    (V : ι → FieldVec m) (A : ι → Label ≃ Label) : Prop :=
  ∀ (x y : ι) (p q : Label), Reach (g D) (atLabel (U x) p) (atLabel (U y) q) ↔
    Reach (g E) (atLabel (V x) (A x p)) (atLabel (V y) (A y q))

theorem Alignment.symm (h : Alignment D E U V A) :
    Alignment E D V U (fun x => (A x).symm) := by
  intro x y p q
  simpa using (h x y ((A x).symm p) ((A y).symm q)).symm

theorem Alignment.anchor (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0) :
    AxisMatch D E (A o) := by
  intro p q
  have hh := h o o p q
  rw [hu,hv] at hh
  exact hh

theorem Alignment.send (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (x : ι) (p q : Label) :
    Reach (g D) (atLabel 0 p) (atLabel (U x) q) ↔
      Reach (g E) (atLabel 0 (A o p)) (atLabel (V x) (A x q)) := by
  have hh := h o x p q
  rw [hu,hv] at hh
  exact hh

theorem Alignment.phase (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hi : Function.Injective U) (hj : Function.Injective V)
    (hp : ∀ a b, A o (a,b) = (φ a,ψ b)) (hd : Continuous D) (he : Continuous E)
    (x : ι) (p : Label) : (A x p).1 = φ p.1 := by
  by_cases hx : x = o
  · subst x
    exact congrArg Prod.fst (hp _ _)
  have hy : U x ≠ 0 := fun h => hx (hi (h.trans hu.symm))
  have hz : V x ≠ 0 := fun h => hx (hj (h.trans hv.symm))
  apply lt_sections
  intro s
  rw [← origin_input hd (U x) hy p s,← origin_input he (V x) hz (A x p) (φ s)]
  have hh (v : ℝ) : Reach (g D) (co s v 0) (atLabel (U x) p) ↔
      Reach (g E) (co (φ s) (ψ v) 0) (atLabel (V x) (A x p)) := by
    have hh := h.send hu hv x (s,v) p
    rw [hp] at hh
    exact hh
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨ψ v,(hh v).mp hv⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := ψ.surjective w
    exact ⟨v,(hh v).mpr hw⟩

theorem Alignment.reverse_input (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (p : Label) (v : ℝ) :
    (∃ t, Reach (g D) (co t v 0) (atLabel (U x) p)) ↔ φ v < (A x p).1 := by
  rw [← origin_input he (V x) hx]
  have hh (t : ℝ) : Reach (g D) (co t v 0) (atLabel (U x) p) ↔
      Reach (g E) (co (φ v) (ψ t) 0) (atLabel (V x) (A x p)) := by
    have hh := h.send hu hv x (t,v) p
    rw [hp] at hh
    exact hh
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨ψ t,(hh t).mp ht⟩
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := ψ.surjective w
    exact ⟨t,(hh t).mpr hw⟩

theorem Alignment.reverse_phase (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (s v : ℝ) :
    φ.symm (A x (s,v)).1 = v + φ.symm (A x (s,0)).1 := by
  have hh (r : ℝ) : r < φ.symm (A x (s,v)).1 ↔ r < v + φ.symm (A x (s,0)).1 := by
    rw [φ.lt_symm_apply,← h.reverse_input hu hv hp he x hx]
    have hi (t : ℝ) : Reach (g D) (co t r 0) (atLabel (U x) (s,v)) ↔
        Reach (g D) (co t (r-v) 0) (atLabel (U x) (s,0)) := by
      simpa only [atLabel,co,trans_co,sub_eq_add_neg,add_neg_cancel] using
        reach_translate (D := D) (co t r 0) (atLabel (U x) (s,v)) (-v)
    simp only [hi,h.reverse_input hu hv hp he x hx]
    rw [← φ.lt_symm_apply]
    constructor <;> intro ha <;> linarith
  exact le_antisymm (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mp hl))
    (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mpr hl))

theorem Alignment.sweep (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (s : ℝ) : ∃ f, Sweep E (V x) f := by
  let k := φ.symm (A x (s,0)).1
  let σ (t : ℝ) := φ.symm t - k
  let f (t : ℝ) := (A x (s,σ t)).2
  have hr (t : ℝ) : A x (s,σ t) = (t,f t) := by
    refine Prod.ext ?_ rfl
    apply φ.symm.injective
    rw [h.reverse_phase hu hv hp he x hx]
    exact sub_add_cancel _ _
  refine ⟨f,?_⟩
  intro a b hab
  have hl : σ a < σ b := sub_lt_sub_right (φ.symm.strictMono hab) k
  have hh : onSheet E (V x) (a,f a) (b,f b) := by
    rw [← hr,← hr]
    exact (h x x _ _).mp ((vertical_iff_all D (U x) s _ _).mpr hl.le)
  refine ⟨hh,?_⟩
  intro w hw
  rcases le_or_gt (f b) w with hle|hgt
  · exact hle
  have hn : onSheet E (V x) (b,w) (b,f b) := (vertical_iff_all E (V x) b _ _).mpr hgt.le
  obtain ⟨⟨t,v⟩,ht⟩ := (A x).surjective (b,w)
  rw [← hr,← ht] at hw
  rw [← ht,← hr] at hn
  have ht₀ := (h x x _ _).mpr hw
  have ht₁ := (h x x _ _).mpr hn
  have hts : s = t := le_antisymm ht₀.u_le ht₁.u_le
  subst t
  have heq : φ.symm b = v + k := by
    have hq := h.reverse_phase hu hv hp he x hx s v
    rw [ht] at hq
    exact hq
  have hv : σ b = v := sub_eq_iff_eq_add.mpr heq
  have ht' := hr b
  rw [hv,ht] at ht'
  exact (congrArg Prod.snd ht'.symm).le


theorem Alignment.reverse_kernel (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (x : ι) (s : ℝ) : E s *ᵥ V x = 0 := by
  by_cases hx : V x = 0
  · rw [hx,mulVec_zero]
  obtain ⟨f,hf⟩ := h.sweep hu hv hp he x hx 0
  exact hf.vanish he ht s

theorem Alignment.reverse_kernels (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (∀ x t, D t *ᵥ U x = 0) ∧ (∀ x t, E t *ᵥ V x = 0) := by
  have hi (a b : ℝ) : (A o).symm (a,b) = (ψ.symm b,φ.symm a) := by
    apply (A o).symm_apply_eq.mpr
    rw [hp,φ.apply_symm_apply,ψ.apply_symm_apply]
  exact ⟨h.symm.reverse_kernel hv hu hi hd hs,h.reverse_kernel hu hv hp he ht⟩

end Gravity.Plane
