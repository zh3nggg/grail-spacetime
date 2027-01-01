import Gpt.GravityLinePhase
import Gpt.GravityAuditStationRelay

/-!
Recovery when the receiving phase is unknown. A launch consists
of all vertical fibers at the same phase a and sites S. The only
extra obstruction is an affine coincidence of two quadratic
arrival functions on S. This criterion applies on any specified
set of later receiving phases.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {L : Set (Sender n)} {T : Set ℝ}

def EqualReads (D : ℝ → Mat n) (L : Set (Sender n))
    (b c : ℝ) (x y : FieldVec n) (v w : ℝ) : Prop :=
  ∀ l ∈ L, ∀ r, Reach (g D) (co l.1 r l.2) (co b v x) ↔
    Reach (g D) (co l.1 r l.2) (co c w y)

def ResolvesOver (D : ℝ → Mat n) (L : Set (Sender n)) (T : Set ℝ) : Prop :=
  ∀ b ∈ T, ∀ c ∈ T, ∀ x y v w, EqualReads D L b c x y v w → b = c ∧ x = y ∧ v = w

def AffineRead (D : ℝ → Mat n) (S : Set (FieldVec n)) (a b c : ℝ) : Prop :=
  ∃ (k : ℝ) (r : FieldVec n), ∀ z ∈ S,
    flight (Reach (g D)) a b z 0 - flight (Reach (g D)) a c z 0 = k + z ⬝ᵥ r

theorem EqualReads.symm (h : EqualReads D L b c x y v w) : EqualReads D L c b y x w v :=
  fun l hl r => (h l hl r).symm

theorem ResolvesOver.atPhase (h : ResolvesOver D L T) (hb : b ∈ T) :
    Resolving D L b := fun _ _ _ _ hr => (h b hb b hb _ _ _ _ hr).2

theorem equal_launch_reads (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hac : a < c) :
    EqualReads D (launch a S) b c x y v w ↔
      ∀ z ∈ S, flight (Reach (g D)) a b z x - flight (Reach (g D)) a c z y = v-w := by
  let F := flight (Reach (g D))
  have hh (z : FieldVec n) :
      (∀ r, Reach (g D) (co a r z) (co b v x) ↔ Reach (g D) (co a r z) (co c w y)) ↔
      F a b z x - F a c z y = v-w := by
    simp only [flight_iff hd hb ha hab,flight_iff hd hb ha hac]
    change (∀ r, F a b z x ≤ v-r ↔ F a c z y ≤ w-r) ↔ _
    constructor
    · intro h
      linarith [(h (v-F a b z x)).mp (by linarith),(h (w-F a c z y)).mpr (by linarith)]
    · intro h r
      constructor <;> intro hi <;> linarith
  constructor
  · intro h z hz
    exact (hh z).mp (h _ ⟨z,hz,rfl⟩)
  · rintro h _ ⟨z,hz,rfl⟩
    exact (hh z).mpr (h z hz)

theorem affineRead_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hac : a < c) :
    AffineRead D S a b c ↔ ∃ x y v w, EqualReads D (launch a S) b c x y v w := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  have h₀ : (0 : FieldVec n) ∈ common D := Submodule.zero_mem _
  have h₁ := common_flight hd hb h₀ hab
  constructor
  · rintro ⟨k,r,h⟩
    obtain ⟨Y,hy,h₂,h₃⟩ := field_initial hd a 0 r
    refine ⟨Y b,0,k + flight (Reach (g D)) a b 0 (Y b),0,
      (equal_launch_reads hd hb ha hab hac).mpr ?_⟩
    intro z hz
    have hh := cross_initial hd hs hb ha hy hab h₂ rfl z
    unfold crossDelay at hh
    rw [h₃] at hh
    linarith [h z hz]
  · rintro ⟨x,y,v,w,h⟩
    obtain ⟨Y,hy,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) 0 x
    obtain ⟨Z,hZ,h₄,h₅⟩ := field_endpoints hd hac (ha _ _) 0 y
    refine ⟨v-w-flight (Reach (g D)) a b 0 x + flight (Reach (g D)) a c 0 y,
      deriv Y a - deriv Z a,?_⟩
    intro z hz
    have hh := cross_initial hd hs hb ha hy hab h₂ h₃ z
    have hi := cross_initial hd hs hb ha hZ hac h₄ h₅ z
    unfold crossDelay at hh hi
    rw [dotProduct_sub]
    linarith [common_flight hd hb h₀ hac,(equal_launch_reads hd hb ha hab hac).mp h z hz]

theorem launch_range_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hT : T.Nonempty) (hu : ∀ t ∈ T, a < t) :
    ResolvesOver D (launch a S) T ↔
      FullSites S ∧ ∀ b ∈ T, ∀ c ∈ T, b < c → ¬ AffineRead D S a b c := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := hT
    refine ⟨(resolving_launch_iff hd hs ha (hu _ ht)).mp (h.atPhase ht),?_⟩
    intro b hb c hc he hi
    obtain ⟨x,y,v,w,hr⟩ := (affineRead_iff hd hs ha (hu _ hb) (hu _ hc)).mp hi
    exact he.ne (h _ hb _ hc _ _ _ _ hr).1
  · rintro ⟨hf,hh⟩ b hb c hc x y v w hr
    rcases lt_trichotomy b c with he|rfl|he
    · exact (hh _ hb _ hc he ((affineRead_iff hd hs ha (hu _ hb) (hu _ hc)).mpr
        ⟨_,_,_,_,hr⟩)).elim
    · exact ⟨rfl,(resolving_launch_iff hd hs ha (hu _ hb)).mpr hf x y v w hr⟩
    · exact (hh _ hc _ hb he ((affineRead_iff hd hs ha (hu _ hc) (hu _ hb)).mpr
        ⟨_,_,_,_,hr.symm⟩)).elim

theorem flight_falls (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hbc : b < c) (hx : x ≠ 0) :
    flight (Reach (g D)) a c x 0 < flight (Reach (g D)) a b x 0 := by
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd (hab.trans hbc) (ha _ _) x 0
  by_contra! hh
  have he := (relay_le_iff hd hs hb hy hab hbc h₀ h₁ 0).mp
    (by rw [common_flight hd hb (Submodule.zero_mem _) hbc,add_zero]; exact hh)
  have hn : Y ≠ 0 := fun h => hx (h₀.symm.trans (congrFun h a))
  exact ha b c ((conjugate_iff_global hd).mpr ⟨hbc,Y,hy,he,h₁,hn⟩)

theorem flight_neg_source (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (x : FieldVec n) :
    flight (Reach (g D)) a b (-x) 0 = flight (Reach (g D)) a b x 0 := by
  have hy : GlobalField D (fun _ => 0) := constant_field (Submodule.zero_mem _)
  have hh := flight_difference hd hs hb ha hy hab x 0
  simp only [zero_add,zero_sub,zero_dotProduct,(hasDerivAt_const a (0 : FieldVec n)).deriv,
    dotProduct_zero,sub_zero,mul_zero,sub_eq_zero] at hh
  exact hh.symm

theorem opposite_range (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hT : T.Nonempty) (hu : ∀ t ∈ T, a < t)
    (hf : FullSites S) (hx : x ≠ 0) (h₀ : 0 ∈ S) (hp : x ∈ S) (hm : -x ∈ S) :
    ResolvesOver D (launch a S) T := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  apply (launch_range_iff hd hs ha hT hu).mpr
  refine ⟨hf,?_⟩
  rintro b h₁ c h₂ hbc ⟨k,r,h⟩
  have hh := h 0 h₀
  have hi := h (-x) hm
  rw [common_flight hd hb (Submodule.zero_mem _) (hu _ h₁),
    common_flight hd hb (Submodule.zero_mem _) (hu _ h₂),zero_dotProduct] at hh
  rw [flight_neg_source hd hs hb ha (hu _ h₁),flight_neg_source hd hs hb ha (hu _ h₂),
    neg_dotProduct] at hi
  linarith [h x hp,flight_falls hd hs hb ha (hu _ h₁) hbc hx]

end Gravity.Plane
