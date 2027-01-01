import Gpt.GravityPointBlind

/-!
Earlier source fibers and a receiver at fixed phase. A source
fiber carries all real values of the vertical coordinate. Equality
of its binary reach profiles is one exact real threshold equality.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Sender (n : ℕ) := ℝ × FieldVec n

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n} {L : Set (Sender n)}

def Reads (D : ℝ → Mat n) (L : Set (Sender n)) (b : ℝ)
    (x y : FieldVec n) (v w : ℝ) : Prop :=
  ∀ l ∈ L, ∀ r, Reach (g D) (co l.1 r l.2) (co b v x) ↔
    Reach (g D) (co l.1 r l.2) (co b w y)

def Resolving (D : ℝ → Mat n) (L : Set (Sender n)) (b : ℝ) : Prop :=
  ∀ x y v w, Reads D L b x y v w → x = y ∧ v = w

def BeforePhase (L : Set (Sender n)) (b : ℝ) : Prop :=
  ∀ l ∈ L, l.1 < b

def FromSites (L : Set (Sender n)) (S : Set (FieldVec n)) : Prop :=
  ∀ l ∈ L, l.2 ∈ S

def launch (a : ℝ) (S : Set (FieldVec n)) : Set (Sender n) :=
  (fun x => (a,x)) '' S

theorem mem_launch {l : Sender n} : l ∈ launch a S ↔ l.1 = a ∧ l.2 ∈ S := by
  rcases l with ⟨s,x⟩
  refine ⟨?_,?_⟩
  · rintro ⟨_,hx,he⟩
    cases he
    exact ⟨rfl,hx⟩
  · rintro ⟨(rfl : s = a),hx⟩
    exact ⟨x,hx,rfl⟩

theorem read_equation (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    (∀ r, Reach (g D) (co a r z) (co b v x) ↔ Reach (g D) (co a r z) (co b w y)) ↔
    flight (Reach (g D)) a b z x - flight (Reach (g D)) a b z y = v-w := by
  simp only [flight_iff hd hb ha hab]
  let F := flight (Reach (g D))
  change (∀ r, F a b z x ≤ v-r ↔ F a b z y ≤ w-r) ↔ F a b z x - F a b z y = v-w
  constructor
  · intro h
    linarith [(h (v-F a b z x)).mp (by linarith),(h (w-F a b z y)).mpr (by linarith)]
  · intro h r
    constructor <;> intro hh <;> linarith

theorem Reads.mono {K : Set (Sender n)} (h : Reads D L b x y v w) (hi : K ⊆ L) :
    Reads D K b x y v w := fun l hl => h l (hi hl)

theorem Resolving.mono {K : Set (Sender n)} (h : Resolving D L b) (hi : L ⊆ K) :
    Resolving D K b := fun _ _ _ _ hh => h _ _ _ _ (hh.mono hi)

theorem Resolving.full (h : Resolving D L b) (hi : FromSites L S) :
    ResolvesAt D S b := by
  intro x y v w hh
  apply h
  intro l hl r
  exact Set.ext_iff.mp hh (⟨_,hi l hl⟩,l.1,r)

theorem Reads.vertical (h : Reads D L b x x v w) (hd : Continuous D)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) {l : Sender n}
    (hl : l ∈ L) (hab : l.1 < b) : v = w := by
  have hh := (read_equation hd hb ha hab).mp (h l hl)
  rwa [sub_self,eq_comm,sub_eq_zero] at hh

theorem Reads.silent (h : Reads D L b x y v w) (hd : Continuous D)
    (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (h₀ : (a,0) ∈ L) (hz : (a,z) ∈ L) :
    crossDelay (flight (Reach (g D))) z (x-y) a b = 0 := by
  have hh (t : FieldVec n) (ht : (a,t) ∈ L) :=
    (read_equation (z := t) (v := v) (w := w) (x := x) (y := y) hd hb ha hab).mp (h _ ht)
  obtain ⟨Y,hy,h₁,h₂⟩ := field_endpoints hd hab (ha _ _) z 0
  rw [cross_velocity hd hs hb ha hy hab h₁ h₂,sub_dotProduct,
    ← cross_velocity hd hs hb ha hy hab h₁ h₂,← cross_velocity hd hs hb ha hy hab h₁ h₂]
  unfold crossDelay
  linarith [hh z hz,hh 0 h₀]

theorem reads_midpoint (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (hy : GlobalField D Y) (h₁ : Y a = y) (h₂ : Y b = x)
    (z : FieldVec n) (v w : ℝ) :
    (∀ r, Reach (g D) (co a r y) (co b v (x+z)) ↔
      Reach (g D) (co a r y) (co b w (x-z))) ↔ 2 * (z ⬝ᵥ deriv Y b) = v-w := by
  have hh := flight_difference hd hs hb ha hy hab 0 z
  rw [h₁,h₂,add_zero,sub_zero,zero_dotProduct,sub_zero] at hh
  rw [read_equation hd hb ha hab,hh]

end Gravity.Plane
