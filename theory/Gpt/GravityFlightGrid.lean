import Gpt.GravityCausalCurve

/-!
Arbitrary finite meshes of an ordered real interval. Both powers
and shifted zero labels of the time coordinate are irrelevant to
the observables. A continuous strictly increasing change of labels
takes fine meshes to fine meshes.
-/
noncomputable section
namespace Gravity.Plane
open Filter Set
open scoped Topology

structure Grid where
  n : ℕ
  mark : ℕ → ℝ

def Fine (a b d : ℝ) (P : Grid) : Prop :=
  P.mark 0 = a ∧ P.mark (P.n+1) = b ∧
  ∀ i ≤ P.n, P.mark i < P.mark (i+1) ∧ P.mark (i+1) - P.mark i ≤ d

variable {a b d e : ℝ} {P : Grid}

theorem Fine.mono (h : Fine a b d P) (hde : d ≤ e) : Fine a b e P :=
  ⟨h.1,h.2.1,fun i hi => ⟨(h.2.2 i hi).1,(h.2.2 i hi).2.trans hde⟩⟩

theorem Fine.ordered (h : Fine a b d P) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.n + 1) :
    P.mark i ≤ P.mark j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (h.2.2 k (by omega)).1.le

theorem Fine.mem (h : Fine a b d P) {i : ℕ} (hi : i ≤ P.n+1) : P.mark i ∈ Icc a b :=
  ⟨h.1 ▸ h.ordered (Nat.zero_le i) hi,h.2.1 ▸ h.ordered hi le_rfl⟩

theorem Fine.sub (h : Fine a b d P) {i : ℕ} (hi : i ≤ P.n) :
    Icc (P.mark i) (P.mark (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (h.mem (i := i) (by omega)).1 (h.mem (i := i+1) (by omega)).2

theorem Fine.nonempty (hab : a < b) (hd : 0 < d) : ∃ P, Fine a b d P := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  let r := (b-a)/((n : ℝ)+1)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
  have hl : r ≤ d := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have he := (div_lt_iff₀ hd).mp hn
    linarith
  refine ⟨⟨n,fun i => a + (i:ℝ)*r⟩,?_,?_,?_⟩
  · simp
  · simp only [Nat.cast_add,Nat.cast_one]
    rw [show ((n:ℝ)+1) * r = b-a by exact mul_div_cancel₀ _ (by positivity)]
    ring
  · intro i _
    simp only [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

def meshes (a b : ℝ) : Filter Grid where
  sets := {S | ∃ d > 0, ∀ P, Fine a b d P → P ∈ S}
  univ_sets := ⟨1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨d,hd,h⟩ he
    exact ⟨d,hd,fun P hp => he (h P hp)⟩
  inter_sets := by
    rintro S T ⟨d,hd,h⟩ ⟨e,he,h'⟩
    exact ⟨min d e,lt_min hd he,fun P hp =>
      ⟨h P (hp.mono (min_le_left _ _)),h' P (hp.mono (min_le_right _ _))⟩⟩

theorem meshes_eventually {f : Grid → Prop} :
    (∀ᶠ P in meshes a b, f P) ↔ ∃ d > 0, ∀ P, Fine a b d P → f P := Iff.rfl

theorem meshes_neBot (hab : a < b) : NeBot (meshes a b) := by
  rw [← frequently_true_iff_neBot,Filter.Frequently,meshes_eventually]
  rintro ⟨d,hd,h⟩
  obtain ⟨P,hP⟩ := Fine.nonempty hab hd
  exact h P hP trivial

def relabel (φ : ℝ → ℝ) (P : Grid) : Grid := ⟨P.n,φ ∘ P.mark⟩

theorem meshes_relabel {φ : ℝ → ℝ} (hc : Continuous φ) (hs : StrictMono φ) (a b : ℝ) :
    Tendsto (relabel φ) (meshes a b) (meshes (φ a) (φ b)) := by
  intro S h
  obtain ⟨e,he,hr⟩ := meshes_eventually (f := fun P => P ∈ S) |>.mp h
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hc.continuousOn) e he
  refine meshes_eventually (f := fun P => relabel φ P ∈ S) |>.mpr ⟨d/2,half_pos hd,?_⟩
  intro P hp
  refine hr _ ⟨congrArg φ hp.1,congrArg φ hp.2.1,?_⟩
  intro i hi
  change i ≤ P.n at hi
  obtain ⟨hl,hw⟩ := hp.2.2 i hi
  have ht := hm _ (hp.mem (i := i+1) (by omega)) _ (hp.mem (i := i) (by omega))
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hl),
    abs_of_pos (sub_pos.mpr (hs hl))] at ht
  exact ⟨hs hl,(ht (hw.trans_lt (half_lt_self hd))).le⟩

end Gravity.Plane
