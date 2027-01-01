import Gpt.GravityLaunchSeparation
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
For each station only vertical coordinates on a discrete grid are probed.
Complete lists of possible answers carry more information than one answer.
The three reference stations supply coordinates on every short receiver face.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

abbrev StationPoint := FieldVec 2
abbrev Level := Fin 3 → ℝ
abbrev Pitch := StationPoint → ℝ

variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def anchors : Fin 3 → StationPoint := ![![0,0],![1,0],![0,1]]

def bary (z : StationPoint) : Level := ![1-z 0-z 1,z 0,z 1]

def residue (A : Mat 2) (z : StationPoint) :=
  (z 0 * A 0 0 + z 1 * A 1 1 - z ⬝ᵥ (A *ᵥ z)) / 2

def level (A : Mat 2) (s : Level) (z : StationPoint) :=
  bary z ⬝ᵥ s + residue A z

theorem anchor_level (A : Mat 2) (s : Level) (j : Fin 3) :
    level A s (anchors j) = s j := by
  fin_cases j <;> simp [anchors,level,bary,residue,dotProduct,mulVec,Fin.sum_univ_succ]

theorem anchor_zero (A : Mat 2) (j : Fin 3) : residue A (anchors j) = 0 := by
  simpa [level] using anchor_level A 0 j

def readCoordinates (A : Mat 2) : Receiver 2 ≃ Level where
  toFun p := ![p.2,p.2+p.1 0-A 0 0/2,p.2+p.1 1-A 1 1/2]
  invFun x := (![x 1-x 0+A 0 0/2,x 2-x 0+A 1 1/2],x 0)
  left_inv p := by
    ext i
    · fin_cases i <;> simp <;> ring
    rfl
  right_inv x := by
    funext j
    fin_cases j <;> simp <;> ring

theorem record (hg : Signal D a b A) :
    ∃ U : Receiver 2 ≃ Level, ∀ (p : Receiver 2) (z : StationPoint) (r : ℝ),
      Reach (g D) (co a r z) (co b p.2 p.1) ↔ r ≤ level A (U p) z := by
  obtain ⟨P,hP⟩ := hg.2.2
  refine ⟨P.trans (readCoordinates A),?_⟩
  intro p z r
  rw [hP]
  unfold level residue
  simp [readCoordinates,bary,dotProduct,Fin.sum_univ_succ]
  ring

def Symbol (h x y : ℝ) : Prop := ∀ j : ℤ, (j:ℝ)*h ≤ x ↔ (j:ℝ)*h ≤ y

def Agrees (σ : Pitch) (D E : Tide) (S : Set StationPoint)
    (a b c : ℝ) (p q : Receiver 2) : Prop :=
  ∀ z ∈ S, ∀ j : ℤ,
    Reach (g D) (co a ((j:ℝ)*σ z) z) (co b p.2 p.1) ↔
    Reach (g E) (co a ((j:ℝ)*σ z) z) (co c q.2 q.1)

def One (σ : Pitch) (D E : Tide) (S : Set StationPoint) (a b c : ℝ) :=
  ∃ p q, Agrees σ D E S a b c p q

def Book (σ : Pitch) (D E : Tide) (S : Set StationPoint) (a b c : ℝ) :=
  ∃ U : Receiver 2 ≃ Receiver 2, ∀ p, Agrees σ D E S a b c p (U p)

def Attained (σ : Pitch) (D E : Tide) (S : Set StationPoint) (a b c : ℝ) :=
  ∀ p, ∃ q, Agrees σ D E S a b c p q

def Included (σ : Pitch) (A B : Mat 2) (S : Set StationPoint) : Prop :=
  ∀ s, ∃ y, ∀ z ∈ S, Symbol (σ z) (level A s z) (level B y z)

theorem Attained.included (h : Attained σ D E S a b c)
    (hg : Signal D a b A) (hh : Signal E a c B) : Included σ A B S := by
  obtain ⟨U,hU⟩ := record hg
  obtain ⟨V,hV⟩ := record hh
  intro s
  obtain ⟨q,hq⟩ := h (U.symm s)
  refine ⟨V q,fun z hz j => ?_⟩
  have he := hq z hz j
  rwa [hU,hV,U.apply_symm_apply] at he

theorem exact_book (σ : Pitch) (h : Catalogue D E S a b c) : Book σ D E S a b c := by
  obtain ⟨U,hU⟩ := h
  exact ⟨U,fun p z hz j => hU p z hz _⟩

theorem Book.both (h : Book σ D E S a b c) :
    Attained σ D E S a b c ∧ Attained σ E D S a c b := by
  obtain ⟨U,hU⟩ := h
  refine ⟨fun p => ⟨U p,hU p⟩,fun p => ⟨U.symm p,?_⟩⟩
  intro z hz j
  have hh := hU (U.symm p) z hz j
  rwa [U.apply_symm_apply,iff_comm] at hh

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem between_multiples {x y r s : ℝ} (hi : Irrational (r/s)) (h : x < y) :
    ∃ i j : ℤ, (i:ℝ)*s - (j:ℝ)*r ∈ Ioo x y := by
  let L : AddSubgroup ℝ := {
    carrier := {t | ∃ i j : ℤ, (i:ℝ)*s - (j:ℝ)*r = t}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
      exact ⟨i+k,j+l,by push_cast; ring⟩
    neg_mem' := by
      rintro _ ⟨i,j,rfl⟩
      exact ⟨-i,-j,by push_cast; ring⟩ }
  have hd : Dense (L : Set ℝ) := by
    refine (dense_addSubgroupClosure_pair_iff.mpr hi).mono ?_
    rw [SetLike.coe_subset_coe,AddSubgroup.closure_le,pair_subset_iff]
    exact ⟨⟨0,-1,by norm_num⟩,⟨1,0,by norm_num⟩⟩
  obtain ⟨t,⟨i,j,rfl⟩,hh⟩ := hd.exists_between h
  exact ⟨i,j,hh⟩

def margin (σ : Pitch) (l : Fin 3 → ℤ) : Level := fun i => (l i:ℝ)*σ (anchors i)

def References (S : Set StationPoint) : Prop := ∀ j, anchors j ∈ S

def Positive (σ : Pitch) (S : Set StationPoint) : Prop := ∀ z ∈ S, 0 < σ z

/-- At each further site one integer translation in the three
reference bins has an irrational effect in units of the local bin. -/
def Separated (σ : Pitch) (S : Set StationPoint) : Prop :=
  ∀ z ∈ S, z ∉ range anchors →
    ∃ l : Fin 3 → ℤ, Irrational ((bary z ⬝ᵥ margin σ l)/σ z)

def Box (σ : Pitch) : Set Level :=
  {s | ∀ i, 0 ≤ s i ∧ s i < σ (anchors i)}

def edge (σ : Pitch) (z : StationPoint) : ℝ :=
  sSup ((fun s => bary z ⬝ᵥ s) '' Box σ)

theorem edge_bound (σ : Pitch) (z : StationPoint) :
    BddAbove ((fun s => bary z ⬝ᵥ s) '' Box σ) := by
  have hc : Continuous (fun s => bary z ⬝ᵥ s) :=
    continuous_const.dotProduct continuous_id
  exact (isCompact_Icc.image hc).bddAbove.mono
    (image_mono (show Box σ ⊆ Icc (0:Level) (σ ∘ anchors) from
      fun _ hh => ⟨fun i => (hh i).1,fun i => (hh i).2.le⟩))

theorem edge_upper (h : y ∈ Box σ) (z : StationPoint) : bary z ⬝ᵥ y ≤ edge σ z :=
  le_csSup (edge_bound σ z) ⟨y,h,rfl⟩

theorem edge_lower (hr : References S) (hp : Positive σ S) {x : ℝ} (hh : x < edge σ z) :
    ∃ s ∈ Box σ, x < bary z ⬝ᵥ s := by
  have hz : (0 : Level) ∈ Box σ := fun i => ⟨le_rfl,hp _ (hr i)⟩
  obtain ⟨_,⟨s,hs,rfl⟩,ht⟩ := exists_lt_of_lt_csSup
    ((show (Box σ).Nonempty from ⟨0,hz⟩).image (fun s => bary z ⬝ᵥ s)) hh
  exact ⟨s,hs,ht⟩

theorem Symbol.zero_shift {x y p : ℝ} {i : ℤ} (h : Symbol p x y)
    (hx : 0 ≤ x - (i:ℝ)*p) (hy : x - (i:ℝ)*p < p) :
    0 ≤ y - (i:ℝ)*p ∧ y - (i:ℝ)*p < p := by
  have he := (h i).mp (sub_nonneg.mp hx)
  have ht := mt (h (i+1)).mpr (by push_cast; linarith)
  push_cast at ht
  exact ⟨sub_nonneg.mpr he,by linarith⟩

theorem same_box {l : Fin 3 → ℤ} (hx : s ∈ Box σ) (j : ℤ)
    (h : ∀ i, Symbol (σ (anchors i))
      ((s + (j:ℝ) • margin σ l) i) (y i)) :
    y - (j:ℝ) • margin σ l ∈ Box σ := by
  intro i
  have ht : (↑(j*l i):ℝ)*σ (anchors i) = ((j:ℝ) • margin σ l) i := by
    simp [margin,mul_assoc]
  have hu := (h i).zero_shift (i := j*l i) (by rw [ht,Pi.add_apply,add_sub_cancel_right]; exact (hx i).1)
    (by rw [ht,Pi.add_apply,add_sub_cancel_right]; exact (hx i).2)
  rw [ht] at hu
  exact hu

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

set_option maxHeartbeats 450000 in
theorem Included.upper (h : Included σ A B S)
    (hr : References S) (hp : Positive σ S) (hi : Separated σ S) (hz : z ∈ S) :
    residue A z ≤ residue B z := by
  by_cases hb : z ∈ range anchors
  · obtain ⟨j,rfl⟩ := hb
    rw [anchor_zero,anchor_zero]
  obtain ⟨l,hl⟩ := hi z hz hb
  by_contra! hne
  obtain ⟨i,j,h₁,h₂⟩ := between_multiples hl
    (add_lt_add_right hne (edge σ z))
  obtain ⟨s,hs,hs'⟩ := edge_lower hr hp
    (show (i:ℝ)*σ z - (j:ℝ)*(bary z ⬝ᵥ margin σ l) - residue A z < edge σ z by
      linarith)
  obtain ⟨y,hy⟩ := h (s + (j:ℝ) • margin σ l)
  have he : y - (j:ℝ) • margin σ l ∈ Box σ := by
    refine same_box hs j ?_
    intro k
    simpa only [anchor_level] using hy _ (hr k)
  have h₃ := edge_upper he z
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at h₃
  have hw : (i:ℝ)*σ z ≤ level A (s + (j:ℝ) • margin σ l) z := by
    rw [level,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith
  have h₄ := (hy z hz i).mp hw
  rw [level] at h₄
  linarith

theorem included_gap (hr : References S) (hp : Positive σ S) (hi : Separated σ S)
    (h₁ : Included σ A B S) (h₂ : Included σ B A S) :
    VanishesModuloAffine S (A-B) := by
  refine ⟨0,fun j => A j j - B j j,?_⟩
  intro z hz
  have hh := le_antisymm (h₁.upper hr hp hi hz) (h₂.upper hr hp hi hz)
  unfold residue at hh
  rw [sub_mulVec,dotProduct_sub]
  conv_rhs => rw [dotProduct,Fin.sum_univ_two]
  linarith

theorem records_equivalent (hr : References S) (hp : Positive σ S)
    (hi : Separated σ S) (hg : Signal D a b A) (hh : Signal E a c B) :
    (Book σ D E S a b c ↔ Catalogue D E S a b c) ∧
    ((Attained σ D E S a b c ∧ Attained σ E D S a c b) ↔ Catalogue D E S a b c) := by
  have hu : (Attained σ D E S a b c ∧ Attained σ E D S a c b) → Catalogue D E S a b c :=
    fun h => hg.catalogue hh (included_gap hr hp hi (h.1.included hg hh) (h.2.included hh hg))
  exact ⟨⟨fun h => hu h.both,exact_book σ⟩,⟨hu,fun h => (exact_book σ h).both⟩⟩

def splitPitch (p q : ℝ) : Pitch :=
  fun z => if z ∈ range anchors then p else q

theorem split_separated {p q : ℝ} (hi : Irrational (p/q)) (S : Set StationPoint) :
    Separated (splitPitch p q) S := by
  intro z _ hz
  refine ⟨fun _ => 1,?_⟩
  have hh : margin (splitPitch p q) (fun _ => 1) = fun _ => p := by
    funext j
    simp [margin,splitPitch,mem_range_self j]
  have hw : bary z ⬝ᵥ (fun _ => p) = p := by
    simp [bary,dotProduct,Fin.sum_univ_succ]
    ring
  rwa [hh,hw,splitPitch,ite_eq_right hz]

theorem split_positive {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (S : Set StationPoint) :
    Positive (splitPitch p q) S := by
  intro z _
  unfold splitPitch
  split <;> assumption

theorem uniform_separated (hp : 0 < t)
    (hi : ∀ z ∈ S, z ∉ range anchors → Irrational (z 0) ∨ Irrational (z 1)) :
    Separated (fun _ => t) S := by
  intro z hz h
  have hh (j : Fin 3) : bary z ⬝ᵥ margin (fun _ => t) (Pi.single j 1) / t = bary z j := by
    have hu : margin (fun _ => t) (Pi.single j 1) = Pi.single j t := by
      funext i
      by_cases hj : i = j <;> simp [margin,hj]
    rw [hu]
    simp [hp.ne']
  rcases hi z hz h with h₁|h₂
  · exact ⟨Pi.single 1 1,by rw [hh]; exact h₁⟩
  exact ⟨Pi.single 2 1,by rw [hh]; exact h₂⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def pitch (β : Pitch) (t : ℝ) : Pitch := fun z => t * β z

def Strict (δ : Allowance) := ∀ a h, 0 < h → 0 < δ a h

def Weak (β : Pitch) (w δ : Allowance) (D E : Tide) (S : Set StationPoint) (a : ℝ) : Prop :=
  ∃ᶠ bc in (𝓝[>] a ×ˢ 𝓝[>] a),
    One (pitch β (δ a (bc.1-a))) D E S a bc.1 bc.2 ∧ |bc.2-bc.1| ≤ w a (bc.1-a)

def Whole (β : Pitch) (w δ : Allowance) (D E : Tide) (S : Set StationPoint) (a : ℝ) : Prop :=
  ∀ U ∈ 𝓝[>] a, ∀ᶠ b in 𝓝[>] a, ∃ c ∈ U,
    Book (pitch β (δ a (b-a))) D E S a b c ∧ |c-b| ≤ w a (b-a)

def Matches (m : Mode) (β : Pitch) (w δ : Allowance) (D E : Tide)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ a ∈ T, match m with
  | .weak => Weak β w δ D E S a
  | .full => Whole β w δ D E S a ∧ Whole β w δ E D S a

theorem Strict.valid (h : Strict δ) : Valid δ := fun a t ht => (h a t ht).le

theorem Positive.pitch (h : Positive β S) (ht : 0 < t) :
    Positive (Grid.pitch β t) S := fun z hz => mul_pos ht (h z hz)

theorem Separated.pitch (h : Separated β S) (ht : 0 < t) :
    Separated (Grid.pitch β t) S := by
  intro z hz h₀
  obtain ⟨l,hl⟩ := h z hz h₀
  refine ⟨l,?_⟩
  have he : margin (Grid.pitch β t) l = t • margin β l := by
    funext j
    simp [margin,Grid.pitch]
    ring
  rwa [he,dotProduct_smul,smul_eq_mul,Grid.pitch,mul_div_mul_left _ _ ht.ne']

theorem book_zero {σ : Pitch} (h : Readout.Directory β 0 D E S a b c) :
    Book σ D E S a b c := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U,fun p z hz j => ?_⟩
  simpa only [zero_mul,sub_zero,← iff_iff_implies_and_implies] using hU p z hz ((j:ℝ)*σ z)

theorem zero_directory (β : Pitch) (h : Catalogue D E S a b c) :
    Readout.Directory β 0 D E S a b c := by
  obtain ⟨U,hU⟩ := h
  exact ⟨U,fun p z hz r => by simpa [iff_iff_implies_and_implies] using hU p z hz r⟩

theorem whole_iff (hr : References S) (hp : Positive β S)
    (hi : Separated β S) (hδ : Strict δ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    Whole β w δ D E S a ↔ Readout.AllWindows β w 0 D E S a := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  constructor
  · intro h U hU
    filter_upwards [hG.2.2,self_mem_nhdsWithin,
      h (U ∩ {c | Signal E a c (H c)}) (inter_mem hU hH.2.2)] with b hb hb' hc
    obtain ⟨c,⟨hc₁,hc₂⟩,hx,hy⟩ := hc
    have hu := hδ a (b-a) (sub_pos.mpr hb')
    have hj := (records_equivalent hr (hp.pitch hu) (hi.pitch hu) hb hc₂).1.mp hx
    exact ⟨c,hc₁,zero_directory β hj,hy⟩
  intro h U hU
  filter_upwards [h U hU] with b hb
  obtain ⟨c,hc,hx,hy⟩ := hb
  exact ⟨c,hc,book_zero hx,hy⟩

theorem full_iff (hr : References S) (hp : Positive β S)
    (hi : Separated β S) (hδ : Strict δ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    Matches .full β w δ D E S T ↔ Readout.Same .full β w 0 D E S T := by
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  exact and_congr (whole_iff hr hp hi hδ hd hs he ht) (whole_iff hr hp hi hδ he ht hd hs)

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem Symbol.symm {p x y : ℝ} (h : Symbol p x y) : Symbol p y x := fun j => (h j).symm

theorem Symbol.bound {p x y : ℝ} (h : Symbol p x y) (hp : 0 < p) : x-p < y := by
  have ht := (h ⌊x/p⌋).mp ((le_div_iff₀ hp).mp (Int.floor_le _))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/p))
  linarith

theorem One.shared (h : One (pitch β d) D E S a b c)
    (hg : Signal D a b A) (hh : Signal E a c B) (hp : Positive β S) (hd : 0 < d) :
    Readout.Shared β d D E S a b c := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨f,hf⟩ := Invariant.table_exists hg p
  obtain ⟨g,hg⟩ := Invariant.table_exists hh q
  refine ⟨p,q,(Invariant.aligned_iff_gap hf hg).mpr ?_⟩
  intro z hz
  have he : Symbol (d * β z) (f z) (g z) := fun j => by
    have hu := h z hz j
    rwa [hf,hg] at hu
  have ht := mul_pos hd (hp z hz)
  exact abs_le.mpr ⟨by linarith [he.symm.bound ht],by linarith [he.bound ht]⟩

theorem Weak.shared (h : Weak β w δ D E S a) (hp : Positive β S) (hδ : Strict δ)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    Readout.Compares .weak β w δ D E S a := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  intro hh
  apply h
  filter_upwards [hh,tendsto_fst.eventually hG.2.2,tendsto_snd.eventually hH.2.2,
    tendsto_fst.eventually self_mem_nhdsWithin] with bc hu hx hy hi
  rintro ⟨hm,hw⟩
  exact hu ⟨hm.shared hx hy hp (hδ a _ (sub_pos.mpr hi)),hw⟩

theorem disturbed {p x y e : ℝ} (h : ¬ Symbol p x y) (hb : |x-y| ≤ e) :
    ∃ i : ℤ, |(i:ℝ)*p-x| ≤ e := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  refine ⟨i,?_⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  by_cases hx : (i:ℝ)*p ≤ x
  · have hy : y < (i:ℝ)*p := not_le.mp fun hy => hi (iff_of_true hx hy)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hy : (i:ℝ)*p ≤ y := Classical.byContradiction fun hy => hi (iff_of_false hx hy)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem single_loss {p x y h : ℝ} (hh : 0 < h)
    (hc : 4 * (n+1 : ℝ) * h ≤ p) (hb : |x-y| ≤ h)
    (i j : Fin (n+1)) (hi : ¬ Symbol p (x+4*i.val*h) (y+4*i.val*h))
    (hj : ¬ Symbol p (x+4*j.val*h) (y+4*j.val*h)) : i = j := by
  obtain ⟨r,hr⟩ := disturbed hi (by simpa only [add_sub_add_right_eq_sub] using hb :
    |(x+4*i.val*h)-(y+4*i.val*h)| ≤ h)
  obtain ⟨s,hs⟩ := disturbed hj (by simpa only [add_sub_add_right_eq_sub] using hb :
    |(x+4*j.val*h)-(y+4*j.val*h)| ≤ h)
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have hit : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hjt : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hc
  have he : r = s := by
    rcases lt_trichotomy r s with hlt|heq|hlt
    · have h₀ : (r:ℝ)+1 ≤ s := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [mul_le_mul_of_nonneg_right h₀ hp.le,mul_le_mul_of_nonneg_right hjt hh.le,
        show 0 ≤ (i.val:ℝ)*h by positivity]
    · exact heq
    have h₀ : (s:ℝ)+1 ≤ r := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [mul_le_mul_of_nonneg_right h₀ hp.le,mul_le_mul_of_nonneg_right hit hh.le,
      show 0 ≤ (j.val:ℝ)*h by positivity]
  subst s
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt|heq|hlt
  · have h₀ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show _+1 ≤ _ from hlt)
    linarith [mul_le_mul_of_nonneg_right h₀ hh.le]
  · exact heq
  have h₀ : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show _+1 ≤ _ from hlt)
  linarith [mul_le_mul_of_nonneg_right h₀ hh.le]

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem avoid [Fintype (↥S)] {x y : Pitch} {h : ℝ} (hh : 0 < h)
    (hc : ∀ z ∈ S, 4 * (Fintype.card (↥S) + 1 : ℝ) * h ≤ σ z)
    (hb : ∀ z ∈ S, |x z-y z| ≤ h) :
    ∃ r : ℝ, ∀ z ∈ S, Symbol (σ z) (x z+r) (y z+r) := by
  let n := Fintype.card (↥S)
  by_contra hn
  have he (i : Fin (n+1)) :
      ∃ z : ↥S, ¬ Symbol (σ z) (x z+4*i.val*h) (y z+4*i.val*h) := by
    by_contra! hi
    exact hn ⟨_,fun z hz => hi ⟨z,hz⟩⟩
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    have hu := hf i
    rw [hij] at hu
    exact single_loss hh (hc _ (f j).property) (hb _ (f j).property) i j hu (hf j)
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at ht
  exact Nat.not_succ_le_self n ht

def shrink (K : ℝ) (δ : Allowance) : Allowance := fun a h => δ a h / K

theorem finite_scale (hf : S.Finite) (hp : Positive β S) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {d : ℝ} {x y : Pitch}, 0 < d → (∀ z ∈ S, |x z - y z| ≤ d/K*β z) →
        ∃ r : ℝ, ∀ z ∈ S, Symbol (d * β z) (x z+r) (y z+r) := by
  let := hf.fintype
  let c : ℝ := 4 * (Fintype.card (↥S) + 1 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB⟩ := (hf.image β).bddAbove
  let M := max 1 B
  have hM : 0 < M := lt_max_of_lt_left one_pos
  obtain ⟨b,hb⟩ := (hf.image fun z => c*M/β z).bddAbove
  let K := max 1 b
  have hK : 0 < K := lt_max_of_lt_left one_pos
  refine ⟨K,le_max_left _ _,?_⟩
  intro d x y hd hx
  refine avoid (σ := pitch β d) (h := d/K*M) (by positivity) ?_ ?_
  · intro z hz
    have hu : c*M/β z ≤ K := le_max_of_le_right (hb ⟨z,hz,rfl⟩)
    have ht := (div_le_iff₀ (hp z hz)).mp hu
    change c*(d/K*M) ≤ d*β z
    calc
      _ = d/K * (c*M) := by ring
      _ ≤ d/K * (K*β z) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by field_simp
  intro z hz
  exact (hx z hz).trans (mul_le_mul_of_nonneg_left (le_max_of_le_right (hB ⟨z,hz,rfl⟩))
    (by positivity))

theorem shared_one {d : ℝ}
    (h : Readout.Shared β (d/K) D E S a b c)
    (hg : Signal D a b A) (hh : Signal E a c B)
    (ha : ∀ {x y : Pitch}, (∀ z ∈ S, |x z - y z| ≤ d/K*β z) →
      ∃ r : ℝ, ∀ z ∈ S, Symbol (d * β z) (x z+r) (y z+r)) :
    One (pitch β d) D E S a b c := by
  obtain ⟨p,q,hp⟩ := h
  obtain ⟨U,hU⟩ := hg.2.2
  obtain ⟨V,hV⟩ := hh.2.2
  let x : Pitch := fun z => (U p).2 + z ⬝ᵥ (U p).1 - (z ⬝ᵥ (A *ᵥ z)) / 2
  let y : Pitch := fun z => (V q).2 + z ⬝ᵥ (V q).1 - (z ⬝ᵥ (B *ᵥ z)) / 2
  have hi : Invariant.Table D a b p x := hU p
  have hj : Invariant.Table E a c q y := hV q
  obtain ⟨r,hr⟩ := ha ((Invariant.aligned_iff_gap hi hj).mp hp)
  refine ⟨U.symm ((U p).1,(U p).2+r),V.symm ((V q).1,(V q).2+r),?_⟩
  intro z hz j
  have ht := hr z hz j
  simp only [hU,hV,U.apply_symm_apply,V.apply_symm_apply,pitch]
  unfold x y at ht
  ring_nf at ht ⊢
  exact ht

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem finite_weights (hf : S.Finite) (hp : Positive β S) : Readout.Weights S β := by
  obtain ⟨K,hK⟩ := (hf.image fun z => z ⬝ᵥ z / β z).bddAbove
  exact ⟨max 1 K,lt_max_of_lt_left one_pos,fun z hz =>
    (div_le_iff₀ (hp z hz)).mp (le_max_of_le_right (hK ⟨z,hz,rfl⟩))⟩

def cost (m : Mode) (δ : Allowance) : Allowance :=
  match m with
  | .weak => δ
  | .full => 0

def Adequate (m : Mode) (β : Pitch) (S : Set StationPoint) : Prop :=
  m = .full → References S ∧ Separated β S

theorem cost_valid (hδ : Strict δ) (m : Mode) : Valid (cost m δ) := by
  cases m with
  | weak => exact hδ.valid
  | full => exact fun _ _ _ => le_rfl

theorem shrink_valid (hδ : Valid δ) (hK : 0 < K) : Valid (shrink K δ) :=
  fun a h ht => div_nonneg (hδ a h ht) hK.le

theorem upper (h : Matches m β w δ D E S T)
    (hp : Positive β S) (hδ : Strict δ) (hs : Adequate m β S)
    (hd : Continuous D) (hx : ∀ t, (D t).IsSymm) (he : Continuous E) (hy : ∀ t, (E t).IsSymm) :
    Readout.Same m β w (cost m δ) D E S T := by
  cases m with
  | weak => exact fun a ha => Weak.shared (h a ha) hp hδ hd hx he hy
  | full => exact (full_iff (hs rfl).1 hp (hs rfl).2 hδ hd hx he hy).mp h

theorem lower (hf : S.Finite) (hp : Positive β S) (hδ : Strict δ) (m : Mode)
    (w : Allowance) (T : Set ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {D E : Tide},
      Continuous D → (∀ t, (D t).IsSymm) → Continuous E → (∀ t, (E t).IsSymm) →
      Readout.Same m β w (shrink K (cost m δ)) D E S T → Matches m β w δ D E S T := by
  obtain ⟨K,hK,hclose⟩ := finite_scale hf hp
  refine ⟨K,hK,?_⟩
  intro D E hd hs he ht hh a ha
  have hc := hh a ha
  cases m with
  | weak =>
    obtain ⟨G,hG⟩ := signal_curve hd hs a
    obtain ⟨H,hH⟩ := signal_curve he ht a
    intro hn
    apply hc
    filter_upwards [tendsto_fst.eventually hG.2.2,tendsto_snd.eventually hH.2.2,
      tendsto_fst.eventually self_mem_nhdsWithin,hn] with bc hg hh' hi hu
    rintro ⟨hj,hw⟩
    exact hu ⟨shared_one hj hg hh' (hclose (hδ a _ (sub_pos.mpr hi))),hw⟩
  | full =>
    have hv {X Y : Tide} (h : Readout.AllWindows β w (shrink K (cost .full δ)) X Y S a) :
        Whole β w δ X Y S a := by
      intro U hU
      filter_upwards [h U hU] with b hb
      obtain ⟨c,hc',hx,hy⟩ := hb
      simp only [shrink,cost,Pi.zero_apply,zero_div] at hx
      exact ⟨c,hc',book_zero hx,hy⟩
    exact ⟨hv hc.1,hv hc.2⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem promote_one (hK : 1 ≤ K) (h : Gauge.Fine m (shrink K δ) n T) :
    Gauge.Fine m δ n T := by
  have hp := lt_of_lt_of_le one_pos hK
  exact Readout.fine_transfer hp (fun _ _ _ => by unfold shrink; exact le_of_eq (by field_simp)) h

theorem promote_add (hw : Valid w) (hK : 1 ≤ K) (h : Gauge.Fine m (w+shrink K δ) n T) :
    Gauge.Fine m (w+δ) n T := by
  have hp := lt_of_lt_of_le one_pos hK
  refine Readout.fine_transfer hp ?_ h
  intro a t ht
  simp only [Pi.add_apply,shrink,mul_add,mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left (hw a t ht) hK) _

theorem promote_effective (hw : Valid w) (hK : 1 ≤ K)
    (h : Gauge.Fine m (Readout.effective w (shrink K δ)) n T) :
    Gauge.Fine m (Readout.effective w δ) n T := by
  have hp := lt_of_lt_of_le one_pos hK
  refine Readout.fine_transfer hp ?_ h
  intro a t ht
  unfold Readout.effective shrink
  rw [mul_add,mul_left_comm K,mul_div_cancel₀ _ hp.ne']
  exact add_le_add_left (le_mul_of_one_le_left (hw a t ht) hK) _

theorem promote_vacuum (hw : Valid w) (hK : 1 ≤ K)
    (h : Readout.VacuumCriterion m w (shrink K δ) S T) :
    Readout.VacuumCriterion m w δ S T := by
  rcases h with ⟨hq,hr⟩|⟨hs,hr⟩|⟨hc,hs,hr⟩
  · exact Or.inl ⟨hq,promote_one hK hr⟩
  · exact Or.inr (Or.inl ⟨hs,promote_effective hw hK hr⟩)
  exact Or.inr (Or.inr ⟨hc,hs,promote_add hw hK hr⟩)

theorem promote_source (hw : Valid w) (hK : 1 ≤ K)
    (h : EnergyCriterion m (Readout.effective w (shrink K δ)) S T) :
    EnergyCriterion m (Readout.effective w δ) S T := by
  rcases h with ⟨hq,hr⟩|⟨hs,hr⟩
  · exact Or.inl ⟨hq,promote_effective hw hK hr⟩
  exact Or.inr ⟨hs,promote_effective hw hK hr⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def Vacuum (m : Mode) (β : Pitch) (w δ : Allowance)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Matches m β w δ D E S T → D = E

def Energy (m : Mode) (β : Pitch) (w δ : Allowance) (κ : ℝ)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Matches m β w δ D E S T → D = E ∧ A = B

def AllTides (m : Mode) (β : Pitch) (w δ : Allowance)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → Matches m β w δ D E S T → D = E

def VacuumMaps (m : Mode) (β : Pitch) (w δ : Allowance)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Matches m β w δ D E S T →
    Invariant.MapsOnto D E

def EnergyMaps (m : Mode) (β : Pitch) (w δ : Allowance) (κ : ℝ)
    (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Matches m β w δ D E S T → Invariant.MapsOnto D E

theorem finite_necessary (hw : Valid w) (hδ : Strict δ) (hk : 0 < κ)
    (hf : S.Finite) (hp : Positive β S) (m : Mode) (T : Set ℝ) :
    (VacuumMaps m β w δ S T → Readout.VacuumCriterion m w (cost m δ) S T) ∧
    (EnergyMaps m β w δ κ S T → EnergyCriterion m (Readout.effective w (cost m δ)) S T) := by
  obtain ⟨K,hK,hl⟩ := lower hf hp hδ m w T
  have hc := shrink_valid (cost_valid hδ m) (lt_of_lt_of_le one_pos hK)
  have hb := finite_weights hf hp
  constructor
  · intro h
    apply promote_vacuum hw hK
    apply (Invariant.vacuum_maps_iff hw hc hb m T).mp
    intro D E hd he hh
    exact h D E hd he (hl hd.1.continuous hd.2.1 he.1.continuous he.2.1 hh)
  intro h
  apply promote_source hw hK
  apply (Invariant.source_maps_iff hk hw hc hb m T).mp
  intro D E A B hd he hh
  exact h D E A B hd he (hl hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh)

theorem sufficient (hw : Valid w) (hδ : Strict δ) (hk : 0 < κ)
    (hp : Positive β S) (hs : Adequate m β S) (T : Set ℝ) :
    (Readout.VacuumCriterion m w (cost m δ) S T → Vacuum m β w δ S T) ∧
    (EnergyCriterion m (Readout.effective w (cost m δ)) S T →
      Energy m β w δ κ S T ∧ AllTides m β w δ S T) := by
  have hu := cost_valid hδ m
  constructor
  · intro h D E hd he hh
    exact Readout.vacuum_sufficient hw hu h D E hd he
      (upper hh hp hδ hs hd.1.continuous hd.2.1 he.1.continuous he.2.1)
  intro h
  have hi := Readout.sufficient (β := β) hu h
  refine ⟨?_,fun D E hd hx he hy hh => hi D E hd hx he hy (upper hh hp hδ hs hd hx he hy)⟩
  intro D E A B hd he hh
  exact hi.source hk D E A B hd he
    (upper hh hp hδ hs hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2)

theorem classification (hw : Valid w) (hδ : Strict δ) (hk : 0 < κ)
    (hf : S.Finite) (hp : Positive β S) (hs : Adequate m β S) (T : Set ℝ) :
    (Vacuum m β w δ S T ↔ Readout.VacuumCriterion m w (cost m δ) S T) ∧
    (Energy m β w δ κ S T ↔ EnergyCriterion m (Readout.effective w (cost m δ)) S T) ∧
    (AllTides m β w δ S T ↔ Energy m β w δ κ S T) ∧
    (VacuumMaps m β w δ S T ↔ Vacuum m β w δ S T) ∧
    (EnergyMaps m β w δ κ S T ↔ Energy m β w δ κ S T) := by
  obtain ⟨hv,he⟩ := finite_necessary hw hδ hk hf hp m T
  obtain ⟨hu,hs'⟩ := sufficient hw hδ hk hp hs T
  have h₁ : Vacuum m β w δ S T → VacuumMaps m β w δ S T := by
    intro h D E hd he hh
    rw [h D E hd he hh]
    exact (Invariant.Isometric.refl E).onto
  have h₂ : Energy m β w δ κ S T → EnergyMaps m β w δ κ S T := by
    intro h D E A B hd he hh
    rw [(h D E A B hd he hh).1]
    exact (Invariant.Isometric.refl E).onto
  have h₃ : AllTides m β w δ S T → EnergyMaps m β w δ κ S T := by
    intro h D E A B hd he hh
    rw [h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh]
    exact (Invariant.Isometric.refl E).onto
  exact ⟨⟨hv ∘ h₁,hu⟩,⟨he ∘ h₂,fun h => (hs' h).1⟩,
    ⟨fun h => (hs' (he (h₃ h))).1,fun h => (hs' (he (h₂ h))).2⟩,
    ⟨hu ∘ hv,h₁⟩,⟨fun h => (hs' (he h)).1,h₂⟩⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

/-- With one matching receiver, even synchronization at every short
window cannot distinguish any two tides on fixed positive grids. -/
theorem one_always (hf : S.Finite) (hp : Positive β S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, One β D E S a b b := by
  obtain ⟨G,hG⟩ := signal_curve hd hs a
  obtain ⟨H,hH⟩ := signal_curve he ht a
  obtain ⟨K,hK,hl⟩ := finite_scale hf hp
  obtain ⟨B,hB,hb⟩ := finite_weights hf hp
  obtain ⟨ε,hε⟩ := exists_gt (amplitude ((-(1/3):ℝ) • (D a-E a))*B)
  have hu := Readout.synchronous hG hH hB hb hε
  have hc : 0 < K := lt_of_lt_of_le one_pos hK
  have hv := ((time_right a).const_mul (ε/2)).eventually
    (gt_mem_nhds (show ε/2 * 0 < 1/K by rw [mul_zero]; positivity))
  filter_upwards [hG.2.2,hH.2.2,hu,hv] with b hg hh hx hy
  have hj := shared_one (hx (1/K) (le_of_lt hy)).shared hg hh (hl one_pos)
  rwa [show pitch β 1 = β by funext z; simp [pitch]] at hj

theorem weak_always (hw : Valid w) (hf : S.Finite) (hp : Positive β S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (T : Set ℝ) :
    Matches .weak β w (fun _ _ => 1) D E S T := by
  intro a _ hn
  obtain ⟨P,hP,Q,hQ,h⟩ := eventually_prod_iff.mp hn
  obtain ⟨b,hb,hb',hc,hi⟩ := ((one_always hf hp hd hs he ht a).and
    (hP.and (hQ.and self_mem_nhdsWithin))).exists
  apply h hb' hc
  change One (pitch β 1) D E S a b b ∧ |b-b| ≤ w a (b-a)
  rw [show pitch β 1 = β by funext z; simp [pitch]]
  exact ⟨hb,by rw [sub_self,abs_zero]; exact hw _ _ (sub_pos.mpr hi)⟩

theorem mixed (hw : Valid w) (hδ : Strict δ) (hk : 0 < κ)
    (hf : S.Finite) (hr : References S)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hi : Irrational (p/q)) (T : Set ℝ) :
    (Vacuum .full (splitPitch p q) w δ S T ↔ Gauge.VacuumCriterion .full w S T) ∧
    (Energy .full (splitPitch p q) w δ κ S T ↔ EnergyCriterion .full w S T) ∧
    (AllTides .full (splitPitch p q) w δ S T ↔ Energy .full (splitPitch p q) w δ κ S T) := by
  have hh := classification (m := .full) hw hδ hk hf (split_positive hp hq S)
    (fun _ => ⟨hr,split_separated hi S⟩) T
  have hz : Readout.effective w 0 = w := by funext a h; simp [Readout.effective]
  have h₀ : Gauge.Fine .full 0 1 T ↔ Dense T := by
    refine ⟨fun h => h.dense,?_⟩
    intro ht ε he
    apply ht.mono
    intro a ha
    refine ⟨ha,Filter.Eventually.frequently ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hu
    exact mul_pos he (pow_pos hu _)
  have hc : Readout.VacuumCriterion .full w 0 S T ↔ Gauge.VacuumCriterion .full w S T := by
    rw [Readout.VacuumCriterion,Gauge.VacuumCriterion,hz,add_zero,h₀]
  exact ⟨hh.1.trans hc,hh.2.1.trans (by rw [cost,hz]),hh.2.2.1⟩

end Gravity.Plane.Grid
end
