import Gpt.GravityAuditOriginBlendGate

/-!
Shared finite prefixes synchronize countably many selectors on a prescribed
Fσ subset. Only topological assumptions enter. The finite integral bound is
imposed later by a separate selector for the common null cover.
-/
noncomputable section
namespace Gravity.Origin

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

variable {K : ℕ → Set ℝ} {q : ℕ → ℝ → ℝ}

/-- The smooth separator retains the entire prescribed collection of marked windows. -/
theorem gate_of_gauge (hc : ∀ i, IsClosed (K i)) (h : Gauge K q) :
    ∃ f : ℝ → ℝ, Gate (⋃ i, K i) f ∧
      ∀ t ∈ ⋃ n, window (plus K q) n, f t = 1 := by
  let A := insert (1:ℝ) (⋃ n, window (plus K q) n)
  let B := ⋃ n, window (minus q) n
  have ha : IsClosed A := (windows_closed (plus_closed hc h)).insert _
  have hb : IsClosed B := windows_closed (minus_closed h)
  have hab : A ⊆ Bᶜ := by
    rintro x (rfl | hx) hm
    · have h₁ : (2:ℝ) ≤ 1 := window_start hm
      norm_num at h₁
    · exact windows_disjoint hx hm
  obtain ⟨f,fd,fr,fs,fo⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hb.isOpen_compl ha hab
  have hp : ∀ t ∈ ⋃ n, window (plus K q) n, f t = 1 :=
    fun t ht => (fo t).mp (Or.inr ht)
  refine ⟨f,⟨fd, fun t => fr (mem_range_self t), (fo 1).mp (mem_insert _ _), ?_, ?_⟩,hp⟩
  · intro x hx
    filter_upwards [h.hit hx, into_window x] with n hn hw
    obtain ⟨i,hi,hm,he⟩ := hn
    exact hp _ (hw (plus K q) (mem_iUnion₂.mpr ⟨i,hi,hm,he⟩))
  · intro x hx
    exact ((h.miss hx).and_eventually (into_window x)).mono fun n ⟨hn,hw⟩ => by
      obtain ⟨i,hi,hm⟩ := hn
      have hh : center n - x ∈ B := hw (minus q) (mem_iUnion₂.mpr ⟨i,hi,hm⟩)
      exact notMem_support.mp (by rw [fs]; exact notMem_compl_iff.mpr hh)

/-- At stage j prepend entries 0 through j−1 to an arbitrary list. -/
def prepend {α : Type*} (p r : ℕ → α) (j i : ℕ) : α :=
  if i < j then p i else r (i-j)

variable {L : ℕ → Set ℝ} {r : ℕ → ℝ → ℝ}

theorem Gauge.prepend_gauge (h : Gauge K q) (g : Gauge L r) (j : ℕ) :
    Gauge (prepend K L j) (prepend q r j) := by
  constructor
  · intro i
    unfold prepend
    split
    · exact h.cont _
    · exact g.cont _
  · intro i x
    unfold prepend
    split
    · exact h.nonneg _ _
    · exact g.nonneg _ _
  · intro i x
    unfold prepend
    split
    · exact h.bound _ _
    · exact g.bound _ _
  · intro i x
    unfold prepend
    split
    · exact h.zero _ _
    · exact g.zero _ _

theorem prepend_cover (h : (⋃ i, K i) ⊆ ⋃ i, L i) (j : ℕ) :
    (⋃ i, prepend K L j i) = ⋃ i, L i := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hij : i < j
    · exact h (mem_iUnion.mpr ⟨i,by simpa [prepend, hij] using hi⟩)
    · exact mem_iUnion.mpr ⟨i-j,by simpa [prepend, hij] using hi⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨i+j,?_⟩
    simpa [prepend, Nat.not_lt_of_ge (Nat.le_add_left j i)] using hi

/-- Uniform in every continuation beyond a fixed witnessing index. -/
theorem Gauge.prefix_hit (h : Gauge K q) {x : ℝ} {i : ℕ} (hx : x ∈ K i) :
    ∀ᶠ n in atTop, ∀ {L : ℕ → Set ℝ} {r : ℕ → ℝ → ℝ}, Gauge L r →
      ∀ j > i, x ∈ plus (prepend K L j) (prepend q r j) n := by
  filter_upwards [eventually_ge_atTop i, h.escape_finite i x] with n hn he
  intro L r g j hj
  have hb : clock (prepend q r j) n x ≤ i := by
    simpa [tick,prepend,hj,(h.zero i x).mpr hx] using
      (clock_le (q := prepend q r j) x hn)
  obtain ⟨l,hl,heq⟩ := attained (prepend q r j) n x
  rw [heq] at hb
  have hli : l ≤ i :=
    Nat.cast_le.mp (((h.prepend_gauge g j).tick_lower n l x).trans hb)
  have hlj := hli.trans_lt hj
  have hb' : tick q n l x ≤ i := by simpa [tick,prepend,hlj] using hb
  have hm : x ∈ K l := by_contra fun h' => (not_lt.mpr hb') (he l hli h')
  refine mem_iUnion₂.mpr ⟨l,hl,?_,?_⟩
  · simpa [prepend, hlj] using hm
  · simpa [tick,prepend,hlj,(h.zero l x).mpr hm] using heq

/-- Simultaneous eventual hits for all selectors at each origin in A. -/
theorem synchronized_gates {A : Set ℝ} {E : ℕ → Set ℝ}
    (hA : ∃ K : ℕ → Set ℝ, (∀ i, IsClosed (K i)) ∧ A = ⋃ i, K i)
    (hE : ∀ j, ∃ L : ℕ → Set ℝ, (∀ i, IsClosed (L i)) ∧ E j = ⋃ i, L i)
    (hs : ∀ j, A ⊆ E j) :
    ∃ f : ℕ → ℝ → ℝ, (∀ j, Gate (E j) (f j)) ∧
      ∀ x ∈ A, ∀ᶠ n in atTop, ∀ j, f j (center n - x) = 1 := by
  obtain ⟨K,hK,rfl⟩ := hA
  choose L hL e using hE
  obtain ⟨q,hq⟩ := gauge_exists hK
  choose r hr using fun j => gauge_exists (hL j)
  have hc : ∀ j i, IsClosed (prepend K (L j) j i) := by
    intro j i
    unfold prepend
    split
    · exact hK _
    · exact hL _ _
  choose f hg hw using fun j =>
    gate_of_gauge (hc j) (hq.prepend_gauge (hr j) j)
  have g : ∀ j, Gate (E j) (f j) := by
    intro j
    rw [e j, ← prepend_cover (K := K) (by rw [← e j]; exact hs j) j]
    exact hg j
  refine ⟨f,g,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hf : ∀ᶠ n in atTop, ∀ j ∈ Iic i, f j (center n - x) = 1 :=
    (eventually_all_finite (finite_Iic i)).mpr fun j _ => (g j).hit x (hs j hx)
  filter_upwards [hf,hq.prefix_hit hi,into_window x] with n hn hp hw'
  intro j
  rcases le_or_gt j i with hj | hj
  · exact hn j hj
  · exact hw j _ (hw' _ (hp (hr j) j hj))

end Gravity.Origin
