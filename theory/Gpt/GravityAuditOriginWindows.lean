import Gpt.GravityAuditOriginClock

/-!
Separated observation windows on a single, predetermined diagonal schedule.
A smooth integrable pulse has plateaux on all late windows of each
specified origin, and hits zero arbitrarily late at every other origin.
-/
noncomputable section
namespace Gravity.Origin
open MeasureTheory Set Filter Function
open scoped ContDiff Topology

variable {K : ℕ → Set ℝ} {q : ℕ → ℝ → ℝ}

def plus (K : ℕ → Set ℝ) (q : ℕ → ℝ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ i ∈ Iic n, K i ∩ {x | clock q n x = i}

def minus (q : ℕ → ℝ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ i ∈ Iic n, clock q n ⁻¹' Icc ((i:ℝ)+1/4) (i+3/4)

theorem plus_closed (hc : ∀ i, IsClosed (K i)) (h : Gauge K q) (n : ℕ) :
    IsClosed (plus K q n) :=
  (finite_Iic n).isClosed_biUnion (fun i _ =>
    (hc i).inter (isClosed_eq (h.clock_cont _) continuous_const))

theorem plus_null (hz : ∀ i, volume (K i) = 0) (q : ℕ → ℝ → ℝ) (n : ℕ) :
    volume (plus K q n) = 0 :=
  (measure_biUnion_null_iff (finite_Iic n).countable).mpr
    fun i _ => measure_mono_null inter_subset_left (hz i)

theorem minus_closed (h : Gauge K q) (n : ℕ) : IsClosed (minus q n) :=
  (finite_Iic n).isClosed_biUnion (fun _ _ => isClosed_Icc.preimage (h.clock_cont _))

theorem plus_minus {x : ℝ} {n : ℕ} (hp : x ∈ plus K q n) (hm : x ∈ minus q n) : False := by
  obtain ⟨i,_,_,(he : clock q n x = i)⟩ := mem_iUnion₂.mp hp
  obtain ⟨j,_,(ht : clock q n x ∈ Icc ((j:ℝ)+1/4) (j+3/4))⟩ := mem_iUnion₂.mp hm
  rcases le_or_gt i j with hij | hij
  · linarith [ht.1,(show (i:ℝ) ≤ j by exact_mod_cast hij)]
  · have hh : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith [ht.2]

def center (n : ℕ) := (n:ℝ)^2 + n + 2

def schedule (u v : ℝ) : Prop := ∃ n : ℕ, u = center n ∧ v = center n

theorem center_large (i : ℕ) : (i:ℝ) ≤ center i := by
  unfold center
  nlinarith [sq_nonneg (i:ℝ)]

theorem centers_separated {i j : ℕ} (h : i < j) : center i + i < center j - j := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  unfold center
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem center_strict : StrictMono center := by
  intro i j h
  linarith [centers_separated h,Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]

theorem schedule_cofinal : Cofinal schedule := by
  intro r
  obtain ⟨i,hi⟩ := exists_nat_ge r
  exact ⟨_,_,⟨i,rfl,rfl⟩,hi.trans (center_large i),hi.trans (center_large i)⟩

def window (E : ℕ → Set ℝ) (n : ℕ) : Set ℝ :=
  (fun t => center n - t) ⁻¹' (E n ∩ Icc (-(n:ℝ)) n)

variable {E F : ℕ → Set ℝ}

theorem window_closed (hc : ∀ i, IsClosed (E i)) (n : ℕ) : IsClosed (window E n) :=
  ((hc n).inter isClosed_Icc).preimage (continuous_const.sub continuous_id')

theorem window_null (hz : ∀ i, volume (E i) = 0) (n : ℕ) : volume (window E n) = 0 := by
  rw [window,reflected_volume]
  exact measure_mono_null inter_subset_left (hz n)

theorem window_bound {x : ℝ} {n : ℕ} (h : x ∈ window E n) :
    center n - n ≤ x ∧ x ≤ center n + n := by
  have h₁ : -(n:ℝ) ≤ center n - x := h.2.1
  have h₂ : center n - x ≤ n := h.2.2
  constructor <;> linarith

theorem window_start {x : ℝ} (h : x ∈ ⋃ n, window E n) : 2 ≤ x := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  have h₁ := (window_bound hn).1
  unfold center at h₁
  nlinarith [sq_nonneg (n:ℝ)]

theorem windows_closed (hc : ∀ i, IsClosed (E i)) : IsClosed (⋃ n, window E n) := by
  have hf : LocallyFinite (window E) := by
    intro x
    obtain ⟨j,hj⟩ := exists_nat_gt x
    refine ⟨Iio (j:ℝ),Iio_mem_nhds hj,(finite_Iio j).subset ?_⟩
    rintro i ⟨y,hy,hy'⟩
    have hh := (window_bound hy).1
    unfold center at hh
    exact Nat.cast_lt.mp (lt_of_le_of_lt (by nlinarith [sq_nonneg ((i:ℝ)-1)] : (i:ℝ) ≤ y) hy')
  exact hf.isClosed_iUnion (window_closed hc)

theorem windows_disjoint {x : ℝ} (hp : x ∈ ⋃ i, window (plus K q) i)
    (hm : x ∈ ⋃ i, window (minus q) i) : False := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hm
  rcases lt_trichotomy i j with h | rfl | h
  · exact (not_le.mpr (centers_separated h)) ((window_bound hj).1.trans (window_bound hi).2)
  · exact plus_minus hi.1 hj.1
  · exact (not_le.mpr (centers_separated h)) ((window_bound hi).1.trans (window_bound hj).2)

theorem into_window (x : ℝ) : ∀ᶠ n : ℕ in atTop,
    ∀ E : ℕ → Set ℝ, x ∈ E n → center n - x ∈ ⋃ i, window E i := by
  obtain ⟨i,hi⟩ := exists_nat_ge |x|
  filter_upwards [eventually_ge_atTop i] with n hn
  intro E hx
  refine mem_iUnion.mpr ⟨n,?_⟩
  rw [window,mem_preimage,sub_sub_cancel]
  exact ⟨hx,abs_le.mp (hi.trans (by exact_mod_cast hn))⟩

theorem selective_plateau {S : Set ℝ} (hS : NullFsigma S) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Integrable (fun t => f t ^ 2) ∧
      (∫ t, f t ^ 2) < ε ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
      (∀ t ≤ 0, f t = 0) ∧ f 1 = 1 ∧ ∀ x : ℝ,
      (x ∈ S → ∀ᶠ n in atTop, f (center n - x) = 1) ∧
      (x ∉ S → ∃ᶠ n in atTop, f (center n - x) = 0) := by
  obtain ⟨K,hc,hz,rfl⟩ := hS
  obtain ⟨q,h⟩ := gauge_exists hc
  let A := insert (1:ℝ) (⋃ n, window (plus K q) n)
  let B := ⋃ n, window (minus q) n
  have ha : IsClosed A := (windows_closed (plus_closed hc h)).insert _
  have hb : IsClosed B := windows_closed (minus_closed h)
  have ma : volume A = 0 := by
    change volume ({(1:ℝ)} ∪ (⋃ n, window (plus K q) n)) = 0
    exact measure_union_null (measure_singleton _) (measure_iUnion_null (window_null (plus_null hz q)))
  have hab : A ⊆ Bᶜ := by
    rintro x (rfl | hx) hm
    · have h₁ : (2:ℝ) ≤ 1 := window_start hm
      norm_num at h₁
    · exact windows_disjoint hx hm
  obtain ⟨U,hu,ho,hm⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal ε)
    (show volume A < ENNReal.ofReal ε by rw [ma]; exact ENNReal.ofReal_pos.mpr hε)
  let V := (U ∩ Ioi 0) ∩ Bᶜ
  have vo : IsOpen V := (ho.inter isOpen_Ioi).inter hb.isOpen_compl
  have vh : volume V < ENNReal.ofReal ε :=
    (measure_mono (show V ⊆ U from fun _ hx => hx.1.1)).trans_lt hm
  have vf : volume V ≠ ⊤ := (vh.trans ENNReal.ofReal_lt_top).ne
  have va : A ⊆ V := by
    intro x hx
    refine ⟨⟨hu hx,?_⟩,hab hx⟩
    rcases hx with rfl | hx
    · exact (zero_lt_one : (0:ℝ) < 1)
    · exact (by linarith [window_start hx] : (0:ℝ) < x)
  obtain ⟨f,fd,fr,fs,fo⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) vo ha va
  have gr : ∀ t, f t ∈ Icc (0:ℝ) 1 := fun t => fr (mem_range_self t)
  have fz (t : ℝ) (ht : t ∉ V) : f t = 0 := notMem_support.mp (fs.symm ▸ ht)
  let F := V.indicator (fun _ => (1:ℝ))
  have hi : Integrable F := (integrableOn_const vf).integrable_indicator vo.measurableSet
  have he (t : ℝ) : ‖f t ^ 2‖ ≤ F t := by
    unfold F
    by_cases ht : t ∈ V
    · rw [indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [(gr t).1,(gr t).2]
    · simp [ht,fz t ht]
  have fi : Integrable (fun t => f t ^ 2) :=
    hi.mono' (fd.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall he)
  have ft : (∫ t, f t ^ 2) < ε := by
    apply lt_of_le_of_lt (integral_mono fi hi (fun t => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f t))] using he t))
    change (∫ x, V.indicator (1 : ℝ → ℝ) x) < ε
    rw [integral_indicator_one vo.measurableSet]
    change (volume V).toReal < ε
    simpa [ENNReal.toReal_ofReal hε.le] using
      (ENNReal.toReal_lt_toReal vf ENNReal.ofReal_ne_top).mpr vh
  refine ⟨f,fd,fi,ft,gr,fun t ht => fz t (fun hx => (not_lt.mpr ht) hx.1.2),
    (fo 1).mp (mem_insert _ _),?_⟩
  intro x
  constructor
  · intro hx
    filter_upwards [h.hit hx,into_window x] with n hn hw
    obtain ⟨i,hi,hm,he⟩ := hn
    exact (fo _).mp (Or.inr (hw (plus K q) (mem_iUnion₂.mpr ⟨i,hi,hm,he⟩)))
  · intro hx
    exact ((h.miss hx).and_eventually (into_window x)).mono fun n ⟨hn,hw⟩ => by
      obtain ⟨i,hi,hm⟩ := hn
      have hh : center n - x ∈ B := hw (minus q) (mem_iUnion₂.mpr ⟨i,hi,hm⟩)
      exact fz _ (fun hx => hx.2 hh)

end Gravity.Origin
