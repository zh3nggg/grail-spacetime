import Gpt.GravityAuditOrigins
import Gpt.GravityPlateau
import Mathlib.Topology.Order.Lattice

/-!
A continuous finite minimum counts progress towards a countable union
of closed sets. On the union it eventually takes integral values at
witnesses. Outside the union it visits a middle half of a unit
interval arbitrarily late. No uniformity in the input is assumed.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter Function
open scoped ContDiff

def NullFsigma (S : Set ℝ) : Prop :=
  ∃ K : ℕ → Set ℝ, (∀ i, IsClosed (K i)) ∧ (∀ i, volume (K i) = 0) ∧ S = ⋃ i, K i

namespace Origin

structure Gauge (K : ℕ → Set ℝ) (q : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ i, Continuous (q i)
  nonneg : ∀ i x, 0 ≤ q i x
  bound : ∀ i x, q i x ≤ 1/4
  zero : ∀ i x, q i x = 0 ↔ x ∈ K i

variable {K : ℕ → Set ℝ} {q : ℕ → ℝ → ℝ}

theorem gauge_exists (hc : ∀ i, IsClosed (K i)) : ∃ q, Gauge K q := by
  choose f hf hr hs _ using fun i =>
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (hc i).isOpen_compl
      (show IsClosed (∅ : Set ℝ) from isClosed_empty) (empty_subset _)
  refine ⟨fun i x => f i x / 4, fun i => (hf i).continuous.div_const _, ?_, ?_, ?_⟩
  · intro i x
    exact div_nonneg (hr i (mem_range_self x)).1 (by norm_num)
  · intro i x
    exact div_le_div_of_nonneg_right (hr i (mem_range_self x)).2 (by norm_num)
  · intro i x
    rw [div_eq_zero_iff, or_iff_left (by norm_num), ← notMem_support, hs i]
    simp

def tick (q : ℕ → ℝ → ℝ) (n i : ℕ) (x : ℝ) := (i:ℝ) + n * q i x

def marks (n : ℕ) := Finset.range (n+1)

theorem mem_marks {i n : ℕ} : i ∈ marks n ↔ i ≤ n := by
  simp [marks]

theorem marks_nonempty (n : ℕ) : (marks n).Nonempty := ⟨0,mem_marks.mpr (Nat.zero_le n)⟩

def clock (q : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  (marks n).inf' (marks_nonempty n) (fun i => tick q n i x)

theorem clock_le {i n : ℕ} (x : ℝ) (h : i ≤ n) : clock q n x ≤ tick q n i x :=
  Finset.inf'_le _ (mem_marks.mpr h)

theorem attained (q : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    ∃ i ≤ n, clock q n x = tick q n i x := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (marks_nonempty n) (fun i => tick q n i x)
  exact ⟨i,mem_marks.mp hi,he⟩

theorem Gauge.clock_cont (h : Gauge K q) (n : ℕ) : Continuous (clock q n) :=
  Continuous.finset_inf'_apply (f := tick q n) (marks_nonempty n)
    (fun i _ => continuous_const.add (continuous_const.mul (h.cont i)))

theorem Gauge.tick_lower (h : Gauge K q) (n i : ℕ) (x : ℝ) : (i:ℝ) ≤ tick q n i x :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.nonneg i x))

theorem Gauge.upper (h : Gauge K q) (n : ℕ) (x : ℝ) : clock q n x ≤ n/4 := by
  refine (clock_le x (Nat.zero_le n)).trans ?_
  unfold tick
  rw [Nat.cast_zero, zero_add]
  nlinarith [h.bound 0 x, Nat.cast_nonneg (α := ℝ) n]

theorem Gauge.step (h : Gauge K q) (n : ℕ) (x : ℝ) :
    clock q (n+1) x ≤ clock q n x + 1/4 := by
  obtain ⟨i,hi,he⟩ := attained q n x
  refine (clock_le x (hi.trans (Nat.le_succ n))).trans ?_
  rw [he]
  unfold tick
  rw [Nat.cast_succ]
  linarith [h.bound i x]

theorem Gauge.escape_finite (h : Gauge K q) (m : ℕ) (x : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ Iic m, x ∉ K i → (m:ℝ) < tick q n i x := by
  refine (eventually_all_finite (finite_Iic m)).mpr fun i _ => ?_
  by_cases hx : x ∈ K i
  · exact Eventually.of_forall fun _ h' => (h' hx).elim
  have hp := lt_of_le_of_ne (h.nonneg i x) (Ne.symm (mt (h.zero i x).mp hx))
  obtain ⟨j,hj⟩ := exists_nat_gt ((m:ℝ) / q i x)
  filter_upwards [eventually_ge_atTop j] with n hn
  intro _
  have hh : (m:ℝ) < (n:ℝ)*q i x :=
    (div_lt_iff₀ hp).mp (hj.trans_le (by exact_mod_cast hn))
  unfold tick
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem Gauge.hit (h : Gauge K q) {x : ℝ} (hx : x ∈ ⋃ i, K i) :
    ∀ᶠ n in atTop, ∃ i ≤ n, x ∈ K i ∧ clock q n x = i := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp hx
  filter_upwards [eventually_ge_atTop m, h.escape_finite m x] with n hn ha
  have hb : clock q n x ≤ m := by
    simpa [tick,(h.zero m x).mpr hm] using (clock_le (q := q) x hn)
  obtain ⟨i,hi,he⟩ := attained q n x
  rw [he] at hb
  have hle : i ≤ m := Nat.cast_le.mp ((h.tick_lower n i x).trans hb)
  have hy : x ∈ K i := by_contra fun hy => (not_lt.mpr hb) (ha i hle hy)
  exact ⟨i,hi,hy,by simpa [tick,(h.zero i x).mpr hy] using he⟩

theorem Gauge.escape (h : Gauge K q) {x : ℝ} (hx : x ∉ ⋃ i, K i) :
    Tendsto (fun n => clock q n x) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨m,hm⟩ := exists_nat_ge r
  filter_upwards [h.escape_finite m x] with n ha
  obtain ⟨i,_,he⟩ := attained q n x
  rw [he]
  refine hm.trans (le_of_not_gt fun hb => ?_)
  have hle : i ≤ m := Nat.cast_le.mp ((h.tick_lower n i x).trans hb.le)
  exact (not_lt.mpr hb.le) (ha i hle (fun hi => hx (mem_iUnion.mpr ⟨i,hi⟩)))

theorem Gauge.miss (h : Gauge K q) {x : ℝ} (hx : x ∉ ⋃ i, K i) :
    ∃ᶠ n : ℕ in atTop, ∃ i : ℕ, i ≤ n ∧ clock q n x ∈ Icc ((i:ℝ)+1/4) (i+3/4) := by
  classical
  refine frequently_atTop.2 fun i => ?_
  have hex : ∃ n, (i:ℝ)+1/4 ≤ clock q n x :=
    ((h.escape hx).eventually (eventually_ge_atTop _)).exists
  let n := Nat.find hex
  have hlo : (i:ℝ)+1/4 ≤ clock q n x := Nat.find_spec hex
  have hin : i < n := Nat.cast_lt.mp (by
    linarith [h.upper n x,Nat.cast_nonneg (α := ℝ) i] : (i:ℝ) < n)
  have hprev : ¬ (i:ℝ)+1/4 ≤ clock q (n-1) x :=
    Nat.find_min hex (show n-1 < n from by omega)
  have hstep := h.step (n-1) x
  rw [Nat.sub_add_cancel (by omega)] at hstep
  exact ⟨n,hin.le,i,hin.le,hlo,by linarith⟩

end Origin
end Gravity
