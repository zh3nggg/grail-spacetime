import Gpt.GravityAuditOriginBlendGate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
One countable family of smooth gates supplies two controls. The weighted
loss can be made small by fixing a finite prefix. The product vanishes
when any active gate is zero. Both are finite expressions locally.
-/
noncomputable section
namespace Gravity.Origin.Blend
open Set Filter
open scoped ContDiff Topology

variable {E : ℕ → Set ℝ} {f : ℕ → ℝ → ℝ} {t : ℝ} {j n k : ℕ}

def weight (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

theorem weight_step (j : ℕ) : weight (j+1) + weight (j+1) = weight j := by
  unfold weight
  rw [pow_succ]
  ring

def error (f : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) :=
  Real.smoothTransition (t-j) * (1-f j t)

theorem error_smooth (g : ∀ j, Gate (E j) (f j)) (j : ℕ) :
    ContDiff ℝ ∞ (error f j) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub (g j).smooth)

theorem error_bounds (g : ∀ j, Gate (E j) (f j)) (j : ℕ) (t : ℝ) :
    error f j t ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr ((g j).bounds t).2),
    (mul_le_of_le_one_left (sub_nonneg.mpr ((g j).bounds t).2)
      (Real.smoothTransition.le_one _)).trans (sub_le_self _ ((g j).bounds t).1)⟩

theorem inactive (f : ℕ → ℝ → ℝ) (h : t ≤ j) : error f j t = 0 := by
  rw [error, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), zero_mul]

theorem hit (h : f j t = 1) : error f j t = 0 := by simp [error, h]

theorem miss (h : f j t = 0) (ht : (j:ℝ)+1 ≤ t) : error f j t = 1 := by
  rw [error, Real.smoothTransition.one_of_one_le (by linarith), h, sub_zero, one_mul]

def loss (f : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range n, weight (j+1) * error f j t

def keep (f : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  ∏ j ∈ Finset.range n, (1 - error f j t)

def F (f : ℕ → ℝ → ℝ) (t : ℝ) := 1 - loss f ⌈t⌉₊ t

def Q (f : ℕ → ℝ → ℝ) (t : ℝ) := keep f ⌈t⌉₊ t


theorem stable (f : ℕ → ℝ → ℝ) (h : t ≤ n) :
    F f t = 1 - loss f n t ∧ Q f t = keep f n t := by
  have hn := Finset.range_mono (Nat.ceil_le.mpr h)
  have he : ∀ j ∈ Finset.range n, j ∉ Finset.range ⌈t⌉₊ → error f j t = 0 := by
    intro i _ hi
    exact inactive f ((Nat.le_ceil t).trans
      (Nat.cast_le.mpr (not_lt.mp (mt Finset.mem_range.mpr hi))))
  constructor
  · unfold F loss
    congr 1
    apply Finset.sum_subset hn
    intro i hi h'
    rw [he i hi h', mul_zero]
  · unfold Q keep
    apply Finset.prod_subset hn
    intro i hi h'
    rw [he i hi h', sub_zero]

theorem F_smooth (g : ∀ j, Gate (E j) (f j)) : ContDiff ℝ ∞ (F f) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hl : ContDiff ℝ ∞ (loss f n) :=
    ContDiff.sum (f := fun i s => weight (i+1) * error f i s)
      fun i _ => contDiff_const.mul (error_smooth g i)
  apply (contDiff_const (c := (1:ℝ)) |>.sub hl).contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with s hs using (stable f hs.le).1

theorem Q_smooth (g : ∀ j, Gate (E j) (f j)) : ContDiff ℝ ∞ (Q f) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hl : ContDiff ℝ ∞ (keep f n) :=
    contDiff_prod (f := fun i s => 1 - error f i s)
      fun i _ => contDiff_const.sub (error_smooth g i)
  apply hl.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hn] with s hs using (stable f hs.le).2

theorem loss_zero (h : ∀ j ∈ Finset.range n, f j t = 1) :
    loss f n t = 0 := by
  exact Finset.sum_eq_zero fun j hj => by rw [hit (h j hj), mul_zero]

theorem tail (g : ∀ j, Gate (E j) (f j)) (h : ∀ j ∈ Finset.range k, f j t = 1) (n : ℕ) :
    loss f n t ≤ weight k := by
  rcases le_total n k with hnk | hkn
  · rw [loss_zero fun j hj => h j (Finset.range_mono hnk hj)]
    exact (weight_pos k).le
  have aux : loss f n t + weight n ≤ weight k := by
    induction n, hkn using Nat.le_induction with
    | base => rw [loss_zero h, zero_add]
    | succ n _ ih =>
      unfold loss at ih ⊢
      rw [Finset.sum_range_succ]
      linarith only [ih, weight_step n,
        mul_le_of_le_one_right (weight_pos (n+1)).le (error_bounds g n t).2]
  exact (le_add_of_nonneg_right (weight_pos n).le).trans aux

theorem F_bounds (g : ∀ j, Gate (E j) (f j)) (t : ℝ) :
    F f t ∈ Icc (0:ℝ) 1 := by
  have h : loss f ⌈t⌉₊ t ≤ 1 := by
    simpa [weight] using tail (t := t) (k := 0) g (by simp) ⌈t⌉₊
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (weight_pos _).le (error_bounds g j t).1)⟩

theorem Q_bounds (g : ∀ j, Gate (E j) (f j)) (t : ℝ) :
    Q f t ∈ Icc (0:ℝ) 1 := by
  have h0 : ∀ j ∈ Finset.range ⌈t⌉₊, 0 ≤ 1 - error f j t :=
    fun j _ => sub_nonneg.mpr (error_bounds g j t).2
  exact ⟨Finset.prod_nonneg h0,
    Finset.prod_le_one₀ h0 fun j _ => sub_le_self _ (error_bounds g j t).1⟩

theorem both_full (h : ∀ j, f j t = 1) : F f t = 1 ∧ Q f t = 1 := by
  constructor
  · rw [F, loss_zero (fun j _ => h j), sub_zero]
  · unfold Q keep
    apply Finset.prod_eq_one
    intro j _
    rw [hit (h j), sub_zero]

theorem both_miss (g : ∀ j, Gate (E j) (f j)) (h : f j t = 0) (ht : (j:ℝ)+1 ≤ t) :
    F f t ≤ 1 - weight (j+1) ∧ Q f t = 0 := by
  have hj : j ∈ Finset.range ⌈t⌉₊ := Finset.mem_range.mpr (Nat.lt_ceil.mpr (by linarith))
  constructor
  · apply sub_le_sub_left
    calc
      weight (j+1) = weight (j+1) * error f j t := by rw [miss h ht, mul_one]
      _ ≤ loss f ⌈t⌉₊ t := Finset.single_le_sum (f := fun i => weight (i+1) * error f i t)
        (fun i _ => mul_nonneg (weight_pos _).le (error_bounds g i t).1) hj
  · unfold Q keep
    exact Finset.prod_eq_zero hj (by rw [miss h ht, sub_self])

theorem F_tendsto (g : ∀ j, Gate (E j) (f j)) {s : ℕ → ℝ}
    (h : ∀ j, ∀ᶠ m in atTop, f j (s m) = 1) :
    Tendsto (fun m => F f (s m)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro w hw
    have tw : Tendsto weight atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨k, hk⟩ := (tw.eventually (gt_mem_nhds (sub_pos.mpr hw))).exists
    have hk' : weight k < 1-w := hk
    have he : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k, f j (s m) = 1 :=
      (eventually_all_finset _).mpr fun j _ => h j
    filter_upwards [he] with m hm
    change w < 1 - loss f ⌈s m⌉₊ (s m)
    linarith only [hk', tail g hm ⌈s m⌉₊]
  · intro w hw
    exact Eventually.of_forall fun m => (F_bounds g (s m)).2.trans_lt hw

end Gravity.Origin.Blend
