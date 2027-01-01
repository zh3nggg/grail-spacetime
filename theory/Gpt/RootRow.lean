import Gpt.RootPulse

/-! Locally finite trains of shrinking windows of bounded multiplicity. -/
noncomputable section
namespace Gravity.Grid
open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {K : ℕ} (g : Grid K) (j : Fin K)

def radius (n : ℕ) := g.right n j - g.left n j + (1/2:ℝ)^n
def wave (n : ℕ) := pulse (g.left n j) (g.radius j n)
def row (x : ℝ) := ∑' n : ℕ, g.wave j n x

lemma radius_pos (n : ℕ) : 0 < g.radius j n :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (g.order n j)) (by positivity)

lemma radius_le (n : ℕ) : g.radius j n ≤ 2 := by
  have hh : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold radius
  linarith [g.upper n j,g.lower n j]

lemma radius_sum : Summable (g.radius j) :=
  (g.small j).add (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma wave_smooth (n : ℕ) : ContDiff ℝ ∞ (g.wave j n) := pulse_smooth _ _

lemma wave_pos {x : ℝ} {n : ℕ} (h : g.wave j n x ≠ 0) :
    (n:ℝ)-4 < x ∧ x < (n:ℝ)+5 := by
  obtain ⟨hl,hu⟩ := pulse_where (g.radius_pos j n) h
  constructor <;> linarith [g.radius_le j n,g.lower n j,g.order n j,g.upper n j]

/-- At most thirteen translates are needed on an entire unit interval
and a small open neighbourhood of it. -/
def cells (a : ℝ) := Finset.Icc (⌊a+6⌋₊ - 12) ⌊a+6⌋₊

lemma cells_size (a : ℝ) : (cells a).card ≤ 13 := by
  rw [cells,Nat.card_Icc]
  omega

lemma finite_row {a x : ℝ} (hx : x ∈ Ioo (a-1) (a+2)) :
    g.row j x = ∑ n ∈ cells a, g.wave j n x := by
  apply tsum_eq_sum
  intro n hn
  by_contra h
  obtain ⟨hl,hu⟩ := g.wave_pos j h
  have h₀ : 0 ≤ a+6 := by linarith [hx.2, Nat.cast_nonneg (α:=ℝ) n]
  apply hn
  refine Finset.mem_Icc.mpr ⟨?_,Nat.le_floor (by linarith [hx.2])⟩
  have hh : (⌊a+6⌋₊:ℝ) ≤ (n:ℝ)+12 := by linarith [hx.1,Nat.floor_le h₀]
  have hnat : ⌊a+6⌋₊ ≤ n+12 := by exact_mod_cast hh
  omega

lemma local_row {a x : ℝ} (hx : x ∈ Icc a (a+1)) :
    g.row j =ᶠ[𝓝 x] fun y => ∑ n ∈ cells a, g.wave j n y := by
  have h : x ∈ Ioo (a-1) (a+2) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact Eventually.mono (isOpen_Ioo.mem_nhds h) (fun _ hy => g.finite_row j hy)

lemma row_smooth : ContDiff ℝ ∞ (g.row j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h := g.local_row j (a:=x) (x:=x) ⟨le_rfl,by linarith⟩
  exact (ContDiff.sum (s:=cells x) (fun n _ => g.wave_smooth j n)).contDiffAt.congr_of_eventuallyEq h

lemma row_range (x : ℝ) : 0 ≤ g.row j x ∧ g.row j x ≤ 13 := by
  rw [g.finite_row j (a:=x) (x:=x) ⟨by linarith,by linarith⟩]
  refine ⟨Finset.sum_nonneg fun _ _ => pulse_nonneg _ _ _,?_⟩
  calc
    _ ≤ ∑ _n ∈ cells x, (1:ℝ) := Finset.sum_le_sum fun _ _ => pulse_le _ _ _
    _ ≤ 13 := by simpa using (show ((cells x).card:ℝ) ≤ 13 by exact_mod_cast cells_size x)

lemma row_zero {x : ℝ} (hx : x ≤ -4) : g.row j x = 0 := by
  have hh (n : ℕ) : g.wave j n x = 0 := by
    by_contra h
    linarith [(g.wave_pos j h).1,Nat.cast_nonneg (α:=ℝ) n]
  simp [row,hh]

lemma row_covers {n : ℕ} {x : ℝ} (hx : x ∈ Icc (g.left n j) (g.right n j)) :
    1 ≤ g.row j x := by
  have hh : g.wave j n x=1 := pulse_one (g.radius_pos j n)
    ⟨hx.1,by unfold radius; linarith [hx.2, show 0 < (1/2:ℝ)^n by positivity]⟩
  have hn : n ∈ cells x := by
    obtain ⟨hl,hu⟩ := g.wave_pos j (show g.wave j n x ≠ 0 by rw [hh]; norm_num)
    have h₀ : 0 ≤ x+6 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hn' : ⌊x+6⌋₊ ≤ n+12 := by
      exact_mod_cast (show (⌊x+6⌋₊:ℝ) ≤ (n:ℝ)+12 by linarith [Nat.floor_le h₀])
    exact Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor (by linarith)⟩
  rw [g.finite_row j (a:=x) (x:=x) ⟨by linarith,by linarith⟩,← hh]
  exact Finset.single_le_sum (f:=fun i => g.wave j i x) (fun i _ => pulse_nonneg _ _ _) hn

#print axioms row_smooth
end Gravity.Grid
