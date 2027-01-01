import Gpt.RootMarkTriple

/-!
Arbitrarily long minimal obstructions. All data are rational.
There are N+1 marks, indexed 0 through N with N even.
The two outer gaps are twice as long as all inner gaps.
-/
noncomputable section
namespace Gravity.Windows.Widths.Chain
open Set Triple
variable {N i j : ℕ}

def X (N i : ℕ) : ℝ := i + (if i=0 then 0 else 1) + (if i=N then 1 else 0)
def delta (N i : ℕ) : ℝ := if i=0 ∨ i=N then 0 else 1+(i%2:ℕ)
def Y (N i : ℕ) := X N i + delta N i / 10

def radius (N : ℕ) : ℝ := N+3
def scale (N : ℕ) := 1/(radius N)^2

theorem radius_pos (N : ℕ) : 0 < radius N := by unfold radius;positivity
theorem scale_pos (N : ℕ) : 0 < scale N := by unfold scale;have := radius_pos N;positivity

theorem span (N : ℕ) : 3*observation.L ≤ 2*radius N := by
  change 3*1 ≤ 2*((N:ℝ)+3)
  linarith [(Nat.cast_nonneg (α:=ℝ) N)]

theorem slight (N : ℕ) : (1+observation.e)*scale N*(radius N)^2 < 2 := by
  rw [mul_assoc,scale,div_mul_cancel₀ _ (pow_ne_zero _ (radius_pos N).ne')]
  norm_num [observation]

theorem inside (h : i ≤ N) : X N i ∈ Ioo (-(radius N)) (radius N) := by
  have hi : (i:ℝ) ≤ N := by exact_mod_cast h
  have hp := Nat.cast_nonneg (α:=ℝ) i
  unfold X radius
  rw [mem_Ioo]
  split_ifs <;> constructor <;> linarith

theorem start (h : 2 ≤ N) :
    X N 1-X N 0 = 2 ∧ Y N 1-Y N 0 = (1+observation.e)*2 := by
  norm_num [Y,X,delta,observation,show 0 ≠ N by omega,show 1 ≠ N by omega]

theorem finish (h : 2 ≤ N) (he : N%2 = 0) :
    X N N-X N (N-1) = 2 ∧ Y N N-Y N (N-1) = (1-observation.e)*2 := by
  have hk : ((N-1:ℕ):ℝ) = N-1 := Nat.cast_sub (by omega : 1 ≤ N) |>.trans (by norm_num)
  norm_num [Y,X,delta,observation,show N ≠ 0 by omega,show N-1 ≠ 0 by omega,
    show N-1 ≠ N by omega, show (N-1)%2=1 by omega,hk]
  constructor <;> ring

theorem step (h : 0 < i) (hj : i+1<N) :
    X N (i+1)-X N i = 1 ∧
    (Y N (i+1)-Y N i = 1-observation.e ∨ Y N (i+1)-Y N i = 1+observation.e) := by
  have hp : (i%2=0 ∧ (i+1)%2=1) ∨ (i%2=1 ∧ (i+1)%2=0) := by omega
  rcases hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp only [Y,X,delta,show i ≠ 0 by omega,show i ≠ N by omega,
      show i+1 ≠ N by omega,Nat.succ_ne_zero,
      or_self,ite_false,Nat.cast_add,Nat.cast_one,observation,h₁,h₂,Nat.cast_zero] <;>
    constructor
  · ring
  · right;ring
  · ring
  · left;ring

theorem spacing (h : i < j) (hj : j ≤ N) : 1 ≤ X N j-X N i := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  simp only [X,show i ≠ N by omega,show j ≠ 0 by omega,ite_false]
  split_ifs <;> linarith

theorem remote (h : i+2 ≤ j) (hj : j ≤ N) :
    (1-observation.e)*(X N j-X N i) < Y N j-Y N i ∧
    Y N j-Y N i < (1+observation.e)*(X N j-X N i) := by
  have hi : (i:ℝ)+2 ≤ j := by exact_mod_cast h
  have bound (a : ℕ) : ((a%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show a%2 ≤ 1 by omega)
  have nonneg (a : ℕ) : 0 ≤ ((a%2:ℕ):ℝ) := Nat.cast_nonneg _
  simp only [Y,X,delta,observation,show i ≠ N by omega,show j ≠ 0 by omega,ite_false,
    false_or,or_false]
  split_ifs <;> constructor <;> linarith [bound i,bound j,nonneg i,nonneg j]

#print axioms start
#print axioms finish
#print axioms step
#print axioms remote
end Gravity.Windows.Widths.Chain
