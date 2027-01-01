import Gpt.RootMarkCriterion

/-!
Local parity restriction for a maximally long chain of forced equalities.
The proof keeps the physical units of the readings and the window length.
-/
noncomputable section
namespace Gravity.Windows.Widths.Parity
open Set
variable {ι : Type*} {W : Widths} {X Y : ι → ℝ} {k : ℕ}

def Rate (W : Widths) (c : ℝ) := c = 1-W.e ∨ c = 1+W.e

def Step (W : Widths) (t z : ℝ) :=
  t = W.L ∧ (z = (1-W.e)*t ∨ z = (1+W.e)*t)

def Hit (W : Widths) (t z c : ℝ) :=
  0 < t ∧ Rate W c ∧
  ((t < W.L ∧ z = c*t + 2*(c-1)*W.L) ∨ (W.L < t ∧ z = c*t))

def Pin (W : Widths) (X Y : ι → ℝ) (i j : ι) (c : ℝ) :=
  Hit W (X j-X i) (Y j-Y i) c ∨ Hit W (X i-X j) (Y i-Y j) c

/-- Local arithmetic at a pinned endpoint. The two forward increments
sum to 2L. An opposite first increment would either violate a long bound
or force the point one step in. -/
private theorem front {c t z u : ℝ} (he : 0 < W.e)
    (hu : u = (1-W.e)*W.L ∨ u = (1+W.e)*W.L)
    (extra : -W.L < t) (pin : Hit W t z c ∨ Hit W (-t) (-z) c)
    (long₁ : W.L ≤ t-W.L →
      (1-W.e)*(t-W.L) ≤ z-u ∧ z-u ≤ (1+W.e)*(t-W.L))
    (long₂ : t < W.L →
      (1-W.e)*(2*W.L-t) ≤ 2*W.L-z ∧ 2*W.L-z ≤ (1+W.e)*(2*W.L-t))
    (free : ¬ (Hit W (t-W.L) (z-u) c ∨ Hit W (W.L-t) (u-z) c)) :
    u = c * W.L := by
  by_contra hn
  have hc : Rate W c := pin.elim (fun h => h.2.1) (fun h => h.2.1)
  have heq : u = (2-c)*W.L := by
    rcases hc with rfl|rfl <;> rcases hu with hu|hu <;>
      first | exact (hn hu).elim | linear_combination hu
  rcases pin with ⟨ht,_,⟨hs,hz⟩|⟨hs,hz⟩⟩|⟨ht,_,⟨_,hz⟩|⟨hs,_⟩⟩
  · obtain ⟨hl,hh⟩ := long₂ hs
    rcases hc with rfl|rfl
    · nlinarith only [hz,hh,mul_pos he ht]
    · nlinarith only [hz,hl,mul_pos he ht]
  · rcases lt_or_ge (t-W.L) W.L with h|h
    · apply free
      refine Or.inl ⟨sub_pos.mpr hs,hc,Or.inl ⟨h,?_⟩⟩
      linear_combination hz - heq
    · obtain ⟨hl,hh⟩ := long₁ h
      rcases hc with rfl|rfl
      · nlinarith only [hz,heq,hl,mul_pos he W.pos]
      · nlinarith only [hz,heq,hh,mul_pos he W.pos]
  · apply free
    refine Or.inr ⟨by linarith only [ht,W.pos],hc,Or.inr ⟨by linarith only [ht],?_⟩⟩
    linear_combination hz + heq
  · linarith only [extra,hs]

private theorem firstRate {i j b l : ι} {c : ℝ} (he : 0 < W.e)
    (pairs : ∀ i j, X i < X j → ∃ u v, W.Contacts (X j-X i) (Y j-Y i) u v)
    (h₁ : Step W (X j-X i) (Y j-Y i))
    (h₂ : X b-X i = 2*W.L)
    (e₂ : Y b-Y i = 2*W.L)
    (extra : -W.L < X l-X i)
    (pin : Pin W X Y i l c)
    (free : ¬ Pin W X Y j l c) :
    Y j-Y i = c*W.L := by
  obtain ⟨hl,hu⟩ := h₁
  rw [hl] at hu
  have x₁ : X l-X i-W.L = X l-X j := by linarith only [hl]
  have z₁ : Y l-Y i-(Y j-Y i) = Y l-Y j := by ring
  apply front (t:=X l-X i) (z:=Y l-Y i) he hu extra
  · simpa only [neg_sub,Pin] using pin
  · rw [x₁,z₁]
    intro h
    obtain ⟨_,_,p⟩ := pairs j l (sub_pos.mp (lt_of_lt_of_le W.pos h))
    exact p.long h
  · have x₂ : 2*W.L-(X l-X i) = X b-X l := by linarith only [h₂]
    have z₂ : 2*W.L-(Y l-Y i) = Y b-Y l := by linarith only [e₂]
    rw [x₂,z₂]
    intro h
    have le : W.L ≤ X b-X l := by linarith only [h,h₂]
    obtain ⟨_,_,p⟩ := pairs l b (sub_pos.mp (lt_of_lt_of_le W.pos le))
    exact p.long le
  · have x₃ : W.L-(X l-X i) = X j-X l := by linarith only [hl]
    have z₃ : Y j-Y i-(Y l-Y i) = Y j-Y l := by ring
    rw [x₁,z₁,x₃,z₃]
    exact free

/-- If two consecutive increments agree, the outer endpoints are both
pinned by their common rate. -/
private theorem twoStep {i j b : ι}
    (h₁ : Step W (X j-X i) (Y j-Y i))
    (h₂ : Step W (X b-X j) (Y b-Y j))
    (free : ∀ c, ¬ Hit W (X b-X i) (Y b-Y i) c) :
    Y b-Y i = 2*W.L := by
  obtain ⟨hl,hu⟩ := h₁
  obtain ⟨hr,hv⟩ := h₂
  rw [hl] at hu
  rw [hr] at hv
  have far : W.L < X b-X i := by linarith only [hl,hr,W.pos]
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exfalso
    apply free (1-W.e)
    refine ⟨W.pos.trans far,Or.inl rfl,Or.inr ⟨far,?_⟩⟩
    rw [show X b-X i = 2*W.L by linarith only [hl,hr]]
    linear_combination hu + hv
  · linear_combination hu + hv
  · linear_combination hu + hv
  · exfalso
    apply free (1+W.e)
    refine ⟨W.pos.trans far,Or.inr rfl,Or.inr ⟨far,?_⟩⟩
    rw [show X b-X i = 2*W.L by linarith only [hl,hr]]
    linear_combination hu + hv

private theorem periodic {y : ℕ → ℝ} {D : ℝ}
    (h : ∀ t : ℕ, t+2 ≤ k → y (t+2) - y t = D)
    (n : ℕ) (hn : 2*n+1 ≤ k) :
    y (2*n+1)-y (2*n) = y 1-y 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, show 2*(n+1) = 2*n+2 by omega]
    linarith only [h (2*n+1) (by omega),h (2*n) (by omega),ih (by omega)]

/-- A chain spanning all available lattice sites cannot have an odd
number of steps if its ends are forced to opposite rates and all
interior marks are free of direct pins. -/
theorem odd_impossible {R c d : ℝ} {a : ℕ → ι} {l r : ι}
    (he : 0 < W.e) (hk : 3 ≤ k) (odd : k % 2 = 1)
    (span : 2*R ≤ ((k:ℝ)+1)*W.L)
    (hx : ∀ i, X i ∈ Ioo (-R) R)
    (pairs : ∀ i j, X i < X j → ∃ u v, W.Contacts (X j-X i) (Y j-Y i) u v)
    (steps : ∀ t : ℕ, t < k → Step W (X (a (t+1))-X (a t)) (Y (a (t+1))-Y (a t)))
    (left : Pin W X Y (a 0) l c) (right : Pin W X Y (a k) r d)
    (opp : c ≠ d)
    (inside : ∀ t : ℕ, 0 < t → t < k → ∀ i b, ¬ Pin W X Y (a t) i b) : False := by
  have pos (t : ℕ) (ht : t ≤ k) : X (a t)-X (a 0) = (t:ℝ)*W.L := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (by omega),(steps t ht).1]
  have jump (t : ℕ) (ht : t+2 ≤ k) : Y (a (t+2))-Y (a t) = 2*W.L := by
    apply twoStep (steps t (by omega)) (steps (t+1) ht)
    intro w hw
    by_cases h : t = 0
    · exact inside (t+2) (by omega) (by omega) (a t) w (Or.inr hw)
    exact inside t (by omega) (by omega) (a (t+2)) w (Or.inl hw)
  have ex₁ : -W.L < X l-X (a 0) := by
    linarith only [pos k le_rfl, (hx l).1, (hx (a k)).2,span]
  have ex₂ : -W.L < -X r-(-X (a k)) := by
    linarith only [pos k le_rfl,(hx r).2,(hx (a 0)).1,span]
  have lc := firstRate he pairs (steps 0 (by omega))
    (show X (a 2)-X (a 0) = 2*W.L by simpa using pos 2 (by omega))
    (jump 0 (by omega)) ex₁ left (inside 1 (by omega) (by omega) l c)

  have rc : Y (a k)-Y (a (k-1)) = d*W.L := by
    have reversed := @firstRate ι W (fun i => -X i) (fun i => -Y i)
      (a k) (a (k-1)) (a (k-2)) r d he
    simp only [neg_lt_neg_iff,neg_sub_neg,Pin] at reversed
    apply reversed
    · exact fun i j h => pairs j i h
    · simpa only [show k-1+1 = k by omega] using steps (k-1) (by omega)
    · have h₁ := (steps (k-1) (by omega)).1
      have h₂ := (steps (k-2) (by omega)).1
      rw [show k-1+1 = k by omega] at h₁
      rw [show k-2+1 = k-1 by omega] at h₂
      linarith only [h₁,h₂]
    · simpa only [show k-2+2 = k by omega] using jump (k-2) (by omega)
    · simpa only [neg_sub_neg] using ex₂
    · exact Or.symm right
    · exact fun h => inside (k-1) (by omega) (by omega) r d h.symm
  have p := periodic (y:=fun i => Y (a i)) jump (k/2) (by omega)
  rw [show 2*(k/2)+1 = k by omega,show 2*(k/2) = k-1 by omega,rc,lc] at p
  exact opp (mul_right_cancel₀ W.pos.ne' p.symm)

#print axioms odd_impossible
end Gravity.Windows.Widths.Parity
