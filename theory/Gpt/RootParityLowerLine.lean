import Gpt.RootParityPairsBase

/-!
For a fixed span, pack the two opposite pins strictly between the
extremes of an alternating unit lattice. Each active unit gap only
transmits equality of slopes. The two non-lattice points force the
first and the last slope, so the complete table is impossible.
-/

noncomputable section
namespace Gravity.Windows.Widths.ParityLower
open Set

variable {ι : Type*} {W : Widths} {R : ℝ} {k i j : ℕ} {u v : ℝ}
  {a : ι → ℕ} {V : ι → ℝ}

/-- Labels 0 through k are the lattice. Labels k+1 and k+2 are the
left and right pin witnesses. Their spatial order switches when k=2. -/
def site (W : Widths) (k i : ℕ) : ℝ :=
  if i ≤ k then i else if i=k+1 then 1+eps W else (k:ℝ)-1-eps W

def height (W : Widths) (k i : ℕ) : ℝ :=
  if i ≤ k then (i%2:ℕ) else 1+eps W

def mark (W : Widths) (k i : ℕ) := W.L * (site W k i - (k:ℝ)/2)
def reading (W : Widths) (k i : ℕ) := W.L * (site W k i + W.e * height W k i)

theorem site_line (W : Widths) (h : i ≤ k) : site W k i = i := ite_eq_left h
theorem height_line (W : Widths) (h : i ≤ k) : height W k i = (i%2:ℕ) := ite_eq_left h

@[simp] theorem site_z (W : Widths) (k : ℕ) : site W k (k+1) = 1+eps W := by
  simp [site]
@[simp] theorem site_w (W : Widths) (k : ℕ) : site W k (k+2) = (k:ℝ)-1-eps W := by
  simp [site]
@[simp] theorem height_z (W : Widths) (k : ℕ) : height W k (k+1) = 1+eps W := by
  simp [height]
@[simp] theorem height_w (W : Widths) (k : ℕ) : height W k (k+2) = 1+eps W := by
  simp [height]

private theorem offset_bounds (hi : W.e < 1) : 0 < eps W ∧ eps W < 1/4 := by
  unfold eps
  constructor <;> linarith [W.lo]

theorem interior (hi : W.e < 1) (hk : 2 ≤ k) (room : (k : ℝ) < 2*R/W.L) (i : ℕ) :
    mark W k i ∈ Ioo (-R) R := by
  obtain ⟨hl,hu⟩ := offset_bounds hi
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have bounds : 0 ≤ site W k i ∧ site W k i ≤ k := by
    unfold site
    split
    · rename_i h
      exact ⟨Nat.cast_nonneg _,by exact_mod_cast h⟩
    split <;> constructor <;> linarith
  unfold mark
  constructor <;> linarith [(lt_div_iff₀ W.pos).mp room,
    mul_nonneg W.pos.le bounds.1,mul_le_mul_of_nonneg_left bounds.2 W.pos.le]

theorem separate (hi : W.e < 1) (bi : i ≤ k+2) (bj : j ≤ k+2)
    (h : mark W k i = mark W k j) : i = j := by
  have s := sub_left_inj.mp (mul_left_cancel₀ W.pos.ne' h)
  obtain ⟨hl,hu⟩ := offset_bounds hi
  have z (n : ℕ) : (n:ℝ) ≠ 1+eps W := by
    intro e
    by_cases h : n ≤ 1
    · linarith [show (n:ℝ) ≤ 1 by exact_mod_cast h]
    linarith [show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)]
  have w (n : ℕ) : (n:ℝ) ≠ (k:ℝ)-1-eps W := by
    intro e
    by_cases h : n+2 ≤ k
    · linarith [show (n:ℝ)+2 ≤ k by exact_mod_cast h]
    linarith [show (k:ℝ) ≤ n+1 by exact_mod_cast (show k ≤ n+1 by omega)]
  have zw : 1+eps W ≠ (k:ℝ)-1-eps W := by
    intro e
    by_cases h : k ≤ 2
    · linarith [show (k:ℝ) ≤ 2 by exact_mod_cast h]
    linarith [show (3:ℝ) ≤ k by exact_mod_cast (show 3 ≤ k by omega)]
  unfold site at s
  split_ifs at s
  · exact_mod_cast s
  · exact (z i s).elim
  · exact (w i s).elim
  · exact (z j s.symm).elim
  · omega
  · exact (zw s).elim
  · exact (w j s.symm).elim
  · exact (zw s.symm).elim
  · omega

theorem mark_lt (W : Widths) (k i j : ℕ) :
    mark W k i < mark W k j ↔ site W k i < site W k j := by
  simp only [mark,mul_lt_mul_iff_right₀ W.pos,sub_lt_sub_iff_right]

theorem normalized (W : Widths) (k i j : ℕ) (u v : ℝ) :
    W.Contacts (mark W k j - mark W k i) (reading W k j - reading W k i) v u ↔
      W.Contacts (W.L*(site W k j-site W k i))
        (W.L*((site W k j-site W k i)+W.e*(height W k j-height W k i))) v u := by
  unfold mark reading
  ring_nf

private theorem adjacent (W : Widths) (i : ℕ) :
    W.L*((((i+1 : ℕ) : ℝ)-i)+W.e*((((i+1)%2:ℕ):ℝ)-↑(i%2:ℕ))) = (1-W.e)*W.L ∨
    W.L*((((i+1 : ℕ) : ℝ)-i)+W.e*((((i+1)%2:ℕ):ℝ)-↑(i%2:ℕ))) = (1+W.e)*W.L := by
  rcases (show (i%2=0 ∧ (i+1)%2=1) ∨ (i%2=1 ∧ (i+1)%2=0) by omega) with
    ⟨a,b⟩|⟨a,b⟩
  · right
    rw [a,b]
    push_cast
    ring
  left
  rw [a,b]
  push_cast
  ring

/-- For any two different lattice labels the adjacent equality of
slopes is the only possible constraint. -/
theorem line_contacts (lo : 0 < W.e) (hi : W.e < 1) (h : i < j)
    (u v : ℝ) (same : i+1=j → u=v) :
    W.Contacts (W.L*((j:ℝ)-i))
      (W.L*(((j:ℝ)-i)+W.e*((↑(j%2:ℕ):ℝ)-↑(i%2:ℕ)))) v u := by
  by_cases hn : i+1=j
  · subst j
    have e := same rfl
    rw [show W.L*(((i+1 : ℕ) : ℝ)-i)=W.L by push_cast; ring]
    have b : (1-W.e)*W.L ≤ (1+W.e)*W.L :=
      mul_le_mul_of_nonneg_right (by linarith) W.pos.le
    have pos := mul_pos (sub_pos.mpr hi) W.pos
    have valid {z : ℝ} (hz : z=(1-W.e)*W.L ∨ z=(1+W.e)*W.L) :
        W.Contacts W.L z v u := by
      have hb : (1-W.e)*W.L ≤ z ∧ z ≤ (1+W.e)*W.L :=
        by rcases hz with rfl|rfl; exact ⟨le_rfl,b⟩; exact ⟨b,le_rfl⟩
      exact ⟨pos.trans_le hb.1,fun l => (lt_irrefl _ l).elim,fun l => (lt_irrefl _ l).elim,
        fun l => (lt_irrefl _ l).elim,fun _ => hb,
        fun _ _ => ⟨e.symm,fun l => (lt_irrefl _ l).elim⟩,
        fun _ _ => ⟨e.symm,fun l => (lt_irrefl _ l).elim⟩⟩
    exact valid (adjacent W i)
  have ht : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
  have hb (n : ℕ) : 0 ≤ (↑(n%2:ℕ):ℝ) ∧ (↑(n%2:ℕ):ℝ) ≤ 1 :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast (show n%2 ≤ 1 by omega)⟩
  let t := (j:ℝ)-i
  let d := (↑(j%2:ℕ):ℝ)-↑(i%2:ℕ)
  have l : -t < d := by unfold t d; linarith [(hb i).2,(hb j).1]
  have r : d < t := by unfold t d; linarith [(hb i).1,(hb j).2]
  have uL : W.L ≤ W.L*t := le_mul_of_one_le_right W.pos.le (by unfold t; linarith)
  have p := mul_pos W.pos lo
  have low : (1-W.e)*(W.L*t) < W.L*(t+W.e*d) := by
    linarith [mul_lt_mul_of_pos_left l p]
  have upp : W.L*(t+W.e*d) < (1+W.e)*(W.L*t) := by
    linarith [mul_lt_mul_of_pos_left r p]
  have nn := not_lt.mpr uL
  exact ⟨(mul_pos (sub_pos.mpr hi) (W.pos.trans_le uL)).trans low,
    fun e => (nn e).elim,fun e => (nn e).elim,fun e => (nn e).elim,
    fun _ => ⟨low.le,upp.le⟩,fun _ e => (low.ne' e).elim,fun _ e => (upp.ne e).elim⟩

private theorem to_edge (p : W.Tangent (mark W k ∘ a) (reading W k ∘ a) V) (r s : ι) :
    Edge W (site W k (a r)) (height W k (a r)) (site W k (a s)) (height W k (a s))
      (V r) (V s) :=
  ⟨fun h => (normalized _ _ _ _ _ _).mp (p.contact s r ((mark_lt W k _ _).mpr h)),
   fun h => (normalized _ _ _ _ _ _).mp (p.contact r s ((mark_lt W k _ _).mpr h))⟩

theorem impossible (lo : 0 < W.e) (hi : W.e < 1) (he : k%2=0) (full : Chain.Full (k+2) a)
    (p : W.Tangent (mark W k ∘ a) (reading W k ∘ a) V) : False := by
  have hp := (offset_bounds hi).1
  have longer : W.L < W.L*(1+eps W) := lt_mul_of_one_lt_right W.pos (by linarith)
  have high (i : ℕ) (bi : i ≤ k) (s : ι) (e : a s = i) : V s = 1+W.e := by
    induction i generalizing s with
    | zero =>
      obtain ⟨z,hz⟩ := full (k+1) (by omega)
      have q := (to_edge p s z).1
      rw [e,hz,site_line W bi,height_line W bi,site_z,height_z] at q
      simp only [Nat.zero_mod,Nat.cast_zero,sub_zero] at q
      have c := q (by linarith)
      obtain ⟨b₁,b₂⟩ := c.top longer.le (by ring)
      exact b₁.symm.trans (b₂ longer)
    | succ i ih =>
      obtain ⟨r,hr⟩ := full i (by omega)
      have q := (to_edge p r s).1
      rw [hr,e,site_line W (show i ≤ k by omega),height_line W (show i ≤ k by omega),
        site_line W bi,height_line W bi] at q
      have c := q (by exact_mod_cast Nat.lt_succ_self i)
      rw [show W.L*(((i+1 : ℕ) : ℝ)-i)=W.L by push_cast; ring] at c
      have link : V s = V r := by
        rcases adjacent W i with eq|eq
        · exact (c.bottom le_rfl eq).1
        exact (c.top le_rfl eq).1
      exact link.trans (ih (by omega) r hr)
  obtain ⟨w,hw⟩ := full (k+2) le_rfl
  obtain ⟨s,hs⟩ := full k (by omega)
  have q := (to_edge p w s).1
  rw [hw,hs,site_w,height_w,site_line W le_rfl,height_line W le_rfl,he,Nat.cast_zero] at q
  have c := q (by linarith)
  rw [show (k:ℝ)-((k:ℝ)-1-eps W) = 1+eps W by ring] at c
  have low := (c.bottom longer.le (by ring)).2 longer
  linarith [high k le_rfl s hs]

#print axioms separate
#print axioms line_contacts
#print axioms impossible


end Gravity.Windows.Widths.ParityLower
