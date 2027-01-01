import Gpt.GravityLaunchReceiver

/-!
The binary tape may contain arbitrary but finitely many wrong answers, including errors already fed back into the policy.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


abbrev Bits := ℕ → Bool
abbrev Policy := ∀ n : ℕ, (Fin n → Bool) → ℝ

def previous (A : Bits) (n : ℕ) (i : Fin n) : Bool := A i

def legal (I : ℕ → Set ℝ) (P : Policy) := ∀ n v, P n v ∈ I n

def agreesAt (P : Policy) (O : ℝ → Prop) (A : Bits) (n : ℕ) :=
  A n = true ↔ O (P n (previous A n))

def replies (P : Policy) (O : ℝ → Prop) (n : ℕ) : Bool := by
  classical
  exact decide (O (P n (fun i => replies P O i.val)))
termination_by n
decreasing_by exact i.isLt

theorem replies_correct (P : Policy) (O : ℝ → Prop) (n : ℕ) :
    agreesAt P O (replies P O) n := by
  classical
  unfold agreesAt
  rw [replies,decide_eq_true_iff]
  rfl

def admissible (F : ℝ → ℝ) (P : Policy) (q c : ℝ) (A : Bits) :=
  ∀ᶠ n in atTop, agreesAt P (Seen q c F) A n

def stable (F : ℝ → ℝ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ A B : Bits,
    admissible F P q c A → admissible F P r d B →
    A =ᶠ[atTop] B → q = r ∧ c = d

def exactRead (F : ℝ → ℝ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ),
    replies P (Seen q c F) = replies P (Seen r d F) → q = r ∧ c = d

theorem stable.exact {P : Policy} (hs : stable F P) : exactRead F P := by
  intro q hq c hc r hr d hd h
  exact hs q hq c hc r hr d hd _ _ (Eventually.of_forall (replies_correct _ _))
    (Eventually.of_forall (replies_correct _ _)) (Eventually.of_forall fun n => congrFun h n)

theorem words_countable (P : Policy) (O : ℝ → Prop) :
    {A : Bits | ∀ᶠ n in atTop, agreesAt P O A n}.Countable := by
  let T (k : ℕ) := {A : Bits | ∀ n ≥ k, agreesAt P O A n}
  have hc (k : ℕ) : (T k).Countable := by
    refine (show MapsTo (fun A => previous A k) (T k) univ from
      fun _ _ => mem_univ _).countable_of_injOn ?_ (to_countable _)
    intro A hA B hB he
    funext j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < k
      · exact congrFun he ⟨j,hj⟩
      have hh : previous A j = previous B j := by
        funext i
        exact ih _ i.isLt
      have ha := hA j (le_of_not_gt hj)
      have hb := hB j (le_of_not_gt hj)
      unfold agreesAt at ha hb
      rw [hh] at ha
      exact Bool.eq_iff_iff.mpr (ha.trans hb.symm)
  refine (countable_iUnion hc).mono ?_
  intro A hA
  obtain ⟨k,hk⟩ := eventually_atTop.mp hA
  exact mem_iUnion.mpr ⟨k,hk⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Vanishing errors in normalized comparison margins are allowed. The physical sign of the exact Jacobi channel satisfies this weaker condition.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P Q : Policy} {A : Bits} {I : ℕ → Set ℝ}

def phase (P : Policy) (A : Bits) (n : ℕ) := P n (previous A n)

/-- Any positive margin eventually forces the correct response. At points converging to the switching surface either bit can be reported. -/
def boundsAbove (F : ℝ → ℝ) (P : Policy) (q k : ℝ) (A : Bits) :=
  ∀ a > k, ∀ᶠ n in atTop, a ≤ threshold F q (phase P A n) → A n ≠ true

def boundsBelow (F : ℝ → ℝ) (P : Policy) (q k : ℝ) (A : Bits) :=
  ∀ b < k, ∀ᶠ n in atTop, threshold F q (phase P A n) ≤ b → A n = true

def calibrated (F : ℝ → ℝ) (P : Policy) (q c : ℝ) (A : Bits) :=
  boundsAbove F P q (c^2) A ∧ boundsBelow F P q (c^2) A

/-- Two possibly erroneous tapes with the same tail cannot have ordered disjoint error bands. -/
def resolves (F : ℝ → ℝ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ k ≥ (0:ℝ), ∀ r l : ℝ, Before q k r l → ∀ A B : Bits,
    boundsAbove F P q k A → boundsBelow F P r l B → A =ᶠ[atTop] B → False

def reliable (F : ℝ → ℝ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∀ r ≥ (0:ℝ), ∀ d > (0:ℝ), ∀ A B : Bits,
    calibrated F P q c A → calibrated F P r d B →
    A =ᶠ[atTop] B → q = r ∧ c = d

theorem resolves.reliable (hs : resolves F P) : reliable F P := by
  intro q hq c hc r hr d hd A B hu hv h
  have hh : ¬ Before q (c^2) r (d^2) :=
    fun ho => hs _ hq _ (sq_nonneg _) _ _ ho A B hu.1 hv.2 h
  have hh' : ¬ Before r (d^2) q (c^2) :=
    fun ho => hs _ hr _ (sq_nonneg _) _ _ ho B A hv.1 hu.2 h.symm
  have hqr : q = r := le_antisymm (le_of_not_gt (fun h => hh' (Or.inl h)))
    (le_of_not_gt (fun h => hh (Or.inl h)))
  refine ⟨hqr,?_⟩
  have he := le_antisymm (le_of_not_gt (fun h => hh' (Or.inr ⟨hqr.symm,h⟩)))
    (le_of_not_gt (fun h => hh (Or.inr ⟨hqr,h⟩)))
  nlinarith

theorem legal.shrink (hp : legal I P) (hh : shrinks I) (A : Bits) :
    Tendsto (phase P A) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_def.mpr fun s hs => ?_
  exact (hh s hs).mono fun n hn => hn (hp _ _)

theorem admissible.calibrated (ha : admissible F P q c A)
    (hf : Alternates F) (hz : pulse F 0 = 0) (hc : 0 < c)
    (ht : Tendsto (phase P A) atTop (𝓝[>] (0:ℝ))) :
    calibrated F P q c A := by
  constructor
  · intro a h
    filter_upwards [ha,ht.eventually (above hf hz hc h q)] with n hn hm he hw
    exact hm he (hn.mp hw)
  intro b h
  filter_upwards [ha,ht.eventually (below hf hz hc h q)] with n hn hm he
  exact hn.mpr (hm he)

theorem reliable.stable (hs : reliable F P) (hf : Alternates F) (hz : pulse F 0 = 0)
    (hp : legal I P) (hh : shrinks I) : stable F P := by
  intro q hq c hc r hr d hd A B hu hv h
  exact hs q hq c hc r hr d hd A B
    (hu.calibrated hf hz hc (hp.shrink hh A)) (hv.calibrated hf hz hd (hp.shrink hh B)) h

def calibratedChange (F : ℝ → ℝ) (P Q : Policy) :=
  ∀ A : Bits, ∀ q : ℝ,
    Tendsto (fun n => threshold F q (phase Q A n) - threshold F q (phase P A n)) atTop (𝓝 0)

theorem boundsAbove.transfer (ha : boundsAbove F Q q k A) (hh : calibratedChange F P Q) :
    boundsAbove F P q k A := by
  intro a h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  filter_upwards [ha _ hb,(hh A q).eventually (lt_mem_nhds (sub_neg.mpr hb'))]
    with n hn hm he
  exact hn (by linarith)

theorem boundsBelow.transfer (ha : boundsBelow F Q q k A) (hh : calibratedChange F P Q) :
    boundsBelow F P q k A := by
  intro a h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  filter_upwards [ha _ hb',(hh A q).eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with n hn hm he
  exact hn (by linarith)

theorem resolves.transfer (hp : resolves F P) (hh : calibratedChange F P Q) :
    resolves F Q := fun q hq k hk r l ho A B hu hv =>
  hp q hq k hk r l ho A B (hu.transfer hh) (hv.transfer hh)

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Tree expansion plus a null limsup bound. Even with the whole transcript there are at most countably many possible replies at almost every fixed density when the weighted budget is finite.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {I : ℕ → Set ℝ} {w : ℕ → ℝ}

def branches (n : ℕ) : Fin (2^n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

def unfolded (P : Policy) : Checks (fun n => 2^n) := fun n i => P n (branches n i)

theorem legal.unfolded {P : Policy} (hp : legal I P) : fits I (unfolded P) :=
  fun _ _ => hp _ _

theorem countable_tapes (hc : Cycles F I w) (hp : legal I P)
    (hs : Summable (fun n => (2:ℝ)^n * w n)) :
    ∀ᵐ q : ℝ, {A : Bits | ∃ c > (0:ℝ), admissible F P q c A}.Countable := by
  filter_upwards [hc.blind hp.unfolded (by simpa using hs)] with q hq
  refine (words_countable P (Seen q 1 F)).mono ?_
  rintro A ⟨c,hc',hA⟩
  have he := eventually_schedule.mp (hq c hc' 1 zero_lt_one).1
  filter_upwards [he,hA] with n hn ha
  obtain ⟨i,hi⟩ := (branches n).surjective (previous A n)
  have h := hn i
  rw [Feedback.unfolded,hi] at h
  exact ha.trans h


theorem tapes_collision {q : ℝ} (hq :
    ((fun c => replies P (Seen q c F)) '' Ioi (0:ℝ)).Countable)
    (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : a < b) :
    ∃ c ∈ Ioo a b, ∃ d ∈ Ioo a b,
      c ≠ d ∧ replies P (Seen q c F) = replies P (Seen q d F) := by
  by_contra! h
  have hm : MapsTo (fun c => replies P (Seen q c F)) (Ioo a b)
      ((fun c => replies P (Seen q c F)) '' Ioi (0:ℝ)) := fun c h' =>
    ⟨c,ha.trans_lt h'.1,rfl⟩
  have hi : InjOn (fun c => replies P (Seen q c F)) (Ioo a b) := by
    intro c hc d hd he
    exact Classical.byContradiction fun hn => h c hc d hd hn he
  have hv := (hm.countable_of_injOn hi hq).measure_zero volume
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hv
  linarith

theorem full_collision (hc : Cycles F I w) (hp : legal I P)
    (hs : Summable (fun n => (2:ℝ)^n * w n)) :
    ∀ᵐ q : ℝ, ∀ a ≥ (0:ℝ), ∀ b > a, ∃ c ∈ Ioo a b, ∃ d ∈ Ioo a b,
      c ≠ d ∧ replies P (Seen q c F) = replies P (Seen q d F) := by
  filter_upwards [countable_tapes hc hp hs] with q hq
  apply tapes_collision
  refine hq.mono ?_
  rintro A ⟨c,hh,rfl⟩
  exact ⟨c,hh,Eventually.of_forall (replies_correct _ _)⟩

theorem injective_obstruction (hs : exactRead F P)
    (hh : ∀ᵐ q : ℝ, 0 ≤ q → ∀ a ≥ (0:ℝ), ∀ b > a, ∃ c ∈ Ioo a b, ∃ d ∈ Ioo a b,
      c ≠ d ∧ replies P (Seen q c F) = replies P (Seen q d F)) : False := by
  have hm := ae_iff.mp hh
  have hu := measure_mono_null (s := Ioo (0:ℝ) 1) (by
    intro q hq hn
    obtain ⟨c,hc,d,hd,he,he'⟩ := hn hq.1.le 0 le_rfl 1 zero_lt_one
    exact he (hs q hq.1.le c hc.1 q hq.1.le d hd.1 he').2) hm
  simp at hu

theorem necessary (hc : Cycles F I w) (hp : legal I P) (hs : exactRead F P) :
    ¬Summable (fun n => (2:ℝ)^n * w n) := fun hn =>
  injective_obstruction hs ((full_collision hc hp hn).mono (fun _ hu _ => hu))

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Offset the comparison by a rational trial amplitude. If two models give the same answer, one of two smaller intervals must still contain the protected point.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {C δ : ℝ}

def Guard (F : ℝ → ℝ) (q c r d x b ε : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ),
    (b-ε ≤ threshold F x h → c ≤ threshold F q h) ∧
    (threshold F x h ≤ b+ε → threshold F r h ≤ d)

theorem rational_guard (hf : Alternates F)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (ho : Before q c r d) :
    ∃ x ≥ (0:ℝ), ∃ b : ℚ, 0 < (b:ℝ) ∧ ∃ e : ℚ, 0 < (e:ℝ) ∧
      ∃ k > c, ∃ l < d, Guard F q k r l x b e := by
  rcases ho with h|⟨rfl,h⟩
  · obtain ⟨z,h₁,h₂⟩ := exists_between h
    refine ⟨z,hq.trans h₁.le,1,by norm_num,1,by norm_num,c+1,by linarith,
      d-1,by linarith,?_⟩
    filter_upwards [shift_threshold hf h₁ (c+1) (-1),shift_threshold hf h₂ 2 (d-1)]
      with t h₁ h₂
    norm_num
    exact ⟨fun h => by
      by_contra! h'
      linarith [h₁ h'.le],h₂⟩
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
  obtain ⟨e,he,he'⟩ := exists_rat_btwn (show 0 < min ((b:ℝ) - c) (d-b) from
    lt_min (sub_pos.mpr hb) (sub_pos.mpr hb'))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp he'
  exact ⟨q,hq,b,hc.trans_lt hb,e,he,
    (b:ℝ)-e,by linarith,(b:ℝ)+e,by linarith,
    Eventually.of_forall (fun _ => ⟨fun h => h,fun h => h⟩)⟩

theorem compare_center (hx : x ∈ Icc 0 C) (hy : y ∈ Icc 0 C)
    (ht : threshold F y t = b) (hw : 0 < widthRatio F t)
    (hu : 8*C*widthRatio F t ≤ 1) (he : 0 ≤ ε) (hδ : δ ≤ ε*widthRatio F t) :
    (x ≤ y+δ → b-ε ≤ threshold F x t) ∧
    (y-δ ≤ x → threshold F x t ≤ b+ε) := by
  let R := widthRatio F t
  let j := 1-4*(x+y)*R
  have hp : 0 ≤ j := by
    unfold j R
    nlinarith [hx.2,hy.2]
  have h₁ : j ≤ 1 := by
    unfold j R
    nlinarith [hx.1,hy.1]
  have hv : ε*R*j ≤ ε*R := mul_le_of_le_one_right (mul_nonneg he hw.le) h₁
  have hd : (threshold F x t-b)*R = (y-x)*j := by
    rw [← ht]
    unfold threshold j R
    field_simp
    ring
  change δ ≤ ε*R at hδ
  have hr : 0 < R := hw
  constructor
  · intro hm
    have hn := mul_le_mul_of_nonneg_right (show -(ε*R) ≤ y-x by linarith) hp
    apply le_of_mul_le_mul_right _ hr
    linarith
  intro hm
  have hn := mul_le_mul_of_nonneg_right (show y-x ≤ ε*R by linarith) hp
  apply le_of_mul_le_mul_right _ hr
  linarith

theorem Guard.margin {q c r d x b ε : ℝ} (hg : Guard F q c r d x b ε)
    (hf : Alternates F) (hx : x ∈ Icc 0 C) (he : 0 ≤ ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ Icc 0 C, threshold F y t = b →
      ∀ δ ≤ ε*widthRatio F t,
        (x ≤ y+δ → c ≤ threshold F q t) ∧ (y-δ ≤ x → threshold F r t ≤ d) := by
  have hr := (width_small hf).const_mul (8*C)
  rw [mul_zero] at hr
  filter_upwards [hg,hr.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin]
    with t ht hu hv y hy hb δ hδ
  have h := compare_center hx hy hb (width_pos hf hv) hu he hδ
  exact ⟨fun h' => ht.1 (h.1 h'),fun h' => ht.2 (h.2 h')⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The bracket shrinks by one half and loses a margin at each step. The binary weight arises exactly, without requiring the widths to be monotone.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {C δ : ℝ} {w : ℕ → ℝ} {A B : Bits} {N J : ℕ}

abbrev Span := ℝ × ℝ

def pivot (p : Span) := (p.1+p.2)/2

def advance (p : Span) (δ : ℝ) (u : Bool) : Span :=
  if u then (pivot p + δ,p.2) else (p.1,pivot p - δ)

def bracket (N : ℕ) (C ε : ℝ) (w : ℕ → ℝ) (A : Bits) : ℕ → Span
| 0 => (0,C)
| n+1 => if n < N then (0,C) else advance (bracket N C ε w A n) (ε*w n) (A n)

def pad (v : Fin n → Bool) : Bits := fun i => if h : i < n then v ⟨i,h⟩ else false

theorem bracket_initial (N : ℕ) (C ε : ℝ) (w : ℕ → ℝ) (A : Bits) :
    bracket N C ε w A N = (0,C) := by
  cases N with
  | zero => rfl
  | succ N => rw [bracket,ite_eq_left (Nat.lt_succ_self _)]

theorem bracket_step (hn : N ≤ n) (C ε : ℝ) (w : ℕ → ℝ) (A : Bits) :
    bracket N C ε w A (n+1) =
      advance (bracket N C ε w A n) (ε*w n) (A n) := by rw [bracket,ite_eq_right hn.not_gt]

theorem bracket_congr (N n : ℕ) (C ε : ℝ) (w : ℕ → ℝ)
    (hu : ∀ i ∈ Ico N n, A i = B i) :
    bracket N C ε w A n = bracket N C ε w B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bracket,bracket]
    split
    · rfl
    rename_i hn
    rw [ih (fun i hi => hu i ⟨hi.1,hi.2.trans (Nat.lt_succ_self _)⟩),
      hu n ⟨le_of_not_gt hn,Nat.lt_succ_self n⟩]

theorem bracket_prefix (N n : ℕ) (C ε : ℝ) (w : ℕ → ℝ) (A : Bits) :
    bracket N C ε w (pad (previous A n)) n = bracket N C ε w A n := by
  apply bracket_congr
  intro i hi
  simp [pad,previous,hi.2]

def cost (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (2:ℝ)^i * w i

theorem cost_step (w : ℕ → ℝ) (n : ℕ) :
    cost w (n+1) = cost w n + 2^n * w n := Finset.sum_range_succ _ _

theorem bracket_width (hn : N ≤ n) (C ε : ℝ) (w : ℕ → ℝ) (A : Bits) :
    2^n * ((bracket N C ε w A n).2-(bracket N C ε w A n).1) =
      2^N * C - 2*ε*(cost w n-cost w N) := by
  induction n, hn using Nat.le_induction with
  | base => simp [bracket_initial]
  | succ n hn ih =>
    rw [bracket_step hn,cost_step,pow_succ]
    unfold advance
    split <;> simp only [pivot] <;> linarith

theorem depth (hw : ∀ n, 0 < w n) (hs : ¬Summable (fun n => (2:ℝ)^n * w n))
    (N : ℕ) (C : ℝ) (he : 0 < ε) :
    ∃ B > N, 2^N * C < 2*ε*(cost w B-cost w N) := by
  have hh : Tendsto (cost w) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun i => mul_nonneg (by positivity) (hw i).le)).mp hs
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop N).and
    (hh.eventually (eventually_gt_atTop (2^N*C/(2*ε)+cost w N)))).exists
  exact ⟨B,hB,(div_lt_iff₀' (by positivity)).mp (lt_sub_iff_add_lt.mpr hB')⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Select any feasible phase in the current cell. At a shared answer the protected value stays inside the newly shortened bracket.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {C δ : ℝ} {w : ℕ → ℝ} {A B : Bits} {N J : ℕ}
    {I : ℕ → Set ℝ} {P : Policy}

/-- A deterministic choice of a phase, also defined for branches on which the bracket is empty. -/
def target (F : ℝ → ℝ) (I : ℕ → Set ℝ) (w : ℕ → ℝ) (b : ℝ)
    (n : ℕ) (x : ℝ) (t : ℝ) :=
  t ∈ I n ∧ threshold F x t = b ∧ w n ≤ widthRatio F t

def select (F : ℝ → ℝ) {I : ℕ → Set ℝ} (hi : ∀ n, (I n).Nonempty)
    (w : ℕ → ℝ) (b : ℝ) (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, target F I w b n x t then h.choose else (hi n).choose

theorem select_mem (F : ℝ → ℝ) (hi : ∀ n, (I n).Nonempty)
    (w : ℕ → ℝ) (b : ℝ) (n : ℕ) (x : ℝ) :
    select F hi w b n x ∈ I n := by
  unfold select
  split
  · rename_i h
    exact h.choose_spec.1
  exact (hi n).choose_spec

theorem select_eventually (hi : ∀ n, (I n).Nonempty) (hf : accessible F I w)
    (hc : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc 0 C, target F I w b n x (select F hi w b n x) := by
  filter_upwards [hf C hc b hb] with n hn x hx
  obtain ⟨t,ht,he,hl,_⟩ := hn x hx
  have hh : ∃ t, target F I w b n x t := ⟨t,ht,he,hl⟩
  rw [select,dite_eq_left hh]
  exact hh.choose_spec

def plays (P : Policy) (T : ℕ → ℝ → ℝ) (N J : ℕ) (C ε : ℝ) (w : ℕ → ℝ) :=
  ∀ n ∈ Ico N J, ∀ A : Bits,
    P n (previous A n) = T n (pivot (bracket N C ε w A n))

def tests (F : ℝ → ℝ) (q c r d x C ε : ℝ) (w : ℕ → ℝ) (T : ℕ → ℝ → ℝ)
    (n : ℕ) :=
  ∀ y ∈ Icc 0 C, (x ≤ y+ε*w n → c ≤ threshold F q (T n y)) ∧
    (y-ε*w n ≤ x → threshold F r (T n y) ≤ d)

theorem Guard.tests (hg : Guard F q c r d x b ε) (hf : Alternates F)
    (hi : ∀ n, (I n).Nonempty) (hn : shrinks I) (ha : accessible F I w)
    (hx : x ∈ Icc 0 C) (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ n in atTop, tests F q c r d x C ε w (select F hi w b) n := by
  filter_upwards [hn _ (hg.margin hf hx he.le),
    select_eventually hi ha (hx.1.trans hx.2) hb] with n ht hu y hy
  obtain ⟨h₁,h₂,h₃⟩ := hu y hy
  exact ht h₁ y hy h₂ _ (mul_le_mul_of_nonneg_left h₃ he.le)

def containsKey (C x : ℝ) (p : Span) :=
  0 ≤ p.1 ∧ p.1 ≤ x ∧ x ≤ p.2 ∧ p.2 ≤ C

theorem containsKey.mid {p : Span} (hp : containsKey C x p) :
    pivot p ∈ Icc 0 C := by
  obtain ⟨hu,hv,ht,hw⟩ := hp
  unfold pivot
  exact ⟨by linarith,by linarith⟩

theorem containsKey.step {p : Span} {u : Bool} (hp : containsKey C x p)
    (hd : 0 ≤ δ) (hl : u = true → pivot p + δ < x) (hr : u ≠ true → x < pivot p - δ) :
    containsKey C x (advance p δ u) := by
  have hv := hp.mid
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
  unfold advance
  split
  · rename_i hu
    exact ⟨add_nonneg hv.1 hd,(hl hu).le,h₃,h₄⟩
  rename_i hu
  exact ⟨h₁,h₂,(hr hu).le,(sub_le_self _ hd).trans hv.2⟩

theorem plays.reject {T : ℕ → ℝ → ℝ} (hh : plays P T N J C ε w)
    (hw : ∀ n, 0 < w n) (he : 0 < ε) (hj : N ≤ J)
    (hd : 2^N * C < 2*ε*(cost w J-cost w N)) (hx : x ∈ Icc 0 C)
    (ht : ∀ n ∈ Ico N J, tests F q c r d x C ε w T n)
    (hu : ∀ n ∈ Ico N J, c ≤ threshold F q (phase P A n) → A n ≠ true)
    (hv : ∀ n ∈ Ico N J, threshold F r (phase P B n) ≤ d → B n = true)
    (hab : ∀ n ∈ Ico N J, A n = B n) : False := by
  have hc (n : ℕ) (hn : N ≤ n) (hn' : n ≤ J) :
      containsKey C x (bracket N C ε w A n) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [bracket_initial]
      exact ⟨le_rfl,hx.1,hx.2,le_rfl⟩
    | succ n hn ih =>
      have hm : n ∈ Ico N J := ⟨hn,hn'⟩
      have hp := ih (Nat.le_of_succ_le hn')
      have hg := ht n hm _ hp.mid
      have hl := hu n hm
      have hr := hv n hm
      have hz := bracket_congr (A := A) (B := B) N n C ε w
        (fun i hi => hab _ ⟨hi.1,hi.2.trans hm.2⟩)
      unfold phase at hl hr
      rw [hh n hm] at hl hr
      rw [← hz,← hab n hm] at hr
      rw [bracket_step hn]
      exact hp.step (mul_pos he (hw n)).le (fun ha =>
        lt_of_not_ge fun hn => hl (hg.1 hn) ha)
        (fun ha => lt_of_not_ge fun hn => ha (hr (hg.2 hn)))
  obtain ⟨_,hl,hr,_⟩ := hc J hj le_rfl
  have hn := mul_nonneg (show (0:ℝ) ≤ 2^J by positivity) (sub_nonneg.mpr (hl.trans hr))
  rw [bracket_width hj] at hn
  linarith

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The same policy runs independent finite blocks arbitrarily late for every rational trial and tolerance. No model-specific information is used to set up a block.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {w : ℕ → ℝ} {I : ℕ → Set ℝ} {A B : Bits}

def exhaustive (F : ℝ → ℝ) (hi : ∀ n, (I n).Nonempty) (w : ℕ → ℝ) (P : Policy) :=
  ∀ C : ℕ, ∀ b e : ℚ, 0 < (e:ℝ) → ∀ N : ℕ, ∃ i ≥ N, ∃ j > i,
    2^i * (C:ℝ) < 2*(e:ℝ)*(cost w j-cost w i) ∧
    plays P (select F hi w b) i j C e w

theorem make_policy (F : ℝ → ℝ) (hi : ∀ n, (I n).Nonempty)
    (hw : ∀ n, 0 < w n) (hs : ¬Summable (fun n => (2:ℝ)^n * w n)) :
    ∃ P : Policy, legal I P ∧ exhaustive F hi w P := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × ℚ × ℚ × ℕ)
  let C := fun k => ((g k).1:ℝ)
  let b := fun k => ((g k).2.1:ℝ)
  let e := fun k => ((g k).2.2.1:ℝ)
  let ε := fun k => if 0 < e k then e k else 1
  let D := fun k => (g k).2.2.2
  have he (k) : 0 < ε k := by unfold ε; split <;> first | assumption | norm_num
  have step (k i : ℕ) : ∃ j > i, 2^i * C k < 2*(ε k)*(cost w j-cost w i) :=
    depth hw hs i (C k) (he k)
  choose J hj hd using step
  let L : ℕ → ℕ := fun n => Nat.rec (D 0) (fun k i => max (D (k+1)) (J k i)) n
  have hh (k : ℕ) : L (k+1) = max (D (k+1)) (J k (L k)) := rfl
  have hl (k : ℕ) : D k ≤ L k := by
    cases k with
    | zero => exact le_rfl
    | succ k => rw [hh]; exact le_max_left _ _
  have hu (k : ℕ) : J k (L k) ≤ L (k+1) := by rw [hh]; exact le_max_right _ _
  have hm := strictMono_nat_of_lt_succ (f := L) fun k => (hj k (L k)).trans_le (hu k)
  obtain ⟨p,hp⟩ := partition_nat L hm
  let P : Policy := fun n v =>
    select F hi w (b (p n)) n
      (pivot (bracket (L (p n)) (C (p n)) (ε (p n)) w (pad v) n))
  refine ⟨P,fun n _ => select_mem _ _ _ _ _ _,?_⟩
  intro c r d hr N
  obtain ⟨k,hk⟩ := hg (c,r,d,N)
  have hc : C k = c := by simp [C,hk]
  have hb : b k = r := by simp [b,hk]
  have hε : ε k = d := by
    unfold ε
    rw [show e k = (d:ℝ) by simp [e,hk],ite_eq_left hr]
  have hN : D k = N := by simp [D,hk]
  refine ⟨L k,hN ▸ hl k,J k (L k),hj k (L k),?_,?_⟩
  · rw [← hc,← hε]
    exact hd k (L k)
  intro n hn A
  have hπ := hp n k ⟨hn.1,hn.2.trans_le (hu k)⟩
  unfold P
  rw [hπ,hc,hε,hb,bracket_prefix]

theorem exhaustive.distinguishes {hi : ∀ n, (I n).Nonempty}
    (hp : exhaustive F hi w P) (hf : Alternates F)
    (hn : shrinks I) (hw : ∀ n, 0 < w n) (ha : accessible F I w)
    (hq : 0 ≤ q) (hc : 0 ≤ c) (ho : Before q c r d)
    (hu : boundsAbove F P q c A) (hv : boundsBelow F P r d B) (hab : A =ᶠ[atTop] B) :
    False := by
  obtain ⟨x,hx,b,hb,e,he,k,hk,l,hl,hg⟩ := rational_guard hf hq hc ho
  obtain ⟨C,hC⟩ := exists_nat_gt x
  have hm := hg.tests hf hi hn ha ⟨hx,hC.le⟩ he hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and ((hu k hk).and ((hv l hl).and hab)))
  obtain ⟨i,hN',j,hj,hc',hp'⟩ := hp C b e he N
  have hne {n : ℕ} (ht : n ∈ Ico i j) := hN n (hN'.trans ht.1)
  exact hp'.reject hw he hj.le hc' ⟨hx,hC.le⟩ (fun _ hl => (hne hl).1)
    (fun _ hl => (hne hl).2.1) (fun _ hl => (hne hl).2.2.1) (fun _ hl => (hne hl).2.2.2)

theorem exhaustive.resolves {hi : ∀ n, (I n).Nonempty}
    (hp : exhaustive F hi w P) (hf : Alternates F)
    (hn : shrinks I) (hw : ∀ n, 0 < w n) (ha : accessible F I w) :
    resolves F P := fun _ hq _ hc _ _ ho _ _ hu hv h =>
  hp.distinguishes hf hn hw ha hq hc ho hu hv h

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
A single bit with feedback in each prescribed period. Arbitrary repetitions of periods are permitted as long as their indices tend to infinity.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {w : ℕ → ℝ} {I : ℕ → Set ℝ} {σ : ℕ → ℕ}

theorem resolution (hc : Cycles F I w) :
    (∃ P : Policy, legal I P ∧ resolves F P) ↔ ¬Summable (fun n => (2:ℝ)^n * w n) := by
  constructor
  · exact fun ⟨_,hp,hs⟩ => necessary hc hp (hs.reliable.stable hc.regular hc.flat hp hc.near).exact
  intro hs
  obtain ⟨K,hK,ha⟩ := hc.lower
  have hw (n : ℕ) := mul_pos hK (hc.positive n)
  have hk : ¬Summable (fun n => (2:ℝ)^n * (K * w n)) := by
    intro ht
    apply hs
    convert ht.mul_left K⁻¹ using 1
    ext n
    field_simp
  obtain ⟨P,hp,he⟩ := make_policy F hc.nonempty hw hk
  exact ⟨P,hp,he.resolves hc.regular hc.near hw ha⟩

theorem recovery (hc : Cycles F I w) :
    (∃ P : Policy, legal I P ∧ stable F P) ↔ ¬Summable (fun n => (2:ℝ)^n * w n) := by
  constructor
  · exact fun ⟨_,hp,hs⟩ => necessary hc hp hs.exact
  intro hn
  obtain ⟨P,hp,he⟩ := (resolution hc).mpr hn
  exact ⟨P,hp,he.reliable.stable hc.regular hc.flat hp hc.near⟩

theorem classification (hc : Cycles F I w) :
    ((∃ P : Policy, legal I P ∧ exactRead F P) ↔ ¬Summable (fun n => (2:ℝ)^n * w n)) ∧
    ((∃ P : Policy, legal I P ∧ stable F P) ↔ ¬Summable (fun n => (2:ℝ)^n * w n)) := by
  refine ⟨⟨fun ⟨_,hp,he⟩ => necessary hc hp he,?_⟩,recovery hc⟩
  intro hs
  obtain ⟨P,hp,he⟩ := (recovery hc).mpr hs
  exact ⟨P,hp,he.exact⟩

theorem reschedule (hc : Cycles F I w) (hσ : Tendsto σ atTop atTop) :
    Cycles F (I ∘ σ) (w ∘ σ) := by
  obtain ⟨U,hu,hU⟩ := hc.upper
  obtain ⟨L,hl,hL⟩ := hc.lower
  exact ⟨hc.regular,hc.flat,(fun _ => hc.nonempty _),
    (fun s hs => hσ.eventually (hc.near s hs)),(fun _ => hc.positive _),
    ⟨U,hu,hσ.eventually hU⟩,L,hl,(fun C hC b hb => hσ.eventually (hL C hC b hb))⟩

theorem criterion (hσ : Tendsto σ atTop atTop) :
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ exactRead envelope P) ↔
      ¬Summable (fun j => (2:ℝ)^j / ((σ j:ℝ)+1)^4)) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ stable envelope P) ↔
      ¬Summable (fun j => (2:ℝ)^j / ((σ j:ℝ)+1)^4)) := by
  simpa only [Function.comp_apply,capacity,inv_pow,div_eq_mul_inv] using
    classification (reschedule envelope_cycles hσ)

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
A restriction on the order of the cells matters. If their order may be fixed again before probing, any infinite sequence that runs out to infinity admits stable feedback.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {w : ℕ → ℝ} {I : ℕ → Set ℝ} {σ : ℕ → ℕ}

theorem swap_subsequences {i j : ℕ → ℕ} (hi : StrictMono i) (hj : StrictMono j)
    (h : ∀ a b, i a ≠ j b) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧ ∀ n, p (j n) = i n := by
  classical
  let f := fun n => if hl : n ∈ range i then j hl.choose
    else if hr : n ∈ range j then i hr.choose else n
  have ha (n : ℕ) : f (i n) = j n := by
    have hh : i n ∈ range i := ⟨n,rfl⟩
    unfold f
    rw [dite_eq_left hh,hi.injective hh.choose_spec]
  have hb (n : ℕ) : f (j n) = i n := by
    have hh : j n ∈ range j := ⟨n,rfl⟩
    have hv : j n ∉ range i := fun ⟨a,he⟩ => h a n he
    unfold f
    rw [dite_eq_right hv,dite_eq_left hh,hj.injective hh.choose_spec]
  have hc : Function.Involutive f := by
    intro x
    by_cases h₁ : x ∈ range i
    · obtain ⟨n,rfl⟩ := h₁
      rw [ha,hb]
    by_cases h₂ : x ∈ range j
    · obtain ⟨n,rfl⟩ := h₂
      rw [hb,ha]
    have hx : f x = x := by unfold f; rw [dite_eq_right h₁,dite_eq_right h₂]
    rw [hx,hx]
  exact ⟨hc.toPerm f,hc,hb⟩

theorem credit_permutation (hw : ∀ n, 0 < w n) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧
      ¬Summable (fun n => (2:ℝ)^n * w (p n)) := by
  have stage (k : ℕ) : ∃ n > k, 1 < (2:ℝ)^n * w k := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const (hw k)
    exact ((eventually_gt_atTop k).and (ht.eventually (eventually_gt_atTop 1))).exists
  choose L hL hL' using stage
  let i : ℕ → ℕ := fun n => Nat.rec 0 (fun _ x => L x + 1) n
  let j := fun n => L (i n)
  have he (n) : i (n+1) = j n + 1 := rfl
  have h₁ (n) : i n < j n := hL (i n)
  have h₂ (n) : j n < i (n+1) := by rw [he]; omega
  have hm := strictMono_nat_of_lt_succ (f := i) fun n => (h₁ n).trans (h₂ n)
  have hn := strictMono_nat_of_lt_succ (f := j) fun n => (h₂ n).trans (h₁ (n+1))
  have hs (a b : ℕ) : i a ≠ j b := by
    rcases le_or_gt a b with h|h
    · exact ((hm.monotone h).trans_lt (h₁ b)).ne
    exact ((h₂ b).trans_le (hm.monotone (Nat.succ_le_of_lt h))).ne'
  obtain ⟨p,hp,hq⟩ := swap_subsequences hm hn hs
  refine ⟨p,hp,fun hu => ?_⟩
  obtain ⟨n,hn'⟩ := ((hu.tendsto_atTop_zero.comp hn.tendsto_atTop).eventually
    (gt_mem_nhds zero_lt_one)).exists
  change (2:ℝ)^j n * w (p (j n)) < 1 at hn'
  rw [hq] at hn'
  exact hn'.not_ge (hL' _).le

theorem reorder (hc : Cycles F I w) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧
      ∃ P : Policy, legal (I ∘ p) P ∧ stable F P := by
  obtain ⟨p,hp,hv⟩ := credit_permutation hc.positive
  exact ⟨p,hp,(recovery (reschedule hc p.injective.nat_tendsto_atTop)).mpr hv⟩

theorem arbitrary_sparse (hσ : Tendsto σ atTop atTop) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧
      ∃ P : Policy, legal (cell ∘ σ ∘ p) P ∧ stable envelope P :=
  reorder (reschedule envelope_cycles hσ)

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The last query in each range captures the feedback density even when period indices are not monotone. For sorted queries this reduces to the cumulative number of bits.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {σ : ℕ → ℕ} {j k : ℕ}

def hits (σ : ℕ → ℕ) (k : ℕ) (i : ℕ) := ∀ j ≥ i, 2^k ≤ σ j

theorem hits_exists (hσ : Tendsto σ atTop atTop) (k : ℕ) : ∃ i, hits σ k i :=
  eventually_atTop.mp (hσ.eventually (eventually_ge_atTop (2^k)))

open Classical in
def depthAt (hσ : Tendsto σ atTop atTop) (k : ℕ) : ℕ := Nat.find (hits_exists hσ k)

theorem at_depth (hσ : Tendsto σ atTop atTop) (k : ℕ) :
    hits σ k (depthAt hσ k) := by
  classical
  exact Nat.find_spec (hits_exists hσ k)

theorem depth_le (hσ : Tendsto σ atTop atTop) (hh : hits σ k j) :
    depthAt hσ k ≤ j := by
  classical
  exact Nat.find_min' (hits_exists hσ k) hh

theorem last_in_band (hσ : Tendsto σ atTop atTop) (he : depthAt hσ k = j+1) :
    σ j < 2^k := by
  by_contra! h
  have hh : hits σ k j := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact h
    exact at_depth hσ k i (by rw [he]; exact hi)
  have := depth_le hσ hh
  omega

theorem count_sorted (hσ : Tendsto σ atTop atTop) (hm : Monotone σ) (k j : ℕ) :
    j < depthAt hσ k ↔ σ j < 2^k := by
  constructor
  · intro h
    by_contra! hh
    exact h.not_ge (depth_le hσ fun i hi => hh.trans (hm hi))
  exact fun h => lt_of_not_ge fun hn => h.not_ge (at_depth hσ k j hn)

def layers (σ : ℕ → ℕ) (p : ℕ × ℕ) : ℝ :=
  if σ p.2 < 2^p.1 then (2:ℝ)^p.2 * (1/16:ℝ)^p.1 else 0

theorem layers_nonneg (σ : ℕ → ℕ) : 0 ≤ layers σ := by
  intro p
  unfold layers
  split <;> simp only [Pi.zero_apply] <;> positivity

def limitPrice (hσ : Tendsto σ atTop atTop) (k : ℕ) :=
  (2:ℝ)^(depthAt hσ k) * (1/16:ℝ)^k

theorem row_finite (hσ : Tendsto σ atTop atTop) (k : ℕ) :
    ∀ j ∉ Finset.range (depthAt hσ k), layers σ (k,j) = 0 := by
  intro j hj
  have hh := at_depth hσ k j (le_of_not_gt (fun hl => hj (Finset.mem_range.mpr hl)))
  simp [layers,hh.not_gt]

theorem row_upper (hσ : Tendsto σ atTop atTop) (k : ℕ) :
    ∑' j, layers σ (k,j) ≤ limitPrice hσ k := by
  rw [tsum_eq_sum (row_finite hσ k)]
  calc
    _ ≤ ∑ j ∈ Finset.range (depthAt hσ k), (2:ℝ)^j*(1/16:ℝ)^k := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold layers
      split
      · exact le_rfl
      positivity
    _ ≤ _ := by
      rw [← Finset.sum_mul,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
      norm_num [limitPrice]

theorem row_lower (hσ : Tendsto σ atTop atTop) (k : ℕ) :
    limitPrice hσ k ≤ (1/16:ℝ)^k + 2*(∑' j, layers σ (k,j)) := by
  unfold limitPrice
  cases h : depthAt hσ k with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (tsum_nonneg (fun _ => layers_nonneg σ _)))
  | succ j =>
    have hl' : Summable (fun i => layers σ (k,i)) := summable_of_ne_finset_zero (row_finite hσ k)
    have hv : ∑ i ∈ ({j} : Finset ℕ), layers σ (k,i) ≤ ∑' i, layers σ (k,i) :=
      hl'.sum_le_tsum _ (fun i _ => layers_nonneg σ (k,i))
    rw [Finset.sum_singleton] at hv
    have hh := last_in_band hσ h
    have hl : (2:ℝ)^j * (1/16:ℝ)^k ≤ ∑' i, layers σ (k,i) := by
      rw [show (2:ℝ)^j * (1/16:ℝ)^k = layers σ (k,j) by simp [layers,hh]]
      exact hv
    rw [pow_succ]
    linarith [show 0 ≤ (1/16:ℝ)^k by positivity]

theorem rows_summable (hσ : Tendsto σ atTop atTop) :
    Summable (layers σ) ↔ Summable (limitPrice hσ) := by
  rw [summable_prod_of_nonneg (layers_nonneg σ)]
  constructor
  · intro h
    exact Summable.of_nonneg_of_le (fun i => by unfold limitPrice; positivity)
      (row_lower hσ) ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
        (by norm_num)).add (h.2.mul_left (2:ℝ)))
  intro h
  exact ⟨(fun k => summable_of_ne_finset_zero (row_finite hσ k)),
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => layers_nonneg σ _)) (row_upper hσ) h⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Interchange a positive series over periods and queries. The cost of the j-th query is comparable with 2^j divided by the fourth power of the period index.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {σ : ℕ → ℕ} {j k : ℕ}

def firstBand (n : ℕ) := Nat.clog 2 (n+1)

theorem firstBand_le {n k : ℕ} : firstBand n ≤ k ↔ n < 2^k :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

theorem firstBand_upper (n : ℕ) : (2:ℕ)^firstBand n ≤ 2*(n+1) := by
  cases h : firstBand n with
  | zero => simp; omega
  | succ k =>
    have hv : 2^k ≤ n := le_of_not_gt fun hh =>
      (show ¬ firstBand n ≤ k by omega) (firstBand_le.mpr hh)
    rw [pow_succ]
    omega

theorem band_bounds (n : ℕ) :
    ((n:ℝ)+1)^4 ≤ (16:ℝ)^firstBand n ∧
    (16:ℝ)^firstBand n ≤ 16*((n:ℝ)+1)^4 := by
  have hh : (2:ℝ)^firstBand n ≤ 2*((n:ℝ)+1) := by exact_mod_cast firstBand_upper n
  have hl : (n:ℝ)+1 ≤ (2:ℝ)^firstBand n := by
    exact_mod_cast (show n+1 ≤ 2^firstBand n from firstBand_le.mp le_rfl)
  rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
  constructor <;> gcongr

theorem col_tail (σ : ℕ → ℕ) (j : ℕ) :
    (fun k => layers σ (k + firstBand (σ j),j)) =
      (fun k => (2:ℝ)^j*(1/16:ℝ)^firstBand (σ j)*(1/16:ℝ)^k) := by
  funext k
  have hj := firstBand_le.mp (Nat.le_add_left (firstBand (σ j)) k)
  simp only [layers,ite_eq_left hj]
  rw [pow_add]
  ring

theorem col_summable (σ : ℕ → ℕ) (j : ℕ) : Summable (fun k => layers σ (k,j)) := by
  rw [← summable_nat_add_iff (firstBand (σ j))]
  rw [col_tail]
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).mul_left _

theorem col_price (σ : ℕ → ℕ) (j : ℕ) :
    (∑' k, layers σ (k,j)) = ((2:ℝ)^j / (16:ℝ)^firstBand (σ j)) * (16/15) := by
  have hi : ∑ k ∈ Finset.range (firstBand (σ j)), layers σ (k,j) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hv := firstBand_le.not.mp (Finset.mem_range.mp hk).not_ge
    simp [layers,hv]
  rw [← (col_summable σ j).sum_add_tsum_nat_add (firstBand (σ j)),hi,zero_add,col_tail,
    tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num),div_pow,one_pow]
  ring

theorem columns_summable (σ : ℕ → ℕ) :
    Summable (layers σ) ↔ Summable (fun j => (2:ℝ)^j / ((σ j:ℝ)+1)^4) := by
  have hs : Summable (layers σ) ↔ Summable (fun j => ∑' k, layers σ (k,j)) := by
    have hh := summable_prod_of_nonneg
      (show 0 ≤ (layers σ ∘ Equiv.prodComm ℕ ℕ) from fun p => layers_nonneg σ _)
    rw [(Equiv.prodComm ℕ ℕ).summable_iff] at hh
    exact hh.trans (and_iff_right (col_summable σ))
  rw [hs]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.mul_left (15:ℝ))
    rw [col_price]
    have hn := (band_bounds (σ n)).2
    field_simp
    linarith
  intro h
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => layers_nonneg σ _))
    (fun n => ?_) (h.mul_right (16/15:ℝ))
  rw [col_price]
  have hn := (band_bounds (σ n)).1
  gcongr

theorem dyadic_criterion (hσ : Tendsto σ atTop atTop) :
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ exactRead envelope P) ↔
      ¬Summable (limitPrice hσ)) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ stable envelope P) ↔
      ¬Summable (limitPrice hσ)) := by
  rw [← rows_summable hσ,columns_summable]
  exact criterion hσ

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The period may itself depend on all preceding answers. Split the remaining budget equally between a node's two successors. The total price paid over the whole truncated tree is bounded by the initial budget.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {K : ℝ} {A : Bits}

def bill (F : ℝ → ℝ) (t : ℝ) := if 0 < t then widthRatio F t else 0

def finiteBill (F : ℝ → ℝ) (P : Policy) (A : Bits) :=
  Tendsto (phase P A) atTop (𝓝[>] (0:ℝ)) ∧
  Summable (fun n => (2:ℝ)^n * bill F (phase P A n))

def balance (F : ℝ → ℝ) (P : Policy) (K : ℝ) : ∀ n : ℕ, (Fin n → Bool) → ℝ
  | 0, _ => K
  | n+1, z₀ =>
    let y : Fin n → Bool := fun i => z₀ i.castSucc
    max 0 ((balance F P K n y - bill F (P n y))/2)

def paid (F : ℝ → ℝ) (P : Policy) (K : ℝ) (n : ℕ) (v : Fin n → Bool) :=
  min (balance F P K n v) (bill F (P n v))

def ledger (F : ℝ → ℝ) (P : Policy) (K : ℝ) (n : ℕ) :=
  ∑ v : Fin n → Bool, balance F P K n v

def layerCost (F : ℝ → ℝ) (P : Policy) (K : ℝ) (n : ℕ) :=
  ∑ v : Fin n → Bool, paid F P K n v

theorem bill_pos (hf : Alternates F) (t : ℝ) : 0 ≤ bill F t := by
  unfold bill
  split
  · exact (width_pos hf (by assumption)).le
  exact le_rfl

theorem balance_pos (hK : 0 ≤ K) (F : ℝ → ℝ) (P : Policy) (v : Fin n → Bool) :
    0 ≤ balance F P K n v := by
  cases n with
  | zero => exact hK
  | succ n => rw [balance]; exact le_max_left _ _

theorem paid_pos (hf : Alternates F) (hK : 0 ≤ K) (P : Policy) (v : Fin n → Bool) :
    0 ≤ paid F P K n v :=
  le_min (balance_pos hK _ _ _) (bill_pos hf _)

theorem layerCost_pos (hf : Alternates F) (hK : 0 ≤ K) (P : Policy) (n : ℕ) :
    0 ≤ layerCost F P K n :=
  Finset.sum_nonneg fun _ _ => paid_pos hf hK _ _

theorem ledger_step (F : ℝ → ℝ) (P : Policy) (K : ℝ) (n : ℕ) :
    ledger F P K (n+1) + layerCost F P K n = ledger F P K n := by
  have he (v : Bool × (Fin n → Bool)) :
      balance F P K (n+1) ((Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) v) =
        max 0 ((balance F P K n v.2 - bill F (P n v.2))/2) := by
    have hh : (fun i : Fin n =>
        (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) v i.castSucc) = v.2 := by
      funext i
      simp [Fin.snocEquiv_apply]
    rw [balance]
    dsimp only
    rw [hh]
  unfold ledger layerCost
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (balance F P K (n+1))]
  simp_rw [he]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold paid
  dsimp only
  rcases le_total (balance F P K n v) (bill F (P n v)) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : (balance F P K n v-bill F (P n v))/2 ≤ 0)]
    ring
  rw [min_eq_right h,max_eq_right (by linarith : 0 ≤ (balance F P K n v-bill F (P n v))/2)]
  ring

theorem summable_ledger (hf : Alternates F) (P : Policy) (hK : 0 ≤ K) :
    Summable (layerCost F P K) := by
  apply summable_of_sum_range_le (layerCost_pos hf hK P) (c := ledger F P K 0)
  intro n
  have he : (∑ i ∈ Finset.range n, layerCost F P K i) + ledger F P K n = ledger F P K 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_assoc,add_comm (layerCost F P K n),ledger_step,ih]
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => balance_pos hK _ _ _)) he

theorem balance_path (F : ℝ → ℝ) (P : Policy) (A : Bits) (K : ℝ) (n : ℕ) :
    K ≤ (∑ i ∈ Finset.range n, (2:ℝ)^i * bill F (phase P A i)) +
      2^n * balance F P K n (previous A n) := by
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    have hv : (balance F P K n (previous A n) - bill F (phase P A n))/2 ≤
        balance F P K (n+1) (previous A (n+1)) := by
      rw [balance]
      exact le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left hv (show (0:ℝ)≤2^n by positivity)
    rw [Finset.sum_range_succ,pow_succ]
    linarith

theorem finiteBill.paid_all (hf : Alternates F) (hp : finiteBill F P A) :
    ∃ K : ℕ, ∀ n, paid F P K n (previous A n) = bill F (phase P A n) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (∑' n, (2:ℝ)^n * bill F (phase P A n))
  refine ⟨K,fun n => ?_⟩
  have hh := hp.2.sum_le_tsum (Finset.range (n+1))
    (fun i _ => mul_nonneg (by positivity) (bill_pos hf _))
  rw [Finset.sum_range_succ] at hh
  have hv := (hh.trans hK.le).trans (balance_path F P A K n)
  exact min_eq_right (le_of_mul_le_mul_left (le_of_add_le_add_left hv)
    (show (0:ℝ)<2^n by positivity))

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The exceptional densities form a single null set for the entire tree. The exceptional set does not depend on the unknown amplitude or the answer errors.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {K : ℝ} {A : Bits}

def cover (F : ℝ → ℝ) (P : Policy) (K r : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ v, Icc (levelRatio F (P n v) - r * paid F P K n v)
    (levelRatio F (P n v) + r * paid F P K n v)

theorem volume_cover (hf : Alternates F) (P : Policy) (hK : 0 ≤ K) (hr : 0 ≤ r) (n : ℕ) :
    volume (cover F P K r n) ≤ ENNReal.ofReal ((2*r) * layerCost F P K n) := by
  unfold cover
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype,layerCost,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (by positivity) (paid_pos hf hK _ _))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.volume_Icc]
  exact le_of_eq (by congr 1; ring)

theorem cover_rare (hf : Alternates F) (P : Policy) :
    ∀ᵐ q : ℝ, ∀ K m : ℕ, ∀ᶠ n in atTop, q ∉ cover F P K m n := by
  apply ae_all_iff.mpr
  intro K
  apply ae_all_iff.mpr
  intro m
  rw [ae_iff]
  have hv : volume (limsup (cover F P K m) atTop) = 0 := by
    apply measure_limsup_atTop_eq_zero
    have hh := (summable_ledger hf P (Nat.cast_nonneg K)).mul_left (2*(m:ℝ))
    exact ((tsum_le_tsum (f := fun n => volume (cover F P K m n))
      (g := fun n => ENNReal.ofReal ((2*(m:ℝ))*layerCost F P K n))
      (volume_cover hf P (Nat.cast_nonneg K) (Nat.cast_nonneg m))).trans_lt
      hh.tsum_ofReal_lt_top).ne
  apply measure_mono_null _ hv
  intro q hq
  rw [mem_limsup_iff_frequently_mem]
  exact hq

theorem price_miss (hf : Alternates F) (P : Policy) :
    ∀ᵐ q : ℝ, ∀ A : Bits, finiteBill F P A →
      ∀ b : ℝ, ∀ᶠ h in Filter.map (phase P A) atTop, threshold F q h ∉ Ioo 0 b := by
  filter_upwards [cover_rare hf P] with q hq A hA b
  obtain ⟨K,hK⟩ := hA.paid_all hf
  obtain ⟨k,hk⟩ := exists_nat_gt (|b|+4*q^2)
  rw [eventually_map]
  filter_upwards [hA.1.eventually self_mem_nhdsWithin,hq K k] with n hn hv hi
  change 0 < phase P A n at hn
  apply hv
  refine mem_iUnion.mpr ⟨previous A n,?_⟩
  have hy := width_pos hf hn
  have h₁ := hi.1
  have h₂ := hi.2
  unfold threshold at h₁ h₂
  rw [← sub_lt_iff_lt_add,lt_div_iff₀ hy] at h₁
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hy] at h₂
  have he₁ := mul_le_mul_of_nonneg_right (show 4*q^2 ≤ k by linarith [abs_nonneg b]) hy.le
  have he₂ := mul_le_mul_of_nonneg_right (show b-4*q^2 ≤ k by
      linarith [le_abs_self b,sq_nonneg q]) hy.le
  rw [hK,bill,ite_eq_left hn]
  exact ⟨by unfold phase at *; linarith,by unfold phase at *; linarith⟩

theorem path_countable (hf : Alternates F) (hz : pulse F 0 = 0) (P : Policy) :
    ∀ᵐ q : ℝ, {A : Bits | finiteBill F P A ∧ ∃ c > (0:ℝ), admissible F P q c A}.Countable := by
  filter_upwards [price_miss hf P] with q hq
  refine (words_countable P (Seen q 1 F)).mono ?_
  rintro A ⟨hA,c,hc,hu⟩
  have he := (lost_interval hf hz hA.1 hc zero_lt_one (by positivity) (by positivity)
    (show c^2 < 2+c^2 by linarith) (show (1:ℝ)^2 < 2+c^2 by nlinarith)
    (hq A hA _)).1
  rw [eventually_map] at he
  filter_upwards [hu,he] with n hn hv
  exact hn.trans hv

theorem path_necessity (hf : Alternates F) (hz : pulse F 0 = 0) (hs : exactRead F P) :
    ∀ᵐ q : ℝ, 0 ≤ q →
      {c : ℝ | 0 < c ∧ finiteBill F P (replies P (Seen q c F))}.Countable := by
  filter_upwards [path_countable hf hz P] with q hq he
  have hm : MapsTo (fun c => replies P (Seen q c F))
      {c : ℝ | 0 < c ∧ finiteBill F P (replies P (Seen q c F))}
      {A : Bits | finiteBill F P A ∧ ∃ c > (0:ℝ), admissible F P q c A} := fun c h =>
    ⟨h.2,c,h.1,Eventually.of_forall (replies_correct _ _)⟩
  exact hm.countable_of_injOn (fun c hc d hd hj => (hs q he c hc.1 q he d hd.1 hj).2) hq

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The actual sequence of periods can depend on previous answers. The benchmark is required only on honest traces, up to a constant allowed to depend on each trace.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {K : ℝ} {A : Bits} {σ τ : ℕ → ℕ}

theorem dominated {f g : ℕ → ℝ} (hf : Summable f) (hg : ∀ n, 0 ≤ g n)
    (hu : ∀ᶠ n in atTop, g n ≤ f n) : Summable g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hu
  apply (summable_nat_add_iff N).mp
  exact Summable.of_nonneg_of_le (fun _ => hg _) (fun n => hN _ (Nat.le_add_left N n))
    ((summable_nat_add_iff N).mpr hf)

def cellPath (P : Policy) (A : Bits) (σ : ℕ → ℕ) :=
  Tendsto σ atTop atTop ∧ ∀ᶠ n in atTop, phase P A n ∈ cell (σ n)

def weighted (σ : ℕ → ℕ) (n : ℕ) := (2:ℝ)^n / ((σ n:ℝ)+1)^4

theorem weighted_nonneg (σ : ℕ → ℕ) (n : ℕ) : 0 ≤ weighted σ n := by
  unfold weighted
  positivity

theorem cellPath.near (h : cellPath P A σ) : Tendsto (phase P A) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_def.mpr fun s hs => ?_
  exact ((h.1.eventually (cell_near s hs)).and h.2).mono fun _ ht => ht.1 ht.2

theorem cellPath.bill_iff (hs : cellPath P A σ) :
    finiteBill envelope P A ↔ Summable (weighted σ) := by
  let L := lowerMass 3/6 * ((2*Real.pi)⁻¹)^4
  let H := (lowerMass 1)⁻¹ * (Real.pi⁻¹)^4
  have hp : 0 < L := by
    have := lowerMass_pos 3
    unfold L
    positivity
  have he (n : ℕ) : weighted σ n = 2^n * capacity (σ n) := by
    rw [weighted,capacity,inv_pow,div_eq_mul_inv]
  constructor
  · intro hb
    refine dominated (hb.2.mul_left L⁻¹) (weighted_nonneg σ) ?_
    filter_upwards [hs.2] with n hn
    rw [he,bill,ite_eq_left (cell_pos hn),le_inv_mul_iff₀ hp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (width_capacity hn).1 (by positivity)
  intro h
  refine ⟨hs.near,dominated (h.mul_left H)
    (fun n => mul_nonneg (by positivity) (bill_pos alternate_envelope _)) ?_⟩
  filter_upwards [hs.2] with n hn
  rw [he,bill,ite_eq_left (cell_pos hn),mul_left_comm H]
  exact mul_le_mul_of_nonneg_left (width_capacity hn).2 (by positivity)

theorem almost_every_path (hs : exactRead envelope P) :
    ∀ᵐ q : ℝ, 0 ≤ q →
      {c : ℝ | 0 < c ∧ ∃ τ, cellPath P (replies P (Seen q c envelope)) τ ∧
        Summable (weighted τ)}.Countable := by
  filter_upwards [path_necessity alternate_envelope envelope_jet hs] with q hq h
  refine (hq h).mono ?_
  rintro c ⟨hc,τ,hτ,ht⟩
  exact ⟨hc,hτ.bill_iff.mpr ht⟩

def respects (σ : ℕ → ℕ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ c > (0:ℝ), ∃ τ,
    cellPath P (replies P (Seen q c envelope)) τ ∧
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, (σ n:ℝ)+1 ≤ K*((τ n:ℝ)+1)

theorem faster (hs : Summable (weighted σ))
    (hu : ∀ᶠ n in atTop, (σ n:ℝ)+1 ≤ K*((τ n:ℝ)+1)) :
    Summable (weighted τ) := by
  refine dominated (hs.mul_left (K^4)) (weighted_nonneg τ) ?_
  filter_upwards [hu] with n hn
  have hv := pow_le_pow_left₀ (by positivity) hn 4
  rw [mul_pow] at hv
  unfold weighted
  field_simp
  linarith

theorem respects.necessary (hu : respects σ P) (hs : exactRead envelope P) :
    ¬Summable (weighted σ) := by
  intro hn
  have hm := ae_iff.mp (almost_every_path hs)
  have hc := measure_mono_null (s := Ioo (0:ℝ) 1) (by
    intro q hq hh
    have hi : (Ioo (0:ℝ) 1).Countable := by
      refine (hh hq.1.le).mono ?_
      intro c hc
      obtain ⟨τ,hτ,K,_,hκ⟩ := hu q hq.1.le c hc.1
      exact ⟨hc.1,τ,hτ,faster hn hκ⟩
    have hv := hi.measure_zero volume
    simp at hv) hm
  simp at hc

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The weak request of exact recovery along individually bounded honest trajectories and the strong request of fixed-period stable feedback have the same feasibility criterion. The last query below each dyadic cutoff determines the logarithmic endpoint.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {σ : ℕ → ℕ} {P : Policy} {α K : ℝ}

theorem fixed_respects (hσ : Tendsto σ atTop atTop) (hp : legal (cell ∘ σ) P) :
    respects σ P := fun _ _ _ _ =>
  ⟨σ,⟨hσ,Eventually.of_forall fun _ => hp _ _⟩,1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩

theorem adaptive_budget (hσ : Tendsto σ atTop atTop) :
    ((∃ P : Policy, respects σ P ∧ exactRead envelope P) ↔ ¬Summable (weighted σ)) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ stable envelope P) ↔ ¬Summable (weighted σ)) ∧
    (Summable (weighted σ) ↔ Summable (limitPrice hσ)) := by
  refine ⟨⟨fun ⟨_,hu,hs⟩ => hu.necessary hs,?_⟩,(criterion hσ).2,
    (columns_summable σ).symm.trans (rows_summable hσ)⟩
  intro hn
  obtain ⟨P,hp,hs⟩ := (criterion hσ).2.mpr hn
  exact ⟨P,fixed_respects hσ hp,hs.exact⟩

def drift (hσ : Tendsto σ atTop atTop) (α : ℝ) (k : ℕ) :=
  ((depthAt hσ k:ℝ) - 4*(k:ℝ)) + α * Real.log ((k:ℝ)+1) / Real.log 2

theorem price_decomposition (hσ : Tendsto σ atTop atTop) (α : ℝ) (k : ℕ) :
    limitPrice hσ k = Real.exp (drift hσ α k * Real.log 2) * ((k:ℝ)+1)^(-α) := by
  have hh : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  have hl : Real.log (limitPrice hσ k) =
      drift hσ α k * Real.log 2 + Real.log ((k:ℝ)+1) * -α := by
    unfold limitPrice drift
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Real.log_div (by norm_num) (by norm_num),Real.log_one,
      show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    push_cast
    field_simp
    ring
  rw [Real.rpow_def_of_pos (by positivity),← Real.exp_add,← hl,Real.exp_log]
  unfold limitPrice
  positivity

theorem drift_bound (hσ : Tendsto σ atTop atTop)
    (hh : ∀ᶠ k in atTop, |drift hσ α k| ≤ K) :
    Summable (limitPrice hσ) ↔ 1 < α := by
  let f := fun k : ℕ => ((k:ℝ)+1)^(-α)
  have he : Summable f ↔ 1 < α := by
    simpa [f] using (summable_nat_add_iff (f := fun n => (n:ℝ)^(-α)) 1).trans
      Real.summable_nat_rpow
  rw [← he]
  have hp := Real.log_pos (by norm_num : (1:ℝ)<2)
  constructor
  · intro hs
    refine dominated (hs.mul_left (Real.exp (K * Real.log 2))) (fun _ => by unfold f; positivity) ?_
    filter_upwards [hh] with k hk
    unfold f
    rw [price_decomposition hσ α,← mul_assoc,← Real.exp_add]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [Real.one_le_exp_iff]
    nlinarith [(abs_le.mp hk).1]
  intro hs
  refine dominated (hs.mul_left (Real.exp (K*Real.log 2)))
    (fun _ => by unfold limitPrice; positivity) ?_
  filter_upwards [hh] with k hk
  unfold f
  rw [price_decomposition hσ α]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mp hk).2 hp.le)) (by positivity)

theorem critical_logarithm (hσ : Tendsto σ atTop atTop)
    (hh : ∀ᶠ k in atTop, |drift hσ α k| ≤ K) :
    ((∃ P : Policy, respects σ P ∧ exactRead envelope P) ↔ α ≤ 1) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ stable envelope P) ↔ α ≤ 1) := by
  obtain ⟨he,hs,hb⟩ := adaptive_budget hσ
  rw [he,hs,hb,drift_bound hσ hh,not_lt]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
No algebraically special receiver phases are needed. It suffices to approximate two scalar functions on each open period from the right, from any dense set.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P Q : Policy} {ι : Type*} {l : Filter ι} {ρ : ι → ℕ}
    {f₁ f₂ : ι → ℝ} {S : Set ℝ} {σ : ℕ → ℕ}

def aligned (F : ℝ → ℝ) (n : ℕ) (s t : ℝ) :=
  |threshold F 0 t - threshold F 0 s| < 1 / ((n:ℝ)+1) ∧
  |threshold F 1 t - threshold F 1 s| < 1 / ((n:ℝ)+1)

theorem round_cell (hf : Alternates F) (hd : Dense S) (n : ℕ) (hh : h ∈ cell m) :
    ∃ t ∈ cell m, t ∈ S ∧ aligned F n h t := by
  have he (q : ℝ) : ∀ᶠ t in 𝓝[>] h, |threshold F q t - threshold F q h| < 1 / ((n:ℝ)+1) := by
    have hc := (threshold_cont hf q).continuousAt (Ioi_mem_nhds (cell_pos hh))
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi h))) _ (by positivity :
        (0:ℝ) < 1/((n:ℝ)+1)))
  have hu : ∀ᶠ t in 𝓝[>] h, t < (marker m)⁻¹ :=
    (eventually_lt_nhds hh.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,hS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hu.and ((he 0).and (he 1)))
  obtain ⟨t,ht,ht'⟩ := hd.exists_between hx
  obtain ⟨hu',he'⟩ := hS ht'
  exact ⟨t,⟨hh.1.trans ht'.1.le,hu'⟩,ht,he'⟩

theorem alignment (hρ : Tendsto ρ l atTop)
    (he : ∀ᶠ x in l, aligned F (ρ x) (f₁ x) (f₂ x)) (q : ℝ) :
    Tendsto (fun x => threshold F q (f₂ x) - threshold F q (f₁ x)) l (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hρ
  have ha (r : ℝ) (hr : r = 0 ∨ r = 1) :
      Tendsto (fun x => threshold F r (f₂ x) - threshold F r (f₁ x)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε),he] with x hx h'
    rw [Real.dist_eq,sub_zero]
    rcases hr with rfl|rfl
    · exact h'.1.trans hx
    exact h'.2.trans hx
  have hm := ((ha 0 (.inl rfl)).const_mul (1-q)).add ((ha 1 (.inr rfl)).const_mul q)
  rw [mul_zero,mul_zero,add_zero] at hm
  refine hm.congr' (Eventually.of_forall fun x => ?_)
  unfold threshold
  ring

theorem legal.round (hp : legal (cell ∘ σ) P) (hd : Dense S) (hf : Alternates F) :
    ∃ Q : Policy, legal (cell ∘ σ) Q ∧ (∀ n v, Q n v ∈ S) ∧ calibratedChange F P Q := by
  have he (n : ℕ) (v : Fin n → Bool) := round_cell hf hd n (hp n v)
  choose Q hQ hs hh using he
  refine ⟨Q,hQ,hs,?_⟩
  intro A q
  exact alignment (ρ := id) tendsto_id
    (Eventually.of_forall (fun n => hh n (previous A n))) q

theorem dense_recovery (hσ : Tendsto σ atTop atTop) (hd : Dense S) :
    (∃ P : Policy, legal (cell ∘ σ) P ∧ (∀ n v, P n v ∈ S) ∧ resolves envelope P) ↔
      ¬Summable (weighted σ) := by
  have hc := reschedule envelope_cycles hσ
  constructor
  · rintro ⟨P,hp,_,hr⟩
    exact (criterion hσ).2.mp ⟨P,hp,hr.reliable.stable hc.regular hc.flat hp hc.near⟩
  intro hn
  obtain ⟨P,hp,hr⟩ := (resolution hc).mpr (by
    change ¬Summable (fun n => (2:ℝ)^n / ((σ n:ℝ)+1)^4) at hn
    simpa only [capacity,Function.comp_apply,inv_pow,div_eq_mul_inv] using hn)
  obtain ⟨Q,hQ,ht,he⟩ := hp.round hd alternate_envelope
  exact ⟨Q,hQ,ht,hr.transfer he⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Exact indistinguishability for the normalized threshold comparison with possibly different tolerances on the two tapes. The lower bound is for that comparison model and does not assert an underlying physical clock disturbance.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {P : Policy} {A : Bits} {α β κ : ℝ}

def inBand (F : ℝ → ℝ) (P : Policy) (q c ε : ℝ) (A : Bits) :=
  boundsAbove F P q (c^2+ε) A ∧ boundsBelow F P q (c^2-ε) A

def overlap (F : ℝ → ℝ) (P : Policy) (q c α r d β : ℝ) :=
  ∃ A B : Bits, inBand F P q c α A ∧ inBand F P r d β B ∧ A =ᶠ[atTop] B

theorem inBand_zero : inBand F P q c 0 A ↔ calibrated F P q c A := by
  simp [inBand,calibrated]

theorem inBand_of_perturbed (hf : Alternates F) (hz : pulse F 0 = 0)
    (hc : 0 < c) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] (0:ℝ)))
    (ha : ∀ᶠ n in atTop, A n = true ↔ Seen q c F (t n))
    (he : ∀ b > ε, ∀ᶠ n in atTop,
      |threshold F q (t n) - threshold F q (phase P A n)| ≤ b) :
    inBand F P q c ε A := by
  constructor
  · intro a h
    obtain ⟨b,hb,hb'⟩ := exists_between (show ε < a-c^2 by linarith)
    filter_upwards [ha,he b hb,ht.eventually
      (above hf hz hc (show c^2 < a-b by linarith) q)] with n hn hm hv hh hh'
    exact hv (by linarith [(abs_le.mp hm).1]) (hn.mp hh')
  intro a h
  obtain ⟨b,hb,hb'⟩ := exists_between (show ε < c^2-a by linarith)
  filter_upwards [ha,he b hb,ht.eventually
    (below hf hz hc (show a+b < c^2 by linarith) q)] with n hn hm hv hh
  exact hn.mpr (hv (by linarith [(abs_le.mp hm).2]))

theorem inBand_of_middle (F : ℝ → ℝ) (P : Policy) (q : ℝ)
    (hl : c^2-α ≤ κ) (hh : κ ≤ c^2+α) :
    inBand F P q c α (replies P (fun h => threshold F q h < κ)) := by
  let O := fun h => threshold F q h < κ
  constructor
  · intro a h
    exact Eventually.of_forall (fun n hv hn => (replies_correct P O n |>.mp hn).not_ge
      ((hh.trans h.le).trans hv))
  intro b h
  exact Eventually.of_forall (fun n hv => (replies_correct P O n).mpr
    (hv.trans_lt (h.trans_le hl)))

theorem overlap_of_gap (F : ℝ → ℝ) (P : Policy) (q : ℝ)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hh : |c^2-d^2| ≤ α+β) :
    overlap F P q c α q d β := by
  let k := max (c^2-α) (d^2-β)
  have hc : k ≤ c^2+α := max_le (by linarith) (by linarith [(abs_le.mp hh).1])
  have hd : k ≤ d^2+β := max_le (by linarith [(abs_le.mp hh).2]) (by linarith)
  exact ⟨_,_,inBand_of_middle F P q (le_max_left _ _) hc,
    inBand_of_middle F P q (le_max_right _ _) hd,EventuallyEq.rfl⟩

theorem resolves.overlap_iff (hp : resolves F P) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    overlap F P q c α r d β ↔ q = r ∧ |c^2-d^2| ≤ α+β := by
  constructor
  · rintro ⟨A,B,hu,hv,he⟩
    have hh : ¬ Before q (c^2+α) r (d^2-β) :=
      fun ho => hp _ hq _ (by positivity) _ _ ho A B hu.1 hv.2 he
    have hh' : ¬ Before r (d^2+β) q (c^2-α) :=
      fun ho => hp _ hr _ (by positivity) _ _ ho B A hv.1 hu.2 he.symm
    have hqr : q = r := le_antisymm (le_of_not_gt (fun h => hh' (Or.inl h)))
      (le_of_not_gt (fun h => hh (Or.inl h)))
    have h₁ := le_of_not_gt (fun h => hh' (Or.inr ⟨hqr.symm,h⟩))
    have h₂ := le_of_not_gt (fun h => hh (Or.inr ⟨hqr,h⟩))
    exact ⟨hqr,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rintro ⟨rfl,h⟩
  exact overlap_of_gap F P _ ha hb h

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The dense-phase reduction also applies to the scheduled lists, without feedback.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {S : Set ℝ} {budget : ℕ → ℕ} {u v : Checks budget}

theorem round_planned (hf : Alternates F) (hd : Dense S) (hu : fits cell u) :
    ∃ v : Checks budget, fits cell v ∧ (∀ n i, v n i ∈ S) ∧
      (∀ n i, aligned F n (u n i) (v n i)) := by
  have he (n) (i : Fin (budget n)) := round_cell hf hd n (hu n i)
  choose v hv hs hh using he
  exact ⟨v,hv,hs,hh⟩

theorem transfer_samples (hu : universalSamples F (schedule u))
    (hh : ∀ n i, aligned F n (u n i) (v n i)) :
    universalSamples F (schedule v) := by
  intro q hq a ha b hb
  obtain ⟨x,hx,hx'⟩ := exists_between hb
  obtain ⟨y,hy,hy'⟩ := exists_between hx'
  let X := Σ n, Fin (budget n)
  let p := fun z : X => z.1
  let G := fun z : X => u z.1 z.2
  let H := fun z : X => v z.1 z.2
  have hm := alignment (F := F) (f₁ := G) (f₂ := H)
    (tendsto_comap (f := p) (x := atTop)) (Eventually.of_forall fun z => hh z.1 z.2) q
  have hn := eventually_comap.mp (hm.eventually
    (Ioo_mem_nhds (sub_neg.mpr hx) (sub_pos.mpr hy')))
  rw [frequently_schedule]
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp hn
  obtain ⟨n,hn,i,hi⟩ := frequently_schedule.mp
    (hu q hq x (ha.trans hx) y hy) (max M N)
  have he : threshold F q (v n i) - threshold F q (u n i) ∈ Ioo (a-x) (b-y) :=
    hM n (le_of_max_le_left hn) ⟨n,i⟩ rfl
  exact ⟨n,le_of_max_le_right hn,i,
    by linarith [hi.1,he.1],by linarith [hi.2,he.2]⟩

theorem dense_planned (hd : Dense S) (budget : ℕ → ℕ) :
    (∃ u : Checks budget, fits cell u ∧ (∀ n i, u n i ∈ S) ∧
      orders envelope (schedule u)) ↔ ¬Summable (fun n => (budget n:ℝ) / ((n:ℝ)+1)^4) := by
  rw [← (envelope_criterion budget).1]
  constructor
  · rintro ⟨u,hu,_,ho⟩
    exact ⟨u,hu,ho⟩
  rintro ⟨u,hu,ho⟩
  obtain ⟨v,hv,hs,he⟩ := round_planned alternate_envelope hd hu
  have hh {u : Checks budget} (h : fits cell u) :=
    (sample_classification alternate_envelope envelope_jet (h.approach cell_near)).1
  exact ⟨v,hv,hs,(hh hv).mpr (transfer_samples ((hh hu).mp ho) he)⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
The sparse strictly increasing schedule 2^(j/m)+j succeeds exactly at m ≥ 4, including equality.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {m : ℕ} {σ : ℕ → ℕ} {S : Set ℝ}

def stride (m j : ℕ) := (2:ℕ)^(j/m) + j

theorem stride_sorted (m : ℕ) : StrictMono (stride m) := by
  intro i j h
  have hh : 2^(i/m) ≤ (2:ℕ)^(j/m) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h.le)
  unfold stride
  omega

theorem four_lower (hm : 4 ≤ m) (n : ℕ) :
    (1/6^4:ℝ) ≤ weighted (stride m) n := by
  have hd : n < 4*((n/4)+1) := by omega
  have hu : n/4 < 2^(n/4) := Nat.lt_two_pow_self
  have hh := Nat.div_le_div_left hm (by norm_num : 0 < 4)
      (a := n)
  have he : (2:ℕ)^(n/m) ≤ 2^(n/4) := Nat.pow_le_pow_right (by decide) hh
  have hw : (stride m n:ℝ)+1 ≤ 6*(2:ℝ)^(n/4) := by
    exact_mod_cast (show stride m n + 1 ≤ 6*(2:ℕ)^(n/4) by unfold stride; omega)
  have hr : ((stride m n:ℝ)+1)^4 ≤ 6^4 * (2:ℝ)^n := by
    have ht := pow_le_pow_left₀ (by positivity) hw 4
    rw [mul_pow,← pow_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self n 4)) (by norm_num))
  rw [weighted,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem three_upper (hm : 0 < m) (hm' : m < 4) (n : ℕ) :
    weighted (stride m) n ≤ 8*(4/5:ℝ)^n := by
  have h₀ : n/3 ≤ n/m := Nat.div_le_div_left (by omega : m ≤ 3) hm
  have hs : (2:ℝ)^(n/3) ≤ (stride m n:ℝ)+1 := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h₀
    exact_mod_cast (show (2:ℕ)^(n/3) ≤ stride m n + 1 by unfold stride; omega)
  have hl : (2:ℝ)^n ≤ 8*(4/5:ℝ)^n * ((2:ℝ)^(n/3))^4 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0:ℕ)) (by positivity)
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ (4/5)^3) n
    rw [mul_pow,mul_pow,← pow_mul (4/5:ℝ),Nat.mul_comm n 3]
    rw [← pow_mul (4/5:ℝ)] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
    rw [div_pow,one_pow]
    field_simp
    rw [← pow_mul,← pow_mul,
      show (8:ℝ)^3 = 2^9 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [weighted,div_le_iff₀ (by positivity)]
  exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity))

theorem stride_price (hm : 0 < m) :
    ¬Summable (weighted (stride m)) ↔ 4 ≤ m := by
  constructor
  · intro hn
    by_contra! h
    exact hn (Summable.of_nonneg_of_le (weighted_nonneg _) (three_upper hm h)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5)
        (by norm_num)).mul_left (8:ℝ)))
  intro h hs
  obtain ⟨n,hn⟩ := (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/6^4))).exists
  exact hn.not_ge (four_lower h _)

theorem stride_criterion (hm : 0 < m) (hd : Dense S) :
    ((∃ P : Policy, respects (stride m) P ∧ exactRead envelope P) ↔ 4 ≤ m) ∧
    ((∃ P : Policy, legal (cell ∘ stride m) P ∧ (∀ n v, P n v ∈ S) ∧
      resolves envelope P) ↔ 4 ≤ m) := by
  have ht := (stride_sorted m).tendsto_atTop
  exact ⟨(adaptive_budget ht).1.trans (stride_price hm),
    (dense_recovery ht hd).trans (stride_price hm)⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end

/-!
Unified comparison. One observation is the existence of the given four-event binary pattern on a whole prescribed receiver plane.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r s k x y ε : ℝ} {M N : Mat 2} {D E G H X Y J C W : Tide}
  {f F g : ℝ → ℝ} {n m : ℕ} {U V R S : ℝ → Tide}

namespace Feedback


variable {σ : ℕ → ℕ} {S : Set ℝ}

def exactBands (F : ℝ → ℝ) (P : Policy) :=
  ∀ q ≥ (0:ℝ), ∀ r ≥ (0:ℝ), ∀ α ≥ (0:ℝ), ∀ β ≥ (0:ℝ), ∀ c d : ℝ,
    overlap F P q c α r d β ↔ q = r ∧ |c^2-d^2| ≤ α+β

/-- The same budget is necessary for error-free readings with flexible honest paths and
sufficient for a fixed-period protocol with any dense menu and exact band separation. -/
theorem feedback_criterion (hσ : Tendsto σ atTop atTop) (hd : Dense S) :
    ((∃ P : Policy, respects σ P ∧ exactRead envelope P) ↔ ¬Summable (weighted σ)) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ (∀ n v, P n v ∈ S) ∧ stable envelope P ∧
      exactBands envelope P) ↔ ¬Summable (weighted σ)) ∧
    (Summable (weighted σ) ↔ Summable (limitPrice hσ)) := by
  obtain ⟨hl,hu,hb⟩ := adaptive_budget hσ
  refine ⟨hl,⟨?_,?_⟩,hb⟩
  · rintro ⟨P,hp,_,he,_⟩
    exact hu.mp ⟨P,hp,he⟩
  intro hn
  obtain ⟨P,hp,ht,hr⟩ := (dense_recovery hσ hd).mpr hn
  exact ⟨P,hp,ht,hr.reliable.stable alternate_envelope envelope_jet hp
    (reschedule envelope_cycles hσ).near,
    fun _ hq _ hr' _ ha _ hb' _ _ => hr.overlap_iff hq hr' ha hb'⟩

theorem order_matters :
    (¬ ∃ P : Policy, respects (stride 3) P ∧ exactRead envelope P) ∧
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧
      ∃ P : Policy, legal (cell ∘ stride 3 ∘ p) P ∧ stable envelope P := by
  have hh := (adaptive_budget (stride_sorted 3).tendsto_atTop).1
  exact ⟨fun h => (by decide : ¬4 ≤ 3) ((stride_price (by decide : 0 < 3)).mp (hh.mp h)),
    arbitrary_sparse (stride_sorted 3).tendsto_atTop⟩

theorem receiver_dichotomy (budget : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
    ((∃ u : Checks budget, fits cell u ∧ (∀ n i, u n i ∈ range ((↑) : ℚ → ℝ)) ∧
      orders envelope (schedule u)) ↔ ¬Summable (fun n => (budget n:ℝ) / ((n:ℝ)+1)^4)) ∧
    ((∃ P : Policy, legal (cell ∘ σ) P ∧ (∀ n v, P n v ∈ range ((↑) : ℚ → ℝ)) ∧
      stable envelope P ∧ exactBands envelope P) ↔
      ¬Summable (fun n => (2:ℝ)^n / ((σ n:ℝ)+1)^4)) :=
  ⟨dense_planned Rat.denseRange_cast budget,(feedback_criterion hσ Rat.denseRange_cast).2.1⟩

end Feedback

end Gravity.Plane.Grid.Amplitude
end
