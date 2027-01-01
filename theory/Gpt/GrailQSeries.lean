import Gpt.GrailQExpense
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Blockwise absorption, with no global derivative term. Two bounds
on the length of the negative support pay for the two terms separately. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

lemma lump_both {f : ℝ → ℝ} (hi : Integrable f) (hp : 0 ≤ a) (hq : 0 ≤ b)
    (h : ∀ x, f x ≤ a+b) (h₁ : L ≤ U) (h₂ : x ≤ y)
    (hs : ∀ z, f z ≠ 0 → z ∈ Icc L U ∧ z ∈ Icc x y) :
    (∫ z, f z) ≤ (U-L)*a+(y-x)*b := by
  by_cases hn : ∀ z, f z = 0
  · simp only [hn,integral_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hp) (mul_nonneg (sub_nonneg.mpr h₂) hq)
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  have hw (z) (hz : f z ≠ 0) : z ∈ Icc (max L x) (min U y) := by
    obtain ⟨⟨hl,hu⟩,⟨hx,hy⟩⟩ := hs z hz
    exact ⟨max_le hl hx,le_min hu hy⟩
  have he := hw z hz
  refine (lump hi h (he.1.trans he.2) hw).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (sub_le_sub (min_le_left _ _) (le_max_left _ _)) hp) (mul_le_mul_of_nonneg_right
      (sub_le_sub (min_le_right _ _) (le_max_right _ _)) hq)

def credit (R : ℝ) (g : ℝ → ℝ) := ∫ u, shelf R u * (g u)^2

lemma credit_pos (R : ℝ) (g : ℝ → ℝ) : 0 ≤ credit R g :=
  integral_nonneg (fun _ => mul_nonneg (pulse_pos _) (sq_nonneg _))

lemma point (hg : Test g) (hR : 0 < R) (hx : x ∈ Icc R (2*R)) :
    (g x)^2 ≤ (128/R)*credit R g + 65536*R^3*expense g R (10*R) := by
  have hp := (shelf_smooth R).continuous
  have hl : ∀ t, 0 ≤ shelf R t := fun _ => pulse_pos _
  obtain ⟨y,hy,hy'⟩ := small_point hg hp hl (by linarith : 4*R ≤ 5*R)
    (t := 1) (fun u hu => (shelf_full hR ⟨hu.1,by linarith [hu.2]⟩).ge)
  obtain ⟨z,hz,hz'⟩ := small_point hg hp hl (by linarith : 7*R ≤ 8*R)
    (t := 1) (fun u hu => (shelf_full hR ⟨by linarith [hu.1],hu.2⟩).ge)
  have he : (g x)^2 ≤ 64*((g y)^2+(g z)^2)+8192*(2*R)^3*expense g R (10*R) := by
    apply local_interp hg _ _ _ (by positivity)
    · rw [abs_le]
      constructor <;> linarith [hy.1,hy.2,hx.1,hx.2]
    · rw [abs_le]
      constructor <;> linarith [hz.1,hz.2,hx.1,hx.2]
    · exact le_trans (by linarith [hz.1,hy.2]) (le_abs_self _)
    · exact ⟨hx.1,by linarith [hx.2]⟩
    · exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  apply le_of_mul_le_mul_left _ hR
  unfold credit
  rw [mul_add R,← mul_assoc R (128/R),mul_div_cancel₀ _ hR.ne']
  linarith only [mul_le_mul_of_nonneg_left he hR.le,hy',hz']

def debit (R b δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  peak R x * cross R (b+δ*x) * (g x)^2

lemma debit_int (hg : Test g) (R b δ : ℝ) : Integrable (debit R b δ g) :=
  hg.weighted ((peak_smooth R).continuous.mul ((cross_smooth R).continuous.comp
    (show Continuous (fun x : ℝ => b+δ*x) by fun_prop)))

lemma debit_budget (hg : Test g) (hR : 0 < R) (hd : 0 < δ) (b : ℝ) :
    (∫ u, debit R b δ g u) ≤ 128*credit R g + 262144*(R/δ)*expense g R (10*R) := by
  have h₁ := mul_nonneg (by positivity : 0 ≤ 128/R) (credit_pos R g)
  have h₂ := mul_nonneg (by positivity : 0 ≤ 65536*R^3) (expense_pos g R (10*R))
  have hs (u : ℝ) (hu : debit R b δ g u ≠ 0) :
      u ∈ Icc R (2*R) ∧ u ∈ Icc ((-2/R^2-b)/δ) ((2/R^2-b)/δ) := by
    have hh : cross R (b+δ*u) ≠ 0 := fun h => hu (by simp [debit,h])
    obtain ⟨hl,hr⟩ := abs_le.mp (cross_location hR hh)
    rw [← neg_div] at hl
    exact ⟨peak_location hR (fun h => hu (by simp [debit,h])),
      (div_le_iff₀ hd).mpr (by linarith),(le_div_iff₀ hd).mpr (by linarith)⟩
  have hf (u : ℝ) : debit R b δ g u ≤
      (128/R)*credit R g + 65536*R^3*expense g R (10*R) := by
    by_cases hz : debit R b δ g u = 0
    · exact hz.le.trans (add_nonneg h₁ h₂)
    unfold debit
    exact (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left
      (pulse_pos _) (pulse_top _)).trans (pulse_top _))).trans (point hg hR (hs u hz).1)
  have he := lump_both (debit_int hg R b δ) h₁ h₂ hf
    (by linarith : R ≤ 2*R) (by gcongr; norm_num : (-2/R^2-b)/δ ≤ (2/R^2-b)/δ) hs
  exact he.trans_eq (by field_simp; ring)

theorem block_budget (hg : Test g) (hR : 0 < R) (hd : 0 < δ) (b : ℝ) :
    -(1/δ)*expense g R (10*R) ≤ sample (block R) b δ g := by
  have he : sample (block R) b δ g =
      (1/R)*(credit R g - 1/1000000*(∫ u, debit R b δ g u)) := by
    unfold sample credit
    rw [← integral_const_mul,← integral_sub (hg.weighted (shelf_smooth R).continuous)
      ((debit_int hg R b δ).const_mul _),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    unfold block debit
    ring
  rw [he]
  apply le_of_mul_le_mul_left _ hR
  rw [← mul_assoc R (1/R),mul_div_cancel₀ _ hR.ne',one_mul]
  have hw := debit_budget hg hR hd b
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw,credit_pos R g, mul_nonneg (show 0 ≤ R*δ⁻¹ by positivity)
    (expense_pos g R (10*R))]

#print axioms block_budget

end Blocks
end Gravity.QEI

/-! Failure of the uniform first-order comparison yields arbitrarily
large separated scales at which every larger allowed radius is costly. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

structure Growth (B : ℕ → ℝ) : Prop where
  start : 1 ≤ B 0
  next : ∀ i, 10*B i < B (i+1)

def Admits (w : ℝ → ℝ) (κ c R : ℝ) : Prop :=
  ∀ z, 1/R^2 ≤ z → z ≤ κ → c/R ≤ w z

lemma radii (hh : ∀ d > 0, ∃ t, 0 < t ∧ t ≤ d ∧
    ∀ z, t ≤ z → z ≤ κ → c*√t < w z) (x : ℝ) :
    ∃ R, 1 ≤ R ∧ 10*x < R ∧ Admits w κ c R := by
  let A := max 1 (10*x+1)
  have ha : 1 ≤ A := le_max_left _ _
  have hx : 10*x+1 ≤ A := le_max_right _ _
  have hp : 0 < A := one_pos.trans_le ha
  obtain ⟨t,ht,hu,hw⟩ := hh (1/A^2) (by positivity)
  have hs : 0 < √t := by positivity
  have he : A ≤ 1/√t := by
    rw [le_div_iff₀ hs,mul_comm,← le_div_iff₀ hp]
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by rw [div_pow,one_pow]; exact hu⟩
  refine ⟨1/√t,ha.trans he,by linarith,?_⟩
  intro z hz hκ
  rw [div_pow,one_pow,Real.sq_sqrt ht.le,one_div_one_div] at hz
  rw [one_div,div_inv_eq_mul]
  exact (hw z hz hκ).le

theorem scales (h : ¬ Refined w) :
    ∃ c > 0, ∃ κ > 0, ∃ B, Growth B ∧ ∀ i, Admits w κ c (B i) := by
  unfold Refined at h
  push Not at h
  obtain ⟨c,κ,hc,hκ,hh⟩ := h
  choose F ha hb hf using radii hh
  let B : ℕ → ℝ := Nat.rec (F 0) (fun _ z => F z)
  refine ⟨c,hc,κ,hκ,B,⟨ha 0,fun _ => hb _⟩,?_⟩
  intro i
  cases i with
  | zero => exact hf 0
  | succ i => exact hf (B i)

lemma Growth.bound (h : Growth B) (i : ℕ) : (i:ℝ)+1 ≤ B i := by
  induction i with
  | zero => simpa using h.start
  | succ i hi =>
    rw [Nat.cast_succ]
    linarith [h.next i,show (0:ℝ) ≤ i by positivity]

lemma Growth.one (h : Growth B) (i : ℕ) : 1 ≤ B i :=
  le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (h.bound _)

lemma Growth.pos (h : Growth B) (i : ℕ) : 0 < B i := one_pos.trans_le (h.one _)

lemma Growth.mono (h : Growth B) : StrictMono B :=
  strictMono_nat_of_lt_succ (fun i => by linarith [h.pos i,h.next i])

lemma Growth.separated (h : Growth B) {i j : ℕ} (hij : i < j) : 10*B i < B j :=
  (h.next _).trans_le (h.mono.monotone hij)

lemma Growth.tendsto (h : Growth B) : Tendsto B atTop atTop := by
  apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
  intro i
  linarith [h.bound i]

lemma Growth.disjoint (h : Growth B) : Pairwise (fun i j =>
    Disjoint (Icc (B i) (10*B i)) (Icc (B j) (10*B j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hu hv
  rcases hij.lt_or_gt with he|he
  · exact (h.separated he).not_ge (hv.1.trans hu.2)
  exact (h.separated he).not_ge (hu.1.trans hv.2)

#print axioms scales
#print axioms Growth.disjoint

end Blocks
end Gravity.QEI

/-! Locally finite assembly and globally uniform longitudinal decay. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

def series (B : ℕ → ℝ) : Profile := fun u v => ∑' i, block (B i) u v

def first (B : ℕ → ℝ) (N : ℕ) : Profile :=
  fun u v => ∑ i ∈ Finset.range N, block (B i) u v

lemma Growth.absent (h : Growth B) (hu : ¬ ∃ i, u ∈ Icc (B i) (10*B i)) (v : ℝ) :
    series B u v = 0 := by
  have he (i : ℕ) : block (B i) u v = 0 :=
    block_off (h.pos i) (fun hi => hu ⟨i,hi⟩) _
  simp [series,he]

lemma Growth.present (h : Growth B) {i : ℕ} (hu : u ∈ Icc (B i) (10*B i)) (v : ℝ) :
    series B u v = block (B i) u v := by
  exact tsum_eq_single i fun j hj =>
    block_off (h.pos j) (Set.disjoint_left.mp (h.disjoint hj.symm) hu) _

lemma Growth.initial (h : Growth B) {N : ℕ} (hu : u < B N) (v : ℝ) :
    series B u v = first B N u v := by
  apply tsum_eq_sum
  intro i hi
  have hh : u < B i := hu.trans_le (h.mono.monotone (le_of_not_gt (Finset.mem_range.not.mp hi)))
  exact block_off (h.pos i) (fun hv => hh.not_ge hv.1) _

lemma Growth.decay (h : Growth B) (u v : ℝ) :
    (1+|u|)*|series B u v| ≤ 11 := by
  by_cases hu : ∃ i, u ∈ Icc (B i) (10*B i)
  · obtain ⟨i,hi⟩ := hu
    have hh := h.pos i
    rw [h.present hi,abs_of_pos (hh.trans_le hi.1)]
    refine (mul_le_mul_of_nonneg_left (block_bound hh u v)
      (by linarith [hi.1] : 0 ≤ 1+u)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hh]
    linarith [hi.2,h.one i]
  simp [h.absent hu]

theorem Growth.smooth (h : Growth B) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => series B z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  obtain ⟨N,hN⟩ := (h.tendsto.eventually (eventually_gt_atTop z.1)).exists
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => first B N p.1 p.2) :=
    ContDiff.sum (fun i _ => block_smooth _)
  apply (hf.contDiffAt (x := z)).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hN)] with p hp
  exact h.initial hp p.2

lemma block_uniform (hR : 0 < R) :
    UniformContinuous (fun z : ℝ × ℝ => block R z.1 z.2) := by
  have hs : HasCompactSupport (shelf R) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 2*R) (b := 10*R))
    intro u hu
    exact Ioo_subset_Icc_self (shelf_location hR hu)
  have hc : HasCompactSupport (fun z : ℝ × ℝ => peak R z.1 * cross R z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact (show IsCompact
      ((Icc R (2*R)) ×ˢ (Icc (-(2/R^2)) (2/R^2))) from isCompact_Icc.prod isCompact_Icc)
    intro z hz
    change peak R z.1 * cross R z.2 ≠ 0 at hz
    obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hz
    exact ⟨peak_location hR hp,abs_le.mp (cross_location hR hq)⟩
  have hs' := (hs.uniformContinuous_of_continuous (shelf_smooth _).continuous).comp
    (show UniformContinuous (fun z : ℝ × ℝ => z.1) from uniformContinuous_fst)
  have hc' := hc.uniformContinuous_of_continuous
    (((peak_smooth R).continuous.comp continuous_fst).mul
      ((cross_smooth R).continuous.comp continuous_snd))
  exact (@Real.uniformContinuous_const_mul (1/R)).comp
    (hs'.sub ((@Real.uniformContinuous_const_mul (1/1000000)).comp hc'))

lemma Growth.first_uniform (h : Growth B) (N : ℕ) :
    UniformContinuous (fun z : ℝ × ℝ => first B N z.1 z.2) := by
  induction N with
  | zero => simp [first,uniformContinuous_const]
  | succ N hi =>
    simp only [first,Finset.sum_range_succ]
    exact hi.add (block_uniform (h.pos N))

theorem Growth.uniform (h : Growth B) :
    UniformContinuous (fun z : ℝ × ℝ => series B z.1 z.2) := by
  have he : TendstoUniformly (fun N (p : ℝ × ℝ) => first B N p.1 p.2)
      (fun p => series B p.1 p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h.tendsto.eventually (eventually_gt_atTop (11/ε))] with N hN
    rintro ⟨u,v⟩
    by_cases hu : u < B N
    · simpa [h.initial hu] using hε
    have hu' := le_of_not_gt hu
    have hf : first B N u v = 0 := by
      refine Finset.sum_eq_zero fun i hi => block_off (h.pos i) ?_ _
      intro hx
      exact (h.separated (Finset.mem_range.mp hi)).not_ge (hu'.trans hx.2)
    change dist (series B u v) (first B N u v) < ε
    rw [hf,Real.dist_eq,sub_zero]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+|u|)
    refine (h.decay u v).trans_lt ?_
    have ht : 11/ε < 1+|u| := by linarith [le_abs_self u]
    exact (div_lt_iff₀ hε).mp ht
  exact he.uniformContinuous (Eventually.of_forall h.first_uniform).frequently

#print axioms Growth.smooth
#print axioms Growth.uniform

end Blocks
end Gravity.QEI
