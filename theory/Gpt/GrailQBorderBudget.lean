import Gpt.GrailQBandTheorem

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

/-- Signed time is unrestricted. The two arguments are natural logarithms
of the inner and outer absolute times. -/
def bracket (l r : ℝ) := zone (exp (r-l)) (exp l)
def cost (S : Tensor) (l r : ℝ) := window S (exp (r-l)) (exp l)

/-- Uniformly bounded mean mass on some arbitrarily long log-time intervals. -/
def Budget (S : Tensor) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ l r : ℝ, 0 ≤ l ∧ T ≤ r-l ∧ cost S l r ≤ C*(r-l)

lemma mem_bracket : t ∈ bracket l r ↔ exp l ≤ |t| ∧ |t| ≤ exp r := by
  simp [bracket,zone,←Real.exp_add]

lemma cost_nonneg (S : Tensor) (l r : ℝ) : 0 ≤ cost S l r := window_nonneg _ _ _

lemma bill_cmp (S : Tensor) (t : ℝ) (hl : l ≤ u₀) (hr : u₁ ≤ r) :
    (bracket u₀ u₁).indicator (totalMass S) t ≤
      (bracket l r).indicator (totalMass S) t := by
  by_cases ht : t ∈ bracket u₀ u₁
  · have hb := mem_bracket.mp ht
    have hu := mem_bracket.mpr
      ⟨(Real.exp_le_exp.mpr hl).trans hb.1,hb.2.trans (Real.exp_le_exp.mpr hr)⟩
    rw [indicator_of_mem ht,indicator_of_mem hu]
  rw [indicator_of_notMem ht]
  exact indicator_nonneg (fun _ _ => total_nonneg _ _) _

lemma cost_mono (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hl : l ≤ u₀) (hr : u₁ ≤ r) : cost S u₀ u₁ ≤ cost S l r :=
  integral_mono (bill_int h ho hp _ _) (bill_int h ho hp _ _)
    (fun t => bill_cmp S t hl hr)

lemma disjoint_cost (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hl : l ≤ u₁) (hi : u₀ < u₁) (hr : u₀ ≤ r) :
    cost S l u₀ + cost S u₁ r ≤ cost S l r := by
  unfold cost window
  rw [←integral_add (bill_int h ho hp _ _) (bill_int h ho hp _ _)]
  apply integral_mono ((bill_int h ho hp _ _).add (bill_int h ho hp _ _))
    (bill_int h ho hp _ _)
  intro t
  change (bracket l u₀).indicator (totalMass S) t + (bracket u₁ r).indicator (totalMass S) t ≤ _
  by_cases ht : t ∈ bracket l u₀
  · have he : t ∉ bracket u₁ r := fun hs =>
      (Real.exp_lt_exp.mpr hi).not_ge ((mem_bracket.mp hs).1.trans (mem_bracket.mp ht).2)
    rw [indicator_of_notMem he,add_zero]
    exact bill_cmp _ _ le_rfl hr
  rw [indicator_of_notMem ht,zero_add]
  exact bill_cmp _ _ hl le_rfl

lemma cheap (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hk : 0 < K) (hC : 0 < A) (hl : 2*(2*K+1) ≤ r-l)
    (hh : cost S l r ≤ A*(r-l)) :
    ∃ x : ℝ, l ≤ x-K ∧ x+K ≤ r ∧ cost S (x-K) (x+K) ≤ 3*A*(2*K+1) := by
  by_contra! hn
  let d := 2*K+1
  have hd : 0 < d := by unfold d; positivity
  have he (n : ℕ) (hL : (n:ℝ)*d ≤ r-l) : (n:ℝ)*(3*A*d) ≤ cost S l (l+n*d) := by
    induction n with
    | zero => simpa using cost_nonneg S l l
    | succ n ih =>
      push_cast at hL ⊢
      specialize ih (by linarith)
      let x := l+(n+1:ℝ)*d-K
      have ha : x-K = l+n*d+1 := by unfold x d; ring
      have hb : x+K = l+(n+1:ℝ)*d := by unfold x; ring
      have hc : l ≤ x-K := by rw [ha]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hd.le]
      have ht := hn x hc (by rw [hb]; linarith)
      have hs := disjoint_cost h ho hp hc
        (show l+(n:ℝ)*d < x-K by linarith) (show l+(n:ℝ)*d ≤ x+K by linarith)
      rw [hb] at ht hs
      change 3*A*d < _ at ht
      linarith
  let n := ⌊(r-l)/d⌋₊
  have hs : (n:ℝ)*d ≤ r-l := (le_div_iff₀ hd).mp (Nat.floor_le (by
    exact div_nonneg (by linarith) hd.le))
  have hg : r-l < ((n:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hc := (he n hs).trans ((cost_mono h ho hp le_rfl (show l+(n:ℝ)*d ≤ r by
    linarith)).trans hh)
  change 2*d ≤ _ at hl
  nlinarith [mul_lt_mul_of_pos_left (show r-l < 3*((n:ℝ)*d) by linarith) hC]

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

structure Panel (S : Tensor) (K C T : ℝ) where
  left : ℝ
  right : ℝ
  late : T ≤ left-K
  span : T ≤ right-left
  first : cost S (left-K) (left+K) ≤ C
  last : cost S (right-K) (right+K) ≤ C
  paid : cost S (left-K) (right+K) ≤ C*(right-left)

lemma Budget.panels (hw : Budget S) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (hk : 0 < K) : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, Nonempty (Panel S K C T) := by
  obtain ⟨A,hA,hf⟩ := hw
  refine ⟨max (3*(8*A)*(2*K+1)) (2*A),lt_max_of_lt_right (by positivity),fun T => ?_⟩
  obtain ⟨l,r,hl,hr,hu⟩ := hf (8*(2*(2*K+1)+|T|))
  let w := (r-l)/8
  have hw : 2*(2*K+1) ≤ w := by unfold w; linarith [abs_nonneg T]
  have hw' : 0 < w := by linarith
  have ht : T ≤ w := by unfold w; linarith [le_abs_self T]
  have hm (x : ℝ) (hx : l ≤ x) (hx' : x+w ≤ r) :
      cost S x (x+w) ≤ (8*A)*(x+w-x) := by
    refine (cost_mono h ho hp hx hx').trans (hu.trans ?_)
    unfold w
    exact le_of_eq (by ring)
  obtain ⟨x,hx,hx',hb⟩ := cheap h ho hp hk (by positivity : 0 < 8*A)
    (show 2*(2*K+1) ≤ (l+w)+w-(l+w) by linarith)
    (hm _ (by linarith) (by unfold w at *; linarith))
  obtain ⟨y,hy,hy',hc⟩ := cheap h ho hp hk (by positivity : 0 < 8*A)
    (show 2*(2*K+1) ≤ (r-w)+w-(r-w) by linarith)
    (hm _ (by unfold w at *; linarith) (by linarith))
  have hs : 4*w ≤ y-x := by unfold w at *; linarith
  refine ⟨⟨x,y,by linarith,by linarith,hb.trans (le_max_left ..),hc.trans (le_max_left ..),?_⟩⟩
  refine (cost_mono h ho hp (by linarith : l ≤ x-K) (by linarith : y+K ≤ r)).trans
    (hu.trans ((le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)))))
  unfold w at hs
  nlinarith [mul_le_mul_of_nonneg_left hs hA.le]

def BoundedWindows (S : Tensor) :=
  ∀ A : ℝ, 1 < A → ∃ B : ℝ, 0 < B ∧ ∃ᶠ R in atTop, window S A R ≤ B

lemma Budget.bounded (hw : Budget S) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    BoundedWindows S := by
  intro A hA
  have ha := zero_lt_one.trans hA
  obtain ⟨C,hC,hp'⟩ := hw.panels h ho hp (K := log A / 2) (half_pos (Real.log_pos hA))
  refine ⟨C,hC,frequently_atTop.mpr ?_⟩
  intro T
  obtain ⟨P⟩ := hp' T
  refine ⟨exp (P.left - log A/2), P.late.trans ?_,?_⟩
  · linarith [Real.add_one_le_exp (P.left-log A/2)]
  have he := P.first
  rw [cost,show P.left+log A/2-(P.left-log A/2) = log A by ring,Real.exp_log ha] at he
  exact he

lemma BoundedWindows.below (hw : BoundedWindows S) : Below S 2 := by
  intro A hA ε hε T
  obtain ⟨B,hB,hf⟩ := hw A hA
  obtain ⟨R,hR,hh⟩ := (hf.and_eventually
    ((eventually_ge_atTop T).and (eventually_gt_atTop (B/ε)))).exists
  have hr := (by positivity : 0 < B/ε).trans hh.2
  have he := mul_lt_mul_of_pos_left (hR.trans_lt ((div_lt_iff₀ hε).mp hh.2))
    (sq_pos_of_pos hr)
  exact ⟨R,hh.1,by linarith⟩

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

lemma link_cost (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c)
    (l r x : ℝ) : cost S l r ≤ cost S l x + cost S x r := by
  unfold cost window
  rw [←integral_add (bill_int h ho hp _ _) (bill_int h ho hp _ _)]
  apply integral_mono (bill_int h ho hp _ _)
    ((bill_int h ho hp _ _).add (bill_int h ho hp _ _))
  intro t
  change (bracket l r).indicator (totalMass S) t ≤
    (bracket l x).indicator (totalMass S) t + (bracket x r).indicator (totalMass S) t
  have hn (a b : ℝ) : 0 ≤ (bracket a b).indicator (totalMass S) t :=
    indicator_nonneg (fun _ _ => total_nonneg _ _) _
  by_cases ht : t ∈ bracket l r
  · rw [indicator_of_mem ht]
    rcases le_total |t| (exp x) with he|he
    · rw [indicator_of_mem (mem_bracket.mpr ⟨(mem_bracket.mp ht).1,he⟩)]
      exact le_add_of_nonneg_right (hn _ _)
    · rw [indicator_of_mem (mem_bracket.mpr ⟨he,(mem_bracket.mp ht).2⟩)]
      exact le_add_of_nonneg_left (hn _ _)
  rw [indicator_of_notMem ht]
  exact add_nonneg (hn _ _) (hn _ _)

lemma of_order (hw : Order S 0) (h : C1 S) (ho : Outer S c L) (hp : 0 ≤ c) :
    Budget S := by
  obtain ⟨C,hC,hf⟩ := hw (exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)
  obtain ⟨l,hl,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_forall_ge_atTop.mpr hf))).exists
  have hc (x : ℝ) (hx : l ≤ x) : cost S x (x+1) ≤ C := by
    simpa [cost] using hb (exp x) (Real.exp_le_exp.mpr hx)
  have he (n : ℕ) : cost S l (l+n+1) ≤ C*(n+1:ℝ) := by
    induction n with
    | zero => simpa using hc l le_rfl
    | succ n ih =>
      push_cast
      rw [← add_assoc l]
      refine (link_cost h ho hp _ _ (l+n+1)).trans ?_
      linarith [hc (l+n+1) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])]
  refine ⟨C,hC,fun T => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact ⟨l,l+n+1,hl,by linarith, by rw [show l+n+1-l = (n:ℝ)+1 by ring];exact he n⟩

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}
open Gravity.QEI.Band

lemma integrable_of_sparse {g : ℝ → Vel → ℝ} {f : Vel → ℝ} {P : ℝ}
    (hc : Continuous f) (hg : ∀ R, Continuous (g R))
    (he : ∀ z, ∀ᶠ R in atTop, g R z = f z)
    (hd : ∃ᶠ R in atTop, (∫⁻ z, ‖g R z‖ₑ) ≤ ENNReal.ofReal P) : Integrable f := by
  have he' (z : Vel) : liminf (fun R : ℝ => ‖g R z‖ₑ) atTop = ‖f z‖ₑ := by
    have hu : Tendsto (fun R => ‖g R z‖ₑ) atTop (𝓝 ‖f z‖ₑ) := by
      exact (tendsto_const_nhds (x := ‖f z‖ₑ)).congr'
        ((he z).mono fun _ hz => by simp only [hz])
    exact hu.liminf_eq
  refine ⟨hc.aestronglyMeasurable,?_⟩
  have hf := lintegral_liminf_le (μ := (volume : Measure Vel))
    (u := (atTop : Filter ℝ)) (f := fun R z => ‖g R z‖ₑ)
    (fun R => (hg R).measurable.eNorm)
  simp_rw [he'] at hf
  exact (hf.trans (liminf_le_of_frequently_le' hd)).trans_lt ENNReal.ofReal_lt_top

lemma bounded_integrable (ho : Outer S c L) (hp₀ : 0 ≤ c) (hl : 0 ≤ L) (h : C1 S) (hc : Conserved S)
    (hp : v ∈ Patch S) (hh : BoundedWindows S) : Integrable (rayMoment S 0 v) := by
  obtain ⟨B,A,hB,hA,hp'⟩ := shell_times hp.1 ho hp₀ hl
    (span_le rest_lt)
  obtain ⟨M,hm,hb⟩ := slope_cap
  obtain ⟨C,hC,hc'⟩ := hh A hA
  let f := fun R => cutoff S v (B*R)
  have hg (R : ℝ) : Continuous (f R) := by
    have hu : Continuous (fun z : Vel => (B*R)⁻¹ • z) := by fun_prop
    exact ((shield_smooth 0).continuous.comp hu).mul (rayMoment_smooth h hp.1 0).continuous
  have he (z : Vel) : ∀ᶠ R in atTop, f R z = rayMoment S 0 v z := by
    filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (norm3 z)] with R hr hz
    have hu := le_mul_of_one_le_left (zero_le_one.trans hr) hB
    have hf : norm3 ((B*R)⁻¹ • z) ≤ 1 := by
      rw [norm3_mul,abs_inv,abs_of_pos ((zero_lt_one.trans_le hr).trans_le hu),
        inv_mul_le_iff₀ ((zero_lt_one.trans_le hr).trans_le hu),mul_one]
      exact hz.trans hu
    unfold f cutoff
    rw [shield_core hf,one_mul]
  let P := 144*M*(A+3)*C
  have hd : ∃ᶠ R in atTop, (∫⁻ z, ‖f R z‖ₑ) ≤ ENNReal.ofReal P := by
    apply (hc'.and_eventually (eventually_ge_atTop (1:ℝ))).mono
    rintro R ⟨hu,hr⟩
    have hbr := le_mul_of_one_le_left (zero_le_one.trans hr) hB
    have ht := (zero_lt_one.trans_le hr).trans_le hbr
    refine (cutoff_budget h hc hp ht).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (loss_bound h ho hp₀ hp.1 hm hb hA hr hbr
      (fun z => hp' R 0 z hr (by simpa using zero_le_one.trans hr))).trans ?_
    have ht' : window S A R ≤ C := hu
    have ha := zero_lt_one.trans hA
    have hm' := zero_lt_one.trans_le hm
    exact mul_le_mul_of_nonneg_left ht' (by positivity)
  exact integrable_of_sparse (rayMoment_smooth h hp.1 0).continuous hg he hd

end Gravity.QEI.Border
