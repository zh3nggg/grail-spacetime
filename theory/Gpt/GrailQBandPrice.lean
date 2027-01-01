import Gpt.GrailQBandTerm

/-! Only an annulus of times can contribute to the difference between
the conserved weight and its Taylor polynomial. The shell width gains
one full power of the radius in each Taylor step. -/

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma square_clock (v a b : Vel) (t : ℝ) :
    clock v a b t ^ 2 - oval v (b-a) =
      defect v * (t^2 - norm3 (b+t • v-a)^2) := by
  have he : a2 (b+t • v-a) = t^2*a2 v + a2 (b-a) + 2*t*dot v (b-a) := by
    rw [show b+t • v-a = t • v - (-(b-a)) by abel,
      a2_sub,a2_smul,Flux.dot_smul]
    have h₁ : a2 (-(b-a)) = a2 (b-a) := by rw [← norm3_sq,norm3_neg,norm3_sq]
    have h₂ : velDot v (-(b-a)) = -dot v (b-a) := by
      simp only [velDot,dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    rw [h₁,h₂]
    ring
  rw [norm3_sq,he,clock,oval,defect]
  ring

lemma Width.frame (hw : Width S L) (hv : a2 v < 1) (a : Vel)
    (hn : S (chart b v t) ≠ 0) :
    ((1-norm3 v)*|t| ≤ |clock v a b t|+width a L ∧
        |clock v a b t| ≤ 2*|t|+width a L) ∧
    ((1-norm3 v)*|t| ≤ norm3 (b-a)+width a L ∧
        norm3 (b-a) ≤ 2*|t|+width a L) := by
  have he := hw.time_span hv a (shear v (t,b)) hn
  rw [time_shear] at he
  refine ⟨he,?_⟩
  have hr : abs (norm3 (b+t • v-a)- |t|) ≤ width a L := hw.radii a (shear v (t,b)) hn
  rw [abs_le] at hr
  have h₁ := norm3_add (b-a) (t • v)
  have h₂ := norm3_add (b+t • v-a) (-(t • v))
  rw [show b-a+t • v=b+t • v-a by abel,norm3_mul] at h₁
  rw [show b+t • v-a + -(t • v)=b-a by abel,norm3_neg,norm3_mul] at h₂
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left ((norm3_small v).mpr hv).le (abs_nonneg t)]

def stretchA (v : Vel) := (10+4*span v)/(1-norm3 v)

lemma factor (hv : a2 v < 1) : 1 < stretchA v := by
  rw [stretchA,lt_div_iff₀ (sub_pos.mpr ((norm3_small v).mpr hv))]
  linarith [span_le hv,norm3_nonneg v]

lemma Width.annulus (hw : Width S L) (hv : a2 v < 1) (hn : S (chart b v t) ≠ 0)
    (hr : 0 < R) (ha : width a L ≤ R)
    (hp : clock v a b t^2/(4*R)^2 ∈ Icc (1:ℝ) 2 ∨
      markAt v a b (4*R) ∈ Icc (1:ℝ) 2) :
    t ∈ zone (stretchA v) R := by
  obtain ⟨h₁,h₂⟩ := hw.frame hv a hn
  have hs : 1 ≤ span v := span_le hv
  have hh : 0 < 4*R := by positivity
  have hm : 4*R ≤ |clock v a b t| ∧ |clock v a b t| ≤ 8*R ∨
      4*R ≤ norm3 (b-a) ∧ norm3 (b-a) ≤ 4*R*span v := by
    rcases hp with hp|hp
    · left
      obtain ⟨hl,hu⟩ := hp
      rw [le_div_iff₀ (sq_pos_of_pos hh)] at hl
      rw [div_le_iff₀ (sq_pos_of_pos hh)] at hu
      exact ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _),
        le_of_sq_le_sq (by rw [sq_abs]; nlinarith) (by positivity)⟩
    right
    obtain ⟨hl,hu⟩ := hp
    rw [markAt,le_div_iff₀ (sq_pos_of_pos hh)] at hl
    have hu' : oval v ((4*R)⁻¹ • (b-a)) ≤ 2 := by
      rw [oval_scale,inv_pow,←div_eq_inv_mul]
      exact hu
    have he := oval_bound hv hu'
    rw [norm3_mul,abs_inv,abs_of_pos hh,inv_mul_le_iff₀ hh] at he
    exact ⟨le_of_sq_le_sq (by rw [norm3_sq]; linarith [oval_le v (b-a)]) (norm3_nonneg _),he⟩
  refine ⟨by rcases hm with he|he <;> linarith,?_⟩
  rw [stretchA,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr ((norm3_small v).mpr hv))]
  rcases hm with he|he <;> linarith [mul_le_mul_of_nonneg_right hs hr.le]

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

def stretchB (v : Vel) := 2*stretchA v+1

lemma factor_pos (hv : a2 v < 1) : 0 < stretchB v := by
  unfold stretchB
  linarith [factor hv]

lemma Width.distance_bound (hw : Width S L) (hv : a2 v < 1)
    (hn : S (chart b v t) ≠ 0) (hr : 0 < R) (ha : width a L ≤ R)
    (ht : t ∈ zone (stretchA v) R) :
    |clock v a b t| ≤ stretchB v*R ∧
    |clock v a b t^2/(4*R)^2 - markAt v a b (4*R)| ≤
      (width a L * stretchB v) / R := by
  have hh : 2*|t| + width a L ≤ stretchB v*R := by
    unfold stretchB
    linarith [ht.2]
  refine ⟨(hw.frame hv a hn).1.2.trans hh,?_⟩
  let d := norm3 (b+t • v-a)
  have he : abs (d-|t|) ≤ width a L := hw.radii a (shear v (t,b)) hn
  have hp := width_nonneg hw a
  have hd : 0 ≤ d := norm3_nonneg _
  have h₁ : abs (|t| - d) ≤ width a L := by rwa [abs_sub_comm]
  have h₂ : abs (|t| + d) ≤ stretchB v*R := by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg t) hd)]
    linarith [(abs_le.mp he).2]
  have h₃ : |t^2 - d^2| ≤ width a L * (stretchB v*R) := by
    rw [←sq_abs t,sq_sub_sq,abs_mul,mul_comm]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) hp
  have h₄ : |defect v| ≤ 1 := by
    rw [abs_of_pos (defect_pos hv),defect]
    linarith [a2_pos v]
  rw [markAt,←sub_div,square_clock,abs_div,abs_mul,abs_of_pos (by positivity : 0<(4*R)^2)]
  have he' : |defect v| * |t^2-d^2| ≤ width a L * (stretchB v*R) :=
    (mul_le_of_le_one_left (abs_nonneg _) h₄).trans h₃
  apply le_trans (div_le_div_of_nonneg_right he' (sq_nonneg _))
  have hq := factor_pos hv
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith only [mul_nonneg (mul_nonneg hp hq.le) (sq_nonneg R)]

lemma read_bound (S : Tensor) (hv : a2 v < 1) (b : Vel) (t : ℝ) :
    |line S v b t| ≤ size S v (t,b) := by
  change |reading S (chart b v t) (driver v)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (speed_coord hv j)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (speed_coord hv i))

lemma Width.pricing (hw : Width S L) (hv : a2 v < 1) (a : Vel) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → width a L ≤ R →
      ∀ b t, |token j k (4*R) (markAt v a b (4*R)) (clock v a b t) * line S v b t -
        key j k (4*R) (clock v a b t) * line S v b t| ≤
          C*R^k/R^(j+1) * account S v (stretchA v) R (t,b) := by
  obtain ⟨D,hD,hd⟩ := (screen_lamp j k).error j
  let B := stretchB v ^ k * D * (width a L * stretchB v)^(j+1)
  have hp := width_nonneg hw a
  have hq := factor_pos hv
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B+1,by positivity,fun {R} hr ha b t => ?_⟩
  have hy : 0 ≤ account S v (stretchA v) R (t,b) :=
    indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _) _
  by_cases hn : S (chart b v t) = 0
  · have hh : line S v b t = 0 := by
      change reading S (chart b v t) (driver v) = 0
      simp [reading,hn]
    simp only [hh,mul_zero,sub_zero,abs_zero]
    positivity
  let y := clock v a b t^2/(4*R)^2
  let s := markAt v a b (4*R)
  by_cases hx : y ∈ Icc (1:ℝ) 2 ∨ s ∈ Icc (1:ℝ) 2
  · have ht := hw.annulus hv hn hr ha hx
    obtain ⟨hu,hd'⟩ := hw.distance_bound hv hn hr ha ht
    have hu' := (hd s y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd' _) hD.le)
    rw [←sub_mul,abs_mul,account,indicator_of_mem
      (show (t,b) ∈ zone (stretchA v) R ×ˢ (univ : Set Vel) from ⟨ht,mem_univ _⟩)]
    refine mul_le_mul ?_ (read_bound S hv b t) (abs_nonneg _) (by positivity)
    rw [token,key,←mul_sub,abs_mul,abs_pow,abs_sub_comm]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu _) hu'
      (abs_nonneg _) (by positivity)).trans ?_
    apply le_trans (b := B*R^k/R^(j+1))
    · apply le_of_eq
      unfold B
      ring
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) (by positivity)
  rw [not_or] at hx
  have he := (screen_lamp j k).zero hx.1
  have hf := (screen_lamp j k).poly_zero j hx.2 y
  change |clock v a b t^k * poly (screen j k) j s y * line S v b t -
      clock v a b t^k * screen j k y * line S v b t| ≤ _
  rw [he,hf,sub_self,abs_zero]
  positivity

end Gravity.QEI.Band

noncomputable section
namespace Gravity.QEI.Band

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n m d l j₀ k₀ : ℕ} {Ω : Set Vel}
variable {F G H : ℝ → ℝ} {α β y : ℝ}

lemma principal_int (h : C1 S) (hp : v ∈ Patch S) (a : Vel) (j k : ℕ)
    (hz : ∀ i < 2*j+k, ZeroRay S i) (hr : 0 < R) :
    Integrable (principal S v a j k R) := by
  let G := iteratedDeriv j (screen j k)
  have hg : Lamp G := (screen_lamp j k).all _
  let f := fun b => G (markAt v a b R)
  have hf : Continuous f := hg.cont.comp (((oval_smooth v).continuous.comp
    (continuous_id'.sub continuous_const)).div_const _)
  have hk : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall a (R*span v)) ?_
    intro b hb
    have hu : oval v (R⁻¹ • (b-a)) ≤ 2 := by
      rw [oval_scale,inv_pow,←div_eq_inv_mul]
      exact (hg.site _ hb).2
    have he := oval_bound hp.1.1 hu
    rw [norm3_mul,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr] at he
    rw [mem_closedBall,dist_eq_norm]
    exact (norm3_sup _).trans he
  have he : principal S v a j k R = fun b => test v j k/R^(2*j) *
      (f b * rayMoment S (2*j+k) v b) :=
    funext fun b => principal_point h hp.1 a b j k hz hp R
  rw [he]
  exact ((hf.mul (rayMoment_smooth h hp.1 _).continuous).integrable_of_hasCompactSupport
    hk.mul_right).const_mul _

lemma Width.main_price (hw : Width S L) (h : C1 S) (hc : Conserved S) (hp : v ∈ Patch S)
    (a : Vel) (j k : ℕ) (hz : ∀ i < 2*j+k, ZeroRay S i) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 0 < R → width a L ≤ R →
      |∫ b, principal S v a j k (4*R) b| ≤
        C*R^k/R^(j+1) * window S (stretchA v) R := by
  obtain ⟨C,hC,hh⟩ := hw.pricing hp.1.1 a j k
  refine ⟨C,hC,fun {R} hr ha => ?_⟩
  let D := C*R^k/R^(j+1)
  have hr' : 0 < 4*R := by positivity
  have hi := principal_int h hp a j k hz hr'
  obtain ⟨hf,he⟩ := hw.residue h hc hp.1.1 a j k hr'
  have hu (b : Vel) : ‖principal S v a j k (4*R) b -
      freight S v a (key j k (4*R)) b‖ ≤ D * ledger S v (stretchA v) R b := by
    have hu := (token_term v a b j k (4*R) (markAt v a b (4*R))).cont
    have hd : Continuous (fun t => key j k (4*R) (clock v a b t)) := by
      have hh : Continuous (clock v a b) := by unfold clock; fun_prop
      exact (hh.pow _).mul ((screen_lamp j k).cont.comp ((hh.pow _).div_const _))
    have hj {g : ℝ → ℝ} (hg : Continuous g) :
        Integrable (fun t => g t * line S v b t) :=
      (hg.mul (read_continuous h v b)).integrable_of_hasCompactSupport
        (read_compact hp.1 b).mul_left
    rw [principal,freight,←integral_sub (hj hu) (hj hd),ledger,←integral_const_mul]
    exact norm_integral_le_of_norm_le ((account_time h v b (stretchA v) R).const_mul D)
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hh hr ha b t)
  have hb := norm_integral_le_of_norm_le
    ((ledger_int h hw.outer zero_le_one v (stretchA v) R).const_mul D)
    (Eventually.of_forall hu)
  rw [integral_sub hi hf,he,sub_zero,integral_const_mul,
    ledger_total h hw.outer zero_le_one,Real.norm_eq_abs] at hb
  exact hb

end Gravity.QEI.Band
