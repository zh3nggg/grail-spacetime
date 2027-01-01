import Gpt.GrailQSeries

/-! No boundary terms from the gaps between blocks. Only finitely many
blocks enter each timelike test, and their second-derivative charges
are integrals on disjoint intervals. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

lemma Growth.expense_sum (h : Growth B) (hg : Test g) (N : ℕ) :
    (∑ i ∈ Finset.range N, expense g (B i) (10*B i)) ≤ penalty g := by
  let V := fun i => Icc (B i) (10*B i)
  have he := integral_biUnion_finset (f := fun u => (deriv (deriv g) u)^2)
    (s := V) (Finset.range N) (fun _ _ => measurableSet_Icc)
    (fun _ _ _ _ hij => h.disjoint hij) (fun _ _ => hg.next.next.square.integrableOn)
  exact he.ge.trans (setIntegral_le_integral hg.next.next.square
    (Eventually.of_forall (fun _ => sq_nonneg _)))

lemma Growth.finite_sample (h : Growth B) (hg : Test g) (b δ : ℝ) :
    ∃ N : ℕ, sample (series B) b δ g =
      ∑ i ∈ Finset.range N, sample (block (B i)) b δ g := by
  obtain ⟨L,hL⟩ := hg.compact.bddAbove
  obtain ⟨N,hN⟩ := (h.tendsto.eventually (eventually_gt_atTop L)).exists
  refine ⟨N,?_⟩
  let f (i : ℕ) (u : ℝ) := block (B i) u (b+δ*u) * (g u)^2
  have hh (i : ℕ) : Integrable (f i) :=
    hg.weighted (ProfileContinuous.line (block_smooth (B i)).continuous _ _)
  have he := integral_finsetSum (f := f) (Finset.range N) (fun i _ => hh i)
  refine Eq.trans ?_ he
  unfold sample
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : g u = 0
  · simp [f,hu]
  have hlt : u < B N := lt_of_le_of_lt (hL (subset_tsupport _ hu)) hN
  rw [h.initial hlt,first,Finset.sum_mul]

theorem Growth.timelike (h : Growth B) : Timelike 1 (series B) := by
  intro b δ hd g hg
  obtain ⟨N,hN⟩ := h.finite_sample hg b δ
  rw [hN]
  have hh := mul_le_mul_of_nonpos_left (h.expense_sum hg N)
    (by exact neg_nonpos.mpr (by positivity) : -(1/δ) ≤ 0)
  rw [Finset.mul_sum] at hh
  exact hh.trans (Finset.sum_le_sum (fun i _ => block_budget hg (h.pos i) hd b))

def train (a : ℝ) (B : ℕ → ℝ) : Profile := fun u v => a * series B u v

lemma Growth.train_test (h : Growth B) (ha : 0 < a) (hk : a ≤ K) :
    Timelike K (train a B) := by
  intro b δ hd g hg
  have he : sample (train a B) b δ g = a * sample (series B) b δ g := by
    unfold sample train
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.timelike b δ hd g hg) ha.le)
  rw [← mul_assoc a, mul_neg,← mul_div_assoc,mul_one]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hk hd.le))
    (penalty_pos _)

theorem Growth.train_control (h : Growth B) (ha : 0 < a) (hc : a ≤ c) (hk : 0 < κ)
    (hw : ∀ i, Admits w κ c (B i)) : Controlled w (train a B) := by
  refine ⟨κ,hk,?_⟩
  intro t ht hs u v hv
  have hn : 0 ≤ w t := by
    obtain ⟨i,hi⟩ := (h.tendsto.eventually (eventually_ge_atTop (√(1/t)))).exists
    have hh : 1/(B i)^2 ≤ t := by
      have hp := h.pos i
      rw [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ ht]
      exact (Real.sqrt_le_iff.mp hi).2
    exact (div_nonneg (ha.le.trans hc) (h.pos i).le).trans (hw i _ hh hs)
  rw [train,train,← mul_sub,abs_mul,abs_of_pos ha]
  by_cases he : ∃ i, u ∈ Icc (B i) (10*B i)
  · obtain ⟨i,hi⟩ := he
    rw [h.present hi,h.present hi]
    rcases le_total t (1/(B i)^2) with hz|hz
    · simp [block,cross_full (h.pos i) (hv.trans hz),cross_zero,hn]
    refine (mul_le_mul_of_nonneg_left (block_diff (h.pos i) _ _) ha.le).trans ?_
    rw [← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_right hc (h.pos i).le).trans (hw i _ hz hs)
  simp [h.absent he,hn]

#print axioms Growth.finite_sample
#print axioms Growth.timelike
#print axioms Growth.train_control

end Blocks
end Gravity.QEI

/-! A single compact test detects a negative contribution of uniform
size at every prescribed scale. Its support stays away from zero. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Blocks
variable {L U κ c : ℝ} {w : ℝ → ℝ} {B : ℕ → ℝ}

def probe (x : ℝ) := patch (8*x-3)

lemma probe_support : tsupport probe ⊆ Icc (1/4) (1/2) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  exact hx (patch_fixture.off _ (by
    by_contra! h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    exact hn ⟨by linarith,by linarith⟩))

lemma probe_test : Test probe :=
  ⟨patch_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => 8*x-3) by fun_prop),
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) probe_support⟩

lemma probe_inside : tsupport probe ⊆ Ioo (-1) 1 :=
  probe_support.trans (Icc_subset_Ioo (by norm_num) (by norm_num))

lemma probe_sq (hR : 0 < R) (u : ℝ) :
    (dilate (4*R) probe u)^2 = peak R u := by
  rw [dilate,probe,peak,pulse]
  rw [show 8*((4*R)⁻¹*u)-3 = (2*u-3*R)/R by field_simp; ring]

lemma peak_compact (hR : 0 < R) : HasCompactSupport (peak R) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ hx => peak_location hR hx)

lemma peak_lower (hR : 0 < R) : R/2 ≤ ∫ u, (peak R u)^2 := by
  have hp : Test (peak R) := ⟨peak_smooth R,peak_compact hR⟩
  have hh : (∫ _ in Icc (5*R/4) (7*R/4), (1:ℝ)) ≤ ∫ u, (peak R u)^2 := by
    refine (setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      hp.square.integrableOn measurableSet_Icc ?_).trans
      (setIntegral_le_integral hp.square (Eventually.of_forall (fun _ => sq_nonneg _)))
    intro u hu
    rw [peak_full hR hu,one_pow]
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : 5*R/4 ≤ 7*R/4),
    smul_eq_mul] at hh
  linarith

lemma Growth.focus (h : Growth B) (i : ℕ) (u : ℝ) :
    train a B u 0 * (dilate (4*B i) probe u)^2 =
      -(a/(1000000*B i)) * (peak (B i) u)^2 := by
  have hr := h.pos i
  rw [probe_sq hr]
  by_cases hu : peak (B i) u = 0
  · simp [hu]
  obtain ⟨hx,hy⟩ := peak_location hr hu
  have hm : shelf (B i) u = 0 := by
    by_contra hn
    exact (shelf_location hr hn).1.not_ge hy
  rw [train,h.present (i := i) ⟨hx,by linarith⟩,block,hm,cross_zero]
  ring

theorem Growth.negative (h : Growth B) (ha : 0 < a) (i : ℕ) :
    center (train a B) (4*B i) probe ≤ -(a/2000000) := by
  have hr := h.pos i
  rw [center,show (fun u => train a B u 0 * (dilate (4*B i) probe u)^2) =
    (fun u => -(a/(1000000*B i)) * (peak (B i) u)^2) from funext (h.focus i),
    integral_const_mul]
  exact (mul_le_mul_of_nonpos_left (peak_lower hr)
    (neg_nonpos.mpr (by positivity))).trans_eq (by field_simp; norm_num)

lemma Growth.fails (h : Growth B) (ha : 0 < a) : ¬ Weak (train a B) probe := by
  intro he
  obtain ⟨A,hA⟩ := eventually_atTop.mp (he (a/4000000) (by positivity))
  obtain ⟨i,hi⟩ := (h.tendsto.eventually (eventually_ge_atTop A)).exists
  have hh := hA (4*B i) (by linarith [h.pos i])
  linarith [h.negative ha i]

#print axioms probe_inside
#print axioms Growth.negative
#print axioms Growth.fails

end Blocks
end Gravity.QEI
