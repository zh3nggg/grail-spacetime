import Gpt.GrailQBandMass

/-! Exact critical orders under either a bounded or a subsequentially
vanishing annulus budget. Both examples concern signed classical tensors. -/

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

/-- The smooth fixed-width example, with ordinary integrals on every
causal affine line. Only timelike restrictions are required to be compact. -/
structure Exact (S : Tensor) (d : ℕ) : Prop where
  smooth : Cone.Smooth S
  symmetric : Symmetric S
  conserved : Conserved S
  nonzero : S ≠ 0
  band : Width S 4
  rapid : Rapid S (d+2)
  decay : Decay S (d+1)
  upper : Order S d
  lower : Cost S d
  causal : CausalZero S
  time : Shell.GlobalTime S
  compact : ∀ p U : Pt, Cone.sq U < (U 0)^2 → ∀ i j,
    HasCompactSupport (fun t => S (affine p U t) i j)
  edge : ∀ v, norm3 v ≤ 1 → ∀ b n, n ≤ d+1 →
    (Integrable (fun t => t^n*line S v b t) ∧ M S n v b = 0) ∧
      ∀ i j, Integrable (entry S n i j v b) ∧ mom S n i j v b = 0
  tested : ∀ v, a2 v < 1 → v ∈ Patch S
  silent : ∀ v, a2 v < 1 → ∀ b n, n ≤ 2*d+6 →
    M S n v b = 0 ∧ ∀ i j, mom S n i j v b = 0
  visible : ∀ v, a2 v < 1 → ∀ b,
    M S (2*d+7) v b = (∫ s, bulb s) * charge v (d+2) ∧ M S (2*d+7) v b ≠ 0

theorem solution (d : ℕ) : Exact (mixed (d+2)) d := by
  let m := d+2
  have hc := mixed_conserved m
  have h := mixed_smooth m
  have hs := mixed_symm m
  have hw := mixed_width m
  have hr := mixed_rapid m
  have hd : Decay (mixed m) (d+1) := hr.decay hw
  have ht := mixed_causal (show 0 < m by unfold m;omega)
  have hv : a2 (0 : Vel) < 1 := by norm_num [a2]
  have hn := mixed_nonzero m hv 0
  have hz : mixed m ≠ 0 := by
    intro he
    exact hn (by simp [he,M,line,reading])
  have hl := cost (d := d) hw (C1.smooth h) hs hc
    (by unfold m;omega) (mixed_patch m hv) hn
  refine ⟨h,hs,hc,hz,hw,hr,hd,hd.order (C1.smooth h) hw.outer zero_le_one,
    hl,ht,ht.global,hw.lifetime,?_,fun _ hu => mixed_patch m hu,?_,?_⟩
  · intro v hu b n he
    have hh := mixed_edge (show n < m by unfold m;omega) hu b
    exact ⟨reading_sum hh,hh⟩
  · intro v hu b n he
    have hh : n ≤ 2*m+2 := by unfold m;omega
    exact ⟨mixed_silent m hu b hh,fun i j => mixed_low m hu b i j hh⟩
  intro v hu b
  rw [show 2*d+7 = 2*(d+2)+3 by omega]
  exact ⟨mixed_top _ hu b,mixed_nonzero _ hu b⟩

theorem sharp (d : ℕ) : ∃ S, Exact S d := ⟨_,solution d⟩

lemma one_more (ho : Order S (d+1)) : Vanishing S d := by
  intro A hA ε hε T
  obtain ⟨C,_,hb⟩ := ho A hA
  obtain ⟨R,hR,ht,hr,hC⟩ := (hb.and ((eventually_ge_atTop T).and
    ((eventually_gt_atTop (0:ℝ)).and (eventually_gt_atTop (C/ε))))).exists
  refine ⟨R,ht,lt_of_mul_lt_mul_right ?_ hr.le⟩
  rw [mul_right_comm,← pow_succ]
  exact hR.trans_lt ((div_lt_iff₀' hε).mp hC)

theorem sharp_small (d : ℕ) :
    ∃ S, Exact S (d+1) ∧ Vanishing S d ∧
      ∀ v, a2 v < 1 → ∀ b, M S (2*d+9) v b ≠ 0 := by
  obtain ⟨S,h⟩ := sharp (d+1)
  refine ⟨S,h,one_more h.upper,fun v hv b => ?_⟩
  rw [show 2*d+9=2*(d+1)+7 by omega]
  exact (h.visible v hv b).2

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

/-- Uniform vanishing of the initial segment of the scalar moments under a
specified annulus hypothesis. Speeds are tested on an open AWEC patch. -/
def Initial (P : Tensor → Prop) (n : ℕ) : Prop :=
  ∀ (T : Tensor) (L : ℝ), Width T L → C1 T → Symmetric T → Conserved T →
    P T → ∀ u ∈ Patch T, ∀ b k, k ≤ n → M T k u b = 0

theorem bounded_iff (d n : ℕ) :
    Initial (fun T => Order T d) n ↔ n ≤ 2*d+6 := by
  constructor
  · intro ht
    obtain ⟨S,h⟩ := sharp d
    have hu : a2 (0 : Vel) < 1 := by norm_num [a2]
    by_contra hn
    exact (h.visible 0 hu 0).2 (ht S 4 h.band (C1.smooth h.smooth) h.symmetric
      h.conserved h.upper 0 (h.tested 0 hu) 0 _ (by omega))
  intro hn T L hw h hs hc ho u hu b k hk
  exact bounded_annuli hw h hs hc ho (hk.trans hn) hu b

theorem small_iff (d n : ℕ) :
    Initial (fun T => Vanishing T d) n ↔ n ≤ 2*d+8 := by
  constructor
  · intro ht
    obtain ⟨S,h,ho,hv⟩ := sharp_small d
    have hu : a2 (0 : Vel) < 1 := by norm_num [a2]
    by_contra hn
    exact hv 0 hu 0 (ht S 4 h.band (C1.smooth h.smooth) h.symmetric
      h.conserved ho 0 (h.tested 0 hu) 0 _ (by omega))
  intro hn T L hw h hs hc ho u hu b k hk
  exact small_annuli hw h hs hc ho (hk.trans hn) hu b

/-- Uniform vanishing in the larger class with only a linear outer bound. -/
def Expanding (P : Tensor → Prop) (n : ℕ) : Prop :=
  ∀ (T : Tensor) (c L : ℝ), Outer T c L → 0 ≤ c → 0 ≤ L →
    C1 T → Symmetric T → Conserved T → P T →
      ∀ u ∈ Patch T, ∀ b k, k ≤ n → M T k u b = 0

lemma open_test {a : ℝ} (h : Realization S d a c) (ha : 0 < a) :
    (0:Vel) ∈ Patch S := by
  have hh := norm3_zero.trans_lt ha
  refine ⟨h.stable _ hh.le (by norm_num [a2]),mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [norm3_cont.continuousAt.eventually (gt_mem_nhds hh)] with u hu b
  exact (h.zero hu.le b).ge

theorem expanding_iff (d n : ℕ) :
    Expanding (fun T => Vanishing T d) n ↔ n ≤ d+3 := by
  constructor
  · intro ht
    obtain ⟨S,h,_⟩ := Both.all_causal (d+1) (by norm_num : (1:ℝ) < 2)
    obtain ⟨L,hL,hb⟩ := h.strip
    have ho : Outer S 2 L := fun p hp => (hb p hp).2
    by_contra hn
    exact h.visible.self_of_nhds 0 (ht S 2 L ho (by norm_num) hL.le
      (C1.smooth h.smooth) h.symmetric h.conserved (one_more h.upper) 0
      (open_test h zero_lt_one) 0 _ (by omega))
  intro hn T c L ho hp hl h hs hc hh u hu b k hk
  exact Both.tested h hs hc ho hp hl hh (hk.trans hn) hu b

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

/-- For positive exponents the bounded budget is one order stronger than
the preceding vanishing test. The case of a merely bounded unweighted
annular budget in the unrestricted expanding class is left open here. -/
theorem expanding_bounded_iff (d n : ℕ) :
    Expanding (fun T => Order T (d+1)) n ↔ n ≤ d+3 := by
  constructor
  · intro ht
    obtain ⟨S,h,_⟩ := Both.all_causal (d+1) (by norm_num : (1:ℝ) < 2)
    obtain ⟨L,hL,hb⟩ := h.strip
    have ho : Outer S 2 L := fun p hp => (hb p hp).2
    by_contra hn
    exact h.visible.self_of_nhds 0 (ht S 2 L ho (by norm_num) hL.le
      (C1.smooth h.smooth) h.symmetric h.conserved h.upper 0
      (open_test h zero_lt_one) 0 _ (by omega))
  intro hn T c L ho hp hl h hs hc hh
  exact (expanding_iff d n).mpr hn T c L ho hp hl h hs hc (one_more hh)

end Gravity.QEI.Band
