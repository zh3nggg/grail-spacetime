import Gpt.GrailQBorderLimit

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

lemma step_compare (hk : 2 ≤ K) (hr : l ≤ r) {q : ℝ} (hq : 0 ≤ q)
    (hu : |t| * exp (1-K) ≤ q) (hv : q ≤ |t| * exp (K-1))
    (he : step l r (q^2) ≠ step l r (t^2)) :
    t ∈ bracket (l-K) (l+K) ∨ t ∈ bracket (r-K) (r+K) := by
  rw [mem_bracket,mem_bracket]
  rcases le_total |t| (exp (l-K)) with h|h
  · have hb : q ≤ exp (l-1) := by
      refine hv.trans ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_)
      rw [←Real.exp_add];congr 1;ring
    have hc := h.trans (Real.exp_le_exp.mpr (by linarith : l-K ≤ l-1))
    exact (he ((early hr (pow_le_pow_left₀ hq hb 2)).1.trans
      (early hr (by simpa using pow_le_pow_left₀ (abs_nonneg t) hc 2)).1.symm)).elim
  rcases le_total |t| (exp (l+K)) with h'|h'
  · exact Or.inl ⟨h,h'⟩
  rcases le_total |t| (exp (r-K)) with h₁|h₁
  · have ha : exp l ≤ q := by
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans hu)
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hb : q ≤ exp (r-1) := by
      refine hv.trans ((mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans_eq ?_)
      rw [←Real.exp_add];congr 1;ring
    have hc := (Real.exp_le_exp.mpr (by linarith : l ≤ l+K)).trans h'
    have hd := h₁.trans (Real.exp_le_exp.mpr (by linarith : r-K ≤ r-1))
    exact (he ((middle (pow_le_pow_left₀ (Real.exp_pos _).le ha 2)
      (pow_le_pow_left₀ hq hb 2)).trans (middle
        (by simpa using pow_le_pow_left₀ (Real.exp_pos _).le hc 2)
        (by simpa using pow_le_pow_left₀ (abs_nonneg t) hd 2)).symm)).elim
  rcases le_total |t| (exp (r+K)) with h₂|h₂
  · exact Or.inr ⟨h₁,h₂⟩
  have ha : exp r ≤ q := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans hu)
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc := (Real.exp_le_exp.mpr (by linarith : r ≤ r+K)).trans h₂
  exact (he ((late hr (pow_le_pow_left₀ (Real.exp_pos _).le ha 2)).1.trans
      (late hr (by simpa using pow_le_pow_left₀ (Real.exp_pos _).le hc 2)).1.symm)).elim

namespace Lab
variable (A : Lab S v)

def box (R : ℝ) :=
  Icc (-R) R ×ˢ closedBall (0:Vel) (A.c*R+A.L)

lemma compact_box (R : ℝ) : IsCompact (A.box R) := isCompact_Icc.prod (isCompact_closedBall _ _)

lemma in_box (hs : S (flat p) ≠ 0) (ht : |p.1| ≤ R) : p ∈ A.box R :=
  ⟨abs_le.mp ht,by
    rw [mem_closedBall,dist_zero_right]
    exact (norm3_sup _).trans ((A.out _ hs).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ht A.hp) _))⟩

namespace Guard
variable {A} (G : A.Guard)

lemma comparable (hu : u ∈ G.allowed) (hs : S (flat p) ≠ 0) (ht : A.N ≤ |p.1|) :
    |p.1| * exp (1-G.K) ≤ norm3 (off v u p) ∧
    norm3 (off v u p) ≤ |p.1| * exp (G.K-1) := by
  have he := (G.fit hu).2.2 ⟨_,A.membership ht hs⟩
  have hx := abs_pos.mp ((zero_lt_one.trans_le A.hn).trans_le ht)
  rw [rescaled _ hx,norm3_mul]
  exact ⟨mul_le_mul_of_nonneg_left he.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left he.2 (abs_nonneg _)⟩

lemma compact_off (hu : u ∈ G.allowed) {g : Chart → ℝ} {M : ℝ}
    (hg : ∀ p : Chart, g p ≠ 0 → S (flat p) ≠ 0 ∧ norm3 (off v u p) ≤ M) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact
    (A.compact_box (max A.N (M/exp (1-G.K))))
  intro p hp
  obtain ⟨hs,he⟩ := hg p hp
  apply A.in_box hs
  rcases le_total |p.1| A.N with h|h
  · exact h.trans (le_max_left ..)
  refine le_trans ?_ (le_max_right ..)
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((G.comparable hu hs h).1.trans he)

end Guard
end Lab
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

def weighted (v u : Vel) (l r : ℝ) (g : Chart → ℝ) (p : Chart) :=
  step l r (a2 (off v u p))*g p

lemma weighted_cont {g : Chart → ℝ} (hl : l ≤ r)
    (hg : ∀ p : Chart, off v u p ≠ 0 → ContinuousAt g p) :
    Continuous (weighted v u l r g) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hz : off v u p = 0
  · apply (continuousAt_const (y := (0:ℝ))).congr
    have hh : a2 (off v u p) < exp (l-1)^2 := by rw [hz];simpa [a2] using
      (show 0 < exp (l-1)^2 by positivity)
    filter_upwards [((a2_cont.comp (off v u).continuous).tendsto p).eventually
      (gt_mem_nhds hh)] with q hq
    change a2 (off v u q) < exp (l-1)^2 at hq
    rw [weighted,(early hl hq.le).1,zero_mul]
  exact (((step_reg hl).continuous.comp
    (a2_cont.comp (off v u).continuous)).continuousAt.mul (hg p hz))

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard) {g : Chart → ℝ}

lemma weighted_int (hu : u ∈ G.allowed) (hl : l ≤ r)
    (hs : ∀ p : Chart, S (flat p) = 0 → g p = 0)
    (hg : ∀ p : Chart, off v u p ≠ 0 → ContinuousAt g p) :
    Integrable (weighted v u l r g) := by
  apply (weighted_cont hl hg).integrable_of_hasCompactSupport
  apply G.compact_off (M := exp r) hu
  intro p hp
  refine ⟨fun h => hp (by rw [weighted,hs p h,mul_zero]),?_⟩
  by_contra! h
  have he := pow_le_pow_left₀ (Real.exp_pos _).le h.le 2
  rw [norm3_sq] at he
  exact hp (by rw [weighted,(late hl he).1,zero_mul])

namespace Sweep
variable {G} (Q : G.Sweep)

def edges (n : ℕ) (p : Chart) :=
  tab S (Q.lo n-G.K) (Q.lo n+G.K) p + tab S (Q.hi n-G.K) (Q.hi n+G.K) p

lemma edges_nonneg (n : ℕ) (p : Chart) : 0 ≤ Q.edges n p :=
  add_nonneg (tab_nonneg ..) (tab_nonneg ..)

lemma edges_int (n : ℕ) : Integrable (Q.edges n) :=
  (A.tab_int _ _).add (A.tab_int _ _)

lemma edges_paid (n : ℕ) : (∫ p, Q.edges n p) ≤ 2*Q.B := by
  rw [show Q.edges n = fun p => tab S (Q.lo n-G.K) (Q.lo n+G.K) p +
    tab S (Q.hi n-G.K) (Q.hi n+G.K) p by rfl,
    integral_add (A.tab_int _ _) (A.tab_int _ _),A.tab_paid,A.tab_paid,two_mul]
  exact add_le_add (Q.P n).first (Q.P n).last

lemma cut_away (u : Vel) : ∀ᶠ n in horizon, ∀ p : Chart,
    S (flat p) ≠ 0 → |p.1| ≤ A.N → step (Q.lo n) (Q.hi n) (a2 (off v u p)) = 0 := by
  obtain ⟨B,hB⟩ := (A.compact_box A.N).exists_bound_of_continuousOn
    (a2_cont.comp (off v u).continuous).continuousOn
  filter_upwards [Q.lo_inf.eventually (eventually_ge_atTop (|B|+2))] with n hn p hs ht
  have hb : |a2 (off v u p)| ≤ B := hB p (A.in_box hs ht)
  have he := Real.add_one_le_exp (Q.lo n-1)
  exact (early (Q.ordered n) (x:=a2 (off v u p))
    (by nlinarith [le_abs_self B,(abs_le.mp hb).2,sq_nonneg (exp (Q.lo n-1)-1)])).1

lemma vanishing {g : ℕ → ℝ} (B : ℝ) (hb : ∀ᶠ n in horizon, |g n| ≤ B) :
    Tendsto (fun n => g n / Q.span n) horizon (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x:=B)).div_atTop Q.span_inf)
  filter_upwards [hb] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (Q.width_pos n)]
  exact div_le_div_of_nonneg_right hn (Q.width_pos n).le

end Sweep
end Lab.Guard
end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

namespace Lab.Guard.Sweep
variable {A : Lab S v} {G : A.Guard} (Q : G.Sweep) {g : Chart → ℝ}
variable {W : C(A.Points,ℝ) →L[ℝ] ℝ}

def Realizes (Q : G.Sweep) (W : C(A.Points,ℝ) →L[ℝ] ℝ) :=
  ∀ f, Tendsto (fun n => Q.eval n f) horizon (𝓝 (W f))

lemma exchange (hw : Q.Realizes W) (f : C(A.Points,ℝ)) (hu : u ∈ G.allowed)
    (hs : ∀ p : Chart, S (flat p) = 0 → g p = 0)
    (hg : ∀ p : Chart, off v u p ≠ 0 → ContinuousAt g p)
    (he : ∀ p : Chart, S (flat p) ≠ 0 → A.N ≤ |p.1| →
      g p = mass S p * A.pull f (point S p)) :
    Tendsto (fun n => (∫ p, weighted v u (Q.lo n) (Q.hi n) g p)/Q.span n)
      horizon (𝓝 (W f)) := by
  let D (n : ℕ) (p : Chart) :=
    weighted v u (Q.lo n) (Q.hi n) g p - A.test f (Q.lo n) (Q.hi n) p
  have hd : ∀ᶠ n in horizon, |∫ p, D n p| ≤ (2*Q.B)*‖f‖ := by
    filter_upwards [Q.cut_away u] with n hn
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((Q.edges_int n).mul_const ‖f‖)
      (Eventually.of_forall ?_)).trans ?_
    · intro p
      have hh := mul_nonneg (Q.edges_nonneg n p) (norm_nonneg f)
      rw [Real.norm_eq_abs]
      by_cases hw' : S (flat p) = 0
      · simpa [D,weighted,Lab.test,hs p hw',mass,elt,hw'] using hh
      by_cases ht : A.N ≤ |p.1|
      · have hk := G.comparable hu hw' ht
        dsimp only [D]
        rw [weighted,Lab.test,he p hw' ht,←mul_assoc,←sub_mul,←sub_mul,abs_mul,abs_mul,
          abs_of_nonneg (mass_nonneg S p)]
        by_cases hx : step (Q.lo n) (Q.hi n) (a2 (off v u p)) = step (Q.lo n) (Q.hi n) (p.1^2)
        · rw [hx,sub_self,abs_zero,zero_mul,zero_mul]
          exact hh
        have hb : |step (Q.lo n) (Q.hi n) (a2 (off v u p)) -
            step (Q.lo n) (Q.hi n) (p.1^2)| ≤ 1 := by
          have ha := step_bounds (Q.ordered n) (a2 (off v u p))
          have hc := step_bounds (Q.ordered n) (p.1^2)
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        refine mul_le_mul ((mul_le_of_le_one_left (mass_nonneg S p) hb).trans ?_)
          (A.pull_bound f _) (abs_nonneg _) (Q.edges_nonneg n p)
        rw [←norm3_sq] at hx
        unfold edges
        rcases step_compare G.large (Q.ordered n) (norm3_nonneg _) hk.1 hk.2 hx with ht'|ht'
        · rw [tab_in ht'];exact le_add_of_nonneg_right (tab_nonneg ..)
        rw [tab_in ht'];exact le_add_of_nonneg_left (tab_nonneg ..)
      have hz := hn p hw' (le_of_not_ge ht)
      have hq : step (Q.lo n) (Q.hi n) (p.1^2) = 0 := by
        by_contra ht'
        exact ht (Q.past n (step_during (Q.ordered n) ht' (by linarith [G.large])))
      simpa [D,weighted,Lab.test,hz,hq] using hh
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (Q.edges_paid n) (norm_nonneg _)
  have hc := (Q.vanishing _ hd).add (hw f)
  rw [zero_add] at hc
  refine hc.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [D]
  rw [integral_sub (G.weighted_int hu (Q.ordered n) hs hg)
    (A.test_int f (Q.ordered n)),eval,sub_div,sub_add_cancel]

end Lab.Guard.Sweep
end Gravity.QEI.Border
