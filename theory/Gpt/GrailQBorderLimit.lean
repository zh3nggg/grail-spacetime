import Gpt.GrailQBorderMeasure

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

abbrev horizon : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

lemma along_top : horizon ≤ atTop := Ultrafilter.of_le _

lemma cluster {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ → E → ℝ)
    {C : ℝ} (hb : ∀ n f, ‖g n f‖ ≤ C*‖f‖)
    (ha : ∀ n f h, g n (f+h) = g n f+g n h)
    (hs : ∀ n f (x : ℝ), g n (x • f) = x*g n f) :
    ∃ W : E →L[ℝ] ℝ, ∀ f, Tendsto (fun n => g n f) horizon (𝓝 (W f)) := by
  have he (f : E) : ∃ x ∈ closedBall (0:ℝ) (C*‖f‖),
      Tendsto (fun n => g n f) horizon (𝓝 x) := by
    refine (isCompact_closedBall _ _).ultrafilter_le_nhds'
      (Ultrafilter.map (fun n => g n f) (Ultrafilter.of (atTop : Filter ℕ))) ?_
    apply Ultrafilter.mem_map.mpr
    exact Filter.Eventually.of_forall (fun n => by
      change g n f ∈ closedBall (0:ℝ) (C*‖f‖)
      rw [mem_closedBall,dist_zero_right];exact hb n f)
  choose W hm ht using he
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := W
      map_add' := fun f h => tendsto_nhds_unique (ht _) (((ht f).add (ht h)).congr'
        (Eventually.of_forall fun n => (ha n f h).symm))
      map_smul' := fun x f => tendsto_nhds_unique (ht _) (((ht f).const_mul x).congr'
        (Eventually.of_forall fun n => (hs n f x).symm)) }
  exact ⟨L.mkContinuous C (fun f => by simpa using! hm f),ht⟩

namespace Lab.Guard
variable {A : Lab S v} (G : A.Guard)

structure Sweep where
  B : ℝ
  pos : 0 < B
  P : ∀ n : ℕ, Panel S G.K B (n+A.N)

lemma sweep : Nonempty G.Sweep := by
  obtain ⟨C,hC,h⟩ := A.supply.panels A.reg A.out A.hp (K:=G.K) (by linarith [G.large])
  exact ⟨C,hC,fun n => (h _).some⟩

namespace Sweep
variable {G} (Q : G.Sweep)
def lo (n : ℕ) := (Q.P n).left
def hi (n : ℕ) := (Q.P n).right
def span (n : ℕ) := Q.hi n-Q.lo n

lemma width (n : ℕ) : (n:ℝ)+A.N ≤ Q.span n := (Q.P n).span
lemma width_pos (n : ℕ) : 0 < Q.span n := by linarith [Q.width n,A.hn,Nat.cast_nonneg (α:=ℝ) n]
lemma ordered (n : ℕ) : Q.lo n ≤ Q.hi n := sub_nonneg.mp (Q.width_pos n).le

lemma later (n : ℕ) : (n:ℝ)+A.N ≤ Q.lo n-G.K := (Q.P n).late
lemma past (n : ℕ) (ht : t ∈ bracket (Q.lo n-G.K) (Q.hi n+G.K)) : A.N ≤ |t| :=
  (show A.N ≤ exp (Q.lo n-G.K) by
    linarith [Q.later n, Real.add_one_le_exp (Q.lo n-G.K),Nat.cast_nonneg (α:=ℝ) n]).trans
    (mem_bracket.mp ht).1

lemma span_inf : Tendsto Q.span horizon atTop := by
  refine tendsto_atTop.2 ?_
  intro B
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).mono_left along_top).eventually
    (eventually_ge_atTop B)] with n hn
  change B ≤ (n:ℝ) at hn
  linarith [Q.width n,A.hn]

lemma lo_inf : Tendsto Q.lo horizon atTop := by
  refine tendsto_atTop.2 ?_
  intro B
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).mono_left along_top).eventually
    (eventually_ge_atTop B)] with n hn
  change B ≤ (n:ℝ) at hn
  linarith [Q.later n,A.hn,G.large]

def eval (n : ℕ) (f : C(A.Points,ℝ)) :=
  (∫ p, A.test f (Q.lo n) (Q.hi n) p)/Q.span n

lemma lim : ∃ W : C(A.Points,ℝ) →L[ℝ] ℝ, ∀ f, Tendsto (fun n => Q.eval n f) horizon
    (𝓝 (W f)) := by
  apply cluster _ (C:=Q.B)
  · intro n f
    rw [eval,Real.norm_eq_abs,abs_div,abs_of_pos (Q.width_pos n),div_le_iff₀ (Q.width_pos n)]
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((A.tab_int (Q.lo n-G.K) (Q.hi n+G.K)).mul_const ‖f‖)
      (Eventually.of_forall (A.test_bound (by linarith [G.large]) f (Q.ordered n)))).trans ?_
    rw [integral_mul_const,A.tab_paid,mul_right_comm Q.B]
    exact mul_le_mul_of_nonneg_right (Q.P n).paid (norm_nonneg _)
  · intro n f g
    simp only [eval,A.test_sum f g (Q.ordered n),add_div]
  intro n f x
  simp only [eval,A.test_scale,mul_div_assoc]

end Sweep
end Lab.Guard
end Gravity.QEI.Border
