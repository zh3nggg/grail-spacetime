import Gpt.GrailQRealize
import Gpt.GrailQSeparated

/-! The disjoint block test can also be met by uniformly bounded
traceless fields. The same completion does not change any central
weighted reading, even at finite scales. -/

noncomputable section
namespace Gravity.QEI

open Real Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff

variable {g : ℝ → ℝ} {a b x y z u v t R h δ r K : ℝ}
namespace Tube
open Flat

variable {T F : Profile} {w q L B : ℝ → ℝ} {C ξ : ℝ}
open Blocks

variable {N : ℕ → ℝ} {ε : ℝ}

lemma cross_off (ht : 2 ≤ R) (hv : 1 < |v|) : cross R v = 0 := by
  apply pulse_off
  rw [abs_div,abs_mul,abs_pow,sq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he : 4 ≤ R^2 := by nlinarith
  nlinarith

lemma prepared_stall (hn : ∀ i, 2 ≤ N i) (a : ℝ) : Stall (prepared a N) := by
  intro u v hv
  unfold prepared train series
  have he (i : ℕ) : block (N i) u v = block (N i) u 2 := by
    rw [block,block,cross_off (hn i) hv,cross_off (hn i) (by norm_num : (1:ℝ) < |(2:ℝ)|)]
  rw [show (fun i => block (N i) u v) = (fun i => block (N i) u 2) from funext he]

lemma prepared_input (h : Growth N) (hn : ∀ i, 2 ≤ N i)
    (ha : 0 < a) (hk : a ≤ constant) :
    Input (train a N) (prepared a N) (margin a) (12*a) := by
  refine ⟨(h.train_smooth a).continuous,h.train_test ha hk,h.prepared_smooth a,
    prepared_stall hn a,margin_smooth a,margin_pos ha,fun _ _ => le_rfl,
    by positivity,h.prepared_decay ha,?_⟩
  intro u
  have he := margin_decay ha u
  rw [abs_of_pos (margin_pos ha _)] at he
  linarith

theorem weighted_pair (hε : 0 < ε) (hw : ¬ Refined w) :
    ∃ (F : Profile) (S₀ S₁ : Tensor) (d : ℝ), 0 < d ∧ d ≤ ε ∧
      Completion F S₀ 0 ∧ Completion F S₁ d ∧ traceFree S₁ ∧ Small S₀ ε ∧ Small S₁ ε ∧
      Controlled w F ∧ Admissible probe ∧ ¬ Weak F probe ∧
      ∃ δ > 0, ∃ R : ℕ → ℝ, Tendsto R atTop atTop ∧ ∀ i, center F (R i) probe ≤ -δ := by
  obtain ⟨c,hc,κ,hκ,N,h,hw'⟩ := scales hw
  let M := fun i => N (i+1)
  have he : Growth M := ⟨h.one _,fun i => h.next (i+1)⟩
  have hn (i : ℕ) : 2 ≤ M i := by
    unfold M
    linarith only [h.next i,h.one i]
  let a := min (min c constant) (ε/168)
  have ha : 0 < a := lt_min (lt_min hc constant_pos) (by positivity)
  have ha' : a ≤ c ∧ a ≤ constant := le_min_iff.mp (min_le_left _ _)
  have hsmall : a ≤ ε/168 := min_le_right _ _
  have hb : 14*(12*a) ≤ ε := by linarith
  obtain ⟨S₀,S₁,h₀,h₁,ht,hs₀,hs₁⟩ := realize (prepared_input he hn ha ha'.2)
  refine ⟨prepared a M,S₀,S₁,3*(12*a),by positivity,by linarith,h₀,h₁,ht,
    hs₀.mono hb,hs₁.mono hb,prepared_control
      (he.train_control ha ha'.1 hκ (fun i => hw' (i+1))),
    ⟨probe_test,probe_inside⟩,he.prepared_fails ha,a/4000000,by positivity,
    fun i => 4*M i,?_,he.prepared_negative ha⟩
  exact tendsto_atTop_mono (fun i => show M i ≤ 4*M i by linarith [he.pos i]) he.tendsto

def JointField (S : Tensor) (w : ℝ → ℝ) : Prop :=
  ∀ u v v' x y : ℝ, |S ![u,v,x,y] 0 0 - S ![u,v',x,y] 0 0| ≤ w (v-v')

theorem separated_pair (hε : 0 < ε) :
    ∃ (F : Profile) (S₀ S₁ : Tensor) (d : ℝ), 0 < d ∧ d ≤ ε ∧
      Completion F S₀ 0 ∧ Completion F S₁ d ∧ traceFree S₁ ∧ Small S₀ ε ∧ Small S₁ ε ∧
      JointField S₀ modulus ∧ JointField S₁ modulus ∧
      Recurrent F ∧ (∀ g, Fixture g → Often F g) ∧ Admissible probe ∧ ¬ Weak F probe := by
  obtain ⟨l,hl,hh⟩ := pulse_lip
  let a := min (min constant (1/(l+1))) (ε/168)
  have ha : 0 < a := lt_min (lt_min constant_pos (by positivity)) (by positivity)
  have ha' : a ≤ constant ∧ a ≤ 1/(l+1) := le_min_iff.mp (min_le_left _ _)
  have hsmall : a ≤ ε/168 := min_le_right _ _
  have hb : 14*(12*a) ≤ ε := by linarith
  have he := (le_div_iff₀ (by positivity)).mp ha'.2
  have hj := joint_margin hh ha (by nlinarith : a ≤ 1) (by linarith)
  have h := prepared_input grid_growth (fun i => by linarith [grid_low i]) ha ha'.1
  obtain ⟨S₀,S₁,h₀,h₁,ht,hs₀,hs₁⟩ := realize h
  have hm := h₀.null.fixed.timelike.local_test
  rw [h₀.axial] at hm
  refine ⟨prepared a grid,S₀,S₁,3*(12*a),by positivity,by linarith,h₀,h₁,ht,
    hs₀.mono hb,hs₁.mono hb,?_,?_,
    modulus_thin.recurrent constant_pos h.smooth.continuous hj.control hm,
    fun _ => modulus_thin.often constant_pos h.smooth.continuous hj.control hm,
    ⟨probe_test,probe_inside⟩,grid_growth.prepared_fails ha⟩
  · exact fun _ _ _ _ _ => (h₀.transverse _ _ _ _ _).trans (hj _ _ _)
  · exact fun _ _ _ _ _ => (h₁.transverse _ _ _ _ _).trans (hj _ _ _)

#print axioms prepared_input
#print axioms weighted_pair
#print axioms separated_pair

end Tube
end Gravity.QEI
