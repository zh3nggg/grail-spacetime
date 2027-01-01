import Gpt.GravityPointFork

/-!
Every observed event belongs to a short segment of an observed
timelike line. Each proper subinterval contains incomparable
observed events, so the line supplies intrinsic tests on either
side of the event.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D B E : ℝ → Mat n} {x y : Record S}
  {l r a b M : ℝ}

theorem finite_fork (hu : mu x < mu y) (hf : FiniteFlight D (mu x) (mu y))
    (h : flight (Reach (g D)) (mu x) (mu y) x.1 y.1 < nu y - nu x) :
    Forked (observedOrder D) x y := by
  let k := flight (Reach (g D)) (mu x) (mu y) x.1 y.1
  let A := relocate x (mu x,nu y-k)
  let B := relocate y (mu y,nu x+k)
  have he (v w : ℝ) : observedOrder D (relocate x (mu x,v)) (relocate y (mu y,w)) ↔
      k ≤ w-v := hf x.1 y.1 v w
  have hh : k < nu y - nu x := h
  refine ⟨(he (nu x) (nu y)).mpr hh.le,A,B,?_,?_,?_,?_,?_,?_⟩
  · exact (vertical_iff_all D x.1 (mu x) (nu x) (nu y-k)).mpr (by linarith)
  · exact (he (nu y-k) (nu y)).mpr (by linarith)
  · exact (he (nu x) (nu x+k)).mpr (by linarith)
  · exact (vertical_iff_all D y.1 (mu y) (nu x+k) (nu y)).mpr (by linarith)
  · exact fun hr => (show ¬ k ≤ (nu x+k) - (nu y-k) by linarith) ((he _ _).mp hr)
  · exact fun hr => hu.not_ge hr.phase

def fixedLine (x : Record S) (M t : ℝ) : Record S :=
  relocate x (t,nu x+M*(t-mu x))

theorem fixedLine_self (x : Record S) (M : ℝ) : fixedLine x M (mu x) = x := by
  simp [fixedLine,relocate,mu,nu,event,atLabel,co]

theorem fixedLine_cont (x : Record S) (M : ℝ) :
    Continuous (fun t => event (fixedLine x M t)) :=
  (c1_co (U := id) (V := fun t => nu x + M*(t-mu x)) (y := fun _ => x.1.val) contDiff_id (contDiff_const.add (contDiff_const.mul
    (contDiff_id.sub contDiff_const))) contDiff_const).continuous

theorem fixedLine_cost (x : Record S) (hab : a < b)
    (hM : ∀ t ∈ Icc a b, profile D (co t 0 x.1.val) ≤ 2*M) :
    observedOrder D (fixedLine x M a) (fixedLine x M b) := by
  let P (t : ℝ) := event (fixedLine x M t)
  have hc : ContDiff ℝ 1 P := c1_co (U := id) (V := fun t => nu x + M*(t-mu x)) (y := fun _ => x.1.val) contDiff_id (contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))) contDiff_const
  refine ⟨a,b,P,hab.le,rfl,rfl,hc.contDiffOn.absolutelyContinuousOnInterval,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
  have hm : HasDerivAt (fun t : ℝ => nu x + M*(t-mu x)) M t := by
    simpa using (((hasDerivAt_id' t).sub_const (mu x)).const_mul M).const_add (nu x)
  refine ⟨co 1 M 0,point_rate_iff.mpr ⟨hasDerivAt_id' t,hm,hasDerivAt_const t x.1.val⟩,
    zero_le_one,?_,fun h => (one_ne_zero h).elim⟩
  have hh : profile D (P t) ≤ 2*M := hM t ht
  simp only [pair_formula,co,trans_co,zero_dotProduct]
  linarith

theorem local_line (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (x : Record S) :
    ∃ (M l r : ℝ), l < mu x ∧ mu x < r ∧
      ∀ a b, l < a → a < b → b < r →
      Forked (observedOrder D) (fixedLine x M a) (fixedLine x M b) := by
  obtain ⟨U,hu,hU⟩ := finite_flight_near hd hs (mu x)
  let F (t : ℝ) := profile D (co t 0 x.1.val)
  have hc : Continuous F :=
    ((continuous_const.dotProduct (hd.matrix_mulVec continuous_const)).neg)
  let K := F (mu x) + 1
  have hk : ∀ᶠ t in 𝓝 (mu x), F t < K :=
    hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨l,r,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hk)
  refine ⟨K/2+1,l,r,hr.1,hr.2,?_⟩
  intro a b hl hab ha
  have ho : Icc a b ⊆ U ∩ {t | F t < K} := (Icc_subset_Ioo hl ha).trans hi
  have hf := hU _ (ho (left_mem_Icc.mpr hab.le)).1 _ (ho (right_mem_Icc.mpr hab.le)).1 hab
  have hw : observedOrder D (fixedLine x (K/2) a) (fixedLine x (K/2) b) :=
    fixedLine_cost x hab (fun t ht => by
      change F t ≤ 2 * (K/2)
      linarith [(show F t < K from (ho ht).2)])
  have h₁ := (hf x.1 x.1 (nu (fixedLine x (K/2) a)) (nu (fixedLine x (K/2) b))).mp hw
  refine finite_fork hab hf ?_
  apply h₁.trans_lt
  change nu x + K/2*(b-mu x) - (nu x + K/2*(a-mu x)) <
    nu x + (K/2+1)*(b-mu x) - (nu x + (K/2+1)*(a-mu x))
  linarith

end Gravity.Plane
