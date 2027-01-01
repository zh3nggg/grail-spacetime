import Gpt.GravityClassification

/-!
Physical affine changes of parameter, including a shift of the
origin and reversal of orientation. An integrated tidal observation
scales by |c|, while the pointwise tidal matrix scales by c².
-/
noncomputable section
namespace Gravity.Parallel
open Matrix Filter MeasureTheory Set Module
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {c : ℝ}

def changeClock (c d : ℝ) (D : ℝ → Mat n) (t : ℝ) : Mat n :=
  c^2 • D (c*t+d)

def changeEnds (c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if 0 < c then (|c| * p.1 + (-d), |c| * p.2+d) else (|c| * p.2 + (-d), |c| * p.1+d)

theorem shift_end (hc : 0 < c) (d : ℝ) :
    Tendsto (fun t => c*t+d) affineEnd affineEnd := by
  intro S hs
  obtain ⟨r,A,ha,hf,hr⟩ := eventually_affineEnd (P := fun t => t ∈ S) |>.mp hs
  let B := (fun t => c*t+d) ⁻¹' A
  have hb : IsClosed B := ha.preimage (by fun_prop)
  have he : volume B ≠ ⊤ := by
    change volume ((c * ·) ⁻¹' ((· + d) ⁻¹' A)) ≠ ⊤
    rw [Real.volume_preimage_mul_left hc.ne',measure_preimage_add_right]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  change ∀ᶠ t in affineEnd, c*t+d ∈ S
  refine eventually_affineEnd.mpr ⟨(r-d)/c,B,hb,he,?_⟩
  intro t ht hn
  exact hr _ (by linarith [(div_le_iff₀ hc).mp ht]) hn

theorem changeEnds_tendsto (hc : c ≠ 0) (d : ℝ) :
    Tendsto (changeEnds c d) (affineEnd ×ˢ affineEnd) (affineEnd ×ˢ affineEnd) := by
  have h₁ := shift_end (abs_pos.mpr hc) (-d)
  have h₂ := shift_end (abs_pos.mpr hc) d
  by_cases hp : 0 < c
  · unfold changeEnds
    simp only [ite_eq_left hp]
    exact (h₁.comp tendsto_fst).prodMk (h₂.comp tendsto_snd)
  · unfold changeEnds
    simp only [ite_eq_right hp]
    exact (h₁.comp tendsto_snd).prodMk (h₂.comp tendsto_fst)

theorem changeClock_cut (D : ℝ → Mat n) (hc : c ≠ 0) (d u v : ℝ) :
    mCut (changeClock c d D) u v =
      |c| • mCut D (changeEnds c d (u,v)).1 (changeEnds c d (u,v)).2 := by
  unfold mCut changeClock
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_comp_mul_add D hc,smul_smul,
    show c^2 * c⁻¹ = c by field_simp]
  rcases hc.lt_or_gt with h|h
  · simp only [changeEnds,ite_eq_right h.not_gt,abs_of_neg h]
    rw [show -(-c*v + -d) = c*v+d by ring,show -c*u+d = c*(-u)+d by ring,
      intervalIntegral.integral_symm,smul_neg,neg_smul]
  · simp only [changeEnds,ite_eq_left h,abs_of_pos h]
    rw [show -(c*u + -d) = c*(-u)+d by ring]

theorem projected_changeClock (D : ℝ → Mat n) (hc : c ≠ 0) (d : ℝ) (x : Vec n)
    (p : ℝ × ℝ) :
    projectedCut (changeClock c d D) x p =
      ((|c| : ℝ) : EReal) * projectedCut D x (changeEnds c d p) := by
  simp only [projectedCut,changeClock_cut D hc,Prod.mk.eta,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul,EReal.coe_mul]

theorem canonical_changeClock (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hc : c ≠ 0) (d : ℝ) (x : Vec n) :
    canonical (changeClock c d D) x = ((|c| : ℝ) : EReal) * canonical D x := by
  have hh := ((disconjugate_limit hd hs ha).2.1 x).comp (changeEnds_tendsto hc d)
  have ht := EReal.Tendsto.const_mul (a := ((|c| : ℝ) : EReal)) hh
    (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have he : projectedCut (changeClock c d D) x =
      fun p => ((|c| : ℝ) : EReal) * (projectedCut D x ∘ changeEnds c d) p :=
    funext (projected_changeClock D hc d x)
  unfold canonical
  rw [he]
  exact ht.liminf_eq

end Gravity.Parallel
