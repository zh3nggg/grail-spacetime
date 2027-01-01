import Gpt.GravityAuditTubeTheorem
import Gpt.GravityAuditTubePower
import Gpt.GravityAuditTubePairs
import Gpt.GrailQCuts

/-!
Sharp classification for the upper limit of ordinary two-sided
integrals, absolutely convergent integrals, and geometric focusing.
The countermodels satisfy both numerical laws at once.
-/
noncomputable section
namespace Gravity.Tube
open Matrix Gravity.Parallel Gravity.Plane Gravity.Plane.Axis Real Set MeasureTheory QEI
open scoped Matrix.Norms.Operator ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {S : MetricField n} {W : ℝ → ℝ} {α ε p : ℝ}

def Ensures (n : ℕ) (α : ℝ) (W : ℝ → ℝ) (P : (ℝ → ℝ) → Prop) : Prop :=
  ∀ D : ℝ → Mat n, ∀ S : MetricField n,
    ContDiff ℝ ∞ D → (∀ t, (D t).IsSymm) → EinsteinPair α D S →
    (NullLaw W D S ∨ EnergyLaw W D S) → P (along S)

def Recurs (T : ℝ → ℝ) : Prop :=
  ∀ ε A : ℝ, 0 < ε → 0 < A → ∃ t, A ≤ t ∧ -ε ≤ ∫ x in -t..t, T x

def Averaged (T : ℝ → ℝ) : Prop := Integrable T → 0 ≤ ∫ t, T t

theorem Recurs.averaged {T : ℝ → ℝ} (h : Recurs T) : Averaged T :=
  fun hi => Recurrent.integral (T := fun t _ => T t) h hi

theorem Wide.recurs (h : Wide W) (hW : ∀ t, 0 < W t) (ha : 0 < α) :
    Ensures n α W Recurs := by
  intro D S hd hs he hl
  have hc := hd.differentiable (by simp)
  have ht := he.source hc hs ha
  rw [ht] at hl ⊢
  rw [along_radiation]
  have hT : ProfileContinuous (fun t _ => ric D t / α) :=
    ((ric_cont hd.continuous).div_const α).comp continuous_fst
  rcases hl with hN|hE
  · exact (h.often QEI.Flat.constant_pos (hN.axis hc hs hW) patch_fixture).recurrent hT
  · exact (h.often (by positivity : 0 < 1 / (32*π^2))
      (hE.axis hc hs hW) patch_fixture).recurrent hT

theorem Countermodel.not_averaged (h : Countermodel W α ε D S) :
    ¬ Ensures n α W Averaged :=
  fun hh => h.violation.not_ge (hh D S h.smooth h.symm h.equation (Or.inr h.energy) h.finite)

theorem classification (hn : 0 < n) (ha : 0 < α) (hw : Continuous W)
    (hW : ∀ t, 0 < W t) :
    (Wide W ↔ Ensures n α W Recurs) ∧ (Wide W ↔ Ensures n α W Averaged) ∧
    (Wide W ↔ Forces n α W) ∧
    (¬ Wide W ↔ ∀ ε > 0, ∃ (D : ℝ → Mat n) (S : MetricField n), Countermodel W α ε D S) := by
  have hd := width_dichotomy hn ha hw hW
  have hf : Ensures n α W Recurs → Ensures n α W Averaged :=
    fun h D S hc hs he hl => (h D S hc hs he hl).averaged
  have hr : Ensures n α W Averaged → Wide W := by
    intro h
    by_contra ht
    obtain ⟨_,_,hh⟩ := hd.2.mp ht 1 zero_lt_one
    exact hh.not_averaged h
  exact ⟨⟨fun h => h.recurs hW ha,fun h => hr (hf h)⟩,
    ⟨fun h => hf (h.recurs hW ha),hr⟩,hd⟩

theorem power_classification (hn : 0 < n) (ha : 0 < α) (hp : 0 ≤ p) :
    (p < 2 ↔ Ensures n α (taper p) Recurs) ∧
    (p < 2 ↔ Ensures n α (taper p) Averaged) ∧
    (p < 2 ↔ Forces n α (taper p)) ∧
    (2 ≤ p ↔ ∀ ε > 0, ∃ (D : ℝ → Mat n) (S : MetricField n),
      Countermodel (taper p) α ε D S) := by
  simpa only [taper_rate hp,not_lt] using
    classification hn ha (taper_continuous p) (taper_pos p)

end Gravity.Tube
