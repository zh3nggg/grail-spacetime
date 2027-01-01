import Gpt.RootWindowMean

/-!
Sharp transfer for continuous nonnegative densities. The real length t can
have either sign. For negative t the inequality tests a lower bound. At a
jump of the extremal envelope continuous densities see its left limit.
-/
noncomputable section
namespace Gravity.Windows
open MeasureTheory Set intervalIntegral Filter Topology

variable {F f : ℝ → ℝ} {a b d x s t c : ℝ} {T : Tests}

def Density (T : Tests) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ x, 0 ≤ f x) ∧
  ∀ {h c}, T.step h c → ∀ x, (∫ y in x..x+h, f y) ≤ c

def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..x,f y

theorem primitive_diff (h : Continuous f) (a b : ℝ) :
    primitive f b - primitive f a = ∫ y in a..b,f y := by
  have he := integral_add_adjacent_intervals
    (h.intervalIntegrable (0:ℝ) a (μ:=volume)) (h.intervalIntegrable a b (μ:=volume))
  unfold primitive
  rw [← he,add_sub_cancel_left]

theorem Density.fits (g : Density T f) : Fits T (primitive f) := by
  constructor
  · intro a b hab
    rw [← sub_nonneg,primitive_diff g.1]
    exact intervalIntegral.integral_nonneg hab fun x _ => g.2.1 x
  · intro h c step a
    rw [← sub_le_iff_le_add',primitive_diff g.1]
    exact g.2.2 step a

theorem Density.transfer (g : Density T f) (B : ∀ s < t, envelope T s ≤ c) (x : ℝ) :
    (∫ y in x..x+t,f y) ≤ c := by
  have hc : Continuous (primitive f) :=
    continuous_primitive (fun a b => g.1.intervalIntegrable a b) 0
  have ht : Tendsto (fun u => primitive f (x+u)-primitive f x) (𝓝[<] t)
      (𝓝 (primitive f (x+t)-primitive f x)) :=
    ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).continuousWithinAt
  rw [← primitive_diff g.1]
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun s hs =>
    (g.fits.bound x s).trans (B s hs))

theorem Fits.smooth_witness (p : Fits T F) (h : s < t) :
    ∃ f, Density T f ∧ F s - F 0 ≤ ∫ y in (0:ℝ)..t,f y := by
  let d := (t-s)/2
  have hd : 0 < d := half_pos (sub_pos.mpr h)
  let G := Windows.back d F
  have hc : Continuous G := back_continuous d p.1
  have hg : Fits T G := p.back hd
  let H := Windows.back d G
  let f := fun y => (G y-G (y-d))/d
  have hf : Continuous f :=
    (hc.sub (hc.comp (continuous_id.sub continuous_const))).div_const d
  have piece (a b : ℝ) : (∫ y in a..b,f y) = H b-H a :=
    integral_eq_sub_of_hasDerivAt (fun x _ => back_derivative d hg.1 hc x)
      (hf.intervalIntegrable _ _)
  refine ⟨f,⟨hf,fun y => div_nonneg (sub_nonneg.mpr (hg.1 (sub_le_self y hd.le))) hd.le,?_⟩,?_⟩
  · intro l c g a
    rw [piece,sub_le_iff_le_add']
    exact (hg.back hd).2 g a
  · rw [piece]
    have eq : t-d-d = s := by unfold d; ring
    have lo : F (t-d-d) ≤ H t := ((back_bounds hd p.1 (t-d)).1.trans (back_bounds hd hg.1 t).1)
    rw [eq] at lo
    exact sub_le_sub lo
      ((back_bounds hd hg.1 0).2.trans (back_bounds hd p.1 0).2)

def Controls (T : Tests) (t c : ℝ) : Prop :=
  ∀ f, Density T f → ∀ x, (∫ y in x..x+t, f y) ≤ c

theorem sharp_continuous (T : Tests) (t c : ℝ) :
    Controls T t c ↔ ∀ s < t, envelope T s ≤ c := by
  refine ⟨fun h s hs => ?_,fun h _ g => g.transfer h⟩
  obtain ⟨f,hf,b⟩ := (envelope_fits T).smooth_witness hs
  simpa only [zero_add,envelope_zero,sub_zero] using b.trans (show
    (∫ y in (0:ℝ)..t,f y) ≤ c by simpa using h f hf 0)

theorem certificate (T : Tests) (t c : ℝ) :
    Controls T t c ↔ ∀ ε : ℝ, 0 < ε → ∃ a b, Walk T a b ∧ t-ε < a ∧ b < c+ε := by
  rw [sharp_continuous]
  constructor
  · intro h ε he
    have hu := h (t-ε/2) (by linarith)
    by_contra hn
    have hq : c+ε ≤ envelope T (t-ε/2) := by
      refine le_envelope ?_
      intro a b ha hw
      exact le_of_not_gt fun hlt => hn ⟨a,b,hw,by linarith,hlt⟩
    linarith
  · intro h s hs
    by_contra! hq
    let ε := min (t-s) (envelope T s-c)
    obtain ⟨a,b,w,ha,hb⟩ := h ε (lt_min (sub_pos.mpr hs) (sub_pos.mpr hq))
    have he : ε ≤ t-s := min_le_left _ _
    have hf : ε ≤ envelope T s-c := min_le_right _ _
    have h1 := envelope_le w (show s ≤ a by linarith)
    linarith

#print axioms sharp_continuous
#print axioms certificate
end Gravity.Windows
