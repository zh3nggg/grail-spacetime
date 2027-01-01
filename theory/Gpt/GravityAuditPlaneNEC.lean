import Gpt.GravityAuditPlaneRegular
import Gpt.GravityPlaneProfile
import Gpt.GravityAuditPlane

/-!
A nonflat smooth plane wave without a conjugate pair on its central
null geodesic must violate null nonnegativity on an open u-window.
The small-trace obstruction has a conserved signed radiation source.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {G inv : MetricField n}

def Nonflat (G inv : MetricField n) : Prop :=
  ∃ (p : Point n) (i j k l : Axis n), riemann G inv p i j k l ≠ 0

theorem Brinkmann.nonflat_iff (h : Brinkmann G inv) :
    Nonflat G inv ↔ generic G inv := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  constructor
  · intro hn
    rw [generic_iff hc hs]
    by_contra! hz
    have he : D = 0 := funext hz
    subst D
    obtain ⟨p,i,j,k,l,hn⟩ := hn
    have hv (p : Point n) (i j l : Axis n) :
        gamma (g 0) (inverse 0) p i j l = 0 := by
      rw [gamma_profile hc hs]
      have hdz : deriv (0 : ℝ → Mat n) (p u) = 0 := (hasDerivAt_const (p u) (0 : Mat n)).deriv
      cases i <;> cases j <;> cases l <;> simp [coefficients,profile,hdz]
    exact hn (by simp [riemann,sumN,dcoord,hv])
  · rintro ⟨t,a,b,e,f,hg⟩
    by_contra hn
    unfold Nonflat at hn
    push Not at hn
    exact hg (by simp [genericComponent,covRiemann,sumN,hn])

theorem Brinkmann.all_partials (h : Brinkmann G inv) : AllPartials G inv := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  exact Plane.all_partials (hd.of_le (by simp)) hs

theorem Brinkmann.radiation_eq (h : Brinkmann G inv) :
    einstein G inv = radiation (alongRic G inv) := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  have he : alongRic (g D) (inverse D) = fun t => (D t).trace := funext (ray_ricci hc hs)
  rw [he]
  exact funext fun p => funext fun i => funext fun j => einstein_profile hc hs p i j

theorem Brinkmann.nec_iff (h : Brinkmann G inv) (p : Point n) :
    NullNonnegative G (einstein G inv) p ↔ 0 ≤ alongRic G inv (p u) := by
  rw [h.radiation_eq]
  obtain ⟨D,_,_,rfl,rfl⟩ := h
  exact radiation_nec_iff D _ _

theorem Brinkmann.negative_ricci (h : Brinkmann G inv) (hn : 0 < n)
    (hg : Nonflat G inv) (ha : ∀ a b, ¬ axisConjugate G inv a b) :
    ∃ t, alongRic G inv t < 0 := by
  by_contra! hp
  obtain ⟨_,hd,hs,hr,hg',_⟩ := h.facts
  have hw : SampledANCC (fun _ _ => True) (ric (screenTidal G inv)) := by
    rw [← hr]
    intro ε hε
    refine ⟨0,?_⟩
    rintro a b ⟨_,hu,hv⟩
    exact (neg_nonpos.mpr hε.le).trans (intervalIntegral.integral_nonneg
      (by linarith : -a ≤ b) (fun t _ => hp t))
  obtain ⟨a,b,he⟩ := (universal_iff hn).mpr independent_no_strip _
    hd.continuous hs hw (hg'.mp (h.nonflat_iff.mp hg))
  exact h.disconjugate ha a b he

theorem Brinkmann.nec_failure (h : Brinkmann G inv) (hn : 0 < n)
    (hg : Nonflat G inv) (ha : ∀ a b, ¬ axisConjugate G inv a b) :
    ∃ t r : ℝ, 0 < r ∧ ∀ p : Point n, |p u - t| < r →
      ¬ NullNonnegative G (einstein G inv) p ∧
      ∀ a : Point n, a u ≠ 0 → pair (einstein G inv) p a a < 0 := by
  obtain ⟨t,ht⟩ := h.negative_ricci hn hg ha
  have hc : Continuous (alongRic G inv) := by
    rw [h.facts.2.2.2.1]
    exact ric_cont h.facts.2.1.continuous
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt hc continuous_const) t ht
  refine ⟨t,r,hr,?_⟩
  intro p hp
  have hl : alongRic G inv (p u) < 0 := hb (by simpa [Metric.mem_ball,Real.dist_eq] using hp)
  refine ⟨mt (h.nec_iff p).mp (not_le.mpr hl),?_⟩
  intro a ha'
  rw [h.radiation_eq,radiation_pair,mul_assoc]
  exact mul_neg_of_neg_of_pos hl (mul_self_pos.mpr ha')

theorem Brinkmann.signed_source (h : Brinkmann G inv) {κ : ℝ} (hκ : 0 < κ) :
    ∃ T : MetricField n,
      (∀ i j, ContDiff ℝ ∞ (fun p => T p i j)) ∧
      T = radiation (fun t => alongRic G inv t / κ) ∧
      (∀ p i j, einstein G inv p i j = κ * T p i j) ∧
      (∀ p k, divergence G inv T p k = 0) ∧
      (∀ p, NullNonnegative G T p ↔ 0 ≤ alongRic G inv (p u)) ∧
      ∀ S : MetricField n, (∀ p i j, einstein G inv p i j = κ * S p i j) → S = T := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  have he : alongRic (g D) (inverse D) = fun t => (D t).trace := funext (ray_ricci hc hs)
  rw [he]
  obtain ⟨T,ht,heq,hr,hn,hu⟩ := source_regular hd hs κ hκ
  exact ⟨T,ht,(source_iff hc hs κ hκ.ne' T).mp heq,heq,hr,hn,hu⟩

/-- Curvature budget along the entire affine line. It is not a
spacetime integral of the source over the transverse coordinates. -/
def FixedPlaneWave (Γ : ℝ → ℝ → Prop) (i : Fin n) (ε κ : ℝ)
    (G inv T : MetricField n) : Prop :=
  Brinkmann G inv ∧ AllPartials G inv ∧ nullAffineAxis G inv ∧
  Nonflat G inv ∧ generic G inv ∧ (∀ a b, ¬ axisConjugate G inv a b) ∧
  TracePrice (screenTidal G inv) ε ∧
  (∃ t, ∀ x : Vec n, x ≠ 0 → screenTidal G inv t *ᵥ x ≠ 0) ∧
  FixedPlaneSplit Γ i (screenTidal G inv) ∧
  (∀ a b, ContDiff ℝ ∞ (fun p => T p a b)) ∧
  T = radiation (fun t => alongRic G inv t / κ) ∧
  (∀ p a b, einstein G inv p a b = κ * T p a b) ∧
  (∀ p k, divergence G inv T p k = 0) ∧
  (∀ p a, pair T p a a ≤ 0) ∧
  ∃ t r : ℝ, 0 < r ∧ ∀ p : Point n, |p u - t| < r →
    ¬ NullNonnegative G T p ∧ ∀ a : Point n, a u ≠ 0 → pair T p a a < 0

theorem fixed_plane_wave_iff {Γ : ℝ → ℝ → Prop} (i : Fin n)
    (hn : 1 < n) {ε κ : ℝ} (he : 0 < ε) (hκ : 0 < κ) :
    (∃ G inv T : MetricField n, FixedPlaneWave Γ i ε κ G inv T) ↔
      ∃ s, ClosedStrip (Tail Γ s) := by
  rw [← fixed_plane_iff i hn he]
  constructor
  · rintro ⟨G,inv,T,h,_,_,_,_,ha,hp,hx,hf,_⟩
    exact ⟨screenTidal G inv,h.facts.2.1,h.facts.2.2.1,hp,hx,h.disconjugate ha,hf⟩
  · rintro ⟨D,hd,hs,hp,hx,ha,hf⟩
    have hc := hd.differentiable (by simp)
    have h : Brinkmann (g D) (inverse D) := ⟨D,hd,hs,rfl,rfl⟩
    have ht := tidal_eq hc hs
    have hg : generic (g D) (inverse D) := by
      obtain ⟨t,hx⟩ := hx
      refine (generic_iff hc hs).mpr ⟨t,fun hz => ?_⟩
      have hh := hx (Pi.single i 1) (by intro h0; simpa using congrFun h0 i)
      exact hh (by rw [hz,zero_mulVec])
    have hn' := h.nonflat_iff.mpr hg
    have ha' : ∀ a b, ¬ axisConjugate (g D) (inverse D) a b :=
      fun a b => mt (axis_conjugate_iff hc hs).mp (ha a b)
    obtain ⟨T,hT,hρ,hE,hC,hN,_⟩ := h.signed_source hκ
    refine ⟨_,_,T,h,h.all_partials,h.facts.1,hn',hg,ha',by rwa [ht],by rwa [ht],
      by rwa [ht],hT,hρ,hE,hC,?_,?_⟩
    · intro p a
      rw [hρ,radiation_pair,mul_assoc,ric_eq hc hs,ht]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (hp.2.1 (p u)).2 hκ.le) (mul_self_nonneg _)
    · obtain ⟨t,r,hr,hw⟩ := h.nec_failure (by omega) hn' ha'
      refine ⟨t,r,hr,?_⟩
      intro p hh
      have hl := (hw p hh).1
      rw [h.nec_iff] at hl
      refine ⟨mt (hN p).mp hl,?_⟩
      intro a ha₀
      rw [hρ,radiation_pair,mul_assoc]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (lt_of_not_ge hl) hκ)
        (mul_self_pos.mpr ha₀)

end Gravity.Plane
