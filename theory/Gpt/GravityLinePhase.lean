import Gpt.GravityLineMinimal
import Gpt.GravityPointCoupling

/-!
For a single earlier phase the criterion is affine spanning,
independently of the waveform. Thus with at most n+1 senders
all phases must actually be the same and all sites must form
an affine frame. A missing direction can only be measured by
using extra information at a different phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {Y : ℝ → FieldVec n} {L : Set (Sender n)}

theorem BeforePhase.launch (hab : a < b) : BeforePhase (Plane.launch a S) b := by
  rintro _ ⟨_,_,rfl⟩
  exact hab

theorem FromSites.launch (S : Set (FieldVec n)) (a : ℝ) :
    FromSites (Plane.launch a S) S := by
  rintro _ ⟨_,hx,rfl⟩
  exact hx

theorem normal_alias (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b)
    (hab : a < b) (hy : GlobalField D Y) (h₁ : Y a = 0)
    (h₂ : deriv Y a = e) (he : e ≠ 0)
    (hz : ∀ s ∈ S, s ⬝ᵥ e = v) :
    Y b ≠ 0 ∧ Reads D (launch a S) b (Y b) (-(Y b)) (-v) v := by
  constructor
  · intro h
    have hh := coupler_initial hd hs hb ha hy hab h₁ h
    rw [mulVec_zero,h₂,eq_comm,neg_eq_zero] at hh
    exact he hh
  · rintro _ ⟨s,hx,rfl⟩
    obtain ⟨Z,hZ,h₀,h₃⟩ := field_endpoints hd hab (ha _ _) s 0
    have hh := reads_midpoint hd hs hb ha hab hZ h₀ h₃ (Y b) (-v) v
    rw [zero_add,zero_sub,← cross_velocity hd hs hb ha hZ hab h₀ h₃,
      cross_initial hd hs hb ha hy hab h₁ rfl,h₂,hz s hx] at hh
    exact hh.mpr (by ring)

theorem resolving_launch_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) :
    Resolving D (launch a S) b ↔ FullSites S := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  constructor
  · intro h
    have hn : S.Nonempty := by
      by_contra! hh
      exact zero_ne_one (h 0 0 0 1 (by simp [Reads,launch,hh])).2
    obtain ⟨p,hp⟩ := hn
    refine ⟨⟨p,hp⟩,?_⟩
    intro z hz
    by_contra he
    have hc (s : FieldVec n) (hs : s ∈ S) : s ⬝ᵥ z = p ⬝ᵥ z := by
      simpa only [sub_dotProduct,sub_eq_zero] using hz s hs p hp
    obtain ⟨Y,hy,h₁,h₂⟩ := field_initial hd a 0 z
    obtain ⟨hf,hr⟩ := normal_alias hd hs hb ha hab hy h₁ h₂ he hc
    have hh := (h _ _ _ _ hr).1
    have h₃ : (2 : ℝ) • Y b = 0 := by rw [two_smul,← sub_neg_eq_add,← hh,sub_self]
    exact hf ((smul_eq_zero.mp h₃).resolve_left two_ne_zero)
  · intro hf x y v w hh
    exact one_phase_separates hd hs hb ha hab hf (fun z hz => hh _ ⟨z,hz,rfl⟩)

theorem small_resolving_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hu : BeforePhase L b)
    (hc : L.encard ≤ ((n+1 : ℕ) : ENat)) :
    Resolving D L b ↔ ∃ a < b, ∃ S, FullSites S ∧ L = launch a S := by
  constructor
  · intro h
    obtain ⟨a,hab,he⟩ := h.one_time hd hs ha hu hc
    have hh : L = launch a (Prod.snd '' L) := by
      ext l
      rw [mem_launch]
      constructor
      · intro hl
        exact ⟨he l hl,⟨l,hl,rfl⟩⟩
      · rintro ⟨hh,⟨r,hr,hr'⟩⟩
        have hrl : r = l := Prod.ext ((he r hr).trans hh.symm) hr'
        exact hrl ▸ hr
    exact ⟨a,hab,_,(resolving_launch_iff hd hs ha hab).mp (hh ▸ h),hh⟩
  · rintro ⟨a,hab,S,hf,rfl⟩
    exact (resolving_launch_iff hd hs ha hab).mpr hf

theorem few_senders_require_span (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hu : BeforePhase L b)
    (hc : L.encard ≤ ((n+1 : ℕ) : ENat)) (hi : FromSites L S)
    (h : Resolving D L b) : FullSites S := by
  obtain ⟨a,hab,K,hf,rfl⟩ := (small_resolving_iff hd hs ha hu hc).mp h
  have hh : K ⊆ S := fun x hx => hi _ ⟨x,hx,rfl⟩
  exact ⟨hf.1.mono hh,fun z hz => hf.2 z (fun x hx y hy => hz x (hh hx) y (hh hy))⟩

theorem HyperplaneSites.not_full (hf : HyperplaneSites S e) : ¬ FullSites S := by
  intro hi
  exact hf.2.1 (hi.2 e (fun x hx y hy => by rw [sub_dotProduct,hf.perp hx,hf.perp hy,sub_self]))

theorem HyperplaneSites.minimum (hf : HyperplaneSites S e)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (hu : BeforePhase L b) (hi : FromSites L S) (h : Resolving D L b) :
    ((n+1 : ℕ) : ENat) < L.encard :=
  lt_of_not_ge (fun hc => hf.not_full (few_senders_require_span hd hs ha hu hc hi h))

end Gravity.Plane
