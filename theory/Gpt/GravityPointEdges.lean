import Gpt.GravityPointAlignment
import Gpt.GravityFlightGerms

/-!
The four-point delay loop is calibrated in the source.
The target sampling frame and even its dimension are unknown.
Only a same-phase ordering of the fibres is needed as input.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {φ : ℝ ≃o ℝ}

theorem Alignment.fiber_coordinates {U : ι → FieldVec n} {V : ι → FieldVec m}
    {A : ι → Label ≃ Label} (h : Alignment D E U V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) :
    ∃ W : ι → ℝ → ℝ ≃o ℝ, ∀ x s v, A x (s,v) = (φ s,W x s v) := by
  let f (x : ι) (s v : ℝ) := (A x (s,v)).2
  have hh (x : ι) (s v : ℝ) : A x (s,v) = (φ s,f x s v) := Prod.ext (hp _ _) rfl
  have hm (x : ι) (s : ℝ) : StrictMono (f x s) := by
    intro v w hvw
    have hu := h x x (s,w) (s,v)
    rw [hh,hh] at hu
    exact lt_of_not_ge (fun ht => hvw.not_ge ((vertical_iff_all D (U x) s w v).mp
      (hu.mpr ((vertical_iff_all E (V x) (φ s) _ _).mpr ht))))
  have hb (x : ι) (s : ℝ) : Function.Surjective (f x s) := by
    intro w
    obtain ⟨⟨t,v⟩,ht⟩ := (A x).surjective (φ s,w)
    rw [hh] at ht
    have hts : t = s := φ.injective (congrArg Prod.fst ht)
    subst t
    exact ⟨v,congrArg Prod.snd ht⟩
  exact ⟨fun x s => (hm x s).orderIsoOfSurjective (f x s) (hb x s),hh⟩

variable {V : Station n → FieldVec m} {A : SheetMap n}

def sampleSite (V : Station n → FieldVec m) (x : FieldVec n) : FieldVec m := by
  classical
  exact if h : x ∈ stations n then V ⟨x,h⟩ else 0

theorem sampleSite_val (V : Station n → FieldVec m) (x : Station n) :
    sampleSite V x.val = V x := by simp [sampleSite,x.property]

def sampledFlight (E : ℝ → Mat m) (V : Station n → FieldVec m) : Times n :=
  fun s t x y => flight (Reach (g E)) s t (sampleSite V x) (sampleSite V y)

theorem Alignment.edges (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ W : Station n → ℝ → ℝ ≃o ℝ, (∀ x s v, A x (s,v) = (φ s,W x s v)) ∧
      NearEdges (flight (Reach (g D))) (sampledFlight E V) φ W := by
  obtain ⟨W,hw⟩ := h.fiber_coordinates hp
  refine ⟨W,hw,?_⟩
  intro r
  obtain ⟨J,hj,hJ⟩ := finite_flight_near hd hs r
  obtain ⟨K,hk,hK⟩ := finite_flight_near he ht (φ r)
  refine ⟨J ∩ φ ⁻¹' K,inter_mem hj (φ.continuous.continuousAt hk),?_⟩
  intro s ha t hb hst x y
  apply maps_threshold
  intro v w
  rw [sampledFlight,sampleSite_val,sampleSite_val,← hJ s ha.1 t hb.1 hst,
    ← hK _ ha.2 _ hb.2 (φ.strictMono hst)]
  have hh := h x y (s,v) (t,w)
  rw [hw,hw] at hh
  exact hh

theorem sampled_coupler (hv : V (origin n) = 0) (E : ℝ → Mat m) (s t : ℝ) (i j : Fin n) :
    coupler (sampledFlight E V) s t i j =
      crossDelay (flight (Reach (g E))) (V (marker i)) (V (marker j)) s t := by
  have h₀ : sampleSite V 0 = 0 := (sampleSite_val V (origin n)).trans hv
  have h₁ (k : Fin n) : sampleSite V (basis k) = V (marker k) := sampleSite_val V (marker k)
  simp only [coupler,of_apply,sampledFlight,crossDelay,h₀,h₁]

theorem Alignment.comparison (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hv : V (origin n) = 0) (i₀ : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ k : ℝ, 0 < k ∧ ∀ s, ∀ᶠ t in 𝓝[>] s, ∀ i j : Fin n,
      crossDelay (flight (Reach (g D))) (basis i) (basis j) s t =
        k * crossDelay (flight (Reach (g E))) (V (marker i)) (V (marker j)) (φ s) (φ t) := by
  obtain ⟨W,_,hw⟩ := h.edges hp hd hs he ht
  obtain ⟨k,hk,hL⟩ := hw.affine i₀ hd hs
  refine ⟨k⁻¹,inv_pos.mpr hk,?_⟩
  intro s
  obtain ⟨U,hu,hU⟩ := hw.scale hk hL s
  have hm : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  filter_upwards [hm,mem_nhdsWithin_of_mem_nhds hu] with t hst ht
  intro i j
  have hh := congrArg (fun M : Mat n => M i j) (hU s (mem_of_mem_nhds hu) t ht hst)
  simp only [Matrix.smul_apply,smul_eq_mul,sampled_coupler hv] at hh
  exact hh

end Gravity.Plane
