import Grail.Order.Thresholds

/-!
# Monotone clocks and local recovery of the tidal profile
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

def stations (n : ℕ) : Set (FieldVec n) :=
  {x | x = 0 ∨ ∃ i : Fin n, x = basis i}

theorem zero_station (n : ℕ) : 0 ∈ stations n := Or.inl rfl

theorem basis_station {n : ℕ} (i : Fin n) : basis i ∈ stations n := Or.inr ⟨i,rfl⟩

theorem stations_nonempty (n : ℕ) : (stations n).Nonempty := ⟨0,zero_station n⟩

def FiberMatch {n : ℕ} (S : Set (FieldVec n)) (D E : ℝ → Mat n)
    (P : ↥S → ℝ ≃ ℝ) (W : ↥S → ℝ → ℝ ≃ ℝ) : Prop :=
  ∀ (x y : ↥S) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
    Reach (g E) (co (P x s) (W x s v) x) (co (P y t) (W y t w) y)

variable {n : ℕ} {S : Set (FieldVec n)} {D E B C : ℝ → Mat n}
  {P : ↥S → ℝ ≃ ℝ} {W : ↥S → ℝ → ℝ ≃ ℝ}

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

abbrev Station (n : ℕ) := ↥(stations n)
def origin (n : ℕ) : Station n := ⟨0,zero_station n⟩
def marker {n : ℕ} (i : Fin n) : Station n := ⟨basis i,basis_station i⟩

variable {n : ℕ} {D E B C : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

theorem maps_threshold (U V : ℝ ≃o ℝ) {a b : ℝ}
    (h : ∀ v w, a ≤ w - v ↔ b ≤ V w - U v) (v : ℝ) :
    V (v+a) = U v + b := by
  apply le_antisymm
  · obtain ⟨w,hw⟩ := V.surjective (U v + b)
    have he := (h v w).mpr (by linarith)
    exact (V.monotone (show v+a ≤ w by linarith)).trans hw.le
  · linarith [(h v (v+a)).mp (by linarith)]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ}

theorem Rescaled.refl (F : Times n) : Rescaled F F (OrderIso.refl ℝ) 1 :=
  fun a b _ => by simp

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {a b d A : ℝ} {P : Grid}

def SameCoupling (F H : Times n) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → coupler F s t = coupler H s t

theorem SameCoupling.elapsed_eq (h : SameCoupling F H a b) (hp : Fine a b d P) (i : Fin n) :
    elapsed F i P = elapsed H i P := by
  apply sum_congr rfl
  intro k hk
  have he := Nat.le_of_lt_succ (mem_range.mp hk)
  have hc := h _ (hp.mem (i := k) (by omega)) _ (hp.mem (i := k+1) (by omega))
    (hp.2.2 k he).1
  change -((coupler F _ _ i i)⁻¹) = -((coupler H _ _ i i)⁻¹)
  rw [hc]

theorem SameCoupling.network_eq (h : SameCoupling F H a b) (hp : Fine a b d P) (i j : Fin n) :
    network F i j P = network H i j P := by
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  have h₀ := hp.mem (i := k) (by omega)
  have h₁ := hp.mem (i := k+1) (by omega)
  have h₂ := hp.mem (i := k+2) (by omega)
  have hu := (hp.2.2 k (by omega)).1
  have hv := (hp.2.2 (k+1) (by omega)).1
  rw [networkSplit,networkSplit,advance,advance,h _ h₀ _ h₁ hu,
    h _ h₁ _ h₂ hv,h _ h₀ _ h₂ (hu.trans hv)]

theorem SameCoupling.decode (h : SameCoupling F H a b) (i : Fin n) :
    spanRead F i a b = spanRead H i a b ∧ networkBlock F a b = networkBlock H a b := by
  have hp : ∀ᶠ P in meshes a b, Fine a b 1 P :=
    meshes_eventually.mpr ⟨1,one_pos,fun _ h => h⟩
  constructor
  · have hh : elapsed F i =ᶠ[meshes a b] elapsed H i := hp.mono fun _ hr => h.elapsed_eq hr i
    unfold spanRead limUnder
    rw [Filter.map_congr hh]
  · ext j k
    have hh : network F j k =ᶠ[meshes a b] network H j k := hp.mono fun _ hr => h.network_eq hr j k
    simp only [networkBlock,Matrix.of_apply,limUnder,Filter.map_congr hh]

def scaledTable (F : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) : Times n :=
  fun a b x y => A * F (φ a) (φ b) x y

theorem scaledTable_rescaled (F : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) :
    Rescaled (scaledTable F φ A) F φ A := by
  intro a b _
  ext i j
  simp only [coupler,scaledTable,Matrix.of_apply,Matrix.smul_apply,crossDelay,smul_eq_mul]
  ring

theorem local_comparison (i : Fin n) (hA : 0 < A)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (ha : ∀ a b, ¬ Conjugate D a b)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : ∀ a b, ¬ Conjugate E a b)
    (hab : a < b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      coupler (flight (Reach (g D))) s t = A • coupler (flight (Reach (g E))) (φ s) (φ t)) :
    b - a = A⁻¹ * (φ b - φ a) ∧
    (∫ t in a..b, D t) = A • ∫ t in φ a..φ b, E t := by
  have hr := scaledTable_rescaled (flight (Reach (g E))) φ A
  have hu := Rescaled.refl (flight (Reach (g D)))
  have hh : SameCoupling (flight (Reach (g D))) (scaledTable (flight (Reach (g E))) φ A) a b :=
    fun s hs t ht hv => (h s hs t ht hv).trans (hr s t hv).symm
  obtain ⟨h₁,h₂⟩ := hh.decode i
  rw [hu.span_eq one_pos hd hs ha i hab,hr.span_eq hA he ht hf i hab] at h₁
  rw [hu.block_eq one_pos hd hs ha hab,hr.block_eq hA he ht hf hab] at h₂
  exact ⟨by simpa using h₁,by simpa using h₂⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n}

def columns (n : ℕ) : (Fin n → FieldVec n) →ₗ[ℝ] Mat n where
  toFun := fun x => Matrix.of fun i j => x j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem neutral_jacobi (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ J V : ℝ → Mat n, J r = 1 ∧ V r = 0 ∧
      ∀ t, HasDerivAt J (V t) t ∧ HasDerivAt V (-(D t * J t)) t ∧
        (J t)ᵀ * V t = (V t)ᵀ * J t := by
  choose Y hy hx hv using fun j : Fin n => field_initial hd r (fun i => (1 : Mat n) i j) 0
  let J (t : ℝ) := columns n (fun i => Y i t)
  let V (t : ℝ) := columns n (fun i => deriv (Y i) t)
  refine ⟨J,V,?_,?_,fun t => ⟨?_,?_,?_⟩⟩
  · ext i j
    exact congrFun (hx j) i
  · ext i j
    exact congrFun (hv j) i
  · exact (columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun j => ((hy j).1.differentiable (by norm_num) t).hasDerivAt)
  · have hh : HasDerivAt (fun s j => deriv (Y j) s)
        (fun j => -(D t *ᵥ Y j t)) t := hasDerivAt_pi.mpr fun j => (hy j).2 t
    exact (columns n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hh
  · ext i j
    have hh := flight_wronskian hs (hy i) (hy j) t r
    rw [hv,hv,dotProduct_zero,dotProduct_zero,sub_zero,sub_eq_zero] at hh
    exact hh.trans (dotProduct_comm _ _)

theorem local_riccati (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ B : ℝ → Mat n, ∀ᶠ t in 𝓝 r,
      (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t := by
  obtain ⟨J,V,hJ,_,h⟩ := neutral_jacobi hd hs r
  have hj : Continuous J := continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
  have h₀ : (J r).det ≠ 0 := by simp [hJ]
  refine ⟨radius J V,?_⟩
  filter_upwards [hj.matrix_det.continuousAt.eventually_ne h₀] with t ht
  obtain ⟨dj,dv,hw⟩ := h t
  have hu := isUnit_iff_ne_zero.mpr ht
  refine ⟨radius_symm hw hu,?_⟩
  have di := inv_deriv dj ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have he := dv.fun_mul di
  have eq : -(D t * J t) * (J t)⁻¹ + V t * -((J t)⁻¹ * V t * (J t)⁻¹) =
      -(radius J V t * radius J V t + D t) := by
    rw [neg_mul,mul_nonsing_inv_cancel_right _ _ hu]
    unfold radius
    noncomm_ring
  rw [eq] at he
  exact he

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {p q : Point n}

theorem causal_phase_interval {G : MetricField n} {P : ℝ → Point n} {a b t : ℝ}
    (hP : AbsolutelyContinuousOnInterval P a b)
    (ht : ∀ᵐ r ∂volume.restrict (Icc a b), ∃ k, HasDerivAt P k r ∧ future G (P r) k)
    (h : t ∈ Icc a b) : P t u ∈ Icc (P a u) (P b u) := by
  have hm {s r : ℝ} (hs : a ≤ s) (hr : r ≤ b) (h₁ : s ≤ r) : Reach G (P s) (P r) := by
    have hh := Icc_subset_Icc hs hr
    refine ⟨s,r,P,h₁,rfl,rfl,hP.mono ?_,ae_mono (Measure.restrict_mono_set _ hh) ht⟩
    rwa [uIcc_of_le h₁,uIcc_of_le (hs.trans (h₁.trans hr))]
  exact ⟨(hm le_rfl h.2 h.1).u_le,(hm h.1 le_rfl h.2).u_le⟩

theorem Reach.replace_on (h : Reach (g D) p q)
    (he : EqOn D E (Icc (p u) (q u))) : Reach (g E) p q := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  refine ⟨a,b,P,hab,rfl,rfl,hP,?_⟩
  filter_upwards [ht,ae_restrict_mem measurableSet_Icc] with t hs hm
  obtain ⟨k,hk,hf⟩ := hs
  have hh := he (causal_phase_interval hP ht hm)
  refine ⟨k,hk,hf.1,?_,hf.2.2⟩
  simpa only [pair_formula,profile,hh] using hf.2.1

theorem reach_eq_on (he : EqOn D E (Icc (p u) (q u))) :
    Reach (g D) p q ↔ Reach (g E) p q :=
  ⟨fun h => h.replace_on he,fun h => h.replace_on he.symm⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Metric
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {a b : ℝ}

theorem phase_clamp {r : ℝ} {S : Set ℝ} (h : S ∈ 𝓝 r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ t, f t ∈ S) ∧ f =ᶠ[𝓝 r] id := by
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp h
  have hh : closedBall r (δ/2) ⊆ ball r δ := closedBall_subset_ball (by linarith)
  obtain ⟨χ,hχ,hr,hs,ho⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) isOpen_ball isClosed_closedBall hh
  let f (t : ℝ) := χ t * t + (1-χ t)*r
  refine ⟨f,(hχ.mul contDiff_id).add ((contDiff_const.sub hχ).mul contDiff_const),?_,?_⟩
  · intro t
    have hc : χ t ∈ Icc (0:ℝ) 1 := hr (mem_range_self t)
    apply hi
    by_cases ht : t ∈ ball r δ
    · exact (convex_ball r δ) ht (mem_ball_self hδ) hc.1
        (sub_nonneg.mpr hc.2) (by ring)
    · have h₀ : χ t = 0 := Function.notMem_support.mp (by rwa [hs])
      simpa [f,h₀] using mem_ball_self (x := r) hδ
  · filter_upwards [closedBall_mem_nhds r (show 0 < δ/2 by positivity)] with t ht
    simp [f,(ho t).mp ht]

theorem local_disconjugate (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ E : ℝ → Mat n, Continuous E ∧ (∀ t, (E t).IsSymm) ∧
      (∀ a b, ¬ Conjugate E a b) ∧ D =ᶠ[𝓝 r] E := by
  obtain ⟨B,hB⟩ := local_riccati hd hs r
  obtain ⟨f,hf,hfB,hid⟩ := phase_clamp hB
  let C := B ∘ f
  let E (t : ℝ) := deriv f t • (C t * C t + D (f t)) - C t * C t
  have hC : WholeBeam C E := by
    intro t
    have he : HasDerivAt B (-(C t * C t + D (f t))) (f t) := (hfB t).2
    refine ⟨(hfB t).1,?_⟩
    have hh := he.scomp t (hf.differentiable one_ne_zero t).hasDerivAt
    have heq : -(C t * C t + E t) = deriv f t • -(C t * C t + D (f t)) := by
      rw [smul_neg]
      unfold E
      abel
    rw [heq]
    exact hh
  have hE : Continuous E := by
    have hc := hC.cont
    exact ((hf.continuous_deriv le_rfl).smul ((hc.mul hc).add (hd.comp hf.continuous))).sub
      (hc.mul hc)
  have hsym (t : ℝ) : (E t).IsSymm := by
    change (E t)ᵀ = E t
    simp only [E,transpose_sub,transpose_smul,transpose_add,transpose_mul,
      show (C t)ᵀ = C t from (hC t).1,show (D (f t))ᵀ = D (f t) from hs _]
  refine ⟨E,hE,hsym,(whole_iff_disconjugate hE hsym).mp ⟨C,hC⟩,?_⟩
  filter_upwards [hid,hid.deriv] with t ht ht'
  simp only [E,ht,ht',id_eq,deriv_id,one_smul]
  abel

theorem flight_replace (he : EqOn D E (Icc a b)) :
    flight (Reach (g D)) a b = flight (Reach (g E)) a b := by
  funext x z
  have hr (v : ℝ) : Reach (g D) (co a 0 x) (co b v z) ↔
      Reach (g E) (co a 0 x) (co b v z) := reach_eq_on he
  simp only [flight,hr]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

def Edge (F H : Times n) (φ : ℝ ≃o ℝ) (W : Station n → ℝ → ℝ ≃o ℝ)
    (s t : ℝ) : Prop :=
  ∀ (x y : Station n) v, W y t (v + F s t x y) = W x s v + H (φ s) (φ t) x y

theorem Edge.loop (h : Edge F H φ W s t) (i j : Fin n) (v : ℝ) :
    W (origin n) s (v + coupler F s t i j) =
      W (origin n) s v + coupler H (φ s) (φ t) i j := by
  let L := v + F s t 0 0 - F s t (basis i) 0
  have h₀ := h (origin n) (origin n) v
  have h₁ := h (marker i) (origin n) L
  have h₂ := h (marker i) (marker j) L
  have h₃ := h (origin n) (marker j) (v + coupler F s t i j)
  change W (origin n) t (v + F s t 0 0) = W (origin n) s v + H (φ s) (φ t) 0 0 at h₀
  change W (origin n) t (L + F s t (basis i) 0) =
    W (marker i) s L + H (φ s) (φ t) (basis i) 0 at h₁
  rw [show L + F s t (basis i) 0 = v + F s t 0 0 by unfold L; ring,h₀] at h₁
  have hh : v + coupler F s t i j + F s t (origin n) (marker j) =
      L + F s t (marker i) (marker j) := by
    simp only [coupler,Matrix.of_apply,crossDelay,L,origin,marker]
    ring
  rw [hh,h₂] at h₃
  simp only [coupler,Matrix.of_apply,crossDelay,origin,marker] at h₁ h₃ ⊢
  linarith

theorem Edge.period (h : Edge F H φ W s t) (i j : Fin n) :
    Shift (W (origin n) s) (coupler F s t i j) := by
  intro x
  have he := h.loop i j 0
  rw [zero_add] at he
  rw [h.loop,he]
  ring

def LinearUnit (A : ℝ) (U : ℝ ≃o ℝ) : Prop := ∀ v, U v = A*v + U 0

theorem Edge.unit_iff (h : Edge F H φ W s t) (x y : Station n) (A : ℝ) :
    LinearUnit A (W x s) ↔ LinearUnit A (W y t) := by
  constructor
  · intro hx v
    have hu (z : ℝ) : W y t z = A*(z - F s t x y) + W x s 0 + H (φ s) (φ t) x y := by
      have hh := h x y (z - F s t x y)
      rwa [sub_add_cancel,hx] at hh
    rw [hu,hu 0]
    ring
  · intro hy v
    have hh := h x y v
    have hz := h x y 0
    rw [hy] at hh hz
    linarith

theorem Edge.scale (h : Edge F H φ W s t) (hA : 0 < A)
    (hw : LinearUnit A (W (origin n) s)) :
    coupler F s t = A⁻¹ • coupler H (φ s) (φ t) := by
  ext i j
  have he := h.loop i j 0
  rw [zero_add,hw] at he
  rw [Matrix.smul_apply,smul_eq_mul,← mul_right_inj' hA.ne',mul_inv_cancel_left₀ hA.ne']
  linarith

def NearEdges (F H : Times n) (φ : ℝ ≃o ℝ) (W : Station n → ℝ → ℝ ≃o ℝ) : Prop :=
  ∀ r : ℝ, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t → Edge F H φ W s t

theorem NearEdges.propagate (h : NearEdges F H φ W)
    (h₀ : LinearUnit A (W (origin n) 0)) :
    ∀ x s, LinearUnit A (W x s) := by
  let L (s : ℝ) := LinearUnit A (W (origin n) s)
  have hc : IsLocallyConstant L := by
    refine (IsLocallyConstant.iff_eventually_eq L).mpr ?_
    intro r
    obtain ⟨U,hu,he⟩ := h r
    have hr := mem_of_mem_nhds hu
    filter_upwards [hu] with s hs
    rcases lt_trichotomy s r with hsr|rfl|hrs
    · exact propext ((he s hs r hr hsr).unit_iff _ _ _)
    · rfl
    · exact propext ((he r hr s hs hrs).unit_iff _ _ _).symm
  intro x s
  obtain ⟨U,hu,he⟩ := h s
  have hp : ∀ᶠ t in 𝓝[>] s, t ∈ U := mem_nhdsWithin_of_mem_nhds hu
  have hq : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (hp.and hq).exists
  have hh : L t := (hc.apply_eq_of_preconnectedSpace t 0).mpr h₀
  exact ((he s (mem_of_mem_nhds hu) t ht hs).unit_iff x (origin n) A).mpr hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

theorem patch_model (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ (l h : ℝ) (E : ℝ → Mat n), r ∈ Ioo l h ∧ Continuous E ∧
      (∀ t, (E t).IsSymm) ∧ (∀ a b, ¬ Conjugate E a b) ∧ EqOn D E (Ioo l h) := by
  obtain ⟨E,he,ht,hf,hr⟩ := local_disconjugate hd hs r
  obtain ⟨l,h,⟨hl,hh⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hr
  exact ⟨l,h,E,⟨hl,hh⟩,he,ht,hf,fun _ hu => hi hu⟩

def FiniteFlight (D : ℝ → Mat n) (s t : ℝ) : Prop :=
  ∀ (x y : FieldVec n) (v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
    flight (Reach (g D)) s t x y ≤ w-v

theorem finite_flight_near (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t → FiniteFlight D s t := by
  obtain ⟨l,h,E,hr,he,ht,hf,hi⟩ := patch_model hd hs r
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  refine ⟨Ioo l h,Ioo_mem_nhds hr.1 hr.2,?_⟩
  intro s hu t hv hst x y v w
  have hh : EqOn D E (Icc s t) := hi.mono (Icc_subset_Ioo hu.1 hv.2)
  rw [flight_replace hh,← flight_iff he hb hf hst]
  exact reach_eq_on hh

theorem near_edges (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (h : ∀ (x y : Station n) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
      Reach (g E) (co (φ s) (W x s v) x) (co (φ t) (W y t w) y)) :
    NearEdges (flight (Reach (g D))) (flight (Reach (g E))) φ W := by
  intro r
  obtain ⟨U,hu,hU⟩ := finite_flight_near hd hs r
  obtain ⟨V,hv,hV⟩ := finite_flight_near he ht (φ r)
  refine ⟨U ∩ φ ⁻¹' V,inter_mem hu (φ.continuous.continuousAt hv),?_⟩
  intro s ha t hb hst x y
  apply maps_threshold
  intro v w
  rw [← hU s ha.1 t hb.1 hst,← hV _ ha.2 _ hb.2 (φ.strictMono hst)]
  exact h x y s t v w

theorem NearEdges.affine (h : NearEdges (flight (Reach (g D))) H φ W) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    ∃ A : ℝ, 0 < A ∧ ∀ x s, LinearUnit A (W x s) := by
  obtain ⟨l,r,E,hr,he,ht,hf,hmatch⟩ := patch_model hd hs 0
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨U,hu,hu'⟩ := h 0
  let f (t : ℝ) := coupler (flight (Reach (g E))) 0 t⁻¹ i i
  have hp : ∀ᶠ t in atTop, Shift (W (origin n) 0) (f t) := by
    have hi : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0,hi hu,hi (gt_mem_nhds hr.2)] with t h₀ h₁ h₂
    have hh := (hu' 0 (mem_of_mem_nhds hu) _ h₁ (inv_pos.mpr h₀)).period i i
    have hL : EqOn D E (Icc 0 t⁻¹) := hmatch.mono (Icc_subset_Ioo hr.1 h₂)
    simpa only [f,coupler,Matrix.of_apply,crossDelay,flight_replace hL] using hh
  obtain ⟨A,hA,hW⟩ := affine_of_shifts hp (cross_asymptotic he ht hb hf i)
  exact ⟨A,hA,h.propagate hW⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {φ : ℝ ≃o ℝ}
  {F H : Times n} {s t A : ℝ} {W : Station n → ℝ → ℝ ≃o ℝ}

def NearScale (F H : Times n) (φ : ℝ ≃o ℝ) (A : ℝ) : Prop :=
  ∀ r : ℝ, ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t →
    coupler F s t = A • coupler H (φ s) (φ t)

theorem NearEdges.scale (h : NearEdges F H φ W) (hA : 0 < A)
    (hw : ∀ x s, LinearUnit A (W x s)) : NearScale F H φ A⁻¹ := by
  intro r
  obtain ⟨U,hu,hU⟩ := h r
  exact ⟨U,hu,fun s hs t ht hl => (hU s hs t ht hl).scale hA (hw _ _)⟩

theorem NearScale.comparison
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ a ∈ U, ∀ b ∈ U, a < b →
      b - a = A⁻¹ * (φ b - φ a) ∧
      (∫ t in a..b, D t) = A • ∫ t in φ a..φ b, E t := by
  obtain ⟨l,u,D',hr,hd',hs',ha',hD⟩ := patch_model hd hs r
  obtain ⟨m,v,E',hq,he',ht',hf',hE⟩ := patch_model he ht (φ r)
  obtain ⟨U,hu,hU⟩ := h r
  obtain ⟨p,q,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  refine ⟨(Ioo l u ∩ φ ⁻¹' Ioo m v) ∩ Ioo p q,
    inter_mem (inter_mem (Ioo_mem_nhds hr.1 hr.2) (φ.continuous.continuousAt
      (Ioo_mem_nhds hq.1 hq.2))) (Ioo_mem_nhds h₀.1 h₀.2),?_⟩
  intro a ha b hb hab
  have ha'₀ : φ a ∈ Ioo m v := ha.1.2
  have hb'₀ : φ b ∈ Ioo m v := hb.1.2
  have hD' : EqOn D D' (Icc a b) := hD.mono (Icc_subset_Ioo ha.1.1.1 hb.1.1.2)
  have hE' : EqOn E E' (Icc (φ a) (φ b)) := hE.mono (Icc_subset_Ioo ha'₀.1 hb'₀.2)
  have hu' : Icc a b ⊆ U := (Icc_subset_Ioo ha.2.1 hb.2.2).trans h₁
  have hL : (∫ t in a..b, D t) = ∫ t in a..b, D' t :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le hab.le])
  have hR : (∫ t in φ a..φ b, E t) = ∫ t in φ a..φ b, E' t :=
    intervalIntegral.integral_congr (by rwa [uIcc_of_le (φ.strictMono hab).le])
  rw [hL,hR]
  refine local_comparison i hA hd' hs' ha' he' ht' hf' hab ?_
  intro s hsa t htb hst
  have hh := hU _ (hu' hsa) _ (hu' htb) hst
  have hL := flight_replace (hD'.mono (Icc_subset_Icc hsa.1 htb.2))
  have hR := flight_replace (hE'.mono (Icc_subset_Icc
    (φ.monotone hsa.1) (φ.monotone htb.2)))
  simpa only [coupler,crossDelay,hL,hR] using hh

theorem NearScale.germ
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∀ᶠ t in 𝓝 r, φ t - A*t = φ r - A*r ∧
      (∫ z in r..t, D z) = A • ∫ z in φ r..φ t, E z := by
  obtain ⟨U,hu,hU⟩ := h.comparison i hA hd hs he ht r
  have hr := mem_of_mem_nhds hu
  filter_upwards [hu] with t hs'
  rcases lt_trichotomy r t with hl|rfl|hl
  · obtain ⟨h₁,h₂⟩ := hU r hr t hs' hl
    have hh := congrArg (A * ·) h₁
    rw [mul_inv_cancel_left₀ hA.ne'] at hh
    exact ⟨by linarith,h₂⟩
  · simp
  · obtain ⟨h₁,h₂⟩ := hU t hs' r hr hl
    have hh := congrArg (A * ·) h₁
    rw [mul_inv_cancel_left₀ hA.ne'] at hh
    refine ⟨by linarith,?_⟩
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (a := φ t),h₂,smul_neg]

private theorem upper_rate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {G : ℝ → X} (h : Continuous G) (a t : ℝ) :
    HasDerivAt (fun s => ∫ r in a..s, G r) (G t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem NearScale.clock
    (h : NearScale (flight (Reach (g D))) (flight (Reach (g E))) φ A)
    (i : Fin n) (hA : 0 < A) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (∀ t, φ t = A*t + φ 0) ∧ D = changeClock A (φ 0) E := by
  have hg := h.germ i hA hd hs he ht
  have hc : IsLocallyConstant (fun t => φ t - A*t) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun r => (hg r).mono fun _ ht => ht.1
  have heq (t : ℝ) : φ t = A*t + φ 0 := by
    have hh : φ t - A*t = φ 0 - A*0 := hc.apply_eq_of_preconnectedSpace t 0
    linarith
  refine ⟨heq,?_⟩
  funext r
  have hφ : HasDerivAt φ A r := by
    rw [funext heq]
    simpa using (((hasDerivAt_id' r).const_mul A).add_const (φ 0))
  have hr := ((upper_rate he (φ r) (φ r)).scomp r hφ).const_smul A
  have hh : HasDerivAt (fun t => ∫ z in r..t, D z) (A • A • E (φ r)) r :=
    hr.congr_of_eventuallyEq ((hg r).mono fun _ hh => hh.2)
  exact ((upper_rate hd r r).unique hh).trans (by rw [smul_smul,heq,changeClock,sq])

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {c d b : ℝ} {p q : Point n}

def clockLinear (n : ℕ) (c : ℝ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (c*p u) (c⁻¹*p v) (trans p)
    map_add' := by intro x y; funext i; cases i <;> simp [co,trans,mul_add]
    map_smul' := by intro a x; funext i; cases i <;> simp [co,trans,mul_left_comm] }

def clockEvent (c d b : ℝ) (p : Point n) : Point n :=
  co (c*p u+d) (c⁻¹*p v+b) (trans p)

theorem clockEvent_eq (c d b : ℝ) (p : Point n) :
    clockEvent c d b p = clockLinear n c p + co d b 0 := by
  funext i
  cases i with
  | u => rfl
  | v => rfl
  | w i => exact (add_zero _).symm

theorem clockEvent_smooth (n : ℕ) (c d b : ℝ) :
    ContDiff ℝ ∞ (clockEvent (n := n) c d b) := by
  rw [funext (clockEvent_eq (n := n) c d b)]
  exact (clockLinear n c).contDiff.add contDiff_const

theorem clockEvent_deriv (c d b : ℝ) (p : Point n) :
    HasFDerivAt (clockEvent c d b) (clockLinear n c) p := by
  rw [funext (clockEvent_eq (n := n) c d b)]
  exact (clockLinear n c).hasFDerivAt.add_const _

theorem clockEvent_left (hc : 0 < c) (d b : ℝ) (p : Point n) :
    clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b)) (clockEvent c d b p) = p := by
  funext i
  cases i <;> simp [clockEvent,co,trans,mul_add,inv_mul_cancel_left₀ hc.ne',
    mul_inv_cancel_left₀ hc.ne']

theorem clockEvent_right (hc : 0 < c) (d b : ℝ) (p : Point n) :
    clockEvent c d b (clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b)) p) = p := by
  funext i
  cases i <;> simp [clockEvent,co,trans,mul_add,inv_mul_cancel_left₀ hc.ne',
    mul_inv_cancel_left₀ hc.ne']

theorem clockEvent_pair (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) (p x y : Point n) :
    pair (g E) (clockEvent c d b p) (clockLinear n c x) (clockLinear n c y) =
      pair (g D) p x y := by
  rw [hz,pair_formula,pair_formula]
  change profile E (clockEvent c d b p) * (c*x u) * (c*y u) -
    (c*x u)*(c⁻¹*y v) - (c⁻¹*x v)*(c*y u) + trans x ⬝ᵥ trans y = _
  simp only [clockEvent,profile,changeClock,co,trans_co,Matrix.smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  field_simp

theorem Reach.reclock (h : Reach (g D) p q) (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) : Reach (g E) (clockEvent c d b p) (clockEvent c d b q) := by
  obtain ⟨a,r,P,har,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    ((clockEvent_smooth n c d b).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).locallyLipschitz.locallyLipschitzOn
  refine ⟨a,r,clockEvent c d b ∘ P,har,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨clockLinear n c k,(clockEvent_deriv c d b (P t)).comp_hasDerivAt t hk,?_,?_,?_⟩
  · exact mul_nonneg hc.le hv.1
  · rw [Function.comp_apply,clockEvent_pair hc hz]
    exact hv.2.1
  · intro he
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hv.2.2 ((mul_eq_zero.mp he).resolve_left hc.ne'))

theorem changeClock_inverse (hc : 0 < c) (hz : D = changeClock c d E) :
    E = changeClock c⁻¹ (-(c⁻¹*d)) D := by
  funext t
  rw [hz,changeClock,changeClock]
  have h : c * (c⁻¹*t + -(c⁻¹*d)) + d = t := by simp [mul_add,mul_inv_cancel_left₀ hc.ne']
  rw [h,smul_smul,← mul_pow,inv_mul_cancel₀ hc.ne',one_pow,one_smul]

theorem clockEvent_reach (hc : 0 < c) (hz : D = changeClock c d E)
    (b : ℝ) (p q : Point n) :
    Reach (g D) p q ↔ Reach (g E) (clockEvent c d b p) (clockEvent c d b q) := by
  refine ⟨fun h => h.reclock hc hz b,fun h => ?_⟩
  have hh := h.reclock (inv_pos.mpr hc) (changeClock_inverse hc hz) (-(c*b))
  rwa [clockEvent_left hc,clockEvent_left hc] at hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ} {c d : ℝ}

theorem shift_threshold {k a b : ℝ} (hc : 0 < c)
    (h : ∀ z, k ≤ c⁻¹*z ↔ k ≤ c⁻¹*z+b-a) : a = b := by
  have hp := h (c*k)
  have hn := h (c*(k+a-b))
  rw [inv_mul_cancel_left₀ hc.ne'] at hp hn
  linarith [hp.mp le_rfl, hn.mpr (by linarith)]

theorem FiberMatch.shift (h : FiberMatch (stations n) D E P W)
    (hc : 0 < c) (hz : D = changeClock c d E)
    (hp : ∀ x s, P x s = c*s+d) (hw : ∀ x s v, W x s v = c⁻¹*v+W x s 0)
    (x y : Station n) (s t : ℝ)
    (hL : ∃ k : ℝ, ∀ v w : ℝ, Reach (g E) (co (c*s+d) v x) (co (c*t+d) w y) ↔
      k ≤ w-v) : W x s 0 = W y t 0 := by
  obtain ⟨k,hk⟩ := hL
  apply shift_threshold (k := k) hc
  intro z
  have h₀ := clockEvent_reach hc hz 0 (co s 0 x) (co t z y)
  change Reach _ _ _ ↔ Reach (g E) (co (c*s+d) (c⁻¹*0+0) x) (co (c*t+d) (c⁻¹*z+0) y) at h₀
  rw [hk,mul_zero,zero_add,add_zero,sub_zero] at h₀
  have hh := h x y s t 0 z
  rw [hp,hp,hw y,hk] at hh
  exact h₀.symm.trans hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D E : ℝ → Mat n} {p q : Point n}
  {P : ↥S → ℝ ≃ ℝ} {W : ↥S → ℝ → ℝ ≃ ℝ}

theorem reach_equal_u_all (D : ℝ → Mat n) (hu : p u = q u) :
    Reach (g D) p q ↔ trans p = trans q ∧ p v ≤ q v := by
  refine ⟨?_,fun h => reach_vertical D hu h.1 h.2⟩
  rintro ⟨a,b,Y,hab,rfl,rfl,hY,ht⟩
  let f (i : Axis n) (t : ℝ) := Y t i
  have hac (i : Axis n) : AbsolutelyContinuousOnInterval (f i) a b := by
    have hc : ContDiff ℝ 1 (fun z : Point n => z i) := contDiff_apply ℝ _ i
    have hK := (isCompact_Icc.image_of_continuousOn hY.continuousOn)
    obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
      hc.locallyLipschitz.locallyLipschitzOn
    exact hfK.comp_absolutelyContinuousOnInterval (mapsTo_image Y _) hY
  have hi (i : Axis n) :
      ∫ t in Icc a b, deriv (f i) t = Y b i - Y a i := by
    rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le hab]
    exact (hac i).integral_deriv_eq_sub
  have hnon : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv (f u) := by
    filter_upwards [ht] with t hs
    obtain ⟨k,hk,hv⟩ := hs
    have he : deriv (f u) t = k u := (hasDerivAt_pi.mp hk u).deriv
    rw [he]
    exact hv.1
  have hit : Integrable (deriv (f u)) (volume.restrict (Icc a b)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (hac u).intervalIntegrable_deriv.1
  have he : deriv (f u) =ᵐ[volume.restrict (Icc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnon hit).mp (by rw [hi,hu,sub_self])
  have hver : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ k, HasDerivAt Y k t ∧
      trans k = 0 ∧ 0 ≤ k v := by
    filter_upwards [ht,he] with t hs hz
    obtain ⟨k,hk,hv⟩ := hs
    have hu' : k u = 0 := (hasDerivAt_pi.mp hk u).deriv.symm.trans hz
    exact ⟨k,hk,hv.vertical hu',hv.2.2 hu'⟩
  constructor
  · ext i
    change Y a (w i) = Y b (w i)
    symm
    rw [← sub_eq_zero,← hi]
    have hz : deriv (f (w i)) =ᵐ[volume.restrict (Icc a b)] 0 := by
      filter_upwards [hver] with t hs
      obtain ⟨k,hk,hx,_⟩ := hs
      exact (hasDerivAt_pi.mp hk (w i)).deriv.trans (congrFun hx i)
    rw [integral_congr_ae hz]
    simp
  · rw [← sub_nonneg,← hi]
    apply integral_nonneg_of_ae
    filter_upwards [hver] with t hs
    obtain ⟨k,hk,_,hv⟩ := hs
    exact hv.trans_eq (hasDerivAt_pi.mp hk v).deriv.symm

theorem vertical_iff_all (D : ℝ → Mat n) (x : FieldVec n) (s v w : ℝ) :
    Reach (g D) (co s v x) (co s w x) ↔ v ≤ w := by
  rw [reach_equal_u_all D (p := co s v x) (q := co s w x) rfl]
  simp [trans_co,co]

theorem fibers_rise (hd : Continuous D) {s t : ℝ} (hst : s < t)
    (x y : FieldVec n) (v₀ : ℝ) :
    ∃ w : ℝ, Reach (g D) (co s v₀ x) (co t w y) := by
  let z := (t-s)⁻¹ • (y-x)
  let Y (r : ℝ) := x + (r-s) • z
  have hy : ContDiff ℝ 1 Y :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hy' (r : ℝ) : HasDerivAt Y z r := by
    unfold Y
    simpa using ((((hasDerivAt_id' r).sub_const s).smul (hasDerivAt_const r z)).const_add x)
  let F (r : ℝ) := (z ⬝ᵥ z - Y r ⬝ᵥ (D r *ᵥ Y r))/2
  have hc : Continuous F :=
    (continuous_const.sub (hy.continuous.dotProduct (hd.matrix_mulVec hy.continuous))).div_const 2
  obtain ⟨m,hm⟩ := (isCompact_Icc.image_of_continuousOn
    (hc.continuousOn (s := Icc s t))).bddAbove
  let X (r : ℝ) := co r (v₀ + m*(r-s)) (Y r)
  have hx : ContDiff ℝ 1 X := c1_co contDiff_id
    (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))) hy
  have hp : X s = co s v₀ x := by simp [X,Y]
  have hq : X t = co t (v₀ + m*(t-s)) y := by
    simp [X,Y,z,smul_inv_smul₀ (sub_pos.mpr hst).ne']
  refine ⟨v₀ + m*(t-s),s,t,X,hst.le,hp,hq,hx.contDiffOn.absolutelyContinuousOnInterval,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
  have hl : F r ≤ m := hm (mem_image_of_mem F hr)
  have hv : HasDerivAt (fun r : ℝ => v₀ + m*(r-s)) m r := by
    simpa using (((hasDerivAt_id' r).sub_const s).const_mul m).const_add v₀
  refine ⟨co 1 m z,point_rate_iff.mpr ⟨hasDerivAt_id' _,hv,hy' r⟩,zero_le_one,?_,?_⟩
  · simp only [pair_formula,profile,X,co,trans_co]
    unfold F at hl
    linarith
  · simp [co]

theorem fibers_connect_all (hd : Continuous D) (x y : ↥S) (s t : ℝ) :
    (∃ v w : ℝ, Reach (g D) (co s v x) (co t w y)) ↔ s < t ∨ (x = y ∧ s = t) := by
  constructor
  · rintro ⟨v,w,hr⟩
    have hu : s ≤ t := hr.u_le
    rcases hu.eq_or_lt with he|hl
    · exact Or.inr ⟨Subtype.ext ((reach_equal_u_all D he).mp hr).1,he⟩
    · exact Or.inl hl
  · rintro (hl|⟨rfl,rfl⟩)
    · exact ⟨0,fibers_rise hd hl x y 0⟩
    · exact ⟨0,0,(vertical_iff_all D x s 0 0).mpr le_rfl⟩

theorem FiberMatch.ordered_all (h : FiberMatch S D E P W) (hn : S.Nonempty)
    (hd : Continuous D) (he : Continuous E) :
    ∃ (φ : ℝ ≃o ℝ) (A : ↥S → ℝ → ℝ ≃o ℝ),
      (∀ x s, P x s = φ s) ∧ (∀ x s v, W x s v = A x s v) ∧
      ∀ (x y : ↥S) (s t v w : ℝ), Reach (g D) (co s v x) (co t w y) ↔
        Reach (g E) (co (φ s) (A x s v) x) (co (φ t) (A y t w) y) := by
  have hw (x : ↥S) (s v w : ℝ) : W x s v ≤ W x s w ↔ v ≤ w := by
    rw [← vertical_iff_all E x (P x s),← vertical_iff_all D x s]
    exact (h x x s s v w).symm
  have ht (x y : ↥S) (s t : ℝ) :
      (s < t ∨ (x = y ∧ s = t)) ↔
      P x s < P y t ∨ (x = y ∧ P x s = P y t) := by
    rw [← fibers_connect_all hd x y s t,← fibers_connect_all he x y (P x s) (P y t)]
    constructor
    · rintro ⟨v,w,hr⟩
      exact ⟨_,_,(h x y s t v w).mp hr⟩
    · rintro ⟨v,w,hr⟩
      obtain ⟨v,rfl⟩ := (W x s).surjective v
      obtain ⟨w,rfl⟩ := (W y t).surjective w
      exact ⟨v,w,(h x y s t v w).mpr hr⟩
  have hu (x : ↥S) (s t : ℝ) : P x s ≤ P x t ↔ s ≤ t := by
    simpa only [eq_self,true_and,← le_iff_lt_or_eq] using (ht x x s t).symm
  have hy (x y : ↥S) (s : ℝ) : P x s ≤ P y s := by
    by_cases hxy : y = x
    · rw [hxy]
    · exact le_of_not_gt fun hr => ((ht y x s s).mpr (Or.inl hr)).elim
        (lt_irrefl _) (fun hh => hxy hh.1)
  obtain ⟨z,hz⟩ := hn
  let z' : ↥S := ⟨z,hz⟩
  let φ : ℝ ≃o ℝ := ⟨P z',fun {s t} => hu z' s t⟩
  let A (x : ↥S) (s : ℝ) : ℝ ≃o ℝ := ⟨W x s,fun {v w} => hw x s v w⟩
  have hp (x : ↥S) (s : ℝ) : P x s = φ s := le_antisymm (hy x z' s) (hy z' x s)
  refine ⟨φ,A,hp,fun _ _ _ => rfl,?_⟩
  intro x y s t v w
  rw [← hp x s,← hp y t]
  exact h x y s t v w

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {P : Station n → ℝ ≃ ℝ}
  {W : Station n → ℝ → ℝ ≃ ℝ} {c d : ℝ}

theorem FiberMatch.common_offset (h : FiberMatch (stations n) D E P W)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hc : 0 < c) (hz : D = changeClock c d E)
    (hp : ∀ x s, P x s = c*s+d) (hw : ∀ x s v, W x s v = c⁻¹*v+W x s 0) :
    ∀ x s, W x s 0 = W (origin n) 0 0 := by
  have hn (r : ℝ) : ∃ U ∈ 𝓝 r, ∀ s ∈ U, ∀ t ∈ U, s < t →
      ∀ x y, W x s 0 = W y t 0 := by
    obtain ⟨U,hu,hU⟩ := finite_flight_near he ht (c*r+d)
    have hφ : Continuous (fun t => c*t+d) := by fun_prop
    refine ⟨(fun t => c*t+d) ⁻¹' U,hφ.continuousAt hu,?_⟩
    intro s ha t hb hst x y
    exact h.shift hc hz hp hw x y s t ⟨_,hU _ ha _ hb
      (add_lt_add_left (mul_lt_mul_of_pos_left hst hc) d) x y⟩
  have hL : IsLocallyConstant (fun s => W (origin n) s 0) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro r
    obtain ⟨U,hu,hU⟩ := hn r
    have hr := mem_of_mem_nhds hu
    filter_upwards [hu] with s hs
    rcases lt_trichotomy s r with hsr|rfl|hrs
    · exact hU s hs r hr hsr _ _
    · rfl
    · exact (hU r hr s hs hrs _ _).symm
  intro x s
  obtain ⟨U,hu,hU⟩ := hn s
  have h₀ : ∀ᶠ t in 𝓝[>] s, t ∈ U := mem_nhdsWithin_of_mem_nhds hu
  have h₁ : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (h₀.and h₁).exists
  exact (hU s (mem_of_mem_nhds hu) t ht hs x (origin n)).trans
    (hL.apply_eq_of_preconnectedSpace t 0)

theorem station_rigidity (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    FiberMatch (stations n) D E P W ↔
    ∃ c d b : ℝ, 0 < c ∧ D = changeClock c d E ∧
      (∀ x s, P x s = c*s+d) ∧ (∀ x s v, W x s v = c⁻¹*v+b) := by
  constructor
  · intro h
    obtain ⟨φ,Z,hP,hW,hR⟩ := h.ordered_all (stations_nonempty n) hd he
    have hL := near_edges hd hs he ht hR
    obtain ⟨A,hA,hZ⟩ := hL.affine i hd hs
    obtain ⟨hφ,hz⟩ := (hL.scale hA hZ).clock i (inv_pos.mpr hA) hd hs he ht
    have hp (x : Station n) (s : ℝ) : P x s = A⁻¹*s + φ 0 := (hP x s).trans (hφ s)
    have hw (x : Station n) (s v : ℝ) : W x s v = (A⁻¹)⁻¹*v + W x s 0 := by
      rw [hW,hW,inv_inv,hZ]
    refine ⟨A⁻¹,φ 0,W (origin n) 0 0,inv_pos.mpr hA,hz,hp,?_⟩
    intro x s v
    rw [hw,h.common_offset he ht (inv_pos.mpr hA) hz hp hw]
  · rintro ⟨c,d,b,hc,hz,hp,hw⟩ x y s t v w
    rw [hp,hp,hw,hw]
    exact clockEvent_reach hc hz b _ _

end Gravity.Plane
end
