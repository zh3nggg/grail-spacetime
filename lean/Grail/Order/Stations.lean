import Grail.Order.Sheets

/-!
# Affine alignment of the transverse station coordinates
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {ι : Type*} {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m}
  {U : ι → FieldVec n} {V : ι → FieldVec m} {A : ι → Label ≃ Label}
  {φ ψ : ℝ ≃o ℝ} {o : ι}

def Alignment (D : ℝ → Mat n) (E : ℝ → Mat m) (U : ι → FieldVec n)
    (V : ι → FieldVec m) (A : ι → Label ≃ Label) : Prop :=
  ∀ (x y : ι) (p q : Label), Reach (g D) (atLabel (U x) p) (atLabel (U y) q) ↔
    Reach (g E) (atLabel (V x) (A x p)) (atLabel (V y) (A y q))

theorem Alignment.symm (h : Alignment D E U V A) :
    Alignment E D V U (fun x => (A x).symm) := by
  intro x y p q
  simpa using (h x y ((A x).symm p) ((A y).symm q)).symm

theorem Alignment.anchor (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0) :
    AxisMatch D E (A o) := by
  intro p q
  have hh := h o o p q
  rw [hu,hv] at hh
  exact hh

theorem Alignment.send (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (x : ι) (p q : Label) :
    Reach (g D) (atLabel 0 p) (atLabel (U x) q) ↔
      Reach (g E) (atLabel 0 (A o p)) (atLabel (V x) (A x q)) := by
  have hh := h o x p q
  rw [hu,hv] at hh
  exact hh

theorem Alignment.phase (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hi : Function.Injective U) (hj : Function.Injective V)
    (hp : ∀ a b, A o (a,b) = (φ a,ψ b)) (hd : Continuous D) (he : Continuous E)
    (x : ι) (p : Label) : (A x p).1 = φ p.1 := by
  by_cases hx : x = o
  · subst x
    exact congrArg Prod.fst (hp _ _)
  have hy : U x ≠ 0 := fun h => hx (hi (h.trans hu.symm))
  have hz : V x ≠ 0 := fun h => hx (hj (h.trans hv.symm))
  apply lt_sections
  intro s
  rw [← origin_input hd (U x) hy p s,← origin_input he (V x) hz (A x p) (φ s)]
  have hh (v : ℝ) : Reach (g D) (co s v 0) (atLabel (U x) p) ↔
      Reach (g E) (co (φ s) (ψ v) 0) (atLabel (V x) (A x p)) := by
    have hh := h.send hu hv x (s,v) p
    rw [hp] at hh
    exact hh
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨ψ v,(hh v).mp hv⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,rfl⟩ := ψ.surjective w
    exact ⟨v,(hh v).mpr hw⟩

theorem Alignment.reverse_input (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (p : Label) (v : ℝ) :
    (∃ t, Reach (g D) (co t v 0) (atLabel (U x) p)) ↔ φ v < (A x p).1 := by
  rw [← origin_input he (V x) hx]
  have hh (t : ℝ) : Reach (g D) (co t v 0) (atLabel (U x) p) ↔
      Reach (g E) (co (φ v) (ψ t) 0) (atLabel (V x) (A x p)) := by
    have hh := h.send hu hv x (t,v) p
    rw [hp] at hh
    exact hh
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨ψ t,(hh t).mp ht⟩
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := ψ.surjective w
    exact ⟨t,(hh t).mpr hw⟩

theorem Alignment.reverse_phase (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (s v : ℝ) :
    φ.symm (A x (s,v)).1 = v + φ.symm (A x (s,0)).1 := by
  have hh (r : ℝ) : r < φ.symm (A x (s,v)).1 ↔ r < v + φ.symm (A x (s,0)).1 := by
    rw [φ.lt_symm_apply,← h.reverse_input hu hv hp he x hx]
    have hi (t : ℝ) : Reach (g D) (co t r 0) (atLabel (U x) (s,v)) ↔
        Reach (g D) (co t (r-v) 0) (atLabel (U x) (s,0)) := by
      simpa only [atLabel,co,trans_co,sub_eq_add_neg,add_neg_cancel] using
        reach_translate (D := D) (co t r 0) (atLabel (U x) (s,v)) (-v)
    simp only [hi,h.reverse_input hu hv hp he x hx]
    rw [← φ.lt_symm_apply]
    constructor <;> intro ha <;> linarith
  exact le_antisymm (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mp hl))
    (not_lt.mp fun hl => (lt_irrefl _) ((hh _).mpr hl))

theorem Alignment.sweep (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E)
    (x : ι) (hx : V x ≠ 0) (s : ℝ) : ∃ f, Sweep E (V x) f := by
  let k := φ.symm (A x (s,0)).1
  let σ (t : ℝ) := φ.symm t - k
  let f (t : ℝ) := (A x (s,σ t)).2
  have hr (t : ℝ) : A x (s,σ t) = (t,f t) := by
    refine Prod.ext ?_ rfl
    apply φ.symm.injective
    rw [h.reverse_phase hu hv hp he x hx]
    exact sub_add_cancel _ _
  refine ⟨f,?_⟩
  intro a b hab
  have hl : σ a < σ b := sub_lt_sub_right (φ.symm.strictMono hab) k
  have hh : onSheet E (V x) (a,f a) (b,f b) := by
    rw [← hr,← hr]
    exact (h x x _ _).mp ((vertical_iff_all D (U x) s _ _).mpr hl.le)
  refine ⟨hh,?_⟩
  intro w hw
  rcases le_or_gt (f b) w with hle|hgt
  · exact hle
  have hn : onSheet E (V x) (b,w) (b,f b) := (vertical_iff_all E (V x) b _ _).mpr hgt.le
  obtain ⟨⟨t,v⟩,ht⟩ := (A x).surjective (b,w)
  rw [← hr,← ht] at hw
  rw [← ht,← hr] at hn
  have ht₀ := (h x x _ _).mpr hw
  have ht₁ := (h x x _ _).mpr hn
  have hts : s = t := le_antisymm ht₀.u_le ht₁.u_le
  subst t
  have heq : φ.symm b = v + k := by
    have hq := h.reverse_phase hu hv hp he x hx s v
    rw [ht] at hq
    exact hq
  have hv : σ b = v := sub_eq_iff_eq_add.mpr heq
  have ht' := hr b
  rw [hv,ht] at ht'
  exact (congrArg Prod.snd ht'.symm).le

theorem Alignment.reverse_kernel (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (x : ι) (s : ℝ) : E s *ᵥ V x = 0 := by
  by_cases hx : V x = 0
  · rw [hx,mulVec_zero]
  obtain ⟨f,hf⟩ := h.sweep hu hv hp he x hx 0
  exact hf.vanish he ht s

theorem Alignment.reverse_kernels (h : Alignment D E U V A) (hu : U o = 0) (hv : V o = 0)
    (hp : ∀ a b, A o (a,b) = (φ b,ψ a)) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (∀ x t, D t *ᵥ U x = 0) ∧ (∀ x t, E t *ᵥ V x = 0) := by
  have hi (a b : ℝ) : (A o).symm (a,b) = (ψ.symm b,φ.symm a) := by
    apply (A o).symm_apply_eq.mpr
    rw [hp,φ.apply_symm_apply,ψ.apply_symm_apply]
  exact ⟨h.symm.reverse_kernel hv hu hi hd hs,h.reverse_kernel hu hv hp he ht⟩

end Gravity.Plane
end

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
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b K : ℝ} {x y : FieldVec n}

theorem cross_entry_bound (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K * (b-a)^2 ≤ 1/2)
    (x : FieldVec n) (i : Fin n) :
    |(b-a)*crossDelay (flight (Reach (g D))) x (basis i) a b - (-x i)| ≤
      (1+‖x‖)*(6*K)*(b-a)^2 := by
  let c := 1+‖x‖
  have hc : 0 < c := by unfold c; positivity
  have hp := sub_pos.mpr hab
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) (c⁻¹ • x) 0
  have hx : ‖Y a‖ ≤ 1 := by
    rw [h₀,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have hw := short_velocity hy hab hx (by rw [h₁]; simp) hk h hm (right_mem_Icc.mpr hab.le) i
  have h₂ : c • Y a = x := by rw [h₀,smul_inv_smul₀ hc.ne']
  have h₃ : c • Y b = 0 := by rw [h₁,smul_zero]
  have h₄ : deriv (fun t => c • Y t) b = c • deriv Y b := ((hy.1.differentiable (by norm_num) b).hasDerivAt.const_smul c).deriv
  rw [cross_velocity hd hs hb ha (hy.smul c) hab h₂ h₃,basis_dot,h₄,Pi.smul_apply,smul_eq_mul]
  have he : (b-a) * (c * deriv Y b i) - -x i =
      (c * (b-a)) * (deriv Y b i - (Y b i-Y a i)/(b-a)) := by
    rw [h₀,h₁,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (mul_pos hc hp)]
  exact (mul_le_mul_of_nonneg_left hw (mul_pos hc hp).le).trans_eq
    (by change c * (b-a) * (6*K*(b-a)) = c*(6*K)*(b-a)^2; ring)

theorem cross_entry_limit (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (a : ℝ) (x : FieldVec n) (i : Fin n) :
    Tendsto (fun b => (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b)
      (𝓝[>] a) (𝓝 (-x i)) := by
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs a
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  obtain ⟨r,_,hk⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.2.le)
    he.norm.continuousOn
  have hh : Tendsto (fun b => (b-a)^2) (𝓝[>] a) (𝓝 0) := by
    have h₀ : Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h₀.sub_const a).pow 2
  have hm : Tendsto (fun b => ‖E r‖ * (b-a)^2) (𝓝[>] a) (𝓝 0) := by
    simpa using hh.const_mul ‖E r‖
  have hn : Tendsto (fun b => (1+‖x‖)*(6*‖E r‖)*(b-a)^2) (𝓝[>] a) (𝓝 0) := by
    simpa using hh.const_mul ((1+‖x‖)*(6*‖E r‖))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] a, b < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.2)
  filter_upwards [hu,hv,hm.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hn.eventually (gt_mem_nhds hε)] with b hab hbu hM hε'
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hr.1 hbu)
  rw [Real.dist_eq]
  simp only [crossDelay,flight_replace h']
  exact (cross_entry_bound he ht hb hf hab (norm_nonneg _)
    (fun s hy => hk (Icc_subset_Icc le_rfl hbu.le hy)) (le_of_lt hM) x i).trans_lt hε'

theorem cross_angle (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (a : ℝ) (x y : FieldVec n) :
    Tendsto (fun b => (b-a) * crossDelay (flight (Reach (g D))) x y a b)
      (𝓝[>] a) (𝓝 (-(y ⬝ᵥ x))) := by
  let F (b : ℝ) (i : Fin n) := (b-a) * crossDelay (flight (Reach (g D))) x (basis i) a b
  have hh : Tendsto F (𝓝[>] a) (𝓝 (-x)) := tendsto_pi_nhds.mpr (cross_entry_limit hd hs a x)
  have hl : Tendsto (fun b => y ⬝ᵥ F b) (𝓝[>] a) (𝓝 (-(y ⬝ᵥ x))) := by
    have hs' : Continuous (fun z : FieldVec n => y ⬝ᵥ z) :=
      (continuous_const (y := y)).dotProduct continuous_id
    simpa [Function.comp_def] using (hs'.continuousAt (x := -x)).tendsto.comp hh
  apply hl.congr'
  obtain ⟨l,u,E,hr,he,ht,hf,hi⟩ := patch_model hd hs a
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr hf
  have hu : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  have hv : ∀ᶠ b in 𝓝[>] a, b < u := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.2)
  filter_upwards [hu,hv] with b hab hbu
  have h' : EqOn D E (Icc a b) := hi.mono (Icc_subset_Ioo hr.1 hbu)
  obtain ⟨Y,hy,h₀,h₁⟩ := field_endpoints he hab (hf _ _) x 0
  have hc (z : FieldVec n) :
      crossDelay (flight (Reach (g D))) x z a b = z ⬝ᵥ deriv Y b := by
    simp only [crossDelay,flight_replace h']
    exact cross_velocity he ht hb hf hy hab h₀ h₁ z
  have hF : F b = (b-a) • deriv Y b := by
    funext i
    unfold F
    rw [hc,basis_dot]
    rfl
  rw [hF,dotProduct_smul,hc,smul_eq_mul]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel

variable {n : ℕ}

theorem station_cases (x : Station n) : x = origin n ∨ ∃ i, x = marker i := by
  rcases x.property with h|⟨i,h⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨i,Subtype.ext h⟩

theorem marker_ne_origin (i : Fin n) : marker i ≠ origin n := by
  intro h
  have he : basis i = 0 := congrArg Subtype.val h
  have hi := congrFun he i
  simp [basis] at hi

theorem marker_injective (n : ℕ) : Function.Injective (marker (n := n)) := by
  intro i j h
  have he : basis i = basis j := congrArg Subtype.val h
  by_contra hn
  have hi := congrFun he i
  simp [basis,hn] at hi

def station_equiv (n : ℕ) : Option (Fin n) ≃ Station n :=
  Equiv.ofBijective (fun z => Option.elim z (origin n) marker) (by
    constructor
    · intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some i => exact (marker_ne_origin i h.symm).elim
      | some i =>
        cases b with
        | none => exact (marker_ne_origin i h).elim
        | some j => exact congrArg some (marker_injective n h)
    · intro x
      rcases station_cases x with rfl|⟨i,rfl⟩
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩)

theorem station_card (n : ℕ) : Nat.card (Station n) = n + 1 := by
  rw [← Nat.card_congr (station_equiv n),Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_fin]

theorem station_discrete (n : ℕ) : DiscreteTopology (Station n) := by
  let : Finite (Station n) := Finite.of_equiv _ (station_equiv n)
  infer_instance

theorem station_disconnected (n : ℕ) : TotallyDisconnectedSpace (Station n) := by
  let := station_discrete n
  infer_instance

theorem station_one_dist (x : Station n) (i : Fin n) :
    ∃ y : Station n, (y.val - x.val) ⬝ᵥ (y.val - x.val) = 1 := by
  rcases station_cases x with rfl|⟨j,rfl⟩
  · refine ⟨marker i,?_⟩
    change (basis i - 0) ⬝ᵥ (basis i - 0) = 1
    rw [sub_zero,basis_dot]
    simp [basis]
  · refine ⟨origin n,?_⟩
    change (0 - basis j) ⬝ᵥ (0 - basis j) = 1
    rw [zero_sub,neg_dotProduct,dotProduct_neg,neg_neg,basis_dot]
    simp [basis]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {φ : ℝ ≃o ℝ}
  {V : Station n → FieldVec m} {A : SheetMap n}

theorem Alignment.gram (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hv : V (origin n) = 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (i j k : Fin n) :
    V (marker j) ⬝ᵥ V (marker i) =
      (basis j ⬝ᵥ basis i) * (V (marker k) ⬝ᵥ V (marker k)) := by
  obtain ⟨c,_,hh⟩ := h.comparison hp hv k hd hs he ht
  let X (i j : Fin n) (t : ℝ) :=
    (t-0) * crossDelay (flight (Reach (g D))) (basis i) (basis j) 0 t
  let Y (i j : Fin n) (t : ℝ) :=
    (φ t-φ 0) * crossDelay (flight (Reach (g E))) (V (marker i)) (V (marker j)) (φ 0) (φ t)
  have hc : Tendsto φ (𝓝[>] 0) (𝓝[>] φ 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      φ.continuous.continuousWithinAt (Eventually.mono self_mem_nhdsWithin
        (fun _ hw => φ.strictMono hw))
  have hX (i j : Fin n) : Tendsto (X i j) (𝓝[>] 0) (𝓝 (-(basis j ⬝ᵥ basis i))) :=
    cross_angle hd hs 0 _ _
  have hY (i j : Fin n) : Tendsto (Y i j) (𝓝[>] 0) (𝓝 (-(V (marker j) ⬝ᵥ V (marker i)))) :=
    (cross_angle he ht (φ 0) (V (marker i)) (V (marker j))).comp hc
  have heq : (fun t => X k k t * Y i j t) =ᶠ[𝓝[>] 0] (fun t => X i j t * Y k k t) := by
    filter_upwards [hh 0] with t h₀
    unfold X Y
    rw [h₀ k k,h₀ i j]
    ring
  have h₁ := tendsto_nhds_unique (((hX k k).mul (hY i j)).congr' heq) ((hX i j).mul (hY k k))
  have h₂ : basis k ⬝ᵥ basis k = 1 := by rw [basis_dot]; simp [basis]
  simpa only [neg_mul_neg,h₂,one_mul] using h₁

def placedFrame (V : Station n → FieldVec m) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => V (marker j) i

theorem placedFrame_apply (hv : V (origin n) = 0) (x : Station n) :
    placedFrame V *ᵥ x.val = V x := by
  rcases station_cases x with rfl|⟨j,rfl⟩
  · exact (Matrix.mulVec_zero _).trans hv.symm
  · change placedFrame V *ᵥ basis j = V (marker j)
    funext i
    simp [placedFrame,basis,Matrix.mulVec,dotProduct_single]

theorem Alignment.orthogonal (h : Alignment D E (fun x : Station n => x.val) V A)
    (hp : ∀ x p, (A x p).1 = φ p.1) (hv : V (origin n) = 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm)
    (hu : ∃ x, V x ⬝ᵥ V x = 1) : (placedFrame V)ᵀ * placedFrame V = 1 := by
  obtain ⟨x,hx⟩ := hu
  rcases station_cases x with rfl|⟨k,rfl⟩
  · simp [hv] at hx
  ext i j
  have hh := h.gram hp hv hd hs he ht j i k
  rw [hx,mul_one,basis_dot] at hh
  change V (marker i) ⬝ᵥ V (marker j) = (1 : Mat n) i j
  rw [hh]
  by_cases hij : i = j
  · subst j
    simp [basis]
  · simp [basis,hij]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {Q : Mat n} {a : FieldVec n} {p q : Point n}

def inFrame (Q : Mat n) (E : ℝ → Mat n) (t : ℝ) : Mat n := Qᵀ * E t * Q

theorem inFrame_cont (he : Continuous E) (Q : Mat n) : Continuous (inFrame Q E) :=
  ((continuous_const (y := Qᵀ)).mul he).mul (continuous_const (y := Q))

theorem inFrame_symm (ht : ∀ t, (E t).IsSymm) (Q : Mat n) (t : ℝ) :
    (inFrame Q E t).IsSymm := by
  unfold Matrix.IsSymm inFrame
  rw [transpose_mul,transpose_mul,transpose_transpose,(ht t).eq,Matrix.mul_assoc]

theorem inFrame_one (E : ℝ → Mat n) : inFrame 1 E = E := by
  funext t
  simp [inFrame]

theorem inFrame_inverse (hQ : Qᵀ * Q = 1) (E : ℝ → Mat n) :
    inFrame Qᵀ (inFrame Q E) = E := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  funext t
  simp only [inFrame,transpose_transpose]
  rw [← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,hh,one_mul,Matrix.mul_assoc,hh,mul_one]

theorem inFrame_origin (hQ : Qᵀ * Q = 1) (ha : ∀ t, E t *ᵥ a = 0) (t : ℝ) :
    inFrame Q E t *ᵥ (-(Qᵀ *ᵥ a)) = 0 := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [inFrame,mulVec_neg,← mulVec_mulVec,mulVec_mulVec a,hh,one_mulVec,
    ← mulVec_mulVec,ha,mulVec_zero,neg_zero]

theorem inFrame_dot (Q : Mat n) (M : Mat n) (x y : FieldVec n) :
    x ⬝ᵥ ((Qᵀ * M * Q) *ᵥ y) = (Q *ᵥ x) ⬝ᵥ (M *ᵥ (Q *ᵥ y)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,Matrix.dotProduct_mulVec x Qᵀ,vecMul_transpose]

theorem frame_dot (hQ : Qᵀ * Q = 1) (x y : FieldVec n) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y := by
  simpa only [mul_one,hQ,one_mulVec] using (inFrame_dot Q 1 x y).symm

def spatialLinear (Q : Mat n) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p u) (p v) (Q *ᵥ trans p)
    map_add' := by
      intro x y
      have hh : trans (x+y) = trans x + trans y := rfl
      funext i
      cases i with
      | u | v => rfl
      | w i => simp [co,hh,mulVec_add]
    map_smul' := by
      intro r x
      have hh : trans (r • x) = r • trans x := rfl
      funext i
      cases i with
      | u | v => rfl
      | w i => simp [co,hh,mulVec_smul] }

def spatial (Q : Mat n) (a : FieldVec n) (p : Point n) := spatialLinear Q p + co 0 0 a

theorem spatial_eq (Q : Mat n) (a : FieldVec n) (p : Point n) :
    spatial Q a p = co (p u) (p v) (Q *ᵥ trans p + a) := by
  funext i
  cases i with
  | u | v => exact add_zero _
  | w i => rfl

theorem spatial_smooth (Q : Mat n) (a : FieldVec n) : ContDiff ℝ ∞ (spatial Q a) :=
  (spatialLinear Q).contDiff.add contDiff_const

theorem spatial_deriv (Q : Mat n) (a : FieldVec n) (p : Point n) :
    HasFDerivAt (spatial Q a) (spatialLinear Q) p :=
  (spatialLinear Q).hasFDerivAt.add_const _

theorem spatial_left (hQ : Qᵀ * Q = 1) (a : FieldVec n) (p : Point n) :
    spatial Qᵀ (-(Qᵀ *ᵥ a)) (spatial Q a p) = p := by
  rw [spatial_eq,spatial_eq,trans_co,mulVec_add,mulVec_mulVec,hQ,one_mulVec,add_neg_cancel_right]
  exact co_trans p

theorem spatial_right (hQ : Qᵀ * Q = 1) (a : FieldVec n) (p : Point n) :
    spatial Q a (spatial Qᵀ (-(Qᵀ *ᵥ a)) p) = p := by
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [spatial_eq,spatial_eq,trans_co,mulVec_add,mulVec_neg,mulVec_mulVec,mulVec_mulVec,
    hh,one_mulVec,one_mulVec,neg_add_cancel_right]
  exact co_trans p

theorem spatial_pair (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (p x y : Point n) :
    pair (g E) (spatial Q a p) (spatialLinear Q x) (spatialLinear Q y) =
      pair (g (inFrame Q E)) p x y := by
  rw [pair_formula,pair_formula]
  change profile E (spatial Q a p) * x u * y u - x u * y v - x v * y u +
    (Q *ᵥ trans x) ⬝ᵥ (Q *ᵥ trans y) = _
  rw [frame_dot hQ,spatial_eq]
  simp only [profile,co,trans_co,mulVec_add,ha,add_zero,add_dotProduct,inFrame,inFrame_dot,
    symm_dot (ht (p u)) a,zero_dotProduct]

theorem Reach.spatial (h : Reach (g (inFrame Q E)) p q) (ht : ∀ t, (E t).IsSymm)
    (hQ : Qᵀ * Q = 1) (ha : ∀ t, E t *ᵥ a = 0) :
    Reach (g E) (spatial Q a p) (spatial Q a q) := by
  obtain ⟨l,r,P,hl,rfl,rfl,hP,ht'⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  have hc : ContDiff ℝ 1 (Plane.spatial Q a) :=
    (spatial_smooth Q a).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hc.locallyLipschitz.locallyLipschitzOn
  refine ⟨l,r,Plane.spatial Q a ∘ P,hl,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht'] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  refine ⟨_,(spatial_deriv Q a (P t)).comp_hasDerivAt t hk,hv.1,?_,hv.2.2⟩
  rw [Function.comp_apply,spatial_pair ht hQ ha]
  exact hv.2.1

theorem spatial_reach (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (p q : Point n) :
    Reach (g (inFrame Q E)) p q ↔ Reach (g E) (spatial Q a p) (spatial Q a q) := by
  refine ⟨fun h => h.spatial ht hQ ha,fun h => ?_⟩
  have hi : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  rw [← inFrame_inverse hQ E] at h
  have hh := h.spatial (inFrame_symm ht Q) hi (inFrame_origin hQ ha)
  rwa [spatial_left hQ,spatial_left hQ] at hh

theorem shift_reach (ht : ∀ t, (E t).IsSymm) (ha : ∀ t, E t *ᵥ a = 0)
    (x y : FieldVec n) (p q : Label) :
    Reach (g E) (atLabel x p) (atLabel y q) ↔
      Reach (g E) (atLabel (x-a) p) (atLabel (y-a) q) := by
  have hQ : (1 : Mat n)ᵀ * 1 = 1 := by simp
  simpa only [inFrame_one,spatial_eq,atLabel,co,trans_co,one_mulVec,sub_add_cancel] using
    (spatial_reach ht hQ ha (atLabel (x-a) p) (atLabel (y-a) q)).symm

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {x : FieldVec n} {p q : Label} {a b : ℝ}

theorem ChartSegment.flight (h : ChartSegment (onSheet E x) p q)
    (hu : p.1 < q.1) (hf : FiniteFlight E p.1 q.1) :
    flight (Reach (g E)) p.1 q.1 x x = q.2 - p.2 := by
  let k := Plane.flight (Reach (g E)) p.1 q.1 x x
  have hh : k ≤ q.2 - p.2 := (hf _ _ _ _).mp h.rel
  refine hh.eq_or_lt.resolve_right ?_
  intro h₀
  let A : Label := (p.1,q.2-k)
  let B : Label := (q.1,p.2+k)
  have h₁ : onSheet E x p A := (vertical_iff_all E x p.1 p.2 (q.2-k)).mpr (by linarith)
  have h₂ : onSheet E x A q := (hf x x (q.2-k) q.2).mpr
    (by change k ≤ q.2-(q.2-k); linarith)
  have h₃ : onSheet E x p B := (hf x x p.2 (p.2+k)).mpr
    (by change k ≤ p.2+k-p.2; linarith)
  have h₄ : onSheet E x B q := (vertical_iff_all E x q.1 (p.2+k) q.2).mpr (by linarith)
  rcases h.chain h₁ h₂ h₃ h₄ with ha|hb
  · have hh' : k ≤ p.2+k-(q.2-k) := (hf x x _ _).mp ha
    linarith
  · exact hu.not_ge (Reach.u_le hb)

theorem ChartSegment.relay (h : ChartSegment (onSheet E x) p q)
    (hu : p.1 < q.1) (hf : ∀ a b, p.1 ≤ a → a < b → b ≤ q.1 → FiniteFlight E a b)
    (hw : ∀ s ∈ Ioo p.1 q.1, ∃ z, onSheet E x p (s,z) ∧ onSheet E x (s,z) q) :
    RelayWindow (Reach (g E)) x p.1 q.1 := by
  intro s hs v w h₀
  obtain ⟨z,h₁,h₂⟩ := hw _ hs
  have h₃ := hf p.1 q.1 le_rfl hu le_rfl
  have h₄ := hf p.1 s le_rfl hs.1 hs.2.le
  have h₅ := hf s q.1 hs.1.le hs.2 le_rfl
  have hp := (h₃ x x v w).mp h₀
  rw [h.flight hu h₃] at hp
  have ha := (h₄ x x p.2 z).mp h₁
  have hb := (h₅ x x z q.2).mp h₂
  exact ⟨v+z-p.2,(h₄ _ _ _ _).mpr (by linarith),(h₅ _ _ _ _).mpr (by linarith)⟩

theorem chain_vanish_near (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (r : ℝ) :
    ∃ U ∈ 𝓝 r, ∀ (x : FieldVec n) (p q : Label), p.1 ∈ U → q.1 ∈ U → p.1 < q.1 →
      ChartSegment (onSheet E x) p q →
      (∀ s ∈ Ioo p.1 q.1, ∃ z, onSheet E x p (s,z) ∧ onSheet E x (s,z) q) →
      E p.1 *ᵥ x = 0 := by
  obtain ⟨l,u,hl,hr,hw⟩ := short_window he ht r
  obtain ⟨V,hv,hf⟩ := finite_flight_near he ht r
  obtain ⟨m,v,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  refine ⟨Ioo l u ∩ Ioo m v,inter_mem (Ioo_mem_nhds hl hr) (Ioo_mem_nhds h₀.1 h₀.2),?_⟩
  intro x p q hp hq hu h hs
  have hh : Icc p.1 q.1 ⊆ V := (Icc_subset_Ioo hp.2.1 hq.2.2).trans hi
  have hz : RelayWindow (Reach (g E)) x p.1 q.1 := h.relay hu
    (fun a b ha hab hb => hf a (hh ⟨ha,hab.le.trans hb⟩) b (hh ⟨ha.trans hab.le,hb⟩) hab) hs
  have hn : Ioo p.1 q.1 ⊆ {t | E t *ᵥ x = 0} := fun _ h' =>
    (hw p.1 q.1 hp.1.1 hu hq.1.2 x).mp hz _ h'
  have hc : IsClosed {t | E t *ᵥ x = 0} :=
    isClosed_eq (he.matrix_mulVec continuous_const) continuous_const
  have h₂ := closure_minimal hn hc
  rw [closure_Ioo hu.ne] at h₂
  exact h₂ (left_mem_Icc.mpr hu.le)

theorem continuous_relay {f : ℝ → Label} (hc : Continuous f)
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, onSheet E x (f a) (f t) ∧ onSheet E x (f t) (f b)) :
    ∀ s ∈ Ioo (f a).1 (f b).1, ∃ z, onSheet E x (f a) (s,z) ∧ onSheet E x (s,z) (f b) := by
  intro s hs
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc.fst.continuousOn (Ioo_subset_Icc_self hs)
  exact ⟨(f t).2,by rw [← he]; exact h t ht⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {x : FieldVec m}

theorem image_of_origin (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (A : Label ≃ₜ Label)
    (h : ∀ p q, onSheet D 0 p q ↔ onSheet E x (A p) (A q)) (r : ℝ) :
    E r *ᵥ x = 0 := by
  obtain ⟨⟨s,v⟩,hp⟩ := A.surjective (r,0)
  obtain ⟨l,u,hl,hr,hseg⟩ := horizontal_segments hd hs s
  obtain ⟨a,b,ha,hb,hbnd⟩ := origin_window hd hs s
  obtain ⟨U,hu,hU⟩ := chain_vanish_near he ht r
  let f (z : ℝ) := A (z,v)
  let g (z : ℝ) := A (s,z)
  have hf : Continuous f := A.continuous.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous g := A.continuous.comp (continuous_const.prodMk continuous_id)
  have hs₀ : (f s).1 = r := congrArg Prod.fst hp
  have hv₀ : (g v).1 = r := congrArg Prod.fst hp
  have hf₀ : ∀ᶠ z in 𝓝[>] s, (f z).1 ∈ U :=
    hf.fst.continuousWithinAt (by rwa [hs₀])
  have hg₀ : ∀ᶠ z in 𝓝[>] v, (g z).1 ∈ U :=
    hg.fst.continuousWithinAt (by rwa [hv₀])
  have hf₁ : ∀ᶠ z in 𝓝[>] s, s < z := self_mem_nhdsWithin
  have hg₁ : ∀ᶠ z in 𝓝[>] v, v < z := self_mem_nhdsWithin
  have hf₂ : ∀ᶠ z in 𝓝[>] s, z < min u b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hr hb))
  obtain ⟨t,ht₀,hst,ht₁⟩ := (hf₀.and (hf₁.and hf₂)).exists
  obtain ⟨w,hw,hvw⟩ := (hg₀.and hg₁).exists
  have hu₀ : (f s).1 ∈ U := by rw [hs₀]; exact mem_of_mem_nhds hu
  have h₁ := (hseg s t hl hst.le (lt_min_iff.mp ht₁).1 v).map A.toEquiv h
  have h₂ := (vertical_segment D 0 s hvw.le).map A.toEquiv h
  have hf₃ : (f s).1 ≤ (f t).1 := Reach.u_le h₁.rel
  have hg₃ : (g v).1 ≤ (g w).1 := Reach.u_le h₂.rel
  have hdif : (f t).1 ≠ (g w).1 := by
    intro hz
    rcases le_total (f t).2 (g w).2 with hv|hv
    · have hq : onSheet E x (f t) (g w) := reach_vertical E hz rfl hv
      exact hst.not_ge (Reach.u_le ((h _ _).mpr hq))
    · have hq : onSheet E x (g w) (f t) := reach_vertical E hz.symm rfl hv
      exact hvw.not_ge (hbnd (s,w) (t,v) ha (lt_min_iff.mp ht₁).2 ((h _ _).mpr hq))
  rcases hf₃.eq_or_lt with h₃|h₃
  · have hh := hg₃.lt_of_ne (fun hh => hdif (h₃.symm.trans hh))
    rw [← hv₀]
    apply hU x _ _ hu₀ hw hh h₂
    exact continuous_relay hg hvw.le (fun z hz => ⟨(h _ _).mp (origin_product D le_rfl hz.1),
      (h _ _).mp (origin_product D le_rfl hz.2)⟩)
  · rw [← hs₀]
    apply hU x _ _ hu₀ ht₀ h₃ h₁
    exact continuous_relay hf hst.le (fun z hz => ⟨(h _ _).mp (origin_product D hz.1 le_rfl),
      (h _ _).mp (origin_product D hz.2 le_rfl)⟩)

end Gravity.Plane
end
