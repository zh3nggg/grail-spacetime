import Gpt.GravityLaunchAxes

/-!
The transverse positions available for deployment.  A nonzero marked
axis can be realized exactly when it annihilates each quadratic which
agrees with an affine function on a four-point subset. The squared
radius must also agree with an affine function on those positions.
A prescribed choice of launch heights cannot enlarge this set.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

def liesOn (V : Plan) (S : Set StationPoint) : Prop :=
  ∀ a, Prod.fst '' V a ⊆ S

def capacity (S : Set StationPoint) : Set (ℝ × ℝ) :=
  {p | ∃ R ⊆ S, R.encard ≤ 4 ∧ VanishesModuloAffine R (1 : Mat 2) ∧
     ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine R M → readAxis p M = 0}

theorem offset_range (U : Set Shot) (M : Mat 2) :
    offsetTable U M ∈ LinearMap.range (affineTable U) ↔
      VanishesModuloAffine (Prod.fst '' U) M := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨-2*s 0,![M 0 0+2*s 0-2*s 1,M 1 1+2*s 0-2*s 2],?_⟩
    rintro _ ⟨i,hi,rfl⟩
    have hh := congrFun hs ⟨i,hi⟩
    change bary i.1 ⬝ᵥ s = residue M i.1 at hh
    simp [bary,residue,dotProduct,mulVec,Fin.sum_univ_succ] at hh ⊢
    linarith
  rintro ⟨c,v,hv⟩
  refine ⟨![-c/2,(M 0 0-v 0-c)/2,(M 1 1-v 1-c)/2],?_⟩
  ext i
  have hh := hv i.val.1 (mem_image_of_mem Prod.fst i.property)
  change bary i.val.1 ⬝ᵥ ![-c/2,(M 0 0-v 0-c)/2,(M 1 1-v 1-c)/2] = residue M i.val.1
  simp [bary,residue,dotProduct,mulVec,Fin.sum_univ_succ] at hh ⊢
  linarith

theorem Tests.capacity (h : Tests U L) (hs : Prod.fst '' U ⊆ S) :
    axisOf L ∈ Grid.capacity S := by
  obtain ⟨W,hw,hc,φ,hφ,_,hl,rfl⟩ := h
  refine ⟨Prod.fst '' W,(image_mono hw).trans hs,(encard_image_le _ _).trans hc,?_,?_⟩
  · rwa [← offset_range,hφ,LinearMap.mem_ker]
  intro M hm hv
  rw [axis_apply hl hm]
  rwa [← offset_range,hφ,LinearMap.mem_ker] at hv

theorem readAxis_zero (h : ∀ M : Mat 2, M.IsSymm → readAxis p M = 0) : p = 0 := by
  have h₁ := h plusWave (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have h₂ := h crossWave (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  norm_num [readAxis,plusWave,crossWave] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem informative (hn : p ≠ 0)
    (h : ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M → readAxis p M = 0) :
    ¬ ∃ L : Mat 2 →ₗ[ℝ] ℝ, L 1 = 1 ∧
      ∀ M : Mat 2, VanishesModuloAffine S (M - L M • (1:Mat 2)) := by
  rintro ⟨L,_,hL⟩
  apply hn
  apply readAxis_zero
  intro M hm
  have hv := h _ (hm.sub (Matrix.isSymm_one.smul (L M))) (hL M)
  change detector p (M - L M • (1:Mat 2)) = 0 at hv
  change detector p M = 0
  simpa using hv

theorem full_axis (h₀ : p ≠ 0)
    (h : ∀ M : Mat 2, M.IsSymm → L M = 0 → readAxis p M = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ axisOf (c • L) = p := by
  have he : ¬ ∀ M : Mat 2, M.IsSymm → readAxis p M = 0 := fun hh => h₀ (readAxis_zero hh)
  push Not at he
  obtain ⟨N,hn,hN⟩ := he
  have hb : L N ≠ 0 := mt (h _ hn) hN
  let c := readAxis p N / L N
  have hc : c ≠ 0 := div_ne_zero hN hb
  have hx (M : Mat 2) (hm : M.IsSymm) : (c • L) M = detector p M := by
    have hi := h _ (hm.sub (hn.smul (L M / L N))) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hb,sub_self])
    change detector p (M - (L M / L N) • N) = 0 at hi
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hi
    rw [hi,LinearMap.smul_apply,smul_eq_mul]
    change detector p N / L N * L M = _
    ring
  refine ⟨c,hc,?_⟩
  conv_rhs => rw [← detector_axis p]
  exact Prod.ext (hx _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    (hx _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl))

def floorShots (S : Set StationPoint) : Set Shot := (fun z => (z,(0:ℝ))) '' S

@[simp] theorem floor_sites (S : Set StationPoint) : Prod.fst '' floorShots S = S := by
  simp [floorShots,image_image]

theorem capacity_test (hn : p ≠ 0) (h : p ∈ capacity S) :
    ∃ U : Set Shot, U ⊆ floorShots S ∧ U.encard ≤ 4 ∧ ∃ L, Tests U L ∧ axisOf L = p := by
  obtain ⟨R,hr,hc,h₁,h⟩ := h
  have hu : (floorShots R).encard ≤ 4 := (encard_image_le _ R).trans hc
  have hn' := informative hn h
  have hi : Function.Injective (affineTable (floorShots R)) := by
    by_contra hf
    apply hn'
    rcases (floorShots R).eq_empty_or_nonempty with hv|hv
    · have hR : R = ∅ := by rw [← floor_sites R,hv,image_empty]
      exact upto_three (by simp [hR])
    simpa only [floor_sites] using line_reduction hf hv
  obtain ⟨φ,hφ⟩ := nullspace hu hi
  let L := φ.comp (offsetTable (floorShots R))
  have he (M : Mat 2) : VanishesModuloAffine R M ↔ L M = 0 := by
    simpa only [hφ,floor_sites,LinearMap.mem_ker,L,LinearMap.comp_apply] using
      (offset_range (floorShots R) M).symm
  have hl := (he _).mp h₁
  have hL : Tests (floorShots R) L := by
    refine ⟨_,Subset.rfl,hu,φ,hφ,?_,hl,rfl⟩
    have hz : heights (floorShots R) = 0 := by
      ext i
      obtain ⟨z,_,he⟩ := i.property
      change i.val.2 = 0
      rw [← he]
    rw [hz,map_zero]
  obtain ⟨c,hc',hx⟩ := full_axis (L := L) hn (fun M hm he' => h M hm ((he _).mpr he'))
  exact ⟨floorShots R,image_mono hr,hu,c • L,hL.smul hc',hx⟩


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

theorem capacity_exact (hn : p ≠ 0) (h : p ∈ capacity S) :
    ∃ R ⊆ S, R.encard = 4 ∧ VanishesModuloAffine R (1 : Mat 2) ∧
      ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine R M → readAxis p M = 0 := by
  obtain ⟨R,hr,hc,h₁,h⟩ := h
  refine ⟨R,hr,hc.antisymm (le_of_not_gt fun h' => ?_),h₁,h⟩
  apply informative hn h
  exact upto_three ((ENat.lt_add_one_iff (n := 3) (by simp)).mp (by norm_num; exact h'))

theorem capacity_mono {R : Set StationPoint} (h : R ⊆ S) : capacity R ⊆ capacity S := by
  rintro p ⟨W,hw,hm⟩
  exact ⟨W,hw.trans h,hm⟩

theorem Rich.capacity (h : Rich V) (hs : liesOn V S) : Dense (Grid.capacity S) := by
  rw [dense_iff_inter_open]
  intro O ho hn
  obtain ⟨⟨a,p⟩,hp,L,hL,hp'⟩ := Dense.inter_open_nonempty h _ (ho.preimage
    (continuous_snd (X := ℝ))) (by obtain ⟨p,hp⟩ := hn; exact ⟨(0,p),hp⟩)
  change p = axisOf L at hp'
  exact ⟨p,hp,hp'.symm ▸ hL.capacity (hs a)⟩

theorem available_plan {n : ℝ → ENat} (hn : Dense {a | 4 ≤ n a})
    (hs : Dense (capacity S)) :
    ∃ V : Plan, counts V n ∧ (∀ a, V a ⊆ floorShots S) ∧
      (∀ a, (V a).encard ≤ 4) ∧ {u : ℝ × Shot | u.2 ∈ V u.1}.Countable ∧ Rich V := by
  classical
  obtain ⟨T,P,hu,hc,hd,hp⟩ := active_dense_in hn (hs.sdiff_finite (finite_singleton 0))
  have pick (a : ℝ) : ∃ U : Set Shot, U ⊆ floorShots S ∧ U.encard ≤ 4 ∧
      (a ∉ T → U = ∅) ∧ (a ∈ T → ∃ L, Tests U L ∧ P a = axisOf L) := by
    by_cases ha : a ∈ T
    · obtain ⟨U,hu,hv,L,hL,he⟩ := capacity_test (show P a ≠ 0 from (hp a ha).2) (hp a ha).1
      exact ⟨U,hu,hv,fun hh => (hh ha).elim,fun _ => ⟨L,hL,he.symm⟩⟩
    exact ⟨∅,empty_subset _,by simp,fun _ => rfl,fun hh => (ha hh).elim⟩
  choose V hv using pick
  refine ⟨V,?_,fun a => (hv a).1,fun a => (hv a).2.1,?_,?_⟩
  · intro a
    by_cases ha : a ∈ T
    · exact (hv a).2.1.trans (hu ha)
    simp [(hv a).2.2.1 ha]
  · have hf (a : ℝ) : (V a).Finite :=
      finite_of_encard_le_coe (k := 4) (by exact_mod_cast (hv a).2.1)
    apply (hc.biUnion (fun a _ => ((hf a).countable.image (Prod.mk a)))).mono
    rintro ⟨a,i⟩ hi
    have ha : a ∈ T := by
      by_contra ha
      change i ∈ V a at hi
      simp [(hv a).2.2.1 ha] at hi
    exact Set.mem_biUnion ha ⟨i,hi,rfl⟩
  apply Dense.mono _ hd
  rintro ⟨a,p⟩ ⟨ha,hp'⟩
  change p = P a at hp'
  subst p
  exact (hv a).2.2.2 ha

theorem deployment_iff (S : Set StationPoint) (n : ℝ → ENat) :
    ((∃ V : Plan, counts V n ∧ liesOn V S ∧ (∀ a, (V a).Finite) ∧ ReadsRotation V)
      ↔ Dense {a | 4 ≤ n a} ∧ Dense (capacity S)) ∧
    ((∃ V : Plan, counts V n ∧ (∀ a, V a ⊆ floorShots S) ∧
      (∀ a, (V a).encard ≤ 4) ∧ {u : ℝ × Shot | u.2 ∈ V u.1}.Countable ∧ ReadsDirection V)
      ↔ Dense {a | 4 ≤ n a} ∧ Dense (capacity S)) := by
  have hn : (∃ V : Plan, counts V n ∧ liesOn V S ∧ (∀ a, (V a).Finite) ∧ ReadsRotation V)
      → Dense {a | 4 ≤ n a} ∧ Dense (capacity S) := by
    rintro ⟨V,hc,hs,hf,hv⟩
    exact ⟨(direction_budget n).1.mp ⟨V,hc,hv⟩,((finite_design hf).2.mp hv).capacity hs⟩
  have hf {V : Plan} (hc : ∀ a, (V a).encard ≤ 4) (a : ℝ) : (V a).Finite :=
    finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc a)
  have hl {V : Plan} (hs : ∀ a, V a ⊆ floorShots S) : liesOn V S := by
    intro a
    exact (image_mono (f := Prod.fst) (hs a)).trans (floor_sites S).subset
  constructor
  · refine ⟨hn,fun h => ?_⟩
    obtain ⟨V,hc,hs,hu,_,hv⟩ := available_plan h.1 h.2
    exact ⟨V,hc,hl hs,hf hu,(finite_design (hf hu)).2.mpr hv⟩
  constructor
  · rintro ⟨V,hc,hs,hu,_,hv⟩
    have hi := finite_design (hf hu)
    exact hn ⟨V,hc,hl hs,hf hu,hi.2.mpr (hi.1.mp hv)⟩
  rintro ⟨h,h'⟩
  obtain ⟨V,hc,hs,hu,hf',hv⟩ := available_plan h h'
  exact ⟨V,hc,hs,hu,hf',(finite_design (hf hu)).1.mpr hv⟩


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

theorem finite_gap (hf : S.Finite) : ¬ Dense (capacity S) := by
  let R := {X ∈ 𝒫 S | X.encard ≤ 4}
  have hr : R.Finite := hf.powerset.subset (fun _ hx => hx.1)
  have pick (X : Set StationPoint) (hx : X ∈ R) :
      ∃ M : Mat 2, M.IsSymm ∧ M.trace = 0 ∧ VanishesModuloAffine X M ∧ M ≠ 0 := by
    have hh : ¬ HarmonicSites X := fun h =>
      (show ¬ (5:ENat) ≤ 4 by norm_num) (h.minimum.trans hx.2)
    unfold HarmonicSites at hh
    push Not at hh
    exact hh
  choose! M hm using pick
  let A (X : Set StationPoint) := {p : ℝ × ℝ | readAxis p (M X) = 0}
  have hc : IsClosed (⋃ X ∈ R, A X) := by
    apply hr.isClosed_biUnion
    intro X _
    apply isClosed_eq _ continuous_const
    exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  have hs : capacity S ⊆ ⋃ X ∈ R, A X := by
    rintro p ⟨X,hx,hx',_,hu⟩
    have hi : X ∈ R := ⟨hx,hx'⟩
    exact mem_biUnion hi (hu _ (hm X hi).1 (hm X hi).2.2.1)
  let slope (X : Set StationPoint) := -(M X 0 0) / M X 0 1
  obtain ⟨y,hy⟩ := (hr.image slope).exists_notMem
  intro hd
  have hp := closure_minimal hs hc (hd (1,y))
  obtain ⟨X,hx,hp⟩ := mem_iUnion₂.mp hp
  obtain ⟨h₁,h₂,_,h₃⟩ := hm X hx
  obtain ⟨hu,hv⟩ := trace_entries h₁ h₂
  change readAxis (1,y) (M X) = 0 at hp
  have h₀ : M X 0 0 + y * M X 0 1 = 0 := by
    simp [readAxis,hu] at hp
    linarith
  by_cases hn : M X 0 1 = 0
  · have hh : M X 0 0 = 0 := by simpa [hn] using h₀
    exact h₃ (by ext i j; fin_cases i <;> fin_cases j <;> simp [hu,hv,hn,hh])
  exact hy ⟨X,hx,(div_eq_iff hn).mpr (by linarith)⟩

theorem finite_station_twist (hf : ∀ a, (V a).Finite) (hs : liesOn V S) (hv : S.Finite) :
    ∃ (M : Mat 2) (E : Tide) (s r : ℝ), 0 < r ∧ M ≠ 0 ∧ VacuumProfile (fun _ => M) ∧
      VacuumProfile E ∧ (∀ t, E t ≠ 0) ∧ (∀ t, r ≤ dist t s → E t = M) ∧
      ¬ Oriented (fun _ => M) E ∧ ¬ Invariant.MapsOnto (fun _ => M) E ∧
      ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook (fun _ => M) E (V a) a b :=
  invisible_twist (fun h => finite_gap hv (h.capacity hs)) hf


end Gravity.Plane.Grid
end

/-!
For four points on the unit circle the relevant phase is half the sum
of their four angles. This is the degree-two case of the leading term
in even trigonometric interpolation. We give both directions directly.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

open Real

variable {α β₀ γ θ μ ν τ : ℝ}

def spot (t : ℝ) : StationPoint := ![Real.cos t,Real.sin t]
def harmonic (θ : ℝ) : Mat 2 := Real.cos θ • plusWave + Real.sin θ • crossWave
def halfSum (s t u v : ℝ) := (s+t+u+v)/2
def normal (θ : ℝ) : ℝ × ℝ := (-Real.sin θ,Real.cos θ)

theorem harmonic_symm (θ : ℝ) : (harmonic θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [harmonic,plusWave,crossWave]

theorem harmonic_quad (t θ : ℝ) :
    spot t ⬝ᵥ (harmonic θ *ᵥ spot t) = Real.cos (2*t-θ) := by
  simp [spot,harmonic,plusWave,crossWave,dotProduct,mulVec,Fin.sum_univ_two,
    Real.cos_sub,Real.sin_two_mul,Real.cos_two_mul]
  linear_combination -Real.cos θ * Real.sin_sq_add_cos_sq t

theorem spot_dot (t θ : ℝ) :
    spot t ⬝ᵥ spot θ = Real.cos (t-θ) := by
  simp [spot,dotProduct,Fin.sum_univ_two,Real.cos_sub]

theorem radius_circle (h : ∀ z ∈ S, ∃ t, z = spot t) :
    VanishesModuloAffine S (1 : Mat 2) := by
  refine ⟨1,0,fun z hz => ?_⟩
  obtain ⟨t,rfl⟩ := h z hz
  rw [one_mulVec,spot_dot,dotProduct_zero,add_zero,sub_self,Real.cos_zero]

theorem chord (α β₀ : ℝ) :
    Real.cos (α - (α+β₀)/2) = Real.cos ((α-β₀)/2) ∧
    Real.cos (β₀ - (α+β₀)/2) = Real.cos ((α-β₀)/2) := by
  rw [show α - (α+β₀)/2 = (α-β₀)/2 by ring,
    show β₀ - (α+β₀)/2 = -((α-β₀)/2) by ring,Real.cos_neg]
  simp

theorem harmonic_flat (α β₀ γ θ : ℝ) :
    VanishesModuloAffine {spot α,spot β₀,spot γ,spot θ}
      (harmonic (halfSum α β₀ γ θ)) := by
  let u := (α+β₀)/2
  let v := (γ+θ)/2
  let c := Real.cos ((α-β₀)/2)
  let d := Real.cos ((γ-θ)/2)
  refine ⟨-Real.cos (u-v)-2*c*d, (2*d) • spot u + (2*c) • spot v,?_⟩
  intro z hz
  obtain ⟨t,rfl,h⟩ : ∃ t, z = spot t ∧ (Real.cos (t-u)-c)*(Real.cos (t-v)-d) = 0 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨α,rfl,mul_eq_zero_of_left (sub_eq_zero.mpr (chord α β₀).1) _⟩
    · exact ⟨β₀,rfl,mul_eq_zero_of_left (sub_eq_zero.mpr (chord α β₀).2) _⟩
    · exact ⟨γ,rfl,mul_eq_zero_of_right _ (sub_eq_zero.mpr (chord γ θ).1)⟩
    exact ⟨θ,rfl,mul_eq_zero_of_right _ (sub_eq_zero.mpr (chord γ θ).2)⟩
  rw [harmonic_quad,dotProduct_add,dotProduct_smul,dotProduct_smul,spot_dot,spot_dot,
    smul_eq_mul,smul_eq_mul]
  have hm := Real.two_mul_cos_mul_cos (t-u) (t-v)
  rw [show t-u+(t-v) = 2*t-halfSum α β₀ γ θ by unfold u v halfSum; ring,
    show t-u-(t-v) = -(u-v) by ring,Real.cos_neg] at hm
  linarith

theorem normal_form (p : ℝ × ℝ) (θ : ℝ) (h : readAxis p (harmonic θ) = 0) :
    ∃ r : ℝ, p = r • normal θ := by
  have he : p.1 * Real.cos θ + p.2 * Real.sin θ = 0 := by
    norm_num [readAxis,harmonic,plusWave,crossWave] at h
    linarith
  refine ⟨-p.1 * Real.sin θ + p.2 * Real.cos θ,?_⟩
  ext
  · simp only [normal,Prod.smul_fst,smul_eq_mul]
    linear_combination Real.cos θ * he - p.1 * Real.sin_sq_add_cos_sq θ
  simp only [normal,Prod.smul_snd,smul_eq_mul]
  linear_combination Real.sin θ * he - p.2 * Real.sin_sq_add_cos_sq θ


end Gravity.Plane.Grid
end

/-!
A finite set supporting no genuinely quadratic function has at most
three elements. Affine restrictions would otherwise be an algebra
separating the points, hence contain the indicator of each singleton.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

open Real

variable {α β₀ γ θ μ ν τ : ℝ}

def affineValues (S : Set StationPoint) : Level →ₗ[ℝ] (↥S → ℝ) where
  toFun s z := s 0 + z.val ⬝ᵥ ![s 1,s 2]
  map_add' s t := by
    ext z
    simp [dotProduct,Fin.sum_univ_two]
    ring
  map_smul' c s := by
    ext z
    simp [dotProduct,Fin.sum_univ_two]
    ring

theorem affine_values {f : ↥S → ℝ} :
    f ∈ LinearMap.range (affineValues S) ↔
      ∃ (c : ℝ) (v : StationPoint), ∀ z : ↥S, f z = c + z.val ⬝ᵥ v := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s 0,![s 1,s 2],fun _ => rfl⟩
  rintro ⟨c,v,h⟩
  refine ⟨![c,v 0,v 1],?_⟩
  ext z
  rw [h]
  simp [affineValues,dotProduct,Fin.sum_univ_two]

theorem affine_values_mul (h : ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M)
    {f g : ↥S → ℝ} (hf : f ∈ LinearMap.range (affineValues S))
    (hg : g ∈ LinearMap.range (affineValues S)) :
    f*g ∈ LinearMap.range (affineValues S) := by
  obtain ⟨c,v,hv⟩ := affine_values.mp hf
  obtain ⟨d,w,hw⟩ := affine_values.mp hg
  let M : Mat 2 :=
    !![v 0*w 0,(v 0*w 1+v 1*w 0)/2;(v 0*w 1+v 1*w 0)/2,v 1*w 1]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨u,r,hm⟩ := h M hs
  refine affine_values.mpr ⟨c*d+u,r+c • w+d • v,fun z => ?_⟩
  rw [Pi.mul_apply,hv,hw]
  have hh := hm z.val z.property
  simp [M,dotProduct,mulVec,Fin.sum_univ_two] at hh ⊢
  linear_combination hh

theorem affine_separator (x y : ↥S) (h : x ≠ y) :
    ∃ f ∈ LinearMap.range (affineValues S), f x = 1 ∧ f y = 0 := by
  let d := x.val-y.val
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun he => h (Subtype.ext he))
  let v := (d ⬝ᵥ d)⁻¹ • d
  refine ⟨fun z => -(y.val ⬝ᵥ v)+z.val ⬝ᵥ v,affine_values.mpr ⟨_,v,fun _ => rfl⟩,?_,by simp⟩
  change -(y.val ⬝ᵥ v) + x.val ⬝ᵥ v = 1
  rw [neg_add_eq_sub,← sub_dotProduct]
  change d ⬝ᵥ ((d ⬝ᵥ d)⁻¹ • d) = 1
  rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ (dotProduct_self_eq_zero.ne.mpr hd)]

theorem affine_single (h : ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M)
    (x : ↥S) (s : Finset (↥S)) (hx : x ∉ s) :
    ∃ f ∈ LinearMap.range (affineValues S), f x = 1 ∧ ∀ y ∈ s, f y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,affine_values.mpr ⟨1,0,fun _ => by simp⟩,rfl,by simp⟩
  | @insert y s _ ih =>
    simp only [Finset.mem_insert,not_or] at hx
    obtain ⟨g,hg,hgx,hgy⟩ := affine_separator x y hx.1
    obtain ⟨f,hf,hfx,hfy⟩ := ih hx.2
    refine ⟨f*g,affine_values_mul h hf hg,by simp [hfx,hgx],?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hs
    · simp [hgy]
    simp [hfy z hs]

theorem quadratic_obstruction (hc : S.encard = 4) :
    ¬ ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M := by
  intro h
  classical
  have hf : S.Finite := finite_of_encard_le_coe (k := 4) (by exact_mod_cast hc.le)
  let := hf.fintype
  have hu : Function.Surjective (affineValues S) := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    intro f _
    rw [← Finset.univ_sum_single f]
    apply Submodule.sum_mem
    intro x _
    obtain ⟨g,hg,hx,hy⟩ := affine_single h x (Finset.univ.erase x) (by simp)
    have he : Pi.single x (f x) = f x • g := by
      ext y
      by_cases hh : y = x
      · simp [hh,hx]
      simp [Pi.single_eq_of_ne hh,hy y (by simp [hh])]
    rw [he]
    exact Submodule.smul_mem _ _ hg
  have hi := LinearMap.finrank_le_finrank_of_surjective hu
  rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hc
  have hk : Fintype.card (↥S) = 4 := by exact_mod_cast hc
  simp [Level,hk] at hi


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

open Real

variable {α β₀ γ θ μ ν τ : ℝ}

theorem vanish_add (h : VanishesModuloAffine S M) (h' : VanishesModuloAffine S N) :
    VanishesModuloAffine S (M+N) := by
  obtain ⟨c,v,hv⟩ := h
  obtain ⟨d,w,hw⟩ := h'
  refine ⟨c+d,v+w,fun z hz => ?_⟩
  rw [add_mulVec,dotProduct_add,hv _ hz,hw _ hz,dotProduct_add]
  ring

theorem harmonic_span (hm : M.IsSymm) (hv : readAxis (normal θ) M = 0) :
    ∃ c d : ℝ, M = c • (1:Mat 2) + d • harmonic θ := by
  let x := (M 0 0 - M 1 1)/2
  let y := M 0 1
  let d := x * Real.cos θ + y * Real.sin θ
  change -Real.sin θ * x + Real.cos θ * y = 0 at hv
  have hx : x = d * Real.cos θ := by
    unfold d
    linear_combination -Real.sin θ * hv - x*Real.sin_sq_add_cos_sq θ
  have hy : y = d * Real.sin θ := by
    unfold d
    linear_combination Real.cos θ * hv - y*Real.sin_sq_add_cos_sq θ
  have hm' : M 1 0 = M 0 1 := hm.apply 0 1
  refine ⟨(M 0 0 + M 1 1)/2,d,?_⟩
  unfold x at hx
  unfold y at hy
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [harmonic,plusWave,crossWave,hm'] <;> linarith

theorem harmonic_capacity (hc : S.encard = 4) (h₁ : VanishesModuloAffine S (1:Mat 2))
    (h : VanishesModuloAffine S (harmonic θ)) (r : ℝ) :
    r • normal θ ∈ capacity S := by
  refine ⟨S,Subset.rfl,hc.le,h₁,fun M hm hv => ?_⟩
  have he : readAxis (normal θ) M = 0 := by
    by_contra hn
    apply quadratic_obstruction hc
    intro N hs
    let j₀ := detector (normal θ) N / detector (normal θ) M
    have hu : readAxis (normal θ) (N - j₀ • M) = 0 := by
      change detector (normal θ) (N - j₀ • M) = 0
      rw [map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (show detector (normal θ) M ≠ 0 from hn)).symm
    obtain ⟨c,d,hd⟩ := harmonic_span (hs.sub (hm.smul j₀)) hu
    have hh := vanish_add (vanish_add (h₁.smul c) (h.smul d)) (hv.smul j₀)
    rwa [← hd,sub_add_cancel] at hh
  simp only [readAxis,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he ⊢
  linear_combination r*he

def points (α β₀ γ θ : ℝ) := ({spot α,spot β₀,spot γ,spot θ} : Set StationPoint)

theorem circle_capacity (h : (points α β₀ γ θ).encard = 4) (r : ℝ) :
    r • normal (halfSum α β₀ γ θ) ∈ capacity (points α β₀ γ θ) := by
  apply harmonic_capacity h _ (harmonic_flat α β₀ γ θ)
  apply radius_circle
  intro z hz
  simp only [points,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with hh|hh|hh|hh
  · exact ⟨_,hh⟩
  · exact ⟨_,hh⟩
  · exact ⟨_,hh⟩
  exact ⟨_,hh⟩

theorem circle_capacity_iff (hp : p ≠ 0) {T : Set ℝ} :
    p ∈ capacity (spot '' T) ↔
      ∃ α ∈ T, ∃ β₀ ∈ T, ∃ γ ∈ T, ∃ θ ∈ T,
        (points α β₀ γ θ).encard = 4 ∧ ∃ r : ℝ, p = r • normal (halfSum α β₀ γ θ) := by
  constructor
  · intro h
    obtain ⟨X,hx,hc,_,hu⟩ := capacity_exact hp h
    obtain ⟨x,y,z,w,_,_,_,_,_,_,he⟩ := Set.encard_eq_four.mp hc
    rw [he] at hx hc hu
    obtain ⟨α,hα,rfl⟩ := hx (show x ∈ ({x,y,z,w} : Set StationPoint) by simp)
    obtain ⟨β₀,hβ,rfl⟩ := hx (show y ∈ ({spot α,y,z,w} : Set StationPoint) by simp)
    obtain ⟨γ,hγ,rfl⟩ := hx (show z ∈ ({spot α,spot β₀,z,w} : Set StationPoint) by simp)
    obtain ⟨θ,hθ,rfl⟩ := hx (show w ∈ ({spot α,spot β₀,spot γ,w} : Set StationPoint) by simp)
    exact ⟨α,hα,β₀,hβ,γ,hγ,θ,hθ,hc,normal_form _ _
      (hu _ (harmonic_symm _) (harmonic_flat α β₀ γ θ))⟩
  rintro ⟨α,hα,β₀,hβ,γ,hγ,θ,hθ,hc,r,rfl⟩
  refine capacity_mono ?_ (circle_capacity hc r)
  intro z hz
  simp only [points,mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mem_image_of_mem _ hα
  · exact mem_image_of_mem _ hβ
  · exact mem_image_of_mem _ hγ
  exact mem_image_of_mem _ hθ


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

open Real

variable {α β₀ γ θ μ ν τ : ℝ}

def angularSites (s : ℝ) (T : Set ℝ) : Set StationPoint :=
  (fun t => spot (s+t)) '' T

def rayRot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

theorem rayRot_cont (θ : ℝ) : Continuous (rayRot θ) := by
  unfold rayRot
  fun_prop

theorem rayRot_back (θ : ℝ) (p : ℝ × ℝ) : rayRot (-θ) (rayRot θ p) = p := by
  ext
  · simp only [rayRot,Real.cos_neg,Real.sin_neg]
    linear_combination p.1 * Real.sin_sq_add_cos_sq θ
  simp only [rayRot,Real.cos_neg,Real.sin_neg]
  linear_combination p.2 * Real.sin_sq_add_cos_sq θ

theorem rayRot_shift (θ t r : ℝ) :
    rayRot θ (r • normal t) = r • normal (θ+t) := by
  ext <;> simp only [rayRot,normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    Real.sin_add,Real.cos_add] <;> ring

theorem translated_chord (s α β₀ γ θ : ℝ) :
    halfSum (s+α) (s+β₀) (s+γ) (s+θ) = 2*s+halfSum α β₀ γ θ := by
  unfold halfSum
  ring

theorem sector_bound (s : ℝ) (hl : T ⊆ Icc (-(ε/2)) (ε/2))
    (hr : 0 ≤ ε) (hu : ε < Real.pi/2)
    (hp : p ∈ capacity (angularSites s T)) :
    Real.cos ε * |(rayRot (-(2*s)) p).1| ≤ |(rayRot (-(2*s)) p).2| := by
  by_cases hn : p = 0
  · simp [hn,rayRot]
  rw [angularSites,show (fun t => spot (s+t)) = spot ∘ (s+·) from rfl,Set.image_comp] at hp
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,_,r,rfl⟩ :=
    (circle_capacity_iff hn).mp hp
  let t := halfSum a b c d
  have he : |t| ≤ ε := by
    obtain ⟨ha',ha''⟩ := hl ha
    obtain ⟨hb',hb''⟩ := hl hb
    obtain ⟨hc',hc''⟩ := hl hc
    obtain ⟨hd',hd''⟩ := hl hd
    unfold t halfSum
    rw [abs_le]
    constructor <;> linarith
  have h₀ : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith,hu⟩
  have hv : Real.cos ε ≤ Real.cos t := by
    rw [← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) he
  rw [translated_chord,rayRot_shift,neg_add_cancel_left]
  simp only [normal,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_neg]
  calc
    _ ≤ Real.cos ε * (|r| * 1) := by
      gcongr
      exact Real.abs_sin_le_one _
    _ ≤ _ := by
      rw [mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_left (hv.trans (le_abs_self _)) (abs_nonneg _)

theorem sector_gap (s : ℝ) (hl : T ⊆ Icc (-(ε/2)) (ε/2))
    (hr : 0 ≤ ε) (hu : ε < Real.pi/2) : ¬ Dense (capacity (angularSites s T)) := by
  intro hd
  let R := rayRot (-(2*s))
  have hc : Continuous R := rayRot_cont _
  have hh : IsClosed {p | Real.cos ε * |(R p).1| ≤ |(R p).2|} :=
    isClosed_le (continuous_const.mul hc.fst.abs) hc.snd.abs
  have he := closure_minimal (fun _ hp => sector_bound s hl hr hu hp) hh
    (hd (rayRot (2*s) (1,0)))
  change Real.cos ε * |(rayRot (-(2*s)) (rayRot (2*s) (1,0))).1| ≤
    |(rayRot (-(2*s)) (rayRot (2*s) (1,0))).2| at he
  have hp := Real.cos_pos_of_mem_Ioo (x := ε) ⟨by linarith,hu⟩
  simp only [rayRot_back,abs_zero,abs_one,mul_one] at he
  exact hp.not_ge he


end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}
open Module
variable {U W : Set Shot} {V : Plan}


variable {p q : ℝ × ℝ}

open Real

variable {α β₀ γ θ μ ν τ : ℝ}

theorem shifted_spot_ne (s : ℝ) (ha : -(Real.pi/4) < a) (hb : b < Real.pi/4)
    (h : a < b) : spot (s+a) ≠ spot (s+b) := by
  intro he
  have hc := congrFun he 0
  have hs := congrFun he 1
  change Real.cos (s+a) = Real.cos (s+b) at hc
  change Real.sin (s+a) = Real.sin (s+b) at hs
  have ht : Real.sin a = Real.sin b := by
    conv_lhs => rw [show a = (s+a)-s by ring,Real.sin_sub,hc,hs]
    rw [← Real.sin_sub,add_sub_cancel_left]
  exact (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) h).ne ht

theorem available_between (h : Ioo (-(Real.pi/4)) (Real.pi/4) ⊆ closure T)
    (ha : -(Real.pi/4) ≤ a) (hb : b ≤ Real.pi/4) (hab : a < b) :
    ∃ t ∈ T, t ∈ Ioo a b := by
  obtain ⟨m,hm,hm'⟩ := exists_between hab
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff_nhds.mp
    (h ⟨ha.trans_lt hm,hm'.trans_le hb⟩) _ (Ioo_mem_nhds hm hm')
  exact ⟨t,ht',ht⟩

set_option maxHeartbeats 500000 in
theorem quarter_access (s : ℝ) (h : Ioo (-(Real.pi/4)) (Real.pi/4) ⊆ closure T)
    (ht : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) (r : ℝ) :
    rayRot (2*s) (r • normal θ) ∈ closure (capacity (angularSites s T)) := by
  rw [mem_closure_iff_nhds]
  intro O ho
  have hc : Continuous (fun t => rayRot (2*s) (r • normal (2*t))) := by
    apply (rayRot_cont _).comp
    unfold normal
    fun_prop
  have hm : θ/2 ∈ Ioo (-(Real.pi/4)) (Real.pi/4) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hp : ∀ᶠ t in 𝓝 (θ/2), rayRot (2*s) (r • normal (2*t)) ∈ O := by
    apply hc.continuousAt.preimage_mem_nhds
    rwa [show 2*(θ/2) = θ by ring]
  obtain ⟨l,u,hl,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (show {t | rayRot (2*s) (r • normal (2*t)) ∈ O} ∈ 𝓝 (θ/2) from hp)
  let i := max l (-(Real.pi/4))
  let j := min u (Real.pi/4)
  have h₀ : i < j := lt_trans (max_lt hl.1 hm.1) (lt_min hl.2 hm.2)
  have hi : -(Real.pi/4) ≤ i := le_max_right _ _
  have hj : j ≤ Real.pi/4 := min_le_right _ _
  obtain ⟨a,ha,ha'⟩ := available_between h hi hj h₀
  obtain ⟨b,hb,hb'⟩ := available_between h (hi.trans ha'.1.le) hj ha'.2
  obtain ⟨c,hc,hc'⟩ := available_between h (hi.trans (ha'.1.trans hb'.1).le) hj hb'.2
  obtain ⟨d,hd,hd'⟩ := available_between h (hi.trans (ha'.1.trans (hb'.1.trans hc'.1)).le) hj hc'.2
  have hd₀ := hd'.2.trans_le hj
  have ha₀ := hi.trans_lt ha'.1
  have he : (points (s+a) (s+b) (s+c) (s+d)).encard = 4 := by
    obtain ⟨hab,hbc,hcd⟩ := (show a < b ∧ b < c ∧ c < d from ⟨hb'.1,hc'.1,hd'.1⟩)
    exact Set.encard_eq_four.mpr ⟨_,_,_,_,
      shifted_spot_ne s ha₀ (hbc.trans (hcd.trans hd₀)) hab,
      shifted_spot_ne s ha₀ (hcd.trans hd₀) (hab.trans hbc),
      shifted_spot_ne s ha₀ hd₀ (hab.trans (hbc.trans hcd)),
      shifted_spot_ne s (ha₀.trans hab) (hcd.trans hd₀) hbc,
      shifted_spot_ne s (ha₀.trans hab) hd₀ (hbc.trans hcd),
      shifted_spot_ne s (ha₀.trans (hab.trans hbc)) hd₀ hcd,rfl⟩
  have hs : points (s+a) (s+b) (s+c) (s+d) ⊆ angularSites s T := by
    intro z hz
    simp only [points,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨a,ha,rfl⟩
    · exact ⟨b,hb,rfl⟩
    · exact ⟨c,hc,rfl⟩
    exact ⟨d,hd,rfl⟩
  refine ⟨_,?_,capacity_mono hs (circle_capacity he r)⟩
  rw [translated_chord,← rayRot_shift]
  let m := (a+b+c+d)/4
  have hl' : l < a := (le_max_left _ _).trans_lt ha'.1
  have hu' : d < u := hd'.2.trans_le (min_le_left _ _)
  have hm' : m ∈ Ioo l u := by
    unfold m
    constructor <;> linarith [hb'.1,hc'.1,hd'.1]
  rw [show halfSum a b c d = 2*m by unfold halfSum m; ring]
  exact hu hm'

theorem normal_tan (p : ℝ × ℝ) (hp : p.2 ≠ 0) :
    ∃ θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∃ r : ℝ, p = r • normal θ := by
  let θ := Real.arctan (-p.1 / p.2)
  have ht : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := Real.arctan_mem_Ioo _
  have hc := Real.cos_pos_of_mem_Ioo ht
  have hh : Real.sin θ / Real.cos θ = -p.1/p.2 := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  rw [div_eq_div_iff hc.ne' hp] at hh
  refine ⟨θ,ht,p.2/Real.cos θ,?_⟩
  ext
  · simp only [normal,Prod.smul_fst,smul_eq_mul]
    field_simp
    linarith
  exact (div_mul_cancel₀ _ hc.ne').symm

theorem quarter_dense (s : ℝ) (h : Ioo (-(Real.pi/4)) (Real.pi/4) ⊆ closure T) :
    Dense (capacity (angularSites s T)) := by
  have hu := (dense_univ (X := ℝ)).prod ((dense_univ (X := ℝ)).sdiff_finite (finite_singleton 0))
  intro p
  let q := rayRot (-(2*s)) p
  have hq : rayRot (2*s) q = p := by simpa [q] using rayRot_back (-(2*s)) p
  rw [← hq]
  have hc : IsClosed (rayRot (2*s) ⁻¹' closure (capacity (angularSites s T))) :=
    isClosed_closure.preimage (rayRot_cont _)
  apply closure_minimal _ hc (hu q)
  rintro x ⟨_,_,hp⟩
  obtain ⟨θ,ht,r,hr⟩ := normal_tan x hp
  rw [hr]
  exact quarter_access s h ht r

theorem aperture_iff (s : ℝ) (hr : 0 ≤ ε)
    (hl : T ⊆ Icc (-(ε/2)) (ε/2)) (hu : Ioo (-(ε/2)) (ε/2) ⊆ closure T) :
    Dense (capacity (angularSites s T)) ↔ Real.pi/2 ≤ ε := by
  refine ⟨fun h => le_of_not_gt (fun he => sector_gap s hl hr he h),fun he => ?_⟩
  apply quarter_dense s
  exact (Ioo_subset_Ioo (by linarith) (by linarith)).trans hu

theorem aperture_budget (n : ℝ → ENat) (s : ℝ) (hr : 0 ≤ ε)
    (hl : T ⊆ Icc (-(ε/2)) (ε/2)) (hu : Ioo (-(ε/2)) (ε/2) ⊆ closure T) :
    ((∃ V : Plan, counts V n ∧ liesOn V (angularSites s T) ∧ (∀ a, (V a).Finite) ∧ ReadsRotation V)
      ↔ Dense {a | 4 ≤ n a} ∧ Real.pi/2 ≤ ε) ∧
    ((∃ V : Plan, counts V n ∧ (∀ a, V a ⊆ floorShots (angularSites s T)) ∧
      (∀ a, (V a).encard ≤ 4) ∧ {u : ℝ × Shot | u.2 ∈ V u.1}.Countable ∧ ReadsDirection V)
      ↔ Dense {a | 4 ≤ n a} ∧ Real.pi/2 ≤ ε) := by
  rw [← aperture_iff s hr hl hu]
  exact deployment_iff _ _


end Gravity.Plane.Grid
end
