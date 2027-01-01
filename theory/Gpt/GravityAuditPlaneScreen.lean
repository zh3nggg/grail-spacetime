import Gpt.GravityObservation

/-!
Parallel screen representatives on all nonzero null geodesics,
including the aligned null generators. The physical representative
on a generator has exactly zero u and v components. Its construction
requires no inverse of a vanishing speed.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {P V : ℝ → Point n} {G inv : MetricField n}

theorem generator_lift_clean (k : Point n) (hu : k u = 0) (x : FieldVec n) :
    lift k x = co 0 0 x ∧ ∀ a, screenProj k a = trans a := by
  simp [lift,screenProj,hu]

theorem screen_linear (k : Point n) (x y : FieldVec n) (c : ℝ) :
    lift k (x+y) = lift k x + lift k y ∧
    lift k (c • x) = c • lift k x := by
  constructor <;> ext i <;> cases i <;>
    simp [lift,co,dotProduct_add,dotProduct_smul,add_div,smul_eq_mul,mul_div_assoc]

theorem null_screen_perp (D : ℝ → Mat n) (p k : Point n)
    (hk : pair (g D) p k k = 0) (x : FieldVec n) :
    pair (g D) p k (lift k x) = 0 := by
  by_cases hu : k u = 0
  · have ht : trans k = 0 := dotProduct_self_eq_zero.mp (by simpa [pair_formula,hu] using hk)
    rw [(generator_lift_clean k hu x).1]
    simp [pair_formula,hu,ht,co]
  · exact lift_perp D p k hu x

theorem null_screen_decompose (D : ℝ → Mat n) (p k a : Point n) (hne : k ≠ 0)
    (hk : pair (g D) p k k = 0) (ha : pair (g D) p k a = 0) :
    ∃! c : ℝ, a = c • k + lift k (screenProj k a) := by
  have he : ∃ c : ℝ, a = c • k + lift k (screenProj k a) := by
    by_cases hu : k u = 0
    · have ht : trans k = 0 := dotProduct_self_eq_zero.mp (by simpa [pair_formula,hu] using hk)
      have hv : k v ≠ 0 := fun h => hne (point_decompose hu h ht)
      have h₀ : a u = 0 := by simpa [pair_formula,hu,ht,hv] using ha
      refine ⟨a v / k v,?_⟩
      rw [(generator_lift_clean k hu _).1,(generator_lift_clean k hu 0).2]
      ext i
      cases i with
      | u => simp [hu,h₀,co]
      | v => simp [co,hv]
      | w i =>
        have hw : k (w i) = 0 := congrFun ht i
        simp [co,hw,trans]
    · exact ⟨a u / k u,screen_cover D p k a hu hk ha⟩
  obtain ⟨c,hc⟩ := he
  refine ⟨c,hc,fun z hz => ?_⟩
  have hw : (z-c) • k = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_right_cancel (hz.symm.trans hc)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hw).resolve_right hne)

theorem null_screen_kernel (D : ℝ → Mat n) (p k a : Point n) (hne : k ≠ 0)
    (hk : pair (g D) p k k = 0) (ha : pair (g D) p k a = 0) :
    screenProj k a = 0 ↔ ∃ z : ℝ, a = z • k := by
  constructor
  · intro h
    obtain ⟨z,hz,_⟩ := null_screen_decompose D p k a hne hk ha
    exact ⟨z,by simpa only [h,lift_zero,add_zero] using hz⟩
  · rintro ⟨z,rfl⟩
    by_cases hu : k u = 0
    · have ht : trans k = 0 := dotProduct_self_eq_zero.mp (by simpa [pair_formula,hu] using hk)
      rw [(generator_lift_clean k hu 0).2]
      ext i
      have hw : k (w i) = 0 := congrFun ht i
      simp [trans,hw]
    · ext i
      simp [screenProj,trans,hu]

theorem null_screen_parallel (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hr : nullRay (g D) (inverse D) P V) (t : ℝ) (x : FieldVec n) :
    covRate (g D) (inverse D) P V (fun s => lift (V s) x) (fun _ => 0) t := by
  by_cases hu : V t u = 0
  · obtain ⟨c,_,hv⟩ := generator_solution hd hs (fun t => (hr t).1) hu (hr t).2.2
    rw [hv]
    unfold covRate
    rw [(generator_connection hd hs _ _ _).1,sub_zero]
    exact hasDerivAt_const _ _
  · exact lift_parallel hd hs (hr t).1 hu x

theorem Brinkmann.all_null_screen (h : Brinkmann G inv) (hr : nullRay G inv P V) (t : ℝ) :
    (∀ x, pair G (P t) (V t) (lift (V t) x) = 0 ∧
      covRate G inv P V (fun s => lift (V s) x) (fun _ => 0) t) ∧
    (∀ x y, pair G (P t) (lift (V t) x) (lift (V t) y) = x ⬝ᵥ y ∧
      curvatureForm G inv (P t) (lift (V t) x) (V t) (lift (V t) y) (V t) =
        x ⬝ᵥ (rayTidal G inv P V t *ᵥ y)) ∧
    ∀ a, pair G (P t) (V t) a = 0 →
      (∃! c : ℝ, a = c • V t + lift (V t) (screenProj (V t) a)) ∧
      (screenProj (V t) a = 0 ↔ ∃ z : ℝ, a = z • V t) := by
  obtain ⟨D,hd,hs,rfl,rfl⟩ := h
  have hc := hd.differentiable (by simp)
  have hk := (hr t).2
  refine ⟨fun x => ⟨null_screen_perp D _ _ hk.2 x,null_screen_parallel hc hs hr t x⟩,
    fun x y => ⟨lift_pair D _ _ x y,?_⟩,fun a ha =>
    ⟨null_screen_decompose D _ _ a hk.1 hk.2 ha,null_screen_kernel D _ _ a hk.1 hk.2 ha⟩⟩
  rw [rayTidal_eq hc hs]
  exact lift_tidal hc hs _ _ _ _

end Gravity.Plane
