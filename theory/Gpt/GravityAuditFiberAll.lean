import Gpt.GravityAuditFiber

/-!
Synchronization with arbitrary continuous profiles. At equal phase,
zero change of the nondecreasing coordinate forces vertical speed
almost everywhere. At increasing phase an affine transverse path
with sufficiently large longitudinal speed always suffices.
-/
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
