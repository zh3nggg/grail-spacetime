import Gpt.GravityPlaneUnique

/-!
Comparison with a complete trajectory uses first the longitudinal
affine coordinate, then uniqueness for the transverse linear system,
and finally uniqueness for two scalar primitives. This proves extension
of every local affine geodesic, with uniqueness of the complete solution.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D : ℝ → Mat n} {P V Q W : ℝ → Point n} {a b s : ℝ}

theorem point_decompose {p q : Point n}
    (hu : p u = q u) (hv : p v = q v) (hw : trans p = trans q) : p = q := by
  exact (co_trans p).symm.trans (by rw [hu,hv,hw,co_trans])

def transverseState (P V : ℝ → Point n) (t : ℝ) : FieldState n :=
  (trans (P t), trans (V t))

theorem transverse_state_rate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    {t : ℝ} (hg : GeodesicAt (g D) (inverse D) P V t) :
    HasDerivAt (transverseState P V)
      (fieldSystem (fun r => (V r u)^2 • D (P r u)) t (transverseState P V t)) t := by
  obtain ⟨hp,_,_,hv⟩ := (geodesic_iff hd hs).mp hg
  exact ((point_rate_iff.mp hp).2.2).prodMk hv

theorem finite_unique (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t ∈ Ioo a b, GeodesicAt (g D) (inverse D) P V t)
    (hk : ∀ t, GeodesicAt (g D) (inverse D) Q W t)
    (hi : s ∈ Ioo a b) (hp : P s = Q s) (hv : V s = W s) :
    EqOn P Q (Ioo a b) ∧ EqOn V W (Ioo a b) := by
  have hp' t ht := (point_rate_iff.mp (hg t ht).1)
  have hq' t := (point_rate_iff.mp (hk t).1)
  have hv' t ht := (geodesic_iff hd hs).mp (hg t ht)
  have hw' t := (geodesic_iff hd hs).mp (hk t)
  have c : EqOn (fun t => V t u) (fun t => W t u) (Ioo a b) :=
    scalar_unique (h := fun _ => 0) hi (fun t ht => (hv' t ht).2.1)
      (fun t _ => (hw' t).2.1) (congrFun hv u)
  have e : EqOn (fun t => P t u) (fun t => Q t u) (Ioo a b) := by
    refine scalar_unique (h := fun t => W t u) hi ?_ (fun t _ => (hq' t).1) (congrFun hp u)
    intro t ht
    rw [show W t u = V t u from (c ht).symm]
    exact (hp' t ht).1
  let E := fun t => (W t u)^2 • D (Q t u)
  have ec : Continuous E := by
    have hc : Continuous (fun t => W t u) :=
      continuous_iff_continuousAt.mpr fun t => (hw' t).2.1.continuousAt
    have he : Continuous (fun t => Q t u) :=
      continuous_iff_continuousAt.mpr fun t => (hq' t).1.continuousAt
    exact (hc.pow 2).smul (hd.continuous.comp he)
  have xy : EqOn (transverseState P V) (transverseState Q W) (Ioo a b) := by
    refine field_local_unique hi ec.continuousOn ?_
      (fun t _ => transverse_state_rate hd hs (hk t)) (by simp [transverseState,hp,hv])
    intro t ht
    have h := transverse_state_rate hd hs (hg t ht)
    simp only [fieldSystem,E] at h ⊢
    rw [show W t u = V t u from (c ht).symm,show Q t u = P t u from (e ht).symm]
    exact h
  have x (t : ℝ) (ht : t ∈ Ioo a b) : trans (P t) = trans (Q t) :=
    congrArg Prod.fst (xy ht)
  have y (t : ℝ) (ht : t ∈ Ioo a b) : trans (V t) = trans (W t) :=
    congrArg Prod.snd (xy ht)
  have d : EqOn (fun t => V t v) (fun t => W t v) (Ioo a b) := by
    refine scalar_unique (h := fun t => drift D (Q t u) (W t u) (trans (Q t)) (trans (W t))) hi
      ?_ (fun t _ => (hw' t).2.2.1) (congrFun hv v)
    intro t ht
    rw [show W t u = V t u from (c ht).symm,show Q t u = P t u from (e ht).symm,
      ← x t ht,← y t ht]
    exact (hv' t ht).2.2.1
  have z : EqOn (fun t => P t v) (fun t => Q t v) (Ioo a b) := by
    refine scalar_unique (h := fun t => W t v) hi ?_ (fun t _ => (hq' t).2.1) (congrFun hp v)
    intro t ht
    rw [show W t v = V t v from (d ht).symm]
    exact (hp' t ht).2.1
  exact ⟨fun t ht => point_decompose (e ht) (z ht) (x t ht),
    fun t ht => point_decompose (c ht) (d ht) (y t ht)⟩

theorem global_unique (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (hg : ∀ t, GeodesicAt (g D) (inverse D) P V t)
    (hk : ∀ t, GeodesicAt (g D) (inverse D) Q W t)
    {s : ℝ} (hp : P s = Q s) (hv : V s = W s) : P = Q ∧ V = W := by
  have he (t : ℝ) : P t = Q t ∧ V t = W t := by
    let a := min s t - 1
    let b := max s t + 1
    have hu : s ∈ Ioo a b := ⟨by unfold a; linarith [min_le_left s t],
      by unfold b; linarith [le_max_left s t]⟩
    have ht : t ∈ Ioo a b := ⟨by unfold a; linarith [min_le_right s t],
      by unfold b; linarith [le_max_right s t]⟩
    obtain ⟨h₁,h₂⟩ := finite_unique hd hs (fun t _ => hg t) hk hu hp hv
    exact ⟨h₁ ht,h₂ ht⟩
  exact ⟨funext (fun t => (he t).1),funext (fun t => (he t).2)⟩

theorem geodesic_extension (hd : ContDiff ℝ 1 D) (hs : ∀ t, (D t).IsSymm)
    {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S) (hi : s ∈ S)
    (hg : ∀ t ∈ S, GeodesicAt (g D) (inverse D) P V t) :
    ∃ Q W : ℝ → Point n, EqOn P Q S ∧ EqOn V W S ∧
      (∀ t, GeodesicAt (g D) (inverse D) Q W t) ∧
      ∀ Q' W', EqOn P Q' S → EqOn V W' S →
        (∀ t, GeodesicAt (g D) (inverse D) Q' W' t) → Q = Q' ∧ W = W' := by
  obtain ⟨Q,W,hp,hv,hk⟩ := full_geodesic hd hs s (P s) (V s)
  have hd' := hd.differentiable one_ne_zero
  have he (t : ℝ) (ht : t ∈ S) : P t = Q t ∧ V t = W t := by
    have hl : min s t ∈ S := by rcases min_choice s t with h|h <;> simp [h,hi,ht]
    have hr : max s t ∈ S := by rcases max_choice s t with h|h <;> simp [h,hi,ht]
    obtain ⟨a,_,ha,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hl)
    obtain ⟨_,b,hb,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hr)
    obtain ⟨l,hal,hlm⟩ := exists_between ha.1
    obtain ⟨r,hmr,hrb⟩ := exists_between hb.2
    have hls : l ∈ S := h₁ ⟨hal,hlm.trans ha.2⟩
    have hrs : r ∈ S := h₂ ⟨hb.1.trans hmr,hrb⟩
    have hsi : s ∈ Ioo l r := ⟨hlm.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hmr⟩
    have hti : t ∈ Ioo l r := ⟨hlm.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hmr⟩
    have sub : Ioo l r ⊆ S := Ioo_subset_Icc_self.trans (hc.ordConnected.out hls hrs)
    obtain ⟨hP,hV⟩ := finite_unique hd' hs (fun x hx => hg x (sub hx)) hk hsi hp.symm hv.symm
    exact ⟨hP hti,hV hti⟩
  refine ⟨Q,W,fun t ht => (he t ht).1,fun t ht => (he t ht).2,hk,?_⟩
  exact fun Q' W' hx hy hf => global_unique hd' hs hk hf
    (hp.trans (hx hi)) (hv.trans (hy hi))

end Gravity.Plane
