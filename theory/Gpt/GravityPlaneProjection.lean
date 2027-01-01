import Gpt.GravityPlaneForce

/-!
Between two zeros of a Jacobi field the u component is free, hence
zero. Then the transverse components solve the parallel screen system.
If they too vanish identically, the v component is free and the
original field is zero. No global existence of that field is assumed.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D : ℝ → Mat n} {P V J W : ℝ → Point n} {a b : ℝ}

theorem derivative_zero_on_segment {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t) (hz : ∀ t ∈ Icc a b, f t = 0) :
    ∀ t ∈ Ioo a b, g t = 0 := by
  intro t ht
  apply (h t ht).unique
  refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hz r (Ioo_subset_Icc_self hr)

theorem free_pair {f g : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t ∧ HasDerivAt g 0 t)
    (ha : f a = 0) (hb : f b = 0) :
    (∀ t ∈ Icc a b, f t = 0) ∧ (∀ t ∈ Ioo a b, g t = 0) := by
  have he : SegmentSolution (fun _ => 0) f a b := by
    refine ⟨hf,fun t ht => ⟨(h t ht).1.differentiableAt,?_⟩⟩
    rw [zero_mul]
    apply (h t ht).2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (h r hr).1.deriv
  have hz := free_no_segment_zeros f a b hab he ha hb
  exact ⟨hz,derivative_zero_on_segment (fun t ht => (h t ht).1) hz⟩

theorem project_conjugate (hd : Differentiable ℝ D) (hs : ∀ t, (D t).IsSymm)
    (h : rayConjugate (g D) (inverse D) P V a b) :
    Conjugate (rayMatrix D P V) a b := by
  obtain ⟨hab,J,⟨hc,W,hw⟩,ha,hb,t,ht,hne⟩ := h
  have hu (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun s => J s u) (W r u) r ∧ HasDerivAt (fun s => W s u) 0 r := by
    obtain ⟨hj,hv⟩ := hw r hr
    unfold covRate at hj
    have hh := And.intro (hasDerivAt_pi.mp hj u) (hasDerivAt_pi.mp hv u)
    simpa only [Pi.sub_apply,Pi.neg_apply,connection_u hd hs,rayForce_u hd hs,
      sub_zero,neg_zero] using hh
  obtain ⟨hju,hwu⟩ := free_pair hab ((continuous_apply u).comp_continuousOn hc) hu
    (congrFun ha u) (congrFun hb u)
  change ∀ t ∈ Icc a b, J t u = 0 at hju
  change ∀ t ∈ Ioo a b, W t u = 0 at hwu
  have he (r : ℝ) (hr : r ∈ Ioo a b) (i : Fin n) :
      HasDerivAt (fun s => J s (w i)) (W r (w i)) r ∧
      HasDerivAt (fun s => W s (w i))
        (-((rayMatrix D P V r *ᵥ trans (J r)) i)) r := by
    obtain ⟨hj,hv⟩ := hw r hr
    unfold covRate at hj
    have hf := congrFun (rayForce_trans hd hs (P r) (V r) (J r)
      (hju r (Ioo_subset_Icc_self hr))) i
    change rayForce _ _ _ _ _ (w i) = (rayMatrix D P V r *ᵥ trans (J r)) i at hf
    have hh := And.intro (hasDerivAt_pi.mp hj (w i)) (hasDerivAt_pi.mp hv (w i))
    simpa only [Pi.sub_apply,Pi.neg_apply,connection_w hd hs,hju r (Ioo_subset_Icc_self hr),
      hwu r hr,hf,mul_zero,sub_zero] using hh
  refine ⟨hab,fun i r => J r (w i),?_,fun i => congrFun ha (w i),fun i => congrFun hb (w i),?_⟩
  · intro i
    refine ⟨(continuous_apply (w i)).comp_continuousOn hc,fun r hr =>
      ⟨(he r hr i).1.differentiableAt,?_⟩⟩
    apply (he r hr i).2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hst
    exact (he s hst i).1.deriv
  · by_contra! hz
    have hjx (r : ℝ) (hr : r ∈ Icc a b) : trans (J r) = 0 :=
      funext (fun i => hz i r hr)
    have hwx (r : ℝ) (hr : r ∈ Ioo a b) : trans (W r) = 0 :=
      funext (fun i => derivative_zero_on_segment (fun s hs => (he s hs i).1) (hz i) r hr)
    have hv (r : ℝ) (hr : r ∈ Ioo a b) :
        HasDerivAt (fun s => J s v) (W r v) r ∧ HasDerivAt (fun s => W s v) 0 r := by
      obtain ⟨hj,hv⟩ := hw r hr
      unfold covRate at hj
      have hh := And.intro (hasDerivAt_pi.mp hj v) (hasDerivAt_pi.mp hv v)
      have hi := Ioo_subset_Icc_self hr
      simpa [connection_v hd hs,rayForce_v hd hs _ _ _ (hju r hi),
        hju r hi,hwu r hr,hjx r hi,hwx r hr] using hh
    have hv' := (free_pair hab ((continuous_apply v).comp_continuousOn hc) hv
      (congrFun ha v) (congrFun hb v)).1
    exact hne (point_decompose (hju t ht) (hv' t ht) (hjx t ht))

end Gravity.Plane
