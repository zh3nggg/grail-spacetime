import Grail.Order.Metric

/-!
# Regular beams, minimizing transverse arcs and the comparison of curves
-/

noncomputable section
namespace Gravity.Plane
open Filter Set
open scoped Topology

structure Grid where
  n : ℕ
  mark : ℕ → ℝ

def Fine (a b d : ℝ) (P : Grid) : Prop :=
  P.mark 0 = a ∧ P.mark (P.n+1) = b ∧
  ∀ i ≤ P.n, P.mark i < P.mark (i+1) ∧ P.mark (i+1) - P.mark i ≤ d

variable {a b d e : ℝ} {P : Grid}

theorem Fine.mono (h : Fine a b d P) (hde : d ≤ e) : Fine a b e P :=
  ⟨h.1,h.2.1,fun i hi => ⟨(h.2.2 i hi).1,(h.2.2 i hi).2.trans hde⟩⟩

theorem Fine.ordered (h : Fine a b d P) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.n + 1) :
    P.mark i ≤ P.mark j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (h.2.2 k (by omega)).1.le

theorem Fine.mem (h : Fine a b d P) {i : ℕ} (hi : i ≤ P.n+1) : P.mark i ∈ Icc a b :=
  ⟨h.1 ▸ h.ordered (Nat.zero_le i) hi,h.2.1 ▸ h.ordered hi le_rfl⟩

theorem Fine.sub (h : Fine a b d P) {i : ℕ} (hi : i ≤ P.n) :
    Icc (P.mark i) (P.mark (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (h.mem (i := i) (by omega)).1 (h.mem (i := i+1) (by omega)).2

theorem Fine.nonempty (hab : a < b) (hd : 0 < d) : ∃ P, Fine a b d P := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  let r := (b-a)/((n : ℝ)+1)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
  have hl : r ≤ d := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have he := (div_lt_iff₀ hd).mp hn
    linarith
  refine ⟨⟨n,fun i => a + (i:ℝ)*r⟩,?_,?_,?_⟩
  · simp
  · simp only [Nat.cast_add,Nat.cast_one]
    rw [show ((n:ℝ)+1) * r = b-a by exact mul_div_cancel₀ _ (by positivity)]
    ring
  · intro i _
    simp only [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

def meshes (a b : ℝ) : Filter Grid where
  sets := {S | ∃ d > 0, ∀ P, Fine a b d P → P ∈ S}
  univ_sets := ⟨1,one_pos,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨d,hd,h⟩ he
    exact ⟨d,hd,fun P hp => he (h P hp)⟩
  inter_sets := by
    rintro S T ⟨d,hd,h⟩ ⟨e,he,h'⟩
    exact ⟨min d e,lt_min hd he,fun P hp =>
      ⟨h P (hp.mono (min_le_left _ _)),h' P (hp.mono (min_le_right _ _))⟩⟩

theorem meshes_eventually {f : Grid → Prop} :
    (∀ᶠ P in meshes a b, f P) ↔ ∃ d > 0, ∀ P, Fine a b d P → f P := Iff.rfl

theorem meshes_neBot (hab : a < b) : NeBot (meshes a b) := by
  rw [← frequently_true_iff_neBot,Filter.Frequently,meshes_eventually]
  rintro ⟨d,hd,h⟩
  obtain ⟨P,hP⟩ := Fine.nonempty hab hd
  exact h P hP trivial

def relabel (φ : ℝ → ℝ) (P : Grid) : Grid := ⟨P.n,φ ∘ P.mark⟩

theorem meshes_relabel {φ : ℝ → ℝ} (hc : Continuous φ) (hs : StrictMono φ) (a b : ℝ) :
    Tendsto (relabel φ) (meshes a b) (meshes (φ a) (φ b)) := by
  intro S h
  obtain ⟨e,he,hr⟩ := meshes_eventually (f := fun P => P ∈ S) |>.mp h
  obtain ⟨d,hd,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a b) hc.continuousOn) e he
  refine meshes_eventually (f := fun P => relabel φ P ∈ S) |>.mpr ⟨d/2,half_pos hd,?_⟩
  intro P hp
  refine hr _ ⟨congrArg φ hp.1,congrArg φ hp.2.1,?_⟩
  intro i hi
  change i ≤ P.n at hi
  obtain ⟨hl,hw⟩ := hp.2.2 i hi
  have ht := hm _ (hp.mem (i := i+1) (by omega)) _ (hp.mem (i := i) (by omega))
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hl),
    abs_of_pos (sub_pos.mpr (hs hl))] at ht
  exact ⟨hs hl,(ht (hw.trans_lt (half_lt_self hd))).le⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology NNReal

variable {n : ℕ} {D : ℝ → Mat n}

theorem norm_of_quadratic_bound {M : Mat n} {C : ℝ} (hc : 0 < C)
    (h : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C * (x ⬝ᵥ x)) :
    ‖M‖ ≤ (n:ℝ) * (C + 1) := by
  let k : ℝ≥0 := ⟨C+1, by positivity⟩
  have he : ‖M‖₊ ≤ ∑ _j : Fin n, k := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hp := h (Pi.single j 1)
    have hh := pair_le_self (M *ᵥ Pi.single j (1:ℝ)) i i
    have hl := hh.trans hp
    rw [abs_of_nonneg (mul_self_nonneg _)] at hl
    simp [Matrix.mulVec, dotProduct_single] at hl
    rw [← NNReal.coe_le_coe]
    change ‖M i j‖ ≤ C + 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [← NNReal.coe_le_coe] at he
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, NNReal.coe_nsmul, nsmul_eq_mul] at he
  exact he

theorem uniform_tube (hD : Continuous D) (a : ℝ) :
    ∃ C K : ℝ, ∀ {L : ℝ} {B : ℝ → Mat n}, a+1 ≤ L → Beam L B D →
      (∀ t ∈ Icc (-a) a, ‖B t‖ ≤ C) ∧
      ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖B t - B s‖ ≤ K * ‖t-s‖ := by
  obtain ⟨c,hc,h⟩ := beam_bound hD a
  obtain ⟨d,hd⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hD.continuousOn
  let C := (n:ℝ) * (c+1)
  refine ⟨C,C*C+d,?_⟩
  intro L B hL hb
  have hs : Icc (-a) a ⊆ Icc (-L) L := Icc_subset_Icc (by linarith) (by linarith)
  have he : ∀ t ∈ Icc (-a) a, ‖B t‖ ≤ C :=
    fun t ht => norm_of_quadratic_bound hc (h hL hb t ht)
  refine ⟨he, fun s hs' t ht => ?_⟩
  refine (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => -(B x * B x + D x))
    (fun x hx => (hb x (hs hx)).2.hasDerivWithinAt) ?_ hs' ht
  intro x hx
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hd x hx))
  exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) (he x hx))

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

section
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  {ι : Type*} {F : ι → ℝ → E} {l : Ultrafilter ι}

theorem compact_chart_limit
    (hb : ∀ a : ℝ, ∃ C K : ℝ, ∀ᶠ i in l,
      (∀ s ∈ Icc (-a) a, ‖F i s‖ ≤ C) ∧
        ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖F i t - F i s‖ ≤ K * ‖t-s‖) :
    ∃ B : ℝ → E, Continuous B ∧
      (∀ t, Tendsto (fun i => F i t) l (𝓝 (B t))) ∧
      ∀ t, Tendsto (fun p : ι × ℝ => F p.1 p.2) ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 (B t)) := by
  have hex : ∀ t : ℝ, ∃ b : E, Tendsto (fun i => F i t) l (𝓝 b) := by
    intro t
    obtain ⟨C, K, h⟩ := hb |t|
    have hm : t ∈ Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
    obtain ⟨b, _, ht⟩ := (isCompact_closedBall (0:E) C).ultrafilter_le_nhds
      (l.map (fun i => F i t)) (by
        rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact h.mono fun i hi => by
          simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hi.1 t hm)
    rw [Ultrafilter.coe_map] at ht
    exact ⟨b, ht⟩
  choose B hB using hex
  have hj : ∀ t : ℝ, ContinuousAt B t ∧
      Tendsto (fun p : ι × ℝ => F p.1 p.2) ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 (B t)) := by
    intro t
    let a := |t|+1
    have ht : t ∈ Ioo (-a) a :=
      ⟨by unfold a; linarith [neg_abs_le t], by unfold a; linarith [le_abs_self t]⟩
    have he : ∀ᶠ s in 𝓝 t, s ∈ Icc (-a) a :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    obtain ⟨C,K,h⟩ := hb a
    have hk : Tendsto (fun s : ℝ => K * ‖s-t‖) (𝓝 t) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_const (y := K)).mul
        (continuous_id'.sub (continuous_const (y := t))).norm).tendsto t
    constructor
    · change Tendsto B (𝓝 t) (𝓝 (B t))
      rw [tendsto_iff_dist_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [he] with s hs
      rw [dist_eq_norm]
      exact le_of_tendsto ((hB s).sub (hB t)).norm
        (h.mono fun i hi => hi.2 t (Ioo_subset_Icc_self ht) s hs)
    · rw [tendsto_iff_dist_tendsto_zero]
      have h₁ := tendsto_iff_dist_tendsto_zero.mp (hB t)
      have hh : Tendsto (fun p : ι × ℝ => K*‖p.2-t‖ + dist (F p.1 t) (B t))
          ((l : Filter ι) ×ˢ 𝓝 t) (𝓝 0) := by
        simpa only [Function.comp_def, add_zero] using
          ((hk.comp (tendsto_snd (f := (l : Filter ι)))).add
            (h₁.comp (tendsto_fst (g := 𝓝 t))))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      refine eventually_prod_iff.mpr ⟨_,h,_,he,?_⟩
      intro i hi s hs
      exact (dist_triangle (F i s) (F i t) (B t)).trans
        (add_le_add (by rw [dist_eq_norm]; exact hi.2 t (Ioo_subset_Icc_self ht) s hs) le_rfl)
  exact ⟨B, continuous_iff_continuousAt.mpr (fun t => (hj t).1), hB, fun t => (hj t).2⟩

end
end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n}

def WholeBeam (B D : ℝ → Mat n) : Prop :=
  ∀ t, (B t).IsSymm ∧ HasDerivAt B (-(B t * B t + D t)) t

theorem WholeBeam.beam (h : WholeBeam B D) (L : ℝ) : Beam L B D :=
  fun t _ => h t

theorem WholeBeam.cont (h : WholeBeam B D) : Continuous B :=
  continuous_iff_continuousAt.mpr fun t => (h t).2.continuousAt

theorem Long.whole (h : Long D) (hD : Continuous D) :
    ∃ B, WholeBeam B D := by
  choose L hL F hF using h
  let l := Ultrafilter.of (atTop : Filter ℝ)
  have he : (l : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have ea (a : ℝ) : ∀ᶠ i in l, a ≤ L i :=
    ((eventually_ge_atTop a).filter_mono he).mono fun i hi => hi.trans (hL i)
  have hC : ∀ a : ℝ, ∃ C K : ℝ, ∀ᶠ i in l,
      (∀ s ∈ Icc (-a) a, ‖F i s‖ ≤ C) ∧
        ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖F i t - F i s‖ ≤ K * ‖t-s‖ := by
    intro a
    obtain ⟨C,K,hh⟩ := uniform_tube hD a
    exact ⟨C,K,(ea (a+1)).mono fun i hi => hh hi (hF i)⟩
  let _ : ProperSpace (Mat n) := FiniteDimensional.proper ℝ (Mat n)
  obtain ⟨G, cG, hG, hj⟩ := compact_chart_limit hC
  refine ⟨G, ?_⟩
  intro t
  constructor
  · have hc : Continuous (fun X : Mat n => Xᵀ) := (flipLinear n).continuous_of_finiteDimensional
    have h₁ := (hc.tendsto (G t)).comp (hG t)
    have h₂ : (fun i => (F i t)ᵀ) =ᶠ[l] (fun i => F i t) := by
      filter_upwards [ea |t|] with i hi
      exact (hF i t ⟨(neg_le_neg hi).trans (neg_abs_le t), (le_abs_self t).trans hi⟩).1.eq
    exact tendsto_nhds_unique (h₁.congr' h₂) (hG t)
  · let Q (A : ℝ → Mat n) (s : ℝ) := -(A s * A s + D s)
    have hq : TendstoUniformlyOnFilter (fun i => Q (F i)) (Q G) l (𝓝 t) := by
      rw [tendstoUniformlyOnFilter_iff_tendsto]
      have h₁ : Tendsto (fun p : ℝ × ℝ => Q G p.2)
          ((l : Filter ℝ) ×ˢ 𝓝 t) (𝓝 (Q G t)) :=
        ((((cG.mul cG).add hD).neg).tendsto t).comp tendsto_snd
      have h₂ : Tendsto (fun p : ℝ × ℝ => Q (F p.1) p.2)
          ((l : Filter ℝ) ×ˢ 𝓝 t) (𝓝 (Q G t)) :=
        (((hj t).mul (hj t)).add ((hD.tendsto t).comp tendsto_snd)).neg
      exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
    refine hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (g := G) hq ?_
      (Eventually.of_forall hG)
    have ht : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have hh : ∀ᶠ s in 𝓝 t, s ∈ Icc (-(|t|+1)) (|t|+1) :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    exact eventually_prod_iff.mpr ⟨_,ea (|t|+1),_,hh, fun {i} hi {s} hs =>
      (hF i s (Icc_subset_Icc (neg_le_neg hi) hi hs)).2⟩

theorem whole_iff_disconjugate (hD : Continuous D) (hs : ∀ t, (D t).IsSymm) :
    (∃ B, WholeBeam B D) ↔ ∀ a b, ¬ Conjugate D a b := by
  constructor
  · rintro ⟨B,h⟩ a b hc
    exact (conjugate_iff_not_long hD hs).mp ⟨a,b,hc⟩ (fun L => ⟨L,le_rfl,B,h.beam L⟩)
  · intro h
    apply Long.whole _ hD
    by_contra hl
    obtain ⟨a,b,hab⟩ := (conjugate_iff_not_long hD hs).mpr hl
    exact h a b hab

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Parallel
open Matrix Set
open scoped Matrix.Norms.Operator ENat

variable {n : ℕ} {a b : ℝ} {D : ℝ → Mat n} {y z : ℝ → FieldVec n}

theorem field_initial (hd : Continuous D) (s : ℝ) (x v : FieldVec n) :
    ∃ y, GlobalField D y ∧ y s = x ∧ deriv y s = v := by
  obtain ⟨f,hf,hr⟩ := exists_global_state hd s (x,v)
  have he : HasDerivAt (fun t => (f t).1) (f s).2 s :=
    (ContinuousLinearMap.fst ℝ (FieldVec n) (FieldVec n)).hasFDerivAt.comp_hasDerivAt s (hr s)
  exact ⟨_,globalField_of_state hd hr,congrArg Prod.fst hf,he.deriv.trans (congrArg Prod.snd hf)⟩

theorem GlobalField.add (hy : GlobalField D y) (hz : GlobalField D z) :
    GlobalField D (fun t => y t + z t) := by
  refine ⟨hy.1.add hz.1,fun t => ?_⟩
  have he : deriv (fun s => y s + z s) = fun s => deriv y s + deriv z s :=
    funext fun s => (((hy.1.differentiable (by norm_num) s).hasDerivAt).fun_add
      (hz.1.differentiable (by norm_num) s).hasDerivAt).deriv
  rw [he,Matrix.mulVec_add,neg_add]
  exact (hy.2 t).fun_add (hz.2 t)

theorem GlobalField.smul (hy : GlobalField D y) (c : ℝ) :
    GlobalField D (fun t => c • y t) := by
  refine ⟨(contDiff_const (c := c)).smul hy.1,fun t => ?_⟩
  have he : deriv (fun s => c • y s) = fun s => c • deriv y s :=
    funext fun s => ((hy.1.differentiable (by norm_num) s).hasDerivAt.const_smul c).deriv
  rw [he,Matrix.mulVec_smul,← smul_neg]
  exact (hy.2 t).const_smul c

theorem field_endpoints (hd : Continuous D) (hab : a < b) (h : ¬ Conjugate D a b)
    (x z : FieldVec n) :
    ∃ y, GlobalField D y ∧ y a = x ∧ y b = z := by
  obtain ⟨y,hy,hx,_⟩ := field_initial hd a x 0
  obtain ⟨J,V,hJ⟩ := exists_vertex hd hab.le
  have hu : IsUnit (J b).det :=
    isUnit_iff_ne_zero.mpr (fun he => h (hJ.conjugate hab le_rfl he))
  let v := (J b)⁻¹ *ᵥ (z - y b)
  obtain ⟨w,hw,he⟩ := (hJ.field le_rfl v).extend hd hab
  have h₀ : w a = J a *ᵥ v := funext (he a (left_mem_Icc.mpr hab.le))
  have h₁ : w b = J b *ᵥ v := funext (he b (right_mem_Icc.mpr hab.le))
  refine ⟨_,hy.add hw,?_,?_⟩
  · simp [hx,h₀,hJ.1]
  · simp only [h₁,v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]
    abel

theorem GlobalField.C1 (hy : GlobalField D y) : ContDiff ℝ 1 y :=
  hy.1.of_le (by norm_num)

theorem GlobalField.velocity_C1 (hy : GlobalField D y) : ContDiff ℝ 1 (deriv y) := by
  have he := hy.1
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num] at he
  exact he.deriv'

end Gravity.Parallel
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q k : Point n} {t : ℝ}

theorem c1_dot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x z : E → FieldVec n} (hx : ContDiff ℝ 1 x) (hz : ContDiff ℝ 1 z) :
    ContDiff ℝ 1 (fun t => x t ⬝ᵥ z t) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ => (contDiff_pi.mp hx i).mul (contDiff_pi.mp hz i)

theorem c1_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat n} {x : E → FieldVec n} (ha : ContDiff ℝ 1 A) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun t => A t *ᵥ x t) := by
  apply contDiff_pi.mpr
  intro i
  exact c1_dot (contDiff_pi.mpr fun j =>
    (eval i j).toContinuousLinearMap.contDiff.comp ha) hx

theorem beam_C1 (hd : Continuous D) (hb : WholeBeam B D) : ContDiff ℝ 1 B := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hb t).2.differentiableAt,?_⟩
  have he : deriv B = fun t => -(B t * B t + D t) := funext fun t => (hb t).2.deriv
  exact Continuous.congr ((hb.cont.mul hb.cont).add hd).neg (fun t => (congrFun he t).symm)

theorem residual_C1 (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y) :
    ContDiff ℝ 1 (residual B y) :=
  hy.velocity_C1.sub (c1_apply (beam_C1 hd hb) hy.C1)

def height (B : ℝ → Mat n) (p : Point n) : ℝ :=
  2 * p v - trans p ⬝ᵥ (B (p u) *ᵥ trans p)

def barrier (B : ℝ → Mat n) (y : ℝ → FieldVec n) (p : Point n) : ℝ :=
  height B p - 2 * (trans p ⬝ᵥ residual B y (p u)) + y (p u) ⬝ᵥ residual B y (p u)

theorem trans_C1 : ContDiff ℝ 1 (trans : Point n → FieldVec n) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ _ (w i)

theorem height_C1 (hd : Continuous D) (hb : WholeBeam B D) :
    ContDiff ℝ 1 (height B) :=
  (contDiff_const.mul (contDiff_apply ℝ _ v)).sub (c1_dot trans_C1
    (c1_apply ((beam_C1 hd hb).comp (contDiff_apply ℝ _ u)) trans_C1))

theorem barrier_C1 (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y) :
    ContDiff ℝ 1 (barrier B y) := by
  have hu : ContDiff ℝ 1 (fun p : Point n => p u) := contDiff_apply ℝ _ u
  have hw := (residual_C1 hd hb hy).comp hu
  exact ((height_C1 hd hb).sub (contDiff_const.mul (c1_dot trans_C1 hw))).add
    (c1_dot (hy.C1.comp hu) hw)

theorem symm_dot {A : Mat n} (h : A.IsSymm) (x z : FieldVec n) :
    x ⬝ᵥ (A *ᵥ z) = (A *ᵥ x) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec x A,← Matrix.mulVec_transpose,h.eq]

def slope (D : ℝ → Mat n) (p k : Point n) (m : FieldVec n) : ℝ :=
  2 * k v - 2 * (trans k ⬝ᵥ m) + k u * (m ⬝ᵥ m - profile D p)

theorem slope_identity (D : ℝ → Mat n) (p k : Point n) (m : FieldVec n) :
    k u * slope D p k m =
      (trans k - k u • m) ⬝ᵥ (trans k - k u • m) - pair (g D) p k k := by
  simp only [slope,pair_formula,sub_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,dotProduct_comm m (trans k)]
  ring

theorem future.slope_nonneg (h : future (g D) p k) (m : FieldVec n) :
    0 ≤ slope D p k m := by
  rcases h.1.eq_or_lt with he|he
  · simp [slope,h.vertical he.symm,he.symm,h.2.2 he.symm]
  · apply nonneg_of_mul_nonneg_right _ he
    rw [slope_identity]
    exact sub_nonneg.mpr (h.2.1.trans (self_nonneg _))

theorem height_rate (hb : WholeBeam B D) {P : ℝ → Point n} (hp : HasDerivAt P k t) :
    HasDerivAt (height B ∘ P) (slope D (P t) k (B (P t u) *ᵥ trans (P t))) t := by
  obtain ⟨hu,hv,hx⟩ := point_rate_iff.mp hp
  have hc := (hb _).2.scomp t hu
  apply ((hv.const_mul 2).fun_sub (dot_deriv hx (product_deriv hc hx))).congr_deriv
  simp only [Function.comp_apply,Matrix.smul_mulVec,Matrix.neg_mulVec,Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec,dotProduct_add,dotProduct_smul,dotProduct_neg,smul_eq_mul,slope,profile]
  rw [quad_sq (hb _).1,symm_dot (hb _).1 _ (trans k),dotProduct_comm _ (trans k)]
  ring

theorem barrier_rate (hb : WholeBeam B D) (hy : GlobalField D y)
    {P : ℝ → Point n} (hp : HasDerivAt P k t) :
    HasDerivAt (barrier B y ∘ P)
      (slope D (P t) k (B (P t u) *ᵥ trans (P t) + residual B y (P t u))) t := by
  obtain ⟨hu,_,hx⟩ := point_rate_iff.mp hp
  have hi : P t u ∈ Icc (-|P t u|) |P t u| := ⟨neg_abs_le _,le_abs_self _⟩
  have hw := (residual_deriv hy (hb.beam _) hi).scomp t hu
  have ht := (picone hy (hb.beam _) hi).scomp t hu
  apply (((height_rate hb hp).fun_sub ((dot_deriv hx hw).const_mul 2)).fun_add ht).congr_deriv
  simp only [Function.comp_apply,smul_eq_mul,dotProduct_smul,dotProduct_neg,slope,
    dotProduct_add,add_dotProduct]
  rw [symm_dot (hb _).1 _ (residual B y _),
    dotProduct_comm (residual B y _) (_ *ᵥ _)]
  ring

theorem Reach.height_le (h : Reach (g D) p q) (hd : Continuous D) (hb : WholeBeam B D) :
    height B p ≤ height B q :=
  h.nondec (height_C1 hd hb) fun hp hk => ⟨_,height_rate hb hp,hk.slope_nonneg _⟩

theorem Reach.barrier_le (h : Reach (g D) p q) (hd : Continuous D) (hb : WholeBeam B D)
    (hy : GlobalField D y) : barrier B y p ≤ barrier B y q :=
  h.nondec (barrier_C1 hd hb hy) fun hp hk => ⟨_,barrier_rate hb hy hp,hk.slope_nonneg _⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q : Point n} {a b c m : ℝ}

theorem c1_co {U V : ℝ → ℝ} (hu : ContDiff ℝ 1 U) (hv : ContDiff ℝ 1 V)
    (hy : ContDiff ℝ 1 y) : ContDiff ℝ 1 (fun t => co (U t) (V t) (y t)) := by
  apply contDiff_pi.mpr
  intro i
  cases i with
  | u => exact hu
  | v => exact hv
  | w i => exact contDiff_pi.mp hy i

theorem reach_vertical (D : ℝ → Mat n) (hu : p u = q u) (hx : trans p = trans q)
    (hv : p v ≤ q v) : Reach (g D) p q := by
  let P (t : ℝ) := co (p u) t (trans p)
  have he : P (q v) = q := by unfold P; rw [hu,hx,co_trans]
  have hh : ContDiff ℝ 1 P := c1_co contDiff_const contDiff_id contDiff_const
  have hp : P (p v) = p := co_trans p
  have hc : ∀ t, ∃ k, HasDerivAt P k t ∧ future (g D) (P t) k := by
    intro t
    refine ⟨co 0 1 0,point_rate_iff.mpr ⟨hasDerivAt_const t (p u),hasDerivAt_id' _,hasDerivAt_const t (trans p)⟩,?_⟩
    simp [future,pair_formula,co,trans_co]
  have hr := reach_of_curve hv hh hc
  rwa [hp,he] at hr

def arc (y : ℝ → FieldVec n) (c m : ℝ) (t : ℝ) : Point n :=
  co t (y t ⬝ᵥ deriv y t / 2 + c + m * t) (y t)

def arcSpeed (D : ℝ → Mat n) (y : ℝ → FieldVec n) (m t : ℝ) : Point n :=
  co 1 ((deriv y t ⬝ᵥ deriv y t - y t ⬝ᵥ (D t *ᵥ y t))/2 + m) (deriv y t)

theorem arc_C1 (hy : GlobalField D y) (c m : ℝ) : ContDiff ℝ 1 (arc y c m) :=
  c1_co contDiff_id (((c1_dot hy.C1 hy.velocity_C1).div_const 2).add contDiff_const |>.add
    (contDiff_const.mul contDiff_id)) hy.C1

theorem arc_rate (hy : GlobalField D y) (c m t : ℝ) :
    HasDerivAt (arc y c m) (arcSpeed D y m t) t := by
  have h := (hy.1.differentiable (by norm_num) t).hasDerivAt
  refine point_rate_iff.mpr ⟨hasDerivAt_id' t,?_,h⟩
  apply ((((dot_deriv h (hy.2 t)).div_const 2).add_const c).fun_add
    ((hasDerivAt_id' t).const_mul m)).congr_deriv
  simp [arcSpeed,co,dotProduct_neg,sub_eq_add_neg]

theorem arc_norm (D : ℝ → Mat n) (y : ℝ → FieldVec n) (c m t : ℝ) :
    pair (g D) (arc y c m t) (arcSpeed D y m t) (arcSpeed D y m t) = -2*m := by
  simp only [pair_formula,profile,arc,arcSpeed,co,trans_co]
  ring

theorem reach_arc (hy : GlobalField D y) (c : ℝ) (hm : 0 ≤ m) (hab : a ≤ b) :
    Reach (g D) (arc y c m a) (arc y c m b) := by
  apply reach_of_curve hab (arc_C1 hy c m)
  intro t
  refine ⟨_,arc_rate hy c m t,?_,?_,?_⟩
  · exact zero_le_one
  · rw [arc_norm]
    linarith
  · simp [arcSpeed,co]

def offset (y : ℝ → FieldVec n) (p : Point n) :=
  p v - trans p ⬝ᵥ deriv y (p u) / 2

theorem arc_endpoint (hy : y (p u) = trans p) (he : c + m * p u = offset y p) :
    arc y c m (p u) = p := by
  rw [arc,hy,add_assoc,he,offset]
  convert co_trans p using 2
  ring

theorem reach_between (hy : GlobalField D y) (hu : p u < q u)
    (hp : y (p u) = trans p) (hq : y (q u) = trans q) (hl : offset y p ≤ offset y q) :
    Reach (g D) p q := by
  let m := (offset y q - offset y p)/(q u - p u)
  let c := offset y p - m * p u
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have h₀ : c + m * p u = offset y p := sub_add_cancel _ _
  have h₁ : c + m * q u = offset y q := by
    have hh : m * (q u - p u) = offset y q - offset y p :=
      div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    unfold c
    linarith
  have hr := reach_arc hy c hm hu.le
  rwa [arc_endpoint hp h₀,arc_endpoint hq h₁] at hr

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {y : ℝ → FieldVec n}
  {p q : Point n}

theorem barrier_on_arc (B : ℝ → Mat n) (hy : y (p u) = trans p) :
    barrier B y p = 2 * offset y p := by
  simp only [barrier,height,offset,Parallel.residual,hy,dotProduct_sub]
  ring

theorem control_equal_u (hd : Continuous D) (B : ℝ → Mat n) (hu : p u = q u)
    (hh : height B p ≤ height B q)
    (h : ∀ y, GlobalField D y → barrier B y p ≤ barrier B y q) :
    trans p = trans q ∧ p v ≤ q v := by
  have hx : trans p = trans q := by
    by_contra hn
    let x := trans q - trans p
    have hn' : 0 < x ⬝ᵥ x := lt_of_le_of_ne (self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr (Ne.symm hn))))
    let c := (height B q - height B p + 1)/(2 * (x ⬝ᵥ x))
    obtain ⟨z,hz,h₀,h₁⟩ := field_initial hd (q u) 0 (c • x)
    have he := h z hz
    simp only [barrier,Parallel.residual,hu,h₀,h₁,Matrix.mulVec_zero,sub_zero,
      zero_dotProduct,dotProduct_smul,smul_eq_mul] at he
    have hc : c * (2 * (x ⬝ᵥ x)) = height B q - height B p + 1 :=
      div_mul_cancel₀ _ (by positivity)
    have hw : x ⬝ᵥ x = trans q ⬝ᵥ x - trans p ⬝ᵥ x := sub_dotProduct _ _ _
    rw [hw] at hc
    linarith
  refine ⟨hx,?_⟩
  simp only [height,hu,hx] at hh
  linarith

theorem reach_iff (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    Reach (g D) p q ↔ p u ≤ q u ∧ height B p ≤ height B q ∧
      ∀ y, GlobalField D y → barrier B y p ≤ barrier B y q := by
  refine ⟨fun h => ⟨h.u_le,h.height_le hd hb,fun _ hy => h.barrier_le hd hb hy⟩,?_⟩
  rintro ⟨hu,hh,h⟩
  rcases hu.eq_or_lt with he|hl
  · obtain ⟨hx,hv⟩ := control_equal_u hd B he hh h
    exact reach_vertical D he hx hv
  obtain ⟨y,hy,hp,hq⟩ := field_endpoints hd hl (ha _ _) (trans p) (trans q)
  have he := h y hy
  rw [barrier_on_arc B hp,barrier_on_arc B hq] at he
  exact reach_between hy hl hp hq (by linarith)

theorem reach_equal_u (hd : Continuous D) (hb : WholeBeam B D)
    (hu : p u = q u) :
    Reach (g D) p q ↔ trans p = trans q ∧ p v ≤ q v :=
  ⟨fun h => control_equal_u hd B hu (h.height_le hd hb) (fun _ hy => h.barrier_le hd hb hy),
    fun h => reach_vertical D hu h.1 h.2⟩

theorem reach_unequal_u (hd : Continuous D) (hb : WholeBeam B D) (hy : GlobalField D y)
    (hu : p u < q u) (hp : y (p u) = trans p) (hq : y (q u) = trans q) :
    Reach (g D) p q ↔ offset y p ≤ offset y q := by
  refine ⟨fun h => ?_,reach_between hy hu hp hq⟩
  have he := h.barrier_le hd hb hy
  rw [barrier_on_arc B hp,barrier_on_arc B hq] at he
  linarith

theorem reach_order (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    CausalOrder (g D) := by
  refine ⟨fun _ => reach_vertical D rfl rfl le_rfl,?_,?_⟩
  · intro p z q hp hq
    rw [reach_iff hd hb ha] at hp hq ⊢
    exact ⟨hp.1.trans hq.1,hp.2.1.trans hq.2.1,
      fun y hy => (hp.2.2 y hy).trans (hq.2.2 y hy)⟩
  · intro p q hp hq
    have hu := le_antisymm hp.u_le hq.u_le
    obtain ⟨hx,hv⟩ := (reach_equal_u hd hb hu).mp hp
    have he := le_antisymm hv ((reach_equal_u hd hb hu.symm).mp hq).2
    exact (co_trans p).symm.trans (by rw [hu,hx,he,co_trans])

theorem reach_closed (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) :
    IsClosed {z : Point n × Point n | Reach (g D) z.1 z.2} := by
  let S := {y : ℝ → FieldVec n // GlobalField D y}
  have he : {z : Point n × Point n | Reach (g D) z.1 z.2} =
      {z | z.1 u ≤ z.2 u} ∩ {z | height B z.1 ≤ height B z.2} ∩
        ⋂ y : S, {z | barrier B y.1 z.1 ≤ barrier B y.1 z.2} := by
    ext z
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,reach_iff hd hb ha]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun y => h.2.2 y.1 y.2⟩,
      fun h => ⟨h.1.1,h.1.2,fun y hy => h.2 ⟨y,hy⟩⟩⟩
  rw [he]
  have hc := (height_C1 hd hb).continuous
  refine IsClosed.inter (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_le (hc.comp continuous_fst) (hc.comp continuous_snd))) (isClosed_iInter ?_)
  intro y
  have hh := (barrier_C1 hd hb y.2).continuous
  exact isClosed_le (hh.comp continuous_fst) (hh.comp continuous_snd)

theorem diamond_closed (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (p q : Point n) : IsClosed (diamond (g D) p q) :=
  ((reach_closed hd hb ha).preimage (continuous_const.prodMk continuous_id)).inter
    ((reach_closed hd hb ha).preimage (continuous_id.prodMk continuous_const))

end Gravity.Plane
end
