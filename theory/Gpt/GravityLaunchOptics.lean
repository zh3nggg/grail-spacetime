import Gpt.GravityLaunchAxes

/-!
A normalized short Jacobi bridge in the optical screen.
The prefix h makes the terminal velocity approach minus the identity
while the unscaled response diverges at the launching phase.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f g F : ℝ → ℝ}

/-- Tidal profile. The trace is 2q, the plus component is c,
and the cross component is c times the given smooth function. -/
def wave (q c : ℝ) (f : ℝ → ℝ) (t : ℝ) : Mat 2 :=
  q • (1 : Mat 2) + c • (plusWave + f t • crossWave)

theorem wave_symm (q c : ℝ) (f : ℝ → ℝ) (t : ℝ) : (wave q c f t).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wave,plusWave,crossWave]

theorem wave_smooth (q c : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (wave q c f) :=
  by unfold wave; fun_prop

theorem wave_trace (q c : ℝ) (f : ℝ → ℝ) (t : ℝ) : (wave q c f t).trace = 2*q := by
  simp [wave,plusWave,crossWave,Matrix.trace_fin_two]
  ring

theorem wave_det (q c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (wave q c f t).det = q^2-c^2*(1+(f t)^2) := by
  simp [wave,plusWave,crossWave,Matrix.det_fin_two]
  ring

def gate : StationPoint := ![1,1]

theorem gate_iff (hs : Signal D 0 h M) : contrast D 0 h gate ↔ 0 < M 0 1 := by
  rw [contrast_iff hs]
  have hi : M 1 0 = M 0 1 := hs.1.apply 0 1
  simp [gate,axial,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hi]
  constructor <;> intro hh <;> linarith

abbrev State := ℝ × Mat 2 × Mat 2

def origin : State := (0,0,-1)

def atTime (X Y : Tide) (t : ℝ) : State := (t,X t,Y t)

abbrev Approach : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 (0:ℝ))

theorem shrink {P : ℝ → ℝ → Prop} (hp : ∀ᶠ u in Approach, P u.1 u.2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 h, P h t := by
  obtain ⟨A,hA,B,hB,he⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨x,y,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  filter_upwards [hA,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₁.2)] with h hh hy t ht
  exact he (show (h,t) ∈ A ×ˢ B from
    ⟨hh,h₂ ⟨h₁.1.trans_le ht.1,ht.2.trans_lt hy⟩⟩)

structure Family (D G : Tide) (X Y : ℝ → Tide) : Prop where
  start : ∀ h, X h 0 = h • (1 : Mat 2) ∧ Y h 0 = -(h • G h)
  edge : ∀ᶠ h in 𝓝[>] (0:ℝ), X h h = 0 ∧
    ∀ t ∈ Icc 0 h, HasDerivAt (X h) (Y h t) t ∧ HasDerivAt (Y h) (-(D t * X h t)) t
  small : Tendsto (fun u : ℝ × ℝ => atTime (X u.1) (Y u.1) u.2) Approach (𝓝 origin)

theorem family (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hg : SignalCurve D 0 G) :
    ∃ X Y, Family D G X Y := by
  obtain ⟨l,r,E,ht,he,hu,ha,hi⟩ := patch_model hd hs 0
  obtain ⟨J,V,C,W,h⟩ := vertex_pair he 0
  let X (s t : ℝ) := s • C t - J t * (s • G s)
  let Y (s t : ℝ) := s • W t - V t * (s • G s)
  refine ⟨X,Y,fun s => ?_,?_,?_⟩
  · simp [X,Y,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  · filter_upwards [mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,ht.2,Subset.rfl⟩,hg.2.2]
      with s hs' hf
    obtain ⟨h₁,h₂⟩ := h.source he hu ha hs'.1
    have heq := hi.mono (Icc_subset_Ioo ht.1 hs'.2)
    have hv : G s = sourceMatrix J C s := by
      apply symmetric_ext hf.1 h₁
      intro z
      have hh := hf.2.1 z
      rw [flight_replace heq,h₂] at hh
      linarith
    constructor
    · unfold X
      rw [hv,sourceMatrix,mul_smul_comm,mul_nonsing_inv_cancel_left _ _ (h.regular ha hs'.1),sub_self]
    intro t ht'
    refine ⟨((h.2.2.2.1 t).1.const_smul s).sub ((h.1 t).1.mul_const (s • G s)),?_⟩
    apply (((h.2.2.2.1 t).2.const_smul s).sub ((h.1 t).2.mul_const (s • G s))).congr_deriv
    simp only [X,heq ht',smul_neg,neg_mul,mul_sub,mul_smul_comm,mul_assoc]
    abel
  have hh : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun s => s • G s) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hz := (tendsto_const_nhds (x := (1 : Mat 2)) (f := 𝓝[>] (0:ℝ))).add
      (hh.smul (hh.smul hg.2.1))
    simp only [zero_smul,add_zero] at hz
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hgt
    change 0 < s at hgt
    conv_rhs => rw [regular_decomposition G hgt]
    simp only [sub_zero,smul_add,smul_inv_smul₀ hgt.ne']
  have ht' : Tendsto Prod.snd Approach (𝓝 (0:ℝ)) := tendsto_snd
  have hf : Tendsto Prod.fst Approach (𝓝 (0:ℝ)) := hh.comp tendsto_fst
  have hc := (hf.smul ((h.2.2.2.1 0).1.continuousAt.tendsto.comp ht')).sub
    (((h.1 0).1.continuousAt.tendsto.comp ht').mul (hl.comp tendsto_fst))
  have hw := (hf.smul ((h.2.2.2.1 0).2.continuousAt.tendsto.comp ht')).sub
    (((h.1 0).2.continuousAt.tendsto.comp ht').mul (hl.comp tendsto_fst))
  simp only [zero_smul,h.2.1,h.2.2.1,zero_mul,one_mul,sub_zero,zero_sub] at hc hw
  exact ht'.prodMk_nhds (hc.prodMk_nhds hw)

end Gravity.Plane.Grid.Amplitude
end

/-!
Determinant derivatives for a 2-dimensional optical screen.
The fourth and sixth derivatives separate the trace and the square
of the amplitude at a short terminal bridge.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f g F : ℝ → ℝ}

def tensor (u : State) := u.2.2 * u.2.1.adjugate

def w₀ (u : State) := u.2.1.det
def w₁ (u : State) := (tensor u).trace
def w₂ (q : ℝ) (u : State) := 2*u.2.2.det - 2*q*w₀ u
def plus (u : State) := tensor u 0 0 - tensor u 1 1
def cross (u : State) := tensor u 0 1 + tensor u 1 0
def w₃ (q c : ℝ) (f : ℝ → ℝ) (u : State) :=
  -4*q*w₁ u + 2*c*(plus u + f u.1 * cross u)
def w₄ (q c : ℝ) (f : ℝ → ℝ) (u : State) :=
  -4*q*w₂ q u + 2*c*(deriv f u.1*cross u - 2*c*(1+f u.1^2)*w₀ u)
def w₅ (q c : ℝ) (f : ℝ → ℝ) (u : State) :=
  -4*q*w₃ q c f u + 2*c*(deriv (deriv f) u.1*cross u - 6*c*f u.1*deriv f u.1*w₀ u -
    2*c*(1+f u.1^2)*w₁ u)
def w₆ (q c : ℝ) (f : ℝ → ℝ) (u : State) :=
  -4*q*w₄ q c f u + 2*c*(deriv (deriv (deriv f)) u.1*cross u -
    (8*c*f u.1*deriv (deriv f) u.1 + 6*c*(deriv f u.1)^2)*w₀ u -
    10*c*f u.1*deriv f u.1*w₁ u - 2*c*(1+f u.1^2)*w₂ q u)

structure At (q c : ℝ) (f : ℝ → ℝ) (X Y : Tide) (t : ℝ) : Prop where
  vel : HasDerivAt X (Y t) t
  acc : HasDerivAt Y (-(wave q c f t * X t)) t

def Rate (X Y : Tide) (t : ℝ) (a b : State → ℝ) :=
  HasDerivAt (fun s => a (atTime X Y s)) (b (atTime X Y t)) t

theorem At.d₀ (e : At q c f X Y t) : Rate X Y t w₀ w₁ := by
  have he := entry_deriv e.vel
  simp only [Rate,w₀,w₁,tensor,atTime,Matrix.det_fin_two]
  apply (((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))).congr_deriv
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Matrix.trace_fin_two,Fin.sum_univ_two]
  ring

theorem At.dtensor (e : At q c f X Y t) :
    HasDerivAt (fun s => tensor (atTime X Y s))
      ((Y t).det • (1 : Mat 2) - (X t).det • wave q c f t) t := by
  have ha : HasDerivAt (fun s => (X s).adjugate) (Y t).adjugate t :=
    adjLinear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t e.vel
  apply (e.acc.fun_mul ha).congr_deriv
  simp only [neg_mul,mul_assoc,Matrix.mul_adjugate,mul_smul_comm,mul_one]
  abel

theorem At.d₁ (e : At q c f X Y t) : Rate X Y t w₁ (w₂ q) := by
  have he := entry_deriv e.dtensor
  simp only [Rate,w₁,Matrix.trace_fin_two]
  apply ((he 0 0).add (he 1 1)).congr_deriv
  simp [w₂,w₀,atTime,wave,plusWave,crossWave]
  ring

theorem At.dplus (e : At q c f X Y t) :
    Rate X Y t plus (fun u => -2*c*w₀ u) := by
  have he := entry_deriv e.dtensor
  apply ((he 0 0).sub (he 1 1)).congr_deriv
  simp [w₀,atTime,wave,plusWave,crossWave]
  ring

theorem At.dcross (e : At q c f X Y t) :
    Rate X Y t cross (fun u => -2*c*f u.1*w₀ u) := by
  have he := entry_deriv e.dtensor
  apply ((he 0 1).add (he 1 0)).congr_deriv
  simp [w₀,atTime,wave,plusWave,crossWave]
  ring

theorem At.dentry (e : At q c f X Y t) :
    Rate X Y t (fun u => tensor u 0 1) (fun u => -c*f u.1*w₀ u) := by
  apply (entry_deriv e.dtensor 0 1).congr_deriv
  simp [w₀,atTime,wave,plusWave,crossWave]
  ring

theorem At.d₂ (e : At q c f X Y t) : Rate X Y t (w₂ q) (w₃ q c f) := by
  have he := entry_deriv e.acc
  have hy := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  simp only [Rate,w₂,atTime,Matrix.det_fin_two]
  apply ((hy.const_mul 2).sub (HasDerivAt.const_mul (2*q) e.d₀)).congr_deriv
  simp [w₃,w₁,tensor,atTime,plus,cross,wave,plusWave,crossWave,Matrix.mul_apply,
    Matrix.adjugate_fin_two,Matrix.trace_fin_two,Fin.sum_univ_two]
  ring

theorem smooth_d (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (hf.of_le (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).deriv'

theorem smooth_rate (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt

theorem Rate.hd {a b : State → ℝ} (e : Rate X Y t a b) :
    HasDerivAt (fun s => a (atTime X Y s)) (b (atTime X Y t)) t := e

theorem At.d₃ (e : At q c f X Y t) (hf : ContDiff ℝ ∞ f) :
    Rate X Y t (w₃ q c f) (w₄ q c f) := by
  apply ((e.d₁.hd.const_mul (-4*q)).add
    ((e.dplus.hd.add ((smooth_rate hf t).mul e.dcross.hd)).const_mul (2*c))).congr_deriv
  simp only [w₄,atTime]
  ring

theorem At.d₄ (e : At q c f X Y t) (hf : ContDiff ℝ ∞ f) :
    Rate X Y t (w₄ q c f) (w₅ q c f) := by
  have hf' := smooth_rate hf t
  apply ((e.d₂.hd.const_mul (-4*q)).add
    ((((smooth_rate (smooth_d hf) t).mul e.dcross.hd).sub
      ((((hf'.pow 2).const_add 1).const_mul (2*c)).mul e.d₀.hd)).const_mul (2*c))).congr_deriv
  simp only [w₅,atTime,Nat.reduceSub,Pi.pow_apply]
  ring

theorem At.d₅ (e : At q c f X Y t) (hf : ContDiff ℝ ∞ f) :
    Rate X Y t (w₅ q c f) (w₆ q c f) := by
  have hf' := smooth_rate hf t
  have hf'' := smooth_rate (smooth_d hf) t
  apply (((e.d₃ hf).hd.const_mul (-4*q)).add
    (((((smooth_rate (smooth_d (smooth_d hf)) t).mul e.dcross.hd).sub
      (((hf'.const_mul (6*c)).mul hf'').mul e.d₀.hd)).sub
      ((((hf'.pow 2).const_add 1).const_mul (2*c)).mul e.d₁.hd)).const_mul (2*c))).congr_deriv
  simp only [w₆,atTime,Nat.reduceSub,Pi.pow_apply,Pi.mul_apply]
  ring

end Gravity.Plane.Grid.Amplitude
end

/-!
Only the joint limits are needed at second, fourth and sixth order.
The perturbed states can depend on both the window length and time.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f g F : ℝ → ℝ}

theorem terminal {u : State} (hu : u.2.1 = 0) (q c : ℝ) (f : ℝ → ℝ) :
    w₀ u = 0 ∧ w₁ u = 0 ∧ w₃ q c f u = 0 ∧ w₄ q c f u = -4*q*w₂ q u ∧
    w₅ q c f u = 0 ∧ tensor u = 0 := by
  have hz : (0 : Mat 2).adjugate = 0 := adjLinear.map_zero
  simp [w₅,w₄,w₃,w₁,w₀,plus,cross,tensor,hu,hz]

theorem central (q c : ℝ) (f : ℝ → ℝ) :
    w₂ q origin = 2 ∧ w₃ q c f origin = 0 ∧ w₄ q c f origin = -8*q ∧
    w₆ q c f origin = 32*q^2-8*c^2*(1+f 0^2) := by
  obtain ⟨hb,ha,h₃,h₄,_,he⟩ := terminal (u := origin) rfl q c f
  have hz : w₂ q origin = 2 := by
    rw [w₂,hb]
    change 2*(-(1:Mat 2)).det - _ = _
    norm_num [Matrix.det_fin_two]
  refine ⟨hz,h₃,by rw [h₄,hz]; ring,?_⟩
  rw [w₆,h₄,hz,cross,he,ha,hb]
  simp only [Matrix.zero_apply,origin]
  ring

theorem continuous_tensor : Continuous tensor := by
  have hc : Continuous (fun u : State => u.2.1.adjugate) :=
    adjLinear.toContinuousLinearMap.continuous.comp continuous_snd.fst
  exact continuous_snd.snd.mul hc

theorem continuous_jet (q c : ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (w₂ q) ∧ Continuous (w₃ q c f) ∧
    Continuous (w₄ q c f) ∧ Continuous (w₆ q c f) := by
  have h₀ : Continuous w₀ := continuous_snd.fst.matrix_det
  have h₁ : Continuous w₁ := continuous_tensor.matrix_trace
  have hc (i j : Fin 2) : Continuous (fun u => tensor u i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_tensor)
  have he := (show Continuous (fun u : State => u.2.2.det) from continuous_snd.snd.matrix_det)
  have hx : Continuous plus := (hc 0 0).sub (hc 1 1)
  have hy : Continuous cross := (hc 0 1).add (hc 1 0)
  have hf₀ := hf.continuous
  have hf₁ := (smooth_d hf).continuous
  have hf₂ := (smooth_d (smooth_d hf)).continuous
  have hf₃ := (smooth_d (smooth_d (smooth_d hf))).continuous
  have h₂ : Continuous (w₂ q) := by unfold w₂; fun_prop
  have h₄ : Continuous (w₄ q c f) := by unfold w₄; fun_prop
  exact ⟨h₂,by unfold w₃; fun_prop,h₄,by unfold w₆; fun_prop⟩

variable {U V R S : ℝ → Tide}

/-- The endpoint is allowed to move with the interval length. -/
theorem Family.diagonal (e : Family D G U V) :
    Tendsto (fun u : ℝ × ℝ => atTime (U u.1) (V u.1) u.1) Approach (𝓝 origin) := by
  have hh : Tendsto Prod.fst Approach (𝓝[>] (0:ℝ)) := tendsto_fst
  exact e.small.comp (hh.prodMk (hh.mono_right nhdsWithin_le_nhds))

theorem Family.bounded (e : Family (wave q c f) G U V) (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 1 < w₂ q (atTime (U h) (V h) h) ∧
      ∀ t ∈ Icc 0 h, w₃ q c f (atTime (U h) (V h) t) < 1 := by
  obtain ⟨h₂,h₃,_⟩ := continuous_jet q c hf
  obtain ⟨h₀,h₁,_⟩ := central q c f
  have hA := (h₂.continuousAt.tendsto.comp e.diagonal).eventually
    (lt_mem_nhds (show 1 < w₂ q origin by rw [h₀]; norm_num))
  have hB := (h₃.continuousAt.tendsto.comp e.small).eventually
    (gt_mem_nhds (show w₃ q c f origin < 1 by rw [h₁]; norm_num))
  have he : ∀ᶠ u in Approach, 1 < w₂ q (atTime (U u.1) (V u.1) u.1) ∧
      w₃ q c f (atTime (U u.1) (V u.1) u.2) < 1 := hA.and hB
  filter_upwards [shrink (P := fun h t => 1 < w₂ q (atTime (U h) (V h) h) ∧
      w₃ q c f (atTime (U h) (V h) t) < 1) he,self_mem_nhdsWithin] with h hh hgt
  exact ⟨(hh h ⟨le_of_lt hgt,le_rfl⟩).1,fun t ht => (hh t ht).2⟩

theorem Family.gap (e : Family (wave q c f) G U V) (e' : Family (wave r d f) H R S)
    (hf : ContDiff ℝ ∞ f) {i j : State → ℝ} (hi : Continuous i) (hj : Continuous j)
    (hij : j origin < i origin) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Icc 0 h,
      w₂ q (atTime (U h) (V h) h) * j (atTime (R h) (S h) t) -
      w₂ r (atTime (R h) (S h) h) * i (atTime (U h) (V h) t) < 0 := by
  have ha := ((continuous_jet q c hf).1.continuousAt.tendsto.comp e.diagonal).mul
    (hj.continuousAt.tendsto.comp e'.small)
  have hb := ((continuous_jet r d hf).1.continuousAt.tendsto.comp e'.diagonal).mul
    (hi.continuousAt.tendsto.comp e.small)
  have hz : w₂ q origin * j origin - w₂ r origin * i origin < 0 := by
    rw [(central q c f).1,(central r d f).1]
    linarith
  apply shrink
  exact (ha.sub hb).eventually (gt_mem_nhds hz)

theorem final_strict {a b : ℝ → ℝ} (_hh : 0 < h)
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt a (b t) t) (ha : a h = 0)
    (hb : ∀ t ∈ Ioo 0 h, b t < 0) : ∀ t ∈ Ico 0 h, 0 < a t := by
  intro t ht
  have hu : Icc t h ⊆ Icc 0 h := Icc_subset_Icc_left ht.1
  obtain ⟨m,hm,he⟩ := exists_hasDerivAt_eq_slope a b ht.2
    (fun s hs => (hd s (hu hs)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (hu (Ioo_subset_Icc_self hs)))
  rw [ha,eq_div_iff (sub_pos.mpr ht.2).ne'] at he
  linarith [mul_neg_of_neg_of_pos (hb m ⟨ht.1.trans_lt hm.1,hm.2⟩) (sub_pos.mpr ht.2)]

theorem final_three {a b c d : ℝ → ℝ} (hh : 0 < h)
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt a (b t) t)
    (he : ∀ t ∈ Icc 0 h, HasDerivAt b (c t) t)
    (hf : ∀ t ∈ Icc 0 h, HasDerivAt c (d t) t)
    (ha : a h = 0) (hb : b h = 0) (hc : c h = 0)
    (hn : ∀ t ∈ Ioo 0 h, d t < 0) : ∀ t ∈ Ico 0 h, 0 < a t := by
  have h₁ := final_strict hh hf hc hn
  have h₂ := final_strict (a := fun s => -b s) (b := fun s => -c s) hh
    (fun t ht => (he t ht).neg) (by simp [hb])
    (fun t ht => neg_neg_of_pos (h₁ t (Ioo_subset_Ico_self ht)))
  exact final_strict hh hd ha (fun t ht => neg_pos.mp (h₂ t (Ioo_subset_Ico_self ht)))

end Gravity.Plane.Grid.Amplitude
end

/-!
Strict pointwise comparison of the normalized third area derivatives.
Only a third-order backward comparison is needed when the trace agrees.
-/
noncomputable section
namespace Gravity.Plane.Grid.Amplitude
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c d t h q r : ℝ} {M N : Mat 2} {D E G H X Y J V C W : Tide}
  {f g F : ℝ → ℝ}

variable {U V R S : ℝ → Tide}

/-- Strict lexicographic order, matter first and Weyl amplitude second. -/
def Before (q c r d : ℝ) : Prop := q < r ∨ q = r ∧ c < d

theorem Family.compare (e : Family (wave q c f) G U V)
    (e' : Family (wave r d f) H R S) (hf : ContDiff ℝ ∞ f)
    (hc : 0 ≤ c) (h0 : Before q c r d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Ico 0 h,
      0 < w₂ q (atTime (U h) (V h) h) * w₃ r d f (atTime (R h) (S h) t) -
          w₂ r (atTime (R h) (S h) h) * w₃ q c f (atTime (U h) (V h) t) := by
  obtain ⟨_,_,hi,hi'⟩ := continuous_jet q c hf
  obtain ⟨_,_,hj,hj'⟩ := continuous_jet r d hf
  obtain ⟨_,_,hi₀,hi₁⟩ := central q c f
  obtain ⟨_,_,hj₀,hj₁⟩ := central r d f
  rcases h0 with ho|⟨rfl,ho⟩
  · have hg := e.gap e' hf hi hj (by rw [hj₀,hi₀]; linarith)
    filter_upwards [e.edge,e'.edge,hg,self_mem_nhdsWithin] with h ha hb hn hh
    have hu (t) (ht : t ∈ Icc 0 h) : At q c f (U h) (V h) t :=
      ⟨(ha.2 t ht).1,(ha.2 t ht).2⟩
    have hs (t) (ht : t ∈ Icc 0 h) : At r d f (R h) (S h) t :=
      ⟨(hb.2 t ht).1,(hb.2 t ht).2⟩
    let x := atTime (U h) (V h)
    let y := atTime (R h) (S h)
    let l := w₂ q (x h)
    let m := w₂ r (y h)
    change ∀ t ∈ Ico 0 h, 0 < l*w₃ r d f (y t) - m*w₃ q c f (x t)
    apply final_strict (b := fun t => l*w₄ r d f (y t) - m*w₄ q c f (x t)) (show 0<h from hh)
    · exact fun t ht => (((hs t ht).d₃ hf).hd.const_mul l).sub
        (((hu t ht).d₃ hf).hd.const_mul m)
    · rw [(terminal (u := x h) ha.1 q c f).2.2.1,(terminal (u := y h) hb.1 r d f).2.2.1]
      ring
    exact fun t ht => hn t (Ioo_subset_Icc_self ht)
  have hg := e.gap e' hf hi' hj' (by
    rw [hj₁,hi₁]
    nlinarith [mul_pos (sub_pos.mpr (pow_lt_pow_left₀ ho hc (by decide : (2:ℕ) ≠ 0)))
      (show 0 < 1+f 0^2 by positivity)])
  filter_upwards [e.edge,e'.edge,hg,self_mem_nhdsWithin] with h ha hb hn hh
  have hu (t) (ht : t ∈ Icc 0 h) : At q c f (U h) (V h) t :=
    ⟨(ha.2 t ht).1,(ha.2 t ht).2⟩
  have hs (t) (ht : t ∈ Icc 0 h) : At q d f (R h) (S h) t :=
    ⟨(hb.2 t ht).1,(hb.2 t ht).2⟩
  let x := atTime (U h) (V h)
  let y := atTime (R h) (S h)
  let l := w₂ q (x h)
  let m := w₂ q (y h)
  change ∀ t ∈ Ico 0 h, 0 < l*w₃ q d f (y t) - m*w₃ q c f (x t)
  obtain ⟨_,_,h₃,h₄,h₅,_⟩ := terminal (u := x h) ha.1 q c f
  obtain ⟨_,_,h₃',h₄',h₅',_⟩ := terminal (u := y h) hb.1 q d f
  apply final_three (b := fun t => l*w₄ q d f (y t) - m*w₄ q c f (x t))
    (c := fun t => l*w₅ q d f (y t) - m*w₅ q c f (x t))
    (d := fun t => l*w₆ q d f (y t) - m*w₆ q c f (x t)) (show 0<h from hh)
  · exact fun t ht => (((hs t ht).d₃ hf).hd.const_mul l).sub (((hu t ht).d₃ hf).hd.const_mul m)
  · exact fun t ht => (((hs t ht).d₄ hf).hd.const_mul l).sub (((hu t ht).d₄ hf).hd.const_mul m)
  · exact fun t ht => (((hs t ht).d₅ hf).hd.const_mul l).sub (((hu t ht).d₅ hf).hd.const_mul m)
  · rw [h₃,h₃']; ring
  · dsimp only [l,m]
    rw [h₄,h₄']; ring
  · rw [h₅,h₅']; ring
  exact fun t ht => hn t (Ioo_subset_Icc_self ht)

theorem Family.positive (e : Family (wave q c f) G U V) (hf : ContDiff ℝ ∞ f)
    (hq : 0 ≤ q) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t ∈ Ico 0 h, 0 < w₃ q c f (atTime (U h) (V h) t) := by
  obtain ⟨H,hh⟩ := signal_curve (wave_smooth 0 0 hf).continuous (wave_symm 0 0 f) 0
  obtain ⟨R,S,he⟩ := family (wave_smooth 0 0 hf).continuous (wave_symm 0 0 f) hh
  have ho : Before 0 0 q c := hq.lt_or_eq.imp_right (fun hs => ⟨hs,hc⟩)
  filter_upwards [he.compare e hf le_rfl ho,he.bounded hf] with h hu hv t ht
  have hx := hu t ht
  simp only [show w₃ 0 0 f (atTime (R h) (S h) t) = 0 by simp [w₃],mul_zero,sub_zero] at hx
  exact pos_of_mul_pos_right hx (le_of_lt (by linarith [hv.1] : 0 < w₂ 0 (atTime (R h) (S h) h)))

end Gravity.Plane.Grid.Amplitude
end
