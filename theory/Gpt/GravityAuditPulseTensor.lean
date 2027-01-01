import Gpt.GravityAuditPulseScreen

/-!
The four-dimensional Einstein-type Hessian correction to spatial
stress. Both summands are separately conserved. Their traces cancel.
The correction is a complete line derivative in every null direction.
-/
noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution


def correction (Q : Event → ℝ) (u w : Event) (p : Event) :=
  d u (d w Q) p - η u w * wave Q p

def component (F : Event → ℝ) (u w : Event) (p : Event) :=
  stress (wave F) u.2 w.2 p - (2/3) * correction (lap F) u w p

variable {F Q : Event → ℝ} {a b v : Space} {R m : ℝ}

theorem correction_smooth (h : ContDiff ℝ ∞ Q) (u w : Event) :
    ContDiff ℝ ∞ (correction Q u w) :=
  (d_smooth (d_smooth h w) u).sub (contDiff_const.mul (wave_smooth h))

theorem component_smooth (h : ContDiff ℝ ∞ F) (u w : Event) :
    ContDiff ℝ ∞ (component F u w) :=
  (stress_smooth (wave_smooth h) _ _).sub (contDiff_const.mul (correction_smooth (lap_smooth h) _ _))

theorem component_symm (h : ContDiff ℝ ∞ F) (u w : Event) :
    component F u w = component F w u := by
  funext p
  have he : η u w = η w u := by rw [η,η,real_inner_comm,mul_comm]
  rw [component,component,stress_symm (wave_smooth h),correction,correction,d_comm (lap_smooth h),he]

theorem component_add (F : Event → ℝ) (u w x p : Event) :
    component F (u+w) x p = component F u x p + component F w x p := by
  have he : η (u+w) x = η u x + η w x := by
    simp only [η,Prod.snd_add,Prod.fst_add,inner_add_left]
    ring
  have hd : d (u+w) (d x (lap F)) p = d u (d x (lap F)) p + d w (d x (lap F)) p :=
    map_add _ u w
  simp only [component,Prod.snd_add,stress_add,correction,he,hd]
  ring

theorem component_smul (F : Event → ℝ) (r : ℝ) (u w p : Event) :
    component F (r • u) w p = r * component F u w p := by
  have he : η (r • u) w = r * η u w := by
    change ⟪r • u.2,w.2⟫ - r*u.1*w.1 = _
    rw [real_inner_smul_left,η]
    ring
  have hd : d (r • u) (d w (lap F)) p = r * d u (d w (lap F)) p :=
    map_smul (fderiv ℝ (d w (lap F)) p) r u
  have hs : (r • u).2 = r • u.2 := rfl
  simp only [component,hs,stress_mul,correction,he,hd]
  ring

def lift (h : ContDiff ℝ ∞ F) : Field := fun p =>
  LinearMap.mk₂ ℝ (fun x y : Event => component F x y p)
    (fun x y z => component_add F x y z p)
    (fun r x y => component_smul F r x y p)
    (fun x y z => by
      rw [component_symm h x (y+z),component_add,component_symm h y x,component_symm h z x])
    (fun r x y => by
      rw [component_symm h x (r • y),component_smul,component_symm h y x]; rfl)

theorem split_d (P : Event → ℝ) (w p : Event) :
    d w P p = w.1 * d clock P p + grad w.2 P p := by
  have hw : w.1 • clock + (0,w.2) = w := by simp [clock]
  calc
    _ = fderiv ℝ P p (w.1 • clock + (0,w.2)) := by rw [hw]; rfl
    _ = _ := by rw [map_add,map_smul,smul_eq_mul]; rfl

theorem correction_div (h : ContDiff ℝ ∞ Q) (w p : Event) :
    d clock (correction Q clock w) p =
      ∑ i : Fin 3, d (0,axes i) (correction Q (0,axes i) w) p := by
  have hc : η clock w = -w.1 := by simp [η,clock]
  have hs (i : Fin 3) : η (0,axes i) w = ⟪axes i,w.2⟫ := by simp [η]
  have he (u : Event) : d u (correction Q u w) p =
      d u (d u (d w Q)) p - η u w * d u (wave Q) p :=
    congrFun (d_lin (d_smooth (d_smooth h w) u) (wave_smooth h) (η u w) u) p
  simp only [he,hc,hs,Finset.sum_sub_distrib]
  change _ = lap (d w Q) p - ∑ i : Fin 3, ⟪axes i,w.2⟫ * grad (axes i) (wave Q) p
  rw [contract_grad]
  have hx := split_d (wave Q) w p
  rw [d_wave h w] at hx
  change lap (d w Q) p - d clock (d clock (d w Q)) p = _ at hx
  linarith

theorem conserved (h : ContDiff ℝ ∞ F) (w p : Event) :
    fderiv ℝ (fun q => lift h q (1,0) w) p (1,0) =
      ∑ i : Fin 3, fderiv ℝ (fun q => lift h q (0,axes i) w) p (0,axes i) := by
  have he (u : Event) : d u (component F u w) p =
      d u (stress (wave F) u.2 w.2) p - 2/3 * d u (correction (lap F) u w) p :=
    congrFun (d_lin (stress_smooth (wave_smooth h) u.2 w.2)
      (correction_smooth (lap_smooth h) u w) (2/3) u) p
  have hs : d clock (stress (wave F) clock.2 w.2) p =
      ∑ i : Fin 3, d (0,axes i) (stress (wave F) (0,axes i).2 w.2) p :=
    conservation (wave_smooth h) w p
  change d clock (component F clock w) p = ∑ i : Fin 3, d (0,axes i) (component F (0,axes i) w) p
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hs,correction_div (lap_smooth h)]

theorem stress_trace (P : Event → ℝ) (p : Event) :
    ∑ i : Fin 3, stress P (axes i) (axes i) p = -2 * lap P p := by
  simp only [stress,real_inner_self_eq_norm_sq,axes.norm_eq_one,one_pow,one_mul,Finset.sum_sub_distrib]
  change lap P p - ∑ _ : Fin 3, lap P p = _
  rw [Fin.sum_univ_three]
  ring

theorem correction_trace (Q : Event → ℝ) (p : Event) :
    -correction Q clock clock p + ∑ i : Fin 3, correction Q (0,axes i) (0,axes i) p =
      -3 * wave Q p := by
  have hc : η clock clock = -1 := by simp [η,clock]
  have hs (i : Fin 3) : η (0,axes i) (0,axes i) = 1 := by
    simp [η]
  simp only [correction,hc,hs,one_mul,Finset.sum_sub_distrib]
  change _ + (lap Q p - ∑ _ : Fin 3, wave Q p) = _
  rw [Fin.sum_univ_three]
  unfold wave
  ring

theorem trace (h : ContDiff ℝ ∞ F) (p : Event) :
    -lift h p (1,0) (1,0) + ∑ i : Fin 3, lift h p (0,axes i) (0,axes i) = 0 := by
  have hz : stress (wave F) clock.2 clock.2 p = 0 := by
    simp only [clock,stress,spatial,grad,show ((0,0):Event) = 0 from rfl,map_zero,inner_zero_left,zero_mul,sub_zero]
  change -component F clock clock p + ∑ i : Fin 3, component F (0,axes i) (0,axes i) p = 0
  simp only [component,hz,Finset.sum_sub_distrib,← Finset.mul_sum,stress_trace,lap_wave h]
  linarith only [correction_trace (lap F) p]


theorem correction_zero (h : ContDiff ℝ ∞ Q) (s : Silent Q v b R) (hv : ‖v‖ = 1) :
    scan (correction Q (1,v) (1,v)) v b = 0 := by
  have he : η (1,v) (1,v) = 0 := by simp [η,hv]
  have hc : correction Q (1,v) (1,v) = d (1,v) (d (1,v) Q) := by
    funext p
    rw [correction,he,zero_mul,sub_zero]
  rw [hc]
  exact scan_along (d_smooth h _) (silent_d s _)

theorem silent_correction (h : ContDiff ℝ ∞ Q) (s : Silent Q v b R) (u w : Event) :
    Silent (correction Q u w) v b R :=
  silent_lin (silent_d (silent_d s w) u) (silent_wave s h) (η u w)

theorem silent_component (h : ContDiff ℝ ∞ F) (s : Silent F v b R) (u w : Event) :
    Silent (component F u w) v b R :=
  silent_lin ((silent_wave s h).stress (wave_smooth h) u.2 w.2)
    (silent_correction (lap_smooth h) (silent_lap s h) u w) (2/3)

theorem Flat.component (h : Flat v m F) (u w : Event) :
    Flat v 0 (Pulse.component F u w) :=
  (((h.box.jet (0,w.2)).jet (0,u.2)).sub h.box.laplacian ⟪u.2,w.2⟫).sub
    (((h.laplacian.jet w).jet u).sub h.laplacian.box (η u w)) (2/3)

theorem lap_add_const (P : Event → ℝ) (c : ℝ) : lap (fun p => P p + c) = lap P := by
  funext p
  apply Finset.sum_congr rfl
  intro i _
  change d (0,axes i) (d (0,axes i) (fun p => P p + c)) p = _
  rw [d_add_const]; rfl

theorem stress_add_const (P : Event → ℝ) (c : ℝ) (x y : Space) :
    stress (fun p => P p + c) x y = stress P x y := by
  funext p
  have he : spatial x y (fun p => P p + c) = spatial x y P :=
    congrArg (d (0,x)) (d_add_const P (0,y) c)
  rw [stress,lap_add_const,he,stress]

theorem correction_add_const (Q : Event → ℝ) (c : ℝ) (u w : Event) :
    correction (fun p => Q p + c) u w = correction Q u w := by
  funext p
  simp only [correction,wave,d_add_const,lap_add_const]

variable (K : Mollifier)

theorem shift_component (u w : Event) :
    component (K.avg (weighted shifted)) u w = component (K.avg (weighted raw)) u w := by
  funext p
  rw [component,shifted_wave,shifted_lap,stress_add_const,correction_add_const,component]

theorem light_support (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    ∃ R, ∀ u w, Silent (component (K.avg (weighted raw)) u w) v b R := by
  obtain ⟨R,_,s⟩ := (stable (stable_null hv hb)).silent K
  refine ⟨R,fun u w => ?_⟩
  rw [← shift_component K]
  exact silent_component (regular K shifted_input) s u w

theorem light_scan (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    scan (component (K.avg (weighted raw)) (1,v) (1,v)) v b =
      -64 * coefficient K v b := by
  obtain ⟨_,_,s⟩ := (stable (stable_null hv hb)).silent K
  have hf := regular K shifted_input
  have hs := ((silent_wave s hf).stress (wave_smooth hf) v v).integrable
    (stress_smooth (wave_smooth hf) _ _).continuous
  have hc := (silent_correction (lap_smooth hf) (silent_lap s hf) (1,v) (1,v)).integrable
    (correction_smooth (lap_smooth hf) _ _).continuous
  rw [← shift_component K]
  simp only [scan,component]
  rw [integral_sub hs (hc.const_mul _),integral_const_mul]
  change scan (stress (wave (K.avg (weighted shifted))) v v) v b -
    2/3 * scan (correction (lap (K.avg (weighted shifted))) (1,v) (1,v)) v b = _
  rw [correction_zero (lap_smooth hf) (silent_lap s hf) hv,mul_zero,sub_zero,stress_scan K hv hb]

def field : Field := lift (regular K raw_input)


/-! Each component and each of its fixed directional derivatives can
still be written as a single kernel against the same weighted pulse. -/

local instance : Measure.IsAddHaarMeasure (volume : Measure Event) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Space))
  infer_instance


def blend (G : Event → ℝ) (p : Event) := ∫ q, G q * weighted raw (p-q)

def Packet (P : Event → ℝ) : Prop :=
  ∃ G : Event → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
    (∀ q, G q ≠ 0 → |q.1| + ‖q.2‖ ≤ 1/2) ∧ P = blend G

theorem packet_avg : Packet (K.avg (weighted raw)) :=
  ⟨K.k,K.smooth,K.compact,K.domain,rfl⟩

theorem Packet.jet (h : Packet F) (u : Event) : Packet (d u F) := by
  obtain ⟨G,hg,s,hq,rfl⟩ := h
  refine ⟨d u G,d_smooth hg u,s.fderiv_apply ℝ u,?_,?_⟩
  · have hs : tsupport G ⊆ {p : Event | |p.1| + ‖p.2‖ ≤ 1/2} :=
      closure_minimal (fun p hp => hq p hp)
        (isClosed_le (continuous_fst.abs.add continuous_snd.norm) continuous_const)
    intro q hv
    exact hs (tsupport_fderiv_apply_subset ℝ u (subset_closure hv))
  funext p
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have E := s.hasFDerivAt_convolution_left L (hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    (local_weight raw_input) p
  have i := (s.fderiv ℝ).convolutionExists_left (L.precompL Event)
    (hg.fderiv_right (m:=∞) (by simp)).continuous (local_weight raw_input) p
  change fderiv ℝ (G ⋆[L, volume] weighted raw) p u = _
  rw [E.fderiv,convolution_def,ContinuousLinearMap.integral_apply i]
  rfl

theorem Packet.lin (hf : Packet F) (hg : Packet Q) (c : ℝ) : Packet (fun p => F p - c * Q p) := by
  obtain ⟨G,hG,sG,dG,rfl⟩ := hf
  obtain ⟨H,hH,sH,dH,rfl⟩ := hg
  refine ⟨fun q => G q-c*H q,hG.sub (contDiff_const.mul hH),?_,?_,?_⟩
  · have s : HasCompactSupport ((fun _ : Event => c) * H) := sH.mul_left
    exact sG.sub s
  · intro q hq
    by_cases h : G q = 0
    · exact dH q (fun hh => hq (by simp only [h,hh,mul_zero,sub_zero]))
    exact dG q h
  funext p
  have hi : Integrable (fun q => G q * weighted raw (p-q)) :=
    sG.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hG.continuous (local_weight raw_input) p
  have hj : Integrable (fun q => H q * weighted raw (p-q)) :=
    sH.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hH.continuous (local_weight raw_input) p
  simp only [blend,sub_mul,mul_assoc]
  rw [integral_sub hi (hj.const_mul c),integral_const_mul]

theorem Packet.add (hf : Packet F) (hg : Packet Q) : Packet (fun p => F p + Q p) := by
  simpa only [neg_one_mul,sub_neg_eq_add] using hf.lin hg (-1)

theorem Packet.laplacian (h : Packet F) : Packet (lap F) := by
  have he (i : Fin 3) : Packet (spatial (axes i) (axes i) F) := (h.jet _).jet _
  have hx : lap F = fun p => spatial (axes 0) (axes 0) F p +
      spatial (axes 1) (axes 1) F p + spatial (axes 2) (axes 2) F p := by
    funext p; rw [lap,Fin.sum_univ_three]
  rw [hx]
  exact ((he 0).add (he 1)).add (he 2)

theorem Packet.box (h : Packet F) : Packet (wave F) := by
  simpa only [one_mul] using! h.laplacian.lin ((h.jet clock).jet clock) 1

theorem Packet.component (h : Packet F) (u w : Event) : Packet (Pulse.component F u w) :=
  (((h.box.jet (0,w.2)).jet (0,u.2)).lin h.box.laplacian ⟪u.2,w.2⟫).lin
    (((h.laplacian.jet w).jet u).lin h.laplacian.box (η u w)) (2/3)

theorem field_packet (u w : Event) : Packet (fun p => field K p u w) :=
  (packet_avg K).component u w

theorem Packet.off (h : Packet F) {p : Event} (hp : p ∉ shell) : F p = 0 := by
  obtain ⟨G,_,_,hd,rfl⟩ := h
  have he (q : Event) : G q * weighted raw (p-q) = 0 := by
    by_cases hq : G q = 0
    · simp [hq]
    simp only [weighted,raw_miss hp (hd q hq),mul_zero]
  simp only [blend,he,integral_zero]

theorem Packet.slice (h : Packet F) (t : ℝ) : HasCompactSupport (fun x : Space => F (t,x)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) (|t|+3/2))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h'
  apply hx
  apply h.off
  intro he
  change abs (‖x‖ - |t|) ≤ 3/2 at he
  linarith [(abs_le.mp he).2]

theorem weight_bound (p : Event) : ‖weighted raw p‖ ≤ 2 + 4*|p.1| := by
  by_cases hx : ‖p.2‖+1 < |p.1| ∨ |p.1|+1 < ‖p.2‖
  · rw [weighted,raw_void p hx,mul_zero,norm_zero]; positivity
  push Not at hx
  have ha : abs (‖p.2‖ - |p.1|) ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : ‖weight p‖ ≤ 1 + 2*|p.1| := by
    rw [weight,Real.norm_eq_abs,← sq_abs p.1,sq_sub_sq,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖p.2‖ + |p.1|)]
    nlinarith [abs_nonneg p.1,norm_nonneg p.2]
  rw [weighted,norm_mul]
  exact (mul_le_mul hb (raw_bound p) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem Packet.linear (h : Packet F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Event, |F p| ≤ C * (1+|p.1|) := by
  obtain ⟨G,hG,sG,hd,rfl⟩ := h
  have hi : Integrable G := hG.continuous.integrable_of_hasCompactSupport sG
  refine ⟨(∫ q, ‖G q‖)*4,by positivity,?_⟩
  intro p
  rw [blend,←Real.norm_eq_abs,mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
  filter_upwards with q
  by_cases hq : G q = 0
  · simp [hq]
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (weight_bound (p-q)).trans ?_
  rw [Prod.fst_sub]
  linarith [hd q hq,abs_sub p.1 q.1,norm_nonneg q.2]

#print axioms conserved
#print axioms trace
#print axioms light_scan
#print axioms Flat.component
#print axioms field_packet
#print axioms Packet.linear

end Gravity.Flash.Pulse
