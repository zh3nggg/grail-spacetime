import Gpt.GravityAuditPulse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Derivatives in spacetime, compact restriction to lines, and the
quadratic polynomial removed from the background. Every time
derivative under a complete scan can be exchanged for a spatial one.
-/
noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution


def clock : Event := (1,0)
def η (a b : Event) : ℝ := ⟪a.2,b.2⟫ - a.1*b.1
def d (a : Event) (P : Event → ℝ) (p : Event) := fderiv ℝ P p a
def wave (P : Event → ℝ) (p : Event) := lap P p - d clock (d clock P) p

variable {P F G : Event → ℝ} {a b v : Space} {R : ℝ}

theorem d_smooth (h : ContDiff ℝ ∞ P) (u : Event) : ContDiff ℝ ∞ (d u P) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem wave_smooth (h : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (wave P) :=
  (lap_smooth h).sub (d_smooth (d_smooth h _) _)

theorem d2 (h : ContDiff ℝ ∞ P) (u w p : Event) :
    d u (d w P) p = fderiv ℝ (fderiv ℝ P) p u w := by
  have hd : Differentiable ℝ (fderiv ℝ P) :=
    (h.fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  unfold d
  rw [fderiv_clm_apply (hd p) (differentiableAt_const w)]
  simp

theorem d_comm (h : ContDiff ℝ ∞ P) (u w : Event) :
    d u (d w P) = d w (d u P) := by
  funext p
  rw [d2 h,d2 h]
  exact (h.contDiffAt (x:=p)).isSymmSndFDerivAt (by simp) _ _

theorem d_add_const (P : Event → ℝ) (u : Event) (c : ℝ) :
    d u (fun p => P p + c) = d u P := by
  funext p
  simp only [d,fderiv_add_const]

theorem d_lin (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (c : ℝ) (u : Event) :
    d u (fun p => F p - c * G p) = fun p => d u F p - c * d u G p := by
  funext p
  have h := hg.differentiable (by simp) p
  unfold d
  rw [fderiv_fun_sub (hf.differentiable (by simp) p) (h.const_mul _),fderiv_const_mul h]
  rfl

theorem d_sub (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (u : Event) :
    d u (fun p => F p - G p) = fun p => d u F p - d u G p := by
  simpa only [one_mul] using d_lin hf hg 1 u

theorem d_lap (h : ContDiff ℝ ∞ P) (u : Event) :
    d u (lap P) = lap (d u P) := by
  funext p
  have hd (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
      DifferentiableAt ℝ (spatial (axes i) (axes i) P) p :=
    (spatial_smooth h _ _).differentiable (by simp) p
  have he (i : Fin 3) : d u (spatial (axes i) (axes i) P) = spatial (axes i) (axes i) (d u P) := by
    let x : Event := (0,axes i)
    change d u (d x (d x P)) = d x (d x (d u P))
    rw [d_comm (d_smooth h x) u x,d_comm h u x]
  calc
    _ = ∑ i : Fin 3, d u (spatial (axes i) (axes i) P) p := by
      unfold lap d
      rw [fderiv_fun_sum hd]
      simp only [Fin.sum_univ_three]
      rfl
    _ = _ := by simp only [he,lap]

theorem d_wave (h : ContDiff ℝ ∞ P) (u : Event) : d u (wave P) = wave (d u P) := by
  unfold wave
  rw [d_sub (lap_smooth h) (d_smooth (d_smooth h _) _),d_lap h,
    d_comm (d_smooth h clock) u clock,d_comm h u clock]

theorem lap_wave (h : ContDiff ℝ ∞ P) : lap (wave P) = wave (lap P) := by
  have e : d clock (d clock (lap P)) = lap (d clock (d clock P)) := by
    rw [d_lap h,d_lap (d_smooth h _)]
  funext p
  have h' := d_smooth (d_smooth h clock) clock
  change _ = lap (lap P) p - d clock (d clock (lap P)) p
  rw [e]
  have hx (a : Space) : spatial a a (wave P) p =
      spatial a a (lap P) p - spatial a a (d clock (d clock P)) p := by
    change d (0,a) (d (0,a) (wave P)) p = _
    unfold wave
    rw [d_sub (lap_smooth h) h',d_sub (d_smooth (lap_smooth h) _) (d_smooth h' _)]
    rfl
  simp only [lap,hx,Finset.sum_sub_distrib]

theorem ray_deriv (h : ContDiff ℝ ∞ P) (p u : Event) (s : ℝ) :
    HasDerivAt (fun t : ℝ => P (p+t • u)) (d u P (p+s • u)) s := by
  have hi : HasDerivAt (fun t : ℝ => p+t • u) u s := by
    simpa using (((hasDerivAt_id' s).smul_const u).const_add p)
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hi

theorem silent_d (s : Silent P v b R) (u : Event) : Silent (d u P) v b R := by
  filter_upwards [eventually_eventually_nhds.mpr s] with c hc
  intro t ht
  have e : base (line v c t) v = c := by simp [base,line]
  have hh : Tendsto (fun p : Event => base p v) (𝓝 (line v c t)) (𝓝 c) := by
    have H : Continuous (fun p : Event => base p v) := by unfold base; fun_prop
    simpa only [e] using (H.continuousAt (x:=line v c t)).tendsto
  have he : P =ᶠ[𝓝 (line v c t)] fun _ => 0 := by
    filter_upwards [hh.eventually hc,
      (isOpen_lt continuous_const continuous_fst.abs).mem_nhds
        (show line v c t ∈ {p : Event | R < |p.1|} from ht)] with p hp hq
    have hi := hp p.1 hq
    simpa only [line,base,sub_add_cancel,Prod.mk.eta] using hi
  rw [d,he.fderiv_eq]
  simp

theorem silent_lin (hf : Silent F v b R) (hg : Silent G v b R) (c : ℝ) :
    Silent (fun p => F p - c * G p) v b R := by
  filter_upwards [hf,hg] with x hx hy
  intro t ht
  rw [hx t ht,hy t ht,mul_zero,sub_zero]

theorem silent_lap (s : Silent P v b R) (h : ContDiff ℝ ∞ P) : Silent (lap P) v b R := by
  filter_upwards [eventually_all.mpr (fun i : Fin 3 => s.second h (axes i) (axes i))] with x hx
  intro t ht
  exact Finset.sum_eq_zero fun i _ => hx i t ht

theorem silent_wave (s : Silent P v b R) (h : ContDiff ℝ ∞ P) : Silent (wave P) v b R := by
  simpa only [one_mul] using! silent_lin (silent_lap s h) (silent_d (silent_d s clock) clock) 1

theorem scan_along (h : ContDiff ℝ ∞ P) (s : Silent P v b R) :
    scan (d (1,v) P) v b = 0 := by
  have hi (t : ℝ) : HasDerivAt (line v b) (1,v) t :=
    (hasDerivAt_id' t).prodMk (by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add b))
  have hd (t : ℝ) : HasDerivAt (fun x => P (line v b x)) (d (1,v) P (line v b t)) t :=
    (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (hi t)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hd
    ((silent_d s _).integrable (d_smooth h _).continuous) (s.integrable h.continuous)

theorem scan_d (h : ContDiff ℝ ∞ P) (s : Silent P v b R) (u : Event) :
    scan (d u P) v b = scan (grad (base u v) P) v b := by
  have hx (p : Event) : d u P p = u.1*d (1,v) P p + grad (base u v) P p := by
    have e : u = u.1 • ((1,v):Event) + (0,base u v) := by
      apply Prod.ext
      · simp
      change u.2 = u.1 • v + (u.2 - u.1 • v)
      abel
    change fderiv ℝ P p u = _
    rw [e,map_add,map_smul,smul_eq_mul]
    rw [← e]
    rfl
  have h₀ := (silent_d s ((1,v):Event)).integrable (d_smooth h _).continuous
  have h₁ := (s.grad h (base u v)).integrable (grad_smooth h _).continuous
  simp only [scan,hx]
  rw [integral_add (h₀.const_mul _) h₁,integral_const_mul]
  change u.1 * scan (d (1,v) P) v b + _ = _
  rw [scan_along h s,mul_zero,zero_add]

theorem scan_wave (h : ContDiff ℝ ∞ P) (s : Silent P v b R) (hv : ‖v‖ = 1) :
    scan (wave P) v b =
      ∑ i : Fin 3, scan (spatial (screenProj (axes i) v) (screenProj (axes i) v) P) v b := by
  have he : scan (d clock (d clock P)) v b = scan (spatial v v P) v b := by
    rw [scan_d (d_smooth h _) (silent_d s _)]
    change scan (d (0,base clock v) (d clock P)) v b = _
    rw [d_comm h,scan_d (d_smooth h _) (silent_d s _)]
    have hc : base clock v = -v := by simp [base,clock]
    rw [hc]
    have hn (p : Event) : spatial (-v) (-v) P p = spatial v v P p := by
      change d (0,-v) (d (0,-v) P) p = d (0,v) (d (0,v) P) p
      rw [← show -((0,v):Event) = (0,-v) by simp]
      rw [d2 h,d2 h,map_neg,map_neg]
      exact neg_neg _
    exact congrArg (fun Q => scan Q v b) (funext hn)
  have ht := (silent_d (silent_d s clock) clock).integrable (d_smooth (d_smooth h _) _).continuous
  have hp := (s.second h v v).integrable (spatial_smooth h _ _).continuous
  have hl := (silent_lap s h).integrable (lap_smooth h).continuous
  have hi (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    (s.second h (screenProj (axes i) v) (screenProj (axes i) v)).integrable (spatial_smooth h _ _).continuous
  have ep (p : Event) : stress P v v p = spatial v v P p - lap P p := by
    rw [stress,real_inner_self_eq_norm_sq,hv,one_pow,one_mul]
  calc
    _ = scan (lap P) v b - scan (d clock (d clock P)) v b := integral_sub hl ht
    _ = -scan (stress P v v) v b := by
      rw [he]; simp only [scan,ep]; rw [integral_sub hp hl,neg_sub]
    _ = _ := by simp only [scan,light_trace h hv,integral_neg,neg_neg,integral_finsetSum _ hi]


/-- The scan is an intercept-independent constant. The radius may
depend on the intercept and is only locally uniform there. -/
structure Flat (v : Space) (m : ℝ) (P : Event → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  support : ∀ b, ∃ R, Silent P v b R
  value : ∀ b, scan P v b = m

variable {m : ℝ}

theorem Flat.integrable (h : Flat v m P) (b : Space) : Integrable (fun t => P (line v b t)) := by
  obtain ⟨_,s⟩ := h.support b
  exact s.integrable h.smooth.continuous

theorem Flat.jet (h : Flat v m P) (u : Event) : Flat v 0 (d u P) := by
  refine ⟨d_smooth h.smooth _,fun b => ?_,fun b => ?_⟩
  · obtain ⟨R,s⟩ := h.support b
    exact ⟨R,silent_d s u⟩
  obtain ⟨R,s⟩ := h.support b
  let a := base u v
  have he : window P v b a R =ᶠ[𝓝 0] fun _ => m :=
    (s.along a).trans (Eventually.of_forall fun _ => h.value _)
  rw [scan_d h.smooth s]
  rw [← (s.grad h.smooth a).at_zero a]
  exact (window_derivative h.smooth v b a R 0).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

theorem Flat.sub (f : Flat v 0 F) (g : Flat v 0 G) (c : ℝ) :
    Flat v 0 (fun p => F p - c * G p) := by
  refine ⟨f.smooth.sub (contDiff_const.mul g.smooth),fun b => ?_,fun b => ?_⟩
  · obtain ⟨x,hx⟩ := f.support b
    obtain ⟨y,hy⟩ := g.support b
    refine ⟨max x y,?_⟩
    filter_upwards [hx,hy] with b hb hb'
    intro t ht
    rw [hb t ((max_lt_iff.mp ht).1),hb' t ((max_lt_iff.mp ht).2),mul_zero,sub_zero]
  rw [scan,integral_sub (f.integrable b) ((g.integrable b).const_mul c),integral_const_mul]
  change scan F v b - c * scan G v b = 0
  rw [f.value,g.value,mul_zero,sub_zero]

theorem Flat.laplacian (h : Flat v m P) : Flat v 0 (lap P) := by
  refine ⟨lap_smooth h.smooth,fun b => ?_,fun b => ?_⟩
  · obtain ⟨R,s⟩ := h.support b
    exact ⟨R,silent_lap s h.smooth⟩
  have H (i : Fin 3) : Flat v 0 (spatial (axes i) (axes i) P) :=
    (h.jet (0,axes i)).jet (0,axes i)
  unfold scan lap
  rw [integral_finsetSum _ (fun i _ => (H i).integrable b)]
  exact Finset.sum_eq_zero fun i _ => (H i).value b

theorem Flat.box (h : Flat v m P) : Flat v 0 (wave P) := by
  simpa only [one_mul] using! h.laplacian.sub ((h.jet clock).jet clock) 1

theorem flat_time (K : Mollifier) (hv : ‖v‖ < 1) :
    Flat v (timeValue (1-‖v‖^2)) (K.avg (weighted raw)) := by
  refine ⟨regular K raw_input,fun b => ?_,time_scan K hv⟩
  obtain ⟨R,_,s⟩ := (stable (stable_time hv b)).silent K
  exact ⟨R,s⟩

/-- Symmetric differences can pass through an integral if the three
original translates are integrable. No bound on a derivative is needed. -/
theorem diff_integral {g : ℝ → Event → ℝ} (hg : ∀ s, Integrable (g s)) (s : ℝ) :
    Integrable (fun q => diff (fun z => g z q) s) ∧
    diff (fun z => ∫ q, g z q) s = ∫ q, diff (fun z => g z q) s := by
  have hh : Integrable (fun q => g s q + g (-s) q) := (hg s).add (hg (-s))
  have hz : Integrable (fun q => g 0 q + g 0 q) := (hg 0).add (hg 0)
  refine ⟨hh.sub hz,?_⟩
  rw [diff]
  simp only [diff]
  rw [integral_sub hh hz,integral_add (hg s) (hg (-s)), integral_add (hg 0) (hg 0)]

def background (K : Mollifier) (p : Event) :=
  K.avg (weighted shifted) p - K.avg (weighted raw) p

theorem bg_identity (K : Mollifier) (p : Event) :
    Integrable (fun q => K.k q * weight (p-q)) ∧
    background K p = ∫ q, K.k q * weight (p-q) := by
  have he : (fun q => K.k q * weight (p-q)) =
      (fun q => K.k q * weighted shifted (p-q)) - (fun q => K.k q * weighted raw (p-q)) := by
    funext q
    simp only [Pi.sub_apply,weighted,shifted]
    ring
  have hg := integrable_avg K shifted_input p
  have hh := integrable_avg K raw_input p
  rw [he]
  exact ⟨hg.sub hh,(integral_sub hg hh).symm⟩

theorem weight_diff (p u : Event) (s : ℝ) :
    diff (fun t => weight (p+t • u)) s = s^2*(2*weight u) := by
  have hw (t : ℝ) : weight (p+t • u) =
      ‖p.2‖^2 + 2*t*⟪p.2,u.2⟫ + t^2*‖u.2‖^2 - (p.1+t*u.1)^2 := by
    change ‖p.2+t • u.2‖^2 - (p.1+t*u.1)^2 = _
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  simp only [diff,hw]
  unfold weight
  ring

theorem bg_diff (K : Mollifier) (p u : Event) (s : ℝ) :
    diff (fun t => background K (p+t • u)) s = s^2*(2*weight u) := by
  let g := fun t : ℝ => fun q => K.k q * weight (p+t • u-q)
  have he : (fun t => background K (p+t • u)) = fun t => ∫ q, g t q :=
    funext fun _ => (bg_identity K _).2
  rw [he,(diff_integral (g:=g) (fun _ => (bg_identity K _).1) s).2]
  have hx (q : Event) :
      diff (fun z => g z q) s = K.k q * (s^2*(2*weight u)) := by
    rw [← weight_diff (p-q) u]
    have hr (z : ℝ) : p+z • u-q = p-q+z • u := by abel
    simp only [diff,g,hr,mul_sub,mul_add]
  simp_rw [hx,integral_mul_const,K.unit,one_mul]

theorem shifted_hessian (K : Mollifier) (u : Event) (p : Event) :
    d u (d u (K.avg (weighted shifted))) p =
      d u (d u (K.avg (weighted raw))) p + 2*weight u := by
  have hf := regular K shifted_input
  have hg := regular K raw_input
  have hh : ContDiff ℝ ∞ (background K) := hf.sub hg
  have hd : HasDerivAt (fun t : ℝ => d u (background K) (p+t • u))
      (d u (d u (background K)) p) 0 := by
    simpa only [zero_smul,add_zero] using ray_deriv (d_smooth hh u) p u 0
  have he := scalar_second (ray_deriv hh p u) hd (Eventually.of_forall (bg_diff K p u))
  unfold background at he
  rw [d_sub hf hg,d_sub (d_smooth hf _) (d_smooth hg _)] at he
  exact (sub_eq_iff_eq_add'.mp he)

theorem shifted_lap (K : Mollifier) :
    lap (K.avg (weighted shifted)) = fun p => lap (K.avg (weighted raw)) p +
      ∑ i : Fin 3, 2 * weight (0,axes i) := by
  funext p
  have he (a : Space) : spatial a a (K.avg (weighted shifted)) p =
      spatial a a (K.avg (weighted raw)) p + 2 * weight (0,a) := shifted_hessian K (0,a) p
  simp only [lap,he,Finset.sum_add_distrib]

theorem shifted_wave (K : Mollifier) :
    wave (K.avg (weighted shifted)) = fun p => wave (K.avg (weighted raw)) p +
      ((∑ i : Fin 3, 2 * weight (0,axes i)) - 2*weight clock) := by
  funext p
  rw [wave,shifted_lap,shifted_hessian,wave]
  ring

#print axioms scan_wave
#print axioms flat_time
#print axioms shifted_wave

end Gravity.Flash.Pulse
