import Gpt.GravityAuditPulseJets

/-!
Test the quartic line transform with two transverse second differences.
Only integrable translates are interchanged with the mollification.
The two projected traces are computed without fixing a frame on the sky.
-/
noncomputable section
namespace Gravity.Flash.Pulse
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff Convolution


variable {P : Event → ℝ} {a b v z : Space} {s r c R : ℝ}

theorem scan_deriv (h : ContDiff ℝ ∞ P) (hs : Silent P v (b+r • z) R) :
    HasDerivAt (fun t : ℝ => scan P v (b+t • z)) (scan (grad z P) v (b+r • z)) r := by
  have hd := window_derivative h v (b+r • z) z R 0
  rw [(hs.grad h z).at_zero z] at hd
  have he := hd.congr_of_eventuallyEq (hs.along z).symm
  have h₀ : HasDerivAt (fun t : ℝ => t-r) (1:ℝ) r := (hasDerivAt_id' r).sub_const r
  have hh : HasDerivAt (fun t : ℝ => scan P v (b+r • z+t • z))
      (scan (grad z P) v (b+r • z)) (r-r) := by simpa only [sub_self] using he
  have hr (t : ℝ) : b+r • z+(t-r) • z = b+t • z := by rw [sub_smul]; abel
  simpa only [Function.comp_def,hr,mul_one] using! hh.comp (h:=fun t => t-r) r h₀

def panel (b a z : Space) (s r : ℝ) := b+s • a+r • z

def firstDiff (P : Event → ℝ) (v b a z : Space) (s r : ℝ) :=
  diff (fun t => scan P v (panel b a z t r)) s

theorem first_deriv (h : ContDiff ℝ ∞ P)
    (hs : ∀ s r, ∃ R, Silent P v (panel b a z s r) R) (s r : ℝ) :
    HasDerivAt (firstDiff P v b a z s) (firstDiff (grad z P) v b a z s r) r := by
  have hx (x : ℝ) : HasDerivAt (fun t => scan P v (panel b a z x t))
      (scan (grad z P) v (panel b a z x r)) r := by
    obtain ⟨_,hx⟩ := hs x r
    exact scan_deriv (b:=b+x • a) (z:=z) h hx
  exact ((hx s).add (hx (-s))).sub ((hx 0).add (hx 0))

theorem fourth_scan (h : ContDiff ℝ ∞ P)
    (hs : ∀ s r, ∃ R, Silent P v (panel b a z s r) R)
    (he : ∀ s r, diff (firstDiff P v b a z s) r = r^2*(s^2*c)) :
    scan (spatial a a (spatial z z P)) v b = c := by
  have ht (s r : ℝ) : ∃ R, Silent (grad z P) v (panel b a z s r) R := by
    obtain ⟨R,hR⟩ := hs s r
    exact ⟨R,hR.grad h z⟩
  obtain ⟨R,hR⟩ := hs 0 0
  simp only [panel,zero_smul,add_zero] at hR
  apply integrated (spatial_smooth h z z) (hR.second h z z)
  intro s
  have hi := scalar_second (first_deriv h hs s) (first_deriv (grad_smooth h z) ht s 0)
    (Eventually.of_forall (he s))
  simpa only [firstDiff,panel,zero_smul,add_zero] using! hi

def factor (v b : Space) := ((1-⟪b,v⟫^2)⁻¹)^2

def mixed (a z : Space) := 8*(‖a‖^2 * ‖z‖^2 + 2*⟪a,z⟫^2)

def view (v b a z : Space) (s r : ℝ) :=
  quartic ⟪panel b a z s r,v⟫ (‖panel b a z s r‖^2)

private theorem fourth_scalar (c l m p q g h s r : ℝ) :
    let A := fun x y : ℝ => c+h*(l*x+m*x^2+p*y+q*y^2+2*x*y*g)
    diff (fun y => diff (fun x => A x y+(A x y)^2) s) r =
      r^2*(s^2*(8*(m*q+2*g^2)*h^2)) := by
  simp only [diff]
  ring

theorem view_diff (ha : ⟪a,v⟫ = 0) (hz : ⟪z,v⟫ = 0) (b : Space) (s r : ℝ) :
    diff (fun y => diff (fun x => view v b a z x y) s) r =
      r^2*(s^2*(mixed a z * factor v b)) := by
  have he (x y : ℝ) : exposure ⟪panel b a z x y,v⟫ (‖panel b a z x y‖^2) =
      exposure ⟪b,v⟫ (‖b‖^2) + (1-⟪b,v⟫^2)⁻¹ *
        (2*⟪b,a⟫*x+‖a‖^2*x^2+2*⟪b,z⟫*y+‖z‖^2*y^2+2*x*y*⟪a,z⟫) := by
    simp only [exposure,panel,inner_add_left,real_inner_smul_left,ha,hz,mul_zero,
      add_zero,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,div_eq_mul_inv]
    ring
  simp only [view,quartic,he]
  exact fourth_scalar _ _ _ _ _ _ _ _ _

theorem factor_ge (hb : |⟪b,v⟫| < 1) : 1 ≤ factor v b := by
  have h : 0 < 1-⟪b,v⟫^2 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪b,v⟫]
  have hi : 1 ≤ (1-⟪b,v⟫^2)⁻¹ := by
    rw [← one_div,le_div_iff₀ h]; nlinarith [sq_nonneg ⟪b,v⟫]
  exact one_le_pow₀ hi


variable (K : Mollifier)

def coefficient (v b : Space) := ∫ q, K.k q * factor v (impact v b q)

theorem coefficient_ge (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) : 1 ≤ coefficient K v b := by
  let c := |⟪b,v⟫|+1/2
  have hc : c^2 < 1 := by unfold c; nlinarith [abs_nonneg ⟪b,v⟫]
  have hi : Integrable (fun q => K.k q * factor v (impact v b q)) := by
    have hm : Measurable (fun q => K.k q * factor v (impact v b q)) := by
      have hk := K.smooth.continuous.measurable
      unfold factor impact
      fun_prop
    apply (K.integrable.norm.mul_const ((1-c^2)⁻¹^2)).mono' hm.aestronglyMeasurable
    filter_upwards with q
    by_cases h : K.k q = 0
    · simp [h]
    have hx : |⟪impact v b q,v⟫| ≤ c := inner_impact hv (K.domain q h) b
    have hl := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at hl
    have ha : 0 < 1 - c^2 := by linarith
    have hr : 0 < 1-⟪impact v b q,v⟫^2 := by linarith
    rw [norm_mul,Real.norm_eq_abs (factor _ _),abs_of_nonneg (sq_nonneg _)]
    unfold factor
    have hbound : (1-⟪impact v b q,v⟫^2)⁻¹ ≤ (1-c^2)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le ha (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbound 2) (norm_nonneg _)
  rw [← K.unit]
  apply integral_mono K.integrable hi
  intro q
  by_cases hk : K.k q = 0
  · simp [hk]
  exact le_mul_of_one_le_right (K.nonneg q) (factor_ge
    ((inner_impact hv (K.domain q hk) b).trans_lt (by linarith)))

theorem scan_mixed (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2)
    (ha : ⟪a,v⟫ = 0) (hz : ⟪z,v⟫ = 0) :
    scan (spatial a a (spatial z z (K.avg (weighted shifted)))) v b =
      mixed a z * coefficient K v b := by
  have hb' (x y : ℝ) : |⟪panel b a z x y,v⟫| < 1/2 :=
    transverse hz (transverse ha hb x) y
  have hs (x y : ℝ) : ∃ R, Silent (K.avg (weighted shifted)) v (panel b a z x y) R := by
    obtain ⟨R,_,hR⟩ := (stable (stable_null hv (hb' x y))).silent K
    exact ⟨R,hR⟩
  apply fourth_scan (regular K shifted_input) hs
  intro s r
  let g := fun y x : ℝ => fun q => K.k q * view v (impact v b q) a z x y
  have hr (x y : ℝ) : Integrable (g y x) ∧
      scan (K.avg (weighted shifted)) v (panel b a z x y) = ∫ q, g y x q := by
    have he (q : Event) : impact v (panel b a z x y) q = panel (impact v b q) a z x y := by
      unfold impact panel; abel
    simpa only [he] using! null_scan K hv (hb' x y)
  let f := fun y : ℝ => fun q => diff (fun x => g y x q) s
  have hi (y : ℝ) : Integrable (f y) ∧
      firstDiff (K.avg (weighted shifted)) v b a z s y = ∫ q, f y q := by
    simp only [firstDiff,fun x => (hr x y).2]
    exact diff_integral (g:=g y) (fun x => (hr x y).1) s
  have he (q : Event) : diff (fun y => f y q) r =
      r^2*(s^2*(mixed a z * (K.k q * factor v (impact v b q)))) := by
    calc
      _ = K.k q * diff (fun y => diff (fun x => view v (impact v b q) a z x y) s) r := by
        simp only [f,g,diff,mul_add,mul_sub]
      _ = _ := by rw [view_diff ha hz]; ring
  have hx : firstDiff (K.avg (weighted shifted)) v b a z s = fun y => ∫ q, f y q :=
    funext fun y => (hi y).2
  rw [hx]
  rw [(diff_integral (g:=f) (fun y => (hi y).1) r).2]
  simp_rw [he,integral_const_mul]
  rfl

theorem mixed_trace (hv : ‖v‖ = 1) (ha : ⟪a,v⟫ = 0) :
    ∑ i : Fin 3, mixed (screenProj (axes i) v) a = 32 * ‖a‖^2 := by
  have he (i : Fin 3) : ⟪screenProj (axes i) v,a⟫ = ⟪axes i,a⟫ := by
    have hz : ⟪v,a⟫ = 0 := by rw [real_inner_comm,ha]
    rw [screenProj,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
  have hx : ∑ i : Fin 3, ⟪axes i,a⟫^2 = ‖a‖^2 := by
    calc
      _ = ∑ i : Fin 3, ⟪a,axes i⟫ * ⟪axes i,a⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm a (axes i),pow_two]
      _ = _ := by rw [axes.sum_inner_mul_inner,real_inner_self_eq_norm_sq]
  simp only [mixed,he,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,screenProj_mass hv,hx]
  ring

theorem screen_scan (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) (ha : ⟪a,v⟫ = 0) :
    scan (spatial a a (wave (K.avg (weighted shifted)))) v b =
      32 * ‖a‖^2 * coefficient K v b := by
  have h := regular K shifted_input
  obtain ⟨_,_,s⟩ := (stable (stable_null hv hb)).silent K
  have he : spatial a a (wave (K.avg (weighted shifted))) =
      wave (spatial a a (K.avg (weighted shifted))) := by
    change d (0,a) (d (0,a) (wave (K.avg (weighted shifted)))) = _
    rw [d_wave h,d_wave (d_smooth h _)]
    rfl
  rw [he,scan_wave (spatial_smooth h a a) (s.second h a a) hv]
  simp_rw [fun i => scan_mixed K hv hb (screenProj_orth hv (axes i)) ha]
  rw [← Finset.sum_mul,mixed_trace hv ha]

theorem stress_scan (hv : ‖v‖ = 1) (hb : |⟪b,v⟫| < 1/2) :
    scan (stress (wave (K.avg (weighted shifted))) v v) v b =
      -64 * coefficient K v b := by
  obtain ⟨_,_,s⟩ := (stable (stable_null hv hb)).silent K
  have hf := regular K shifted_input
  have h := wave_smooth hf
  let a := fun i : Fin 3 => screenProj (axes i) v
  have hi (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :=
    ((silent_wave s hf).second h (a i) (a i)).integrable (spatial_smooth h _ _).continuous
  simp only [scan,light_trace h hv,integral_neg]
  rw [integral_finsetSum _ hi]
  change -(∑ i, scan (spatial (a i) (a i) (wave (K.avg (weighted shifted)))) v b) = _
  have hx (i : Fin 3) : ⟪a i,v⟫ = 0 := screenProj_orth hv _
  simp_rw [fun i => screen_scan K hv hb (hx i)]
  rw [← Finset.sum_mul,← Finset.mul_sum,show ∑ i, ‖a i‖^2 = 2 from screenProj_mass hv]
  ring

#print axioms coefficient_ge
#print axioms stress_scan

end Gravity.Flash.Pulse
