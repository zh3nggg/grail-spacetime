import Gpt.GrailQOneShell

/-! A timelike direction with a transverse pencil having a common
lower time cutoff. The entire field is allowed to be two-sided. -/

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

def Clear (S : Tensor) (v : Vel) : Prop :=
  ∀ a : Vel, ∃ w : Vel, 0 < norm3 w ∧ ∃ N : ℝ, 0 ≤ N ∧
    ∀ s t : ℝ, t ≤ -N → Gap.line S v (a+s • w) t = 0

def Future (S : Tensor) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ p : Pt, p 0 ≤ -N → S p = 0

lemma future_clear (hf : Future S) (v : Vel) : Clear S v := by
  obtain ⟨N,hN,he⟩ := hf
  intro a
  refine ⟨ek 0,?_,N,hN,?_⟩
  · norm_num [norm3,a2,ek,Pi.single_apply,Fin.sum_univ_succ]
  intro s t ht
  change reading S (chart _ v t) (driver v) = 0
  simp [reading,he (chart _ v t) ht]

lemma Clear.axis (hf : Clear S v) (a : Vel) (c L : ℝ) :
    ∃ w : Vel, ∃ N : ℝ, 0 ≤ N ∧
      (c+1)*(N+1)+L+norm3 a < norm3 w ∧
      ∀ s t : ℝ, t ≤ -N → Gap.line S v (a+s • w) t = 0 := by
  obtain ⟨u,hu,N,hN,hh⟩ := hf a
  obtain ⟨r,hr⟩ := exists_gt (max 0 (((c+1)*(N+1)+L+norm3 a)/norm3 u))
  obtain ⟨hr',hr''⟩ := max_lt_iff.mp hr
  refine ⟨r • u,N,hN,?_,fun s t ht => ?_⟩
  · rw [norm3_mul,abs_of_pos hr']
    exact (div_lt_iff₀ hu).mp hr''
  rw [smul_smul]
  exact hh _ _ ht

lemma Clear.pencil (hf : Clear S v) (hv : v ∈ Stable S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (a : Vel) :
    ∃ w : Vel, ∃ B : ℝ, 1 < B ∧ ∀ s : ℝ, 1 ≤ |s| → ∀ t : ℝ,
      Gap.line S v (a+s • w) t ≠ 0 → |s| ≤ t ∧ t ≤ B*|s| := by
  obtain ⟨w,N,hN,hw,hh⟩ := hf.axis a c L
  obtain ⟨C,hC,hc⟩ := reading_time hv
  have ha := norm3_nonneg a
  have hu := norm3_nonneg w
  refine ⟨w,1+C*(1+norm3 a+norm3 w),lt_add_of_pos_right _ (by positivity),?_⟩
  intro s hs t ht
  have ht' : -N < t := lt_of_not_ge (fun hx => ht (hh s t hx))
  constructor
  · by_contra! hz
    have hu' : |t| ≤ (N+1)*|s| := by
      rw [abs_le]
      constructor <;> nlinarith
    have hn : S (flat (shear v (t,a+s • w))) ≠ 0 := by
      intro hx
      exact ht (by simp [Gap.line,reading,hx])
    have hh' := intercept ho hp ((norm3_small v).mpr hv.1).le hu' hn
    have hj := norm3_add (-a) (a+s • w)
    rw [neg_add_cancel_left,norm3_neg,norm3_mul] at hj
    have hy := mul_lt_mul_of_pos_left hw (zero_lt_one.trans_le hs)
    linarith only [hy,hj,hh',le_mul_of_one_le_left hl hs,le_mul_of_one_le_left ha hs]
  apply (le_abs_self t).trans ((hc _ t ht).trans ?_)
  have hg := norm3_add a (s • w)
  rw [norm3_mul] at hg
  have hg' : 1+norm3 (a+s • w) ≤ (1+norm3 a+norm3 w)*|s| := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hg' hC.le,abs_nonneg s]

lemma beam_cont (h : C1 S) (v a w : Vel) :
    Continuous (fun p : ℝ × ℝ => Gap.line S v (a+p.1 • w) p.2) := by
  have hh : Continuous (fun p : ℝ × ℝ => chart (a+p.1 • w) v p.2) :=
    chart_smooth.continuous.comp (continuous_const.prodMk
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd))
  change Continuous (fun p : ℝ × ℝ => ∑ i, ∑ j, driver v i *
    S (chart (a+p.1 • w) v p.2) i j * driver v j)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul ((h i j).continuous.comp hh)).mul continuous_const

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

def Moderate (S : Tensor) (Ω : Set Vel) (m : ℕ) :=
  Slow S m ∨ ∀ v ∈ Ω, Flight S v m

def Enough (S : Tensor) (Ω : Set Vel) : Prop :=
  Ω ⊆ closure {v | v ∈ Ω ∧ Clear S v}

lemma Flight.panel (hg : Flight S v m) (h : C1 S) (a w : Vel)
    (he : Screen (fun s => line S v (a+s • w)) B m) :
    ∃ K : ℝ, Panel (fun s => line S v (a+s • w)) K B m := by
  obtain ⟨M,hM,hu⟩ := hg
  have ha := norm3_nonneg a
  have hw := norm3_nonneg w
  refine ⟨M * (1+norm3 a+norm3 w)^m,by positivity,he.width,
    fun _ => read_continuous h v _,he.compact,he.time,?_,he.poly⟩
  intro s hs
  have hh := norm3_add a (s • w)
  rw [norm3_mul] at hh
  have hh' : 1 + norm3 (a+s • w) ≤ (1+norm3 a+norm3 w) * |s| := by nlinarith
  rw [mul_assoc,← mul_pow]
  exact (hu _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith [norm3_nonneg (a+s • w)]) hh' _) hM.le)

lemma identify_ray (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hw : Moderate S Ω m) (hΩ : IsOpen Ω) (hu : Ω ⊆ Stable S)
    (hz : ZeroOn Ω S 0) (hv : v ∈ Ω) (hf : Clear S v) (a : Vel) :
    Blind (Gap.line S v a) := by
  obtain ⟨w,B,hB,ht⟩ := hf.pencil (hu hv) ho hp hl a
  let f := fun (s : ℝ) => Gap.line S v (a+s • w)
  have he : Screen f B m := by
    refine ⟨hB,beam_cont h v a w,fun _ => read_compact (hu hv) _,ht,?_⟩
    intro n
    have hh : ∀ l, n+m < l → ∀ T, Move S l T → ZeroOn Ω T n ∧ SpentOn Ω T n := by
      rcases hw with hg|hg
      · exact Slow.full_loss h hs hc hΩ hu ho hp hl hg hz n
      · exact full_loss h hs hc hΩ hu hg hz n
    obtain ⟨P,hP,hP'⟩ := as_poly h (hu hv) n (n+m+1)
      (fun T ht => (hh _ (Nat.lt_succ_self _) T ht).1 v hv) a w
    refine ⟨P,?_,fun s => ?_⟩
    · by_cases h : P = 0
      · simp [h]
      exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr hP)
    exact (hP' _).trans (read_power h (hu hv) n _).symm
  intro n
  rcases hw with _|hg
  · simpa only [f,zero_smul,add_zero] using he.unseen n
  obtain ⟨_,hk⟩ := (hg v hv).panel h a w he
  simpa only [zero_smul,add_zero] using hk.unseen n

lemma reading_zero (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hw : Moderate S Ω m) (hΩ : IsOpen Ω) (hu : Ω ⊆ Stable S)
    (hz : ZeroOn Ω S 0) (ha : Enough S Ω) (hv : v ∈ Ω) (p : Pt) :
    pair (S p) (driver v) (driver v) = 0 := by
  have hh (i : Fin 4) : Continuous (fun v => driver v i) :=
    (contDiff_pi.mp driver_smooth i).continuous
  have ht : Continuous (fun u => pair (S p) (driver u) (driver u)) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((hh i).mul continuous_const).mul (hh j)
  apply closure_minimal _ (isClosed_eq ht continuous_const) (ha hv)
  rintro v ⟨hv,hf⟩
  let b := spatialPart p - p 0 • v
  have hb := identify_ray h hs hc ho hp hl hw hΩ hu hz hv hf b
  have he := hb.zero (read_continuous h v b) (read_compact (hu hv) b) (p 0)
  have he' : flat (shear v (p 0,b)) = p := by
    rw [show shear v (p 0,b) = split4 p from by simp [b,shear,split4]]
    exact flat_split4 p
  rw [Gap.line,he'] at he
  exact he

theorem visibility (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hw : Moderate S Ω m) (hΩ : IsOpen Ω) (hu : Ω ⊆ Stable S)
    (ha : Enough S Ω) (hn : Ω.Nonempty)
    (hz : ∀ v ∈ Ω, ∀ b, amount S v b = 0) : S = 0 := by
  have hz' : ZeroOn Ω S 0 := by
    intro v hv b
    rw [← read_power h (hu hv) 0 b]
    simpa [amount] using hz v hv b
  obtain ⟨v,hv⟩ := hn
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hΩ v hv
  ext p i j
  apply split_component (hs p) _ i j
  intro Z
  exact polar (mem_ball_self hr) (q := 0) (v := v) (by simp [dot4])
    (fun _ hx _ => reading_zero h hs hc ho hp hl hw hΩ hu hz' ha (hr' hx) p)
    (by simp [dot4])

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

lemma low_order (h : C1 S) (hc : Conserved S) (ho : Outer S c L)
    (hp : 0 ≤ c) (hl : 0 ≤ L) (hw : Slow S 0) : ZeroRay S 0 := by
  intro v hv' a
  have hv := hv'.1
  have ha : nonnegative S v := interior_subset hv'.2
  obtain ⟨B,A,hB,hA,hh⟩ := shell_times hv ho hp hl (span_le rest_lt)
  obtain ⟨M,hm,hb⟩ := slope_cap
  have hn (b : Vel) : 0 ≤ rayMoment S 0 v b := by
    rw [← read_power h hv 0 b]
    simpa [amount] using ha b
  let f (z : Vel) := shield 0 z * rayMoment S 0 v (a+z)
  have hc' : Continuous f :=
    (shield_smooth 0).continuous.mul ((rayMoment_smooth h hv 0).continuous.comp
      (continuous_const.add continuous_id))
  have hi := hc'.integrable_of_hasCompactSupport (μ := volume)
    (show HasCompactSupport f from (shield_compact rest_lt).mul_right)
  have hf : 0 ≤ f := fun z => mul_nonneg (shield_nonneg _ _) (hn _)
  have hz : (∫ z, f z) = 0 := by
    apply le_antisymm _ (integral_nonneg hf)
    apply hw.close (T := max 1 (norm3 a + span 0)) (C := 144*M*(A+3)) hA
    intro R hr
    rw [pow_zero,one_mul]
    obtain ⟨hr',ha'⟩ := max_le_iff.mp hr
    have hr₀ := zero_lt_one.trans_le hr'
    have hbr := le_mul_of_one_le_left hr₀.le hB
    refine (localize h hv hn a (ha'.trans hbr)).trans ?_
    rw [← loss_identity h hc hv (hr₀.trans_le hbr)]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_nonneg (hr₀.trans_le hbr).le _)).trans
      (loss_bound h ho hp hv hm hb hA hr' hbr (fun z =>
        hh R 0 z hr' (by simpa using hr₀.le)))
  have he := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hf hi).mp hz)
    hc' continuous_const
  have hj : f 0 = 0 := congrFun he 0
  simpa only [f,shield_core (z := 0) (by simp) 0,one_mul,add_zero] using hj


theorem patch_zero (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L)
    (hw : Slow S 0) (ha : Enough S (Patch S)) (hn : (Patch S).Nonempty) : S = 0 := by
  apply visibility h hs hc ho hp hl (m := 0) (Or.inl hw) (patch_open _) inter_subset_left ha hn
  intro v hv b
  have he := low_order h hc ho hp hl hw v hv b
  rw [← read_power h hv.1 0 b] at he
  simpa [amount] using he

def Floor (S : Tensor) : Prop :=
  ∃ A : ℝ, 1 < A ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ R in atTop, ε ≤ window S A R

lemma light_iff : Slow S 0 ↔ ¬ Floor S := by
  simp only [Slow,Floor,not_exists,not_and,eventually_atTop,not_forall,not_le,exists_prop,
    pow_zero,mul_one]

theorem lower_window (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0)
    (ha : Enough S (Patch S)) (hv : (Patch S).Nonempty) : Floor S :=
  Classical.byContradiction fun hh => hn (patch_zero h hs hc ho hp hl (light_iff.mpr hh) ha hv)

theorem dichotomy (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0)
    (hw : Slow S 0) (ha : Enough S (Patch S)) : Recurrence S ↔ ¬ Adverse S := by
  refine ⟨incompatible,fun ht => recurrence_of_no_patch h ?_⟩
  rintro ⟨v,hv⟩
  exact hn (patch_zero h hs hc ho hp hl hw ha ⟨v,stable_patch h ht hv⟩)

lemma future_enough (hf : Future S) (Ω : Set Vel) : Enough S Ω :=
  fun v hv => subset_closure ⟨hv,future_clear hf v⟩

theorem future_flights (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0)
    (hw : Slow S 0) (hf : Future S) (ha : Tested S) : Recurrence S :=
  (dichotomy h hs hc ho hp hl hn hw (future_enough hf _)).mpr (tested_safe ha)

end Gravity.QEI.Forward

noncomputable section
namespace Gravity.QEI.Forward

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Shell
open Gravity.QEI.Near
open Real (exp log)

variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j : Fin 4} {k : Fin 3} {n : ℕ}

variable {T : Tensor} {Ω : Set Vel} {m l : ℕ}

/-- At negative times only one spatial coordinate is confined, to a
strip whose width need only be sublinear. -/
def Rear (S : Tensor) : Prop :=
  ∃ k : Fin 3, ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ p : Pt,
    p 0 ≤ -N → S p ≠ 0 → |p k.succ - p 0 * d| ≤ ε * |p 0|

lemma off_plane {d : ℝ}
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ p : Pt,
      p 0 ≤ -N → S p ≠ 0 → |p k.succ - p 0 * d| ≤ ε * |p 0|)
    (hv : v k ≠ d) : Clear S v := by
  intro a
  let ε := |v k - d|/2
  have he : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hv))
  obtain ⟨N,hN⟩ := hu ε he
  obtain ⟨j,hj⟩ := exists_ne k
  obtain ⟨R,hR⟩ := exists_gt (max (max N 0) (|a k|/ε))
  obtain ⟨hR',hw⟩ := max_lt_iff.mp hR
  obtain ⟨hn,hp⟩ := max_lt_iff.mp hR'
  refine ⟨ek j,?_,R,hp.le,?_⟩
  · have hh := coord_sq (ek j) j
    rw [show ek j j = 1 by simp [ek]] at hh
    exact Real.sqrt_pos.mpr (by linarith)
  intro s t ht
  have hz : S (chart (a+s • ek j) v t) = 0 := by
    by_contra he'
    have hh := hN _ (show (chart (a+s • ek j) v t) 0 ≤ -N from
      (show t ≤ -N by linarith)) he'
    change |(a k+s*ek j k+t*v k) - t*d| ≤ ε * |t| at hh
    have hh' : ek j k = 0 := by simp [ek,hj.symm]
    rw [hh',mul_zero,add_zero,show a k+t*v k-t*d = a k + t*(v k-d) by ring] at hh
    have hf := abs_sub (a k+t*(v k-d)) (a k)
    rw [add_sub_cancel_left,abs_mul,show |v k-d| = 2*ε by unfold ε; ring] at hf
    have ht' : R ≤ |t| := by linarith [neg_le_abs t]
    linarith only [hf,hh,(div_lt_iff₀ he).mp hw,mul_le_mul_of_nonneg_right ht' he.le]
  change reading S (chart _ v t) (driver v) = 0
  simp [reading,hz]

lemma rear_enough (hr : Rear S) (ho : IsOpen Ω) : Enough S Ω := by
  obtain ⟨k,d,hu⟩ := hr
  intro v hv
  by_cases he : v k = d
  · let f := fun t : ℝ => v+t • ek k
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hh : f 0 = v := by simp [f]
    have hn := hf.continuousAt.eventually (ho.mem_nhds (show f 0 ∈ Ω by rwa [hh]))
    rw [← hh]
    apply mem_closure_of_tendsto (hf.continuousAt.continuousWithinAt (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds] with x hx hx'
    have hp : 0 < x := hx
    refine ⟨hx',off_plane hu ?_⟩
    simp [f,ek,he,hp.ne']
  exact subset_closure ⟨hv,off_plane hu he⟩

theorem rear_flights (h : C1 S) (hs : Symmetric S) (hc : Conserved S)
    (ho : Outer S c L) (hp : 0 ≤ c) (hl : 0 ≤ L) (hn : S ≠ 0)
    (hw : Slow S 0) (hr : Rear S) (ha : Tested S) : Recurrence S :=
  (dichotomy h hs hc ho hp hl hn hw (rear_enough hr (patch_open _))).mpr (tested_safe ha)

end Gravity.QEI.Forward
