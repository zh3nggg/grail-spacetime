import Gpt.GrailQBorderPivot
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Compact tests. Directional differentiation of a continuous-function-valued
test requires only joint continuity of the scalar derivative near the base. -/

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma tube {Y : Type*} [TopologicalSpace Y] {p : Y × X → Prop} {x : Y}
    (h : ∀ z, ∀ᶠ u in 𝓝 (x,z), p u) :
    ∀ᶠ y in 𝓝 x, ∀ z, p (y,z) := by
  have he : ({x}:Set Y) ×ˢ (univ : Set X) ⊆ interior {u | p u} := by
    rintro ⟨y,z⟩ ⟨h₁,_⟩
    change y = x at h₁
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h z)
  obtain ⟨U,V,hU,_,hu,hv,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior he
  filter_upwards [hU.mem_nhds (hu (mem_singleton x))] with y hy z
  exact interior_subset (hh ⟨hy,hv (mem_univ _)⟩)

lemma scalar_jet {f g : ℝ → C(X,ℝ)}
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, HasDerivAt (fun s => f s z) (g t z) t)
    (hc : ContinuousAt g 0) :
    HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, ‖g t z-g 0 z‖ < ε := by
    have hu := (hc.sub (continuousAt_const (y := g 0))).norm
    have he : ∀ᶠ t in 𝓝 (0:ℝ), ‖g t-g 0‖ < ε :=
      hu.eventually (gt_mem_nhds (by simpa using hε))
    filter_upwards [he] with t ht z
    exact (ContinuousMap.norm_coe_le_norm (g t-g 0) z).trans_lt ht
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (hd.and hh)
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro z
  let G := fun s : ℝ => f s z - s*g 0 z
  have he (s : ℝ) (hs : s ∈ ball (0:ℝ) r) :
      HasDerivAt G (g s z - g 0 z) s := by
    simpa only [one_mul] using! ((hb hs).1 z).sub ((hasDerivAt_id' s).mul_const (g 0 z))
  have hu := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (he s hs).differentiableAt)
    (fun s hs => by rw [(he s hs).deriv];exact ((hb hs).2 z).le)
    (mem_ball_self hr) ht
  simp only [sub_apply,smul_apply,smul_eq_mul,sub_zero,G,zero_mul] at hu ⊢
  rwa [sub_right_comm]

lemma scalar_cont {Y : Type*} [TopologicalSpace Y] {f : Y → C(X,ℝ)} {x : Y}
    (hc : ∀ z, ContinuousAt (fun q : Y × X => f q.1 q.2) (x,z)) :
    ContinuousAt f x := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hh : ∀ᶠ t in 𝓝 x, ∀ z, ‖f t z-f x z‖ < ε/2 := by
    apply tube (p := fun q : Y × X => ‖f q.1 q.2 - f x q.2‖ < ε/2)
    intro z
    have hu := ((hc z).sub ((f x).continuous.comp continuous_snd).continuousAt).norm
    exact hu.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [hh] with t ht
  rw [dist_eq_norm]
  exact ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z => (ht z).le).trans_lt
    (half_lt_self hε)

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- All derivatives here are auxiliary derivatives on the punctured space. -/
def Reg (F : Vel → ℝ) : Prop := ∀ z ≠ 0, ContDiffAt ℝ ∞ F z

def pd (i : Fin 3) (F : Vel → ℝ) := D (ek i) F
def lap (F : Vel → ℝ) := fun z => ∑ i, pd i (pd i F) z

lemma Reg.cont (h : Reg F) (hz : z ≠ 0) : ContinuousAt F z := (h z hz).continuousAt

lemma Reg.diff (h : Reg F) (hz : z ≠ 0) : DifferentiableAt ℝ F z :=
  (h z hz).differentiableAt (by simp)

lemma Reg.dx (h : Reg F) (i : Fin 3) : Reg (pd i F) := by
  intro z hz
  exact ((h z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Reg.lift (h : Reg F) : Reg (lap F) :=
  fun z hz => ContDiffAt.sum fun i _ => ((h.dx i).dx i) z hz

lemma Reg.comm (h : Reg F) (hz : z ≠ 0) (i j : Fin 3) :
    pd i (pd j F) z = pd j (pd i F) z := by
  have hd := ((h z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (k l : Fin 3) : pd k (pd l F) z = fderiv ℝ (fderiv ℝ F) z (ek k) (ek l) := by
    unfold pd D
    rw [fderiv_clm_apply hd (differentiableAt_const (ek l))]
    simp
  rw [he,he]
  exact (h z hz).isSymmSndFDerivAt (by simp) _ _

def Same (F G : Vel → ℝ) := ∀ z ≠ 0, F z = G z
lemma Same.refl (F : Vel → ℝ) : Same F F := fun _ _ => rfl
lemma Same.symm (h : Same F G) : Same G F := fun _ hz => (h _ hz).symm
lemma Same.trans (h : Same F G) (hh : Same G H) : Same F H :=
  fun _ hz => (h _ hz).trans (hh _ hz)
lemma Same.dx (h : Same F G) (i : Fin 3) : Same (pd i F) (pd i G) := by
  intro z hz
  have he : F =ᶠ[𝓝 z] G := (eventually_ne_nhds hz).mono h
  exact congrArg (fun d : Vel →L[ℝ] ℝ => d (ek i)) he.fderiv_eq
lemma Same.lift (h : Same F G) : Same (lap F) (lap G) :=
  fun z hz => Finset.sum_congr rfl fun i _ => ((h.dx i).dx i) z hz

lemma Reg.flow (h : Reg F) (i : Fin 3) : Same (pd i (lap F)) (lap (pd i F)) := by
  intro z hz
  have he : pd i (lap F) z = ∑ j, pd i (pd j (pd j F)) z := by
    change fderiv ℝ (fun y => ∑ j, pd j (pd j F) y) z (ek i) = _
    rw [fderiv_fun_sum (fun j _ => ((h.dx j).dx j).diff hz)]
    simp
    rfl
  rw [he]
  exact Finset.sum_congr rfl fun j _ => ((h.dx j).comm hz i j).trans
    ((Same.dx (F := pd i (pd j F)) (G := pd j (pd i F))
      (fun _ hx => h.comm hx i j) j) _ hz)

lemma Reg.flow₂ (h : Reg F) (i : Fin 3) : Same (pd i (lap (lap F))) (lap (lap (pd i F))) :=
  (h.lift.flow i).trans (h.flow i).lift

end Gravity.QEI.Border

noncomputable section
namespace Gravity.QEI.Border

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff
open Gravity.QEI.Cone Gravity.QEI.Flux Gravity.QEI.Gap Gravity.QEI.Near
open Gravity.QEI.Shell (chart totalMass)
open Gravity.QEI.Both
open Real (sqrt log)
variable {S : Tensor} {o p : Pt} {u v w b a z : Vel} {t s x c L A B r R N : ℝ}
variable {i j k : Fin 3} {n m d l : ℕ} {Ω : Set Vel}
variable {F G H : Vel → ℝ} {α β : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A simultaneous signed test on a compact system of asymptotic coordinates.
The time coordinate is allowed to vanish. -/
structure Frame (X : Type*) [TopologicalSpace X] [CompactSpace X] where
  a : C(X,ℝ)
  b : C(X,Vel)
  T : Fin 4 → Fin 4 → C(X,ℝ)
  symm : ∀ i j, T i j = T j i
  W : C(X,ℝ) →L[ℝ] ℝ
  U : Set Vel
  region : IsOpen U
  zero : 0 ∈ U
  apart : ∀ h ∈ U, ∀ z, b z - a z • h ≠ 0

namespace Frame
variable (P : Frame X)

def y (h : Vel) (z : X) := P.b z - P.a z • h

lemma away (hu : u ∈ P.U) (z : X) : P.y u z ≠ 0 := P.apart u hu z

@[fun_prop] lemma y_cont : Continuous P.y.uncurry := by
  change Continuous (fun q : Vel × X => P.b q.2 - P.a q.2 • q.1)
  exact (P.b.continuous.comp continuous_snd).sub
    ((P.a.continuous.comp continuous_snd).smul continuous_fst)

lemma y_step (u w : Vel) (s : ℝ) (z : X) :
    P.y (u+s • w) z = P.y u z + s • ((-P.a z) • w) := by
  unfold y
  module

def useTest (f : X → ℝ) : C(X,ℝ) := by
  classical
  exact if hc : Continuous f then ⟨f,hc⟩ else 0

omit [CompactSpace X] in
lemma apply_test {f : X → ℝ} (hc : Continuous f) (z : X) : useTest f z = f z := by
  simp [useTest,hc]

def atLine (F : Vel → ℝ) (u : Vel) : C(X,ℝ) := useTest (fun z => F (P.y u z))

lemma at_apply (hf : ∀ y ≠ 0, ContinuousAt F y) (hu : u ∈ P.U) (z : X) :
    P.atLine F u z = F (P.y u z) := by
  apply apply_test
  refine continuous_iff_continuousAt.mpr fun x =>
    (hf _ (P.away hu x)).comp ?_
  exact (P.y_cont.comp (continuous_const.prodMk continuous_id)).continuousAt

lemma reg_apply (hf : Reg F) (hu : u ∈ P.U) (z : X) :
    P.atLine F u z = F (P.y u z) := P.at_apply (fun _ hz => hf.cont hz) hu z

lemma compose (hf : ∀ y ≠ 0, ContinuousAt F y) (hu : u ∈ P.U) (z : X) :
    ContinuousAt (fun q : Vel × X => P.atLine F q.1 q.2) (u,z) := by
  have hc : ContinuousAt (fun q : Vel × X => F (P.y q.1 q.2)) (u,z) :=
    (hf _ (P.away hu z)).tendsto.comp (P.y_cont.tendsto (u,z))
  refine hc.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (P.region.mem_nhds hu)]
    with q hq
  exact (P.at_apply hf hq q.2).symm

lemma coherent (hf : ∀ y ≠ 0, ContinuousAt F y) (hu : u ∈ P.U) :
    ContinuousAt (P.atLine F) u := scalar_cont (P.compose hf hu)

lemma y_path (u : Vel) (i : Fin 3) (z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P.y (u+s • ek i) z) ((-P.a z) • ek i) t := by
  simp only [P.y_step]
  simpa using ((hasDerivAt_id' t).smul_const ((-P.a z) • ek i)).const_add (P.y u z)

lemma point_jet (hf : Reg F) (u : Vel) (i : Fin 3) (z : X)
    (ht : u+t • ek i ∈ P.U) :
    HasDerivAt (fun s : ℝ => P.atLine F (u+s • ek i) z)
      (((-P.a) * P.atLine (pd i F) (u+t • ek i) : C(X,ℝ)) z) t := by
  have he := (hf.diff (P.away ht z)).hasFDerivAt.comp_hasDerivAt t (P.y_path u i z t)
  have hc : Continuous (fun t : ℝ => u + t • ek i) := by fun_prop
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [mul_apply,neg_apply,map_smul,smul_eq_mul]
    rw [P.reg_apply (hf.dx i) ht]
    rfl
  filter_upwards [(hc.tendsto t).eventually (P.region.mem_nhds ht)] with s hs
  exact P.reg_apply hf hs z

lemma along_axis (hf : Reg F) (hu : u ∈ P.U) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => P.atLine F (u+t • ek i))
      ((-P.a) * P.atLine (pd i F) u) 0 := by
  have ht : u+(0:ℝ) • ek i ∈ P.U := by simpa using hu
  have hc : Continuous (fun t : ℝ => u + t • ek i) := by fun_prop
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), u+t • ek i ∈ P.U :=
    (hc.tendsto 0).eventually (P.region.mem_nhds ht)
  let f := fun t : ℝ => P.atLine F (u+t • ek i)
  let g := fun t : ℝ => (-P.a)*P.atLine (pd i F) (u+t • ek i)
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, HasDerivAt (fun s => f s z) (g t z) t :=
    hh.mono fun _ hg z => P.point_jet hf u i z hg
  have hd' : ContinuousAt (fun t : ℝ => P.atLine (pd i F) (u+t • ek i)) 0 :=
    (P.coherent (F := pd i F) (fun _ hz => (hf.dx i).cont hz) ht).tendsto.comp (hc.tendsto 0)
  have hk : ContinuousAt g 0 := (continuousAt_const (y := -P.a)).mul hd'
  have h := scalar_jet (f := f) (g := g) hd hk
  exact h.congr_deriv (by simp [g])

end Frame
end Gravity.QEI.Border
