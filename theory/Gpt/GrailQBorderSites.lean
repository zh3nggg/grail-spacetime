import Gpt.GrailQBorderBoost
import Gpt.GrailQBorderWindow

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

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

structure Lab (S : Tensor) (v : Vel) where
  c : ℝ
  L : ℝ
  r : ℝ
  N : ℝ
  reg : C1 S
  sy : Symmetric S
  law : Conserved S
  out : Outer S c L
  hp : 0 ≤ c
  hl : 0 ≤ L
  valid : v ∈ Patch S
  hn : 1 ≤ N
  hr : 0 < r
  empty : EmptyAt S v r N
  supply : Budget S

lemma closed_sym : IsClosed {H : Form | sym H} := by
  simp only [sym,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

namespace Lab
variable (A : Lab S v)

def sites : Set (Vel × Form) :=
  {z | ‖z.1‖ ≤ A.c+A.L ∧ ‖z.2‖ ≤ 1 ∧ sym z.2 ∧ A.r ≤ norm3 (z.1-v)}

abbrev Points := ↥A.sites

lemma compact : IsCompact A.sites := by
  refine ((isCompact_closedBall (0:Vel) (A.c+A.L)).prod
    (isCompact_closedBall (0:Form) 1)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (show Continuous (fun z : Vel × Form => ‖z.1‖) by fun_prop) (continuous_const (y := A.c+A.L))).inter
      ((isClosed_le (show Continuous (fun z : Vel × Form => ‖z.2‖) by fun_prop) (continuous_const (y := (1:ℝ)))).inter
        ((closed_sym.preimage continuous_snd).inter
          (isClosed_le continuous_const (norm3_cont.comp (continuous_fst.sub continuous_const)))))
  intro z hz
  exact ⟨by simpa using hz.1,by simpa using hz.2.1⟩

instance : CompactSpace A.Points := isCompact_iff_compactSpace.mp A.compact

lemma hv (A : Lab S v) : a2 v < 1 := A.valid.1.1

def source (z : A.Points) := ((1,z.val.1) : Chart)
lemma source_cont : Continuous A.source :=
  continuous_const.prodMk (continuous_fst.comp continuous_subtypeVal)

lemma separated (z : A.Points) : off v 0 (A.source z) ≠ 0 := by
  have hn : z.val.1 - v ≠ 0 := by
    intro he
    have hh := z.property.2.2.2
    rw [he] at hh
    apply A.hr.not_ge
    simpa using hh
  have he := boost_ne A.hv hn
  simpa [map_sub,boost_v A.hv,off_def,place_def,source] using he

def radius (u : Vel) (z : A.Points) := norm3 (off v u (A.source z))

lemma radius_cont : Continuous A.radius.uncurry := by
  have hc : Continuous (fun p : Vel × A.Points =>
      place v (A.source p.2) - tau v (A.source p.2) • p.1) :=
    ((place v).continuous.comp (A.source_cont.comp continuous_snd)).sub
      (((tau v).continuous.comp (A.source_cont.comp continuous_snd)).smul continuous_fst)
  exact norm3_cont.comp hc

lemma radius_pos (z : A.Points) : 0 < A.radius 0 z := by
  unfold radius
  rw [norm3]
  exact Real.sqrt_pos.mpr (a2_strict (A.separated z))

end Lab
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

open Real (exp)
variable {l r u₀ u₁ u₂ k₀ D₀ K δ T Y Z : ℝ} {p q : Chart}

namespace Lab
variable (A : Lab S v)

def eligible (K : ℝ) (u : Vel) :=
  0 < lead v u ∧ speed v u ∈ Patch S ∧
  ∀ z : A.Points, exp (1-K) ≤ A.radius u z ∧ A.radius u z ≤ exp (K-1)

set_option maxHeartbeats 480000 in
lemma fits : ∃ K : ℝ, 2 ≤ K ∧ ∀ᶠ u in 𝓝 (0:Vel), A.eligible K u := by
  have hc : Continuous (A.radius 0) := by
    have hh := A.radius_cont.comp (show Continuous (fun z : A.Points => ((0:Vel),z)) by fun_prop)
    exact hh
  have hl := hc.log (fun z => (A.radius_pos z).ne')
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hl.continuousOn
  let L := |K|+2
  have hh : ∀ᶠ u in 𝓝 (0:Vel), ∀ z, exp (1-L) ≤ A.radius u z ∧ A.radius u z ≤ exp (L-1) := by
    refine tube (p := fun p : Vel × A.Points =>
      exp (1-L) ≤ A.radius p.1 p.2 ∧ A.radius p.1 p.2 ≤ exp (L-1)) ?_
    intro z
    have hg : |log (A.radius 0 z)| ≤ K := hK z (mem_univ _)
    have hu : exp (1-L) < A.radius 0 z := by
      rw [←Real.log_lt_log_iff (Real.exp_pos _) (A.radius_pos _),Real.log_exp]
      unfold L
      linarith [le_abs_self K,(abs_le.mp hg).1]
    have hv : A.radius 0 z < exp (L-1) := by
      rw [←Real.log_lt_log_iff (A.radius_pos _) (Real.exp_pos _),Real.log_exp]
      unfold L
      linarith [le_abs_self K,(abs_le.mp hg).2]
    filter_upwards [(A.radius_cont.tendsto (0,z)).eventually
      (Ioo_mem_nhds hu hv)] with p hp
    exact ⟨hp.1.le,hp.2.le⟩
  have hs : speed v 0 ∈ Patch S := by simpa [speed_zero] using A.valid
  have hu : 0 < lead v 0 := by simp [lead_zero]
  refine ⟨L,le_add_of_nonneg_left (abs_nonneg _),?_⟩
  filter_upwards [hh,(speed_cont v).eventually ((patch_open S).mem_nhds hs),
    (lead_cont v).continuousAt.eventually (lt_mem_nhds hu)] with u he ha hb
  exact ⟨hb,ha,he⟩

structure Guard where
  K : ℝ
  large : 2 ≤ K
  central : ∀ᶠ u in 𝓝 (0:Vel), A.eligible K u

lemma guarded : Nonempty A.Guard := by
  obtain ⟨K,hK,he⟩ := A.fits
  exact ⟨K,hK,he⟩

def tp (i j : Fin 4) : C(A.Points,ℝ) :=
  ⟨fun z => heat v z.val.2 i j, by unfold heat cross; fun_prop⟩

namespace Guard
variable {A} (G : A.Guard)
def allowed := interior {u | A.eligible G.K u}
lemma center : 0 ∈ G.allowed := mem_interior_iff_mem_nhds.mpr G.central
lemma fit (hu : u ∈ G.allowed) : A.eligible G.K u := interior_subset hu
lemma free (hu : u ∈ G.allowed) (z : A.Points) : off v u (A.source z) ≠ 0 := by
  have hx := (Real.exp_pos _).trans_le ((G.fit hu).2.2 z).1
  unfold radius at hx
  intro he
  rw [he] at hx
  simp at hx

def frame (W : C(A.Points,ℝ) →L[ℝ] ℝ) : Frame A.Points where
  a := ⟨fun z => tau v (A.source z), (tau v).continuous.comp A.source_cont⟩
  b := ⟨fun z => place v (A.source z), (place v).continuous.comp A.source_cont⟩
  T := A.tp
  symm := fun i j => ContinuousMap.ext fun z => heat_flip z.property.2.2.1 v i j
  W := W
  U := G.allowed
  region := isOpen_interior
  zero := G.center
  apart := fun _ h z => G.free h z

end Guard
end Lab
end Gravity.QEI.Border
