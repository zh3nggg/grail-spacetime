import Gpt.GrailQBorderTransport
import Gpt.GrailQBorderProjection

/-! Quadratic dependence of the logarithmic angular averages on the test
direction. This uses all nearby ray directions and no derivative of the field. -/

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

namespace Frame
variable (P : Frame X)

def read (F : Vel → ℝ) (u : Vel) := P.W (P.ray u * P.atLine F u)

def Angular := ∀ u ∈ P.U, ∀ F, ContinuousOff F → Hom F → P.read F u = 0

lemma read_add (hf : ContinuousOff F) (hg : ContinuousOff G) (hu : u ∈ P.U) :
    P.read (fun z => F z + G z) u = P.read F u + P.read G u := by
  have he : P.atLine (fun z => F z+G z) u = P.atLine F u + P.atLine G u := by
    ext z
    rw [add_apply,P.at_apply hf hu,P.at_apply hg hu]
    exact P.at_apply (fun x hx => (hf x hx).add (hg x hx)) hu z
  rw [read,he,mul_add,map_add]
  rfl

lemma reads (ha : P.Angular) (hu : u ∈ P.U) (k : Fin 3) (w : Vel) (he : 0 < x) :
    P.read (cover k w x) u = P.read ell u := by
  have ht := ha u hu _ (fun z hz => (cover_cont k w he z hz).sub (ell_cont z hz))
    (cover_hom k w he)
  have heq : P.atLine (cover k w x - ell) u =
      P.atLine (cover k w x) u - P.atLine ell u := by
    ext z
    rw [sub_apply,P.at_apply (cover_cont k w he) hu,P.at_apply ell_cont hu]
    exact P.at_apply (fun y hy => (cover_cont k w he y hy).sub (ell_cont y hy)) hu z
  rw [read,heq,mul_sub,map_sub] at ht
  exact sub_eq_zero.mp ht

def term (k : Fin 3) (u w : Vel) (ε t : ℝ) :=
  P.ray (u+t • w)*(P.atLine (cover k w ε) (u+t • w)-P.atLine (cover k w ε) u)

def error (k : Fin 3) (u w : Vel) (ε : ℝ) :=
  P.term k u w ε 2 - (3:ℝ) • P.term k u w ε 1 + (3:ℝ) • P.term k u w ε 0 -
    P.term k u w ε (-1)

def residue (u w : Vel) :=
  P.read ell (u+(2:ℝ) • w) - 3*P.read ell (u+(1:ℝ) • w) +
    3*P.read ell (u+(0:ℝ) • w) - P.read ell (u+(-1:ℝ) • w)

def Spoke (P : Frame X) (u w : Vel) := ∀ a ∈ spots, u + a • w ∈ P.U

lemma Spoke.center (h : P.Spoke u w) : u ∈ P.U := by
  simpa only [zero_smul,add_zero] using h 0 (by simp [spots])

lemma realized (ha : P.Angular) (hs : P.Spoke u w) (k : Fin 3) (he : 0 < x) :
    P.W (P.error k u w x) = P.residue u w := by
  have ht (t : ℝ) (hr : t ∈ spots) : P.W (P.term k u w x t) =
      P.read ell (u+t • w) - P.W (P.ray (u+t • w) * P.atLine (cover k w x) u) := by
    rw [term,mul_sub,map_sub,←P.reads ha (hs t hr) k w he]
    rfl
  let f := fun t : ℝ => P.ray (u+t • w) * P.atLine (cover k w x) u
  have hf : f 2 - (3:ℝ) • f 1 + (3:ℝ) • f 0 - f (-1) = 0 := by
    ext z
    simp only [f,sub_apply,add_apply,smul_apply,smul_eq_mul,mul_apply,zero_apply]
    have hh := P.ray_quadratic u w z
    unfold Third at hh
    linear_combination P.atLine (cover k w x) u z * hh
  have hz := congrArg P.W hf
  simp only [f,map_sub,map_add,map_smul,map_zero,smul_eq_mul] at hz
  simp only [error,map_sub,map_add,map_smul,smul_eq_mul,residue,
    ht 2 (by simp [spots]),ht 1 (by simp [spots]),ht 0 (by simp [spots]),ht (-1) (by simp [spots])]
  linarith only [hz]

end Frame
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

namespace Frame
variable (P : Frame X)

lemma pole_y (k : Fin 3) (u w : Vel) (t : ℝ) (z : X) :
    pole k w (P.y (u+t • w) z) = pole k w (P.y u z) := by
  rw [P.y_step,smul_smul,pole_step]

lemma read_cont (hu : u ∈ P.U) : ContinuousAt (P.read ell) u :=
  P.W.continuous.continuousAt.comp (P.ray_cont.continuousAt.mul (P.coherent ell_cont hu))

lemma residue_cont (hs : P.Spoke u w) : ContinuousAt (P.residue u) w := by
  have hc (t : ℝ) (ht : t ∈ spots) :
      ContinuousAt (fun v => P.read ell (u+t • v)) w := by
    have hh : Continuous (fun v => u+t • v) := by fun_prop
    have he := (P.read_cont (hs t ht)).tendsto.comp (hh.tendsto w)
    exact he
  exact ((hc 2 (by simp [spots])).sub
    (continuousAt_const.mul (hc 1 (by simp [spots])))).add
      (continuousAt_const.mul (hc 0 (by simp [spots]))) |>.sub
        (hc (-1) (by simp [spots]))

def limit (u v : Vel) (t : ℝ) :=
  ‖P.ray (u+t • v)‖ * (‖P.atLine ell (u+t • v)‖+‖P.atLine ell u‖)

lemma limit_cont (hs : P.Spoke u w) (ht : t ∈ spots) :
    ContinuousAt (fun v => P.limit u v t) w := by
  have hh : Continuous (fun v => u+t • v) := by fun_prop
  have hc : ContinuousAt (fun v => P.atLine ell (u+t • v)) w :=
    by
      have he := (P.coherent ell_cont (hs t ht)).tendsto.comp (hh.tendsto w)
      exact he
  exact ((P.ray_cont.comp hh).continuousAt.norm).mul (hc.norm.add continuousAt_const)

lemma term_bound (hs : P.Spoke u w) (ht : t ∈ spots) (he : 0 < x)
    (k : Fin 3) (z : X) : |P.term k u w x t z| ≤ P.limit u w t := by
  rw [term,mul_apply,sub_apply,P.at_apply (cover_cont k w he) (hs t ht),
    P.at_apply (cover_cont k w he) (Spoke.center P hs),abs_mul]
  have hk (r : ℝ) (hr : r ∈ spots) :
      |ell (P.y (u+r • w) z)| ≤ ‖P.atLine ell (u+r • w)‖ := by
    rw [←P.at_apply ell_cont (hs r hr),←Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  have hx : |ell (P.y u z)| ≤ ‖P.atLine ell u‖ := by
    simpa using hk 0 (by simp [spots])
  have ha := cover_lip he (P.away (hs t ht) z) (P.away (Spoke.center P hs) z)
    (P.pole_y k u w t z)
  refine mul_le_mul ?_ (ha.trans ((abs_sub ..).trans (add_le_add (hk t ht) hx)))
    (abs_nonneg _) (norm_nonneg _)
  rw [←Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm _ _

lemma term_off (hs : P.Spoke u w) (ht : t ∈ spots) (z : X)
    (hp : 0 < pole k w (P.y u z)) :
    ∀ᶠ p : ℝ × X in 𝓝 (0,z), 0 < p.1 → P.term k u w p.1 t p.2 = 0 := by
  have hh (r : ℝ) : ∀ᶠ p : ℝ × X in 𝓝 (0,z),
      p.1*a2 (P.y (u+r • w) p.2) < pole k w (P.y u p.2) := by
    have hc (q) : Continuous (fun p : ℝ × X => P.y q p.2) :=
      P.y_cont.comp (continuous_const.prodMk continuous_snd)
    exact (isOpen_lt (continuous_fst.mul (a2_cont.comp (hc _)))
      ((pole_cont k w).comp (hc u))).mem_nhds (by simpa using hp)
  have hh₀ : ∀ᶠ p : ℝ × X in 𝓝 (0,z),
      p.1*a2 (P.y u p.2) < pole k w (P.y u p.2) := by simpa using hh 0
  filter_upwards [hh t,hh₀] with p ha hb he
  rw [term,mul_apply,sub_apply,P.at_apply (cover_cont k w he) (hs t ht),
    P.at_apply (cover_cont k w he) (Spoke.center P hs),cover,cover,P.pole_y,
    max_eq_left ha.le,max_eq_left hb.le,sub_self,mul_zero]

end Frame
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

namespace Frame
variable (P : Frame X)

lemma error_off (hs : P.Spoke u w) (z : X) (hp : 0 < pole k w (P.y u z)) :
    ∀ᶠ p : ℝ × X in 𝓝 (0,z), 0 < p.1 → P.error k u w p.1 p.2 = 0 := by
  filter_upwards [P.term_off hs (by simp [spots] : (2:ℝ) ∈ spots) z hp,
    P.term_off hs (by simp [spots] : (1:ℝ) ∈ spots) z hp,
    P.term_off hs (by simp [spots] : (0:ℝ) ∈ spots) z hp,
    P.term_off hs (by simp [spots] : (-1:ℝ) ∈ spots) z hp] with p ha hb hc hd he
  simp [error,ha he,hb he,hc he,hd he]

lemma error_bound (hs : P.Spoke u w) (hu : ∀ t ∈ spots, P.limit u w t ≤ B)
    (k : Fin 3) (he : 0 < x) (z : X) : |P.error k u w x z| ≤ 8*B := by
  have hh (t) (ht : t ∈ spots) : |P.term k u w x t z| ≤ B :=
    (P.term_bound hs ht he k z).trans (hu t ht)
  have ha := abs_le.mp (hh 2 (by simp [spots]))
  have hb := abs_le.mp (hh 1 (by simp [spots]))
  have hc := abs_le.mp (hh 0 (by simp [spots]))
  have hd := abs_le.mp (hh (-1) (by simp [spots]))
  simp only [error,sub_apply,add_apply,smul_apply,smul_eq_mul,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

lemma uniform_error (hs : P.Spoke u w) :
    ∃ B, 0 < B ∧ ∀ᶠ v in 𝓝 w, P.Spoke u v ∧
      ∀ k, ∀ ε > 0, ∀ z, |P.error k u v ε z| ≤ B := by
  let C := (∑ t ∈ spots_finite.toFinset, |P.limit u w t|)+1
  have hc : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one
  have hh : ∀ᶠ v in 𝓝 w, ∀ t ∈ spots, u+t • v ∈ P.U ∧ P.limit u v t ≤ C := by
    refine (eventually_all_finite spots_finite).mpr fun t ht => ?_
    have he : P.limit u w t < C := ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun t => |P.limit u w t|) (fun _ _ => abs_nonneg _)
        (spots_finite.mem_toFinset.mpr ht))).trans_lt (lt_add_one _)
    have ht' : Continuous (fun v => u+t • v) := by fun_prop
    exact ((ht'.tendsto w).eventually (P.region.mem_nhds (hs t ht))).and
      ((P.limit_cont hs ht).eventually (ge_mem_nhds he))
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [hh] with v hv
  have h₀ : P.Spoke u v := fun t ht => (hv t ht).1
  exact ⟨h₀,fun k _ he z => P.error_bound h₀ (fun t ht => (hv t ht).2) k he z⟩

lemma no_sign (ha : P.Angular) (hs : P.Spoke u w) {s : ℝ}
    (hw : w ≠ 0) (hy : 0 < s*P.residue u w) : False := by
  obtain ⟨B,hB,hb⟩ := P.uniform_error hs
  let α := s*P.residue u w/2
  have hp : 0 < α := half_pos hy
  let W := s • P.W
  obtain ⟨N,hN⟩ := exists_nat_gt (‖W‖*B/α)
  have he : ∀ᶠ v in 𝓝 w, α ≤ s*P.residue u v :=
    (continuousAt_const.mul (P.residue_cont hs)).eventually (le_mem_nhds (half_lt_self hy))
  obtain ⟨k,f,hf,hh⟩ := varied w hw (hb.and he) N
  refine no_pack W hp hB.le hN (fun i => P.error k u (f i)) ?_
    (fun i => (hf i).1.2 k) ?_
  · intro i ε hε
    change α ≤ s*P.W (P.error k u (f i) ε)
    rw [P.realized ha (hf i).1.1 k hε]
    exact (hf i).2
  intro z i j hij
  rcases hh i j hij (P.y u z) (P.away (Spoke.center P hs) z) with hi|hj
  · exact (P.error_off (hf i).1.1 z hi).mono fun _ he ht => Or.inl (he ht)
  exact (P.error_off (hf j).1.1 z hj).mono fun _ he ht => Or.inr (he ht)

theorem angular_log (ha : P.Angular) : Van P.U 3 (P.read ell) := by
  apply Pure.van _ P.region
  intro u w hs
  by_cases hw : w = 0
  · subst w
    simp only [Third,smul_zero,add_zero]
    ring
  change P.residue u w = 0
  rcases lt_trichotomy 0 (P.residue u w) with hu|hu|hu
  · exact (P.no_sign ha hs (s := 1) hw (by linarith)).elim
  · exact hu.symm
  exact (P.no_sign ha hs (s := -1) hw (by linarith)).elim

end Frame
end Gravity.QEI.Border
