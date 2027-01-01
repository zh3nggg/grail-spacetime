import Gpt.GravityPointTransverse
import Gpt.GravityPointSlack

/-!
Arbitrary endpoint perturbations, including transverse motion.
The only strict assumption is a positive vertical allowance on
the given path. No restriction is imposed on intervening foci.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {S : Set (FieldVec n)} {D : ℝ → Mat n} {x y : Record S}
  {p q : Point n} {δ : ℝ}

def verticalShift (p : Point n) (b : ℝ) := co (p u) (p v+b) (trans p)

def glideData (p q : Point n) (z : Point n × Point n) : Glide n :=
  let c := (z.2 u-z.1 u)/(q u-p u)
  let H := (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))
  let m := (z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)))/(q u-p u)
  ((c,z.1 u - c * p u,m),H,trans z.1 - trans p - p u • H)

theorem glideData_cont (h : p u < q u) (r s : ℝ) :
    ContinuousAt (glideData p q) (verticalShift p r,verticalShift q s) := by
  have hc : Continuous (trans (n := n)) := continuous_pi fun i => continuous_apply (w i)
  have he : Continuous (fun z : Point n × Point n => trans z.1) := hc.comp continuous_fst
  have hf : Continuous (fun z : Point n × Point n => trans z.2) := hc.comp continuous_snd
  have ht : Continuous (fun z : Point n × Point n =>
      (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))) :=
    (continuous_const (y := (q u-p u)⁻¹)).smul
      ((hf.sub he).sub (continuous_const (y := trans q-trans p)))
  have h₀ : (verticalShift q s u - verticalShift p r u) / (q u-p u) ≠ 0 := by
    change (q u-p u)/(q u-p u) ≠ 0
    rw [div_self (sub_pos.mpr h).ne']
    exact one_ne_zero
  have hw := (ht.dotProduct (continuous_const (y := trans q-trans p)))
  unfold glideData
  fun_prop (disch := assumption)

theorem glideData_base (h : p u < q u) (r s : ℝ) :
    glideData p q (verticalShift p r,verticalShift q s) =
      ((1,0,(s-r)/(q u-p u)),0,0) := by
  simp [glideData,verticalShift,co,trans_co,div_self (sub_pos.mpr h).ne']
  ring

theorem glideData_exact (h : p u < q u) (z : Point n × Point n) :
    ∃ b, glide (glideData p q z) b p = z.1 ∧ glide (glideData p q z) b q = z.2 := by
  let c := (z.2 u-z.1 u)/(q u-p u)
  let d := z.1 u - c*p u
  let H := (q u-p u)⁻¹ • (trans z.2-trans z.1-(trans q-trans p))
  let X := trans z.1 - trans p - p u • H
  let m := (z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)))/(q u-p u)
  let b := z.1 v-c⁻¹*(p v + H ⬝ᵥ trans p)-m*p u
  have hc : c*(q u-p u) = z.2 u-z.1 u := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have hm : m*(q u-p u) = z.2 v-z.1 v - c⁻¹*(q v - p v + H ⬝ᵥ (trans q-trans p)) :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  rw [dotProduct_sub] at hm
  have hh : (q u-p u) • H = trans z.2-trans z.1-(trans q-trans p) :=
    smul_inv_smul₀ (sub_pos.mpr h).ne' _
  rw [sub_smul] at hh
  have hx : trans q + q u • H + X = trans z.2 := by
    unfold X
    calc
      _ = trans q + (q u • H - p u • H) + trans z.1 - trans p := by abel
      _ = _ := by rw [hh]; abel
  refine ⟨b,?_⟩
  change glide ((c,d,m),H,X) b p = z.1 ∧ glide ((c,d,m),H,X) b q = z.2
  rw [glide_eq,glide_eq,show c*p u+d = z.1 u by unfold d; ring,
    show c⁻¹*(p v + H ⬝ᵥ trans p)+m*p u+b = z.1 v by unfold b; ring,
    show trans p+p u • H+X = trans z.1 by unfold X; abel,
    show c*q u+d = z.2 u by unfold d; linarith,
    show c⁻¹*(q v + H ⬝ᵥ trans q)+m*q u+b = z.2 v by unfold b; linarith,hx,
    co_trans,co_trans]
  exact ⟨rfl,rfl⟩

theorem Reach.robust (h : Reach (g D) p q) (hd : Continuous D)
    (hu : p u < q u) {r s : ℝ} (hs : r < s) :
    ∀ᶠ z : Point n × Point n in 𝓝 (verticalShift p r,verticalShift q s), Reach (g D) z.1 z.2 := by
  have ht := (glideData_cont hu r s).tendsto
  rw [glideData_base hu] at ht
  have hm := div_pos (sub_pos.mpr hs) (sub_pos.mpr hu)
  filter_upwards [ht.eventually (h.glide hd hm)] with z hz
  obtain ⟨b,hp,hq⟩ := glideData_exact hu z
  exact hp ▸ hq ▸ hz b

def coordinates (n : ℕ) : (FieldVec n × Label) ≃ₜ Point n where
  toFun := fun z => atLabel z.1 z.2
  invFun := fun p => (trans p,(p u,p v))
  left_inv := fun _ => rfl
  right_inv := co_trans
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i with
    | u => exact continuous_snd.fst
    | v => exact continuous_snd.snd
    | w i => exact (continuous_apply i).comp continuous_fst
  continuous_invFun := (continuous_pi fun i => continuous_apply (w i)).prodMk
    ((continuous_apply u).prodMk (continuous_apply v))

theorem event_embedding (S : Set (FieldVec n)) :
    Topology.IsEmbedding (event (S := S)) :=
  (coordinates n).isEmbedding.comp (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.id)

theorem event_cont (S : Set (FieldVec n)) : Continuous (event (S := S)) :=
  (event_embedding S).continuous

theorem observedOrder.robust_left (h : observedOrder D x y) (hd : Continuous D)
    (hu : mu x < mu y) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 x, observedOrder D z (elevate y δ) := by
  have hh := Reach.robust h hd hu hδ
  have hp : verticalShift (event x) 0 = event x := by rw [verticalShift,add_zero,co_trans]
  rw [hp] at hh
  exact ((event_cont S).continuousAt.tendsto.prodMk_nhds tendsto_const_nhds).eventually hh

theorem observedOrder.robust_right (h : observedOrder D x y) (hd : Continuous D)
    (hu : mu x < mu y) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 y, observedOrder D (elevate x (-δ)) z := by
  have hh := Reach.robust h hd hu (neg_lt_zero.mpr hδ)
  have hp : verticalShift (event y) 0 = event y := by rw [verticalShift,add_zero,co_trans]
  rw [hp] at hh
  exact (tendsto_const_nhds.prodMk_nhds (event_cont S).continuousAt.tendsto).eventually hh

end Gravity.Plane
