import Gpt.GrailQBandTheorem

/-! Local finite differences for the logarithmic angular test. A directional
cubic difference is converted to mixed differences on a small 5 by 5 grid. -/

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
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def diffs : (n : ℕ) → (Vel → ℝ) → Vel → (Fin n → Vel) → ℝ
  | 0,F,x,_ => F x
  | n+1,F,x,h => diffs n F (x+h 0) (Fin.tail h) - diffs n F x (Fin.tail h)

def Van (Ω : Set Vel) (n : ℕ) (F : Vel → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ᶠ h in 𝓝 (0:Fin n → Vel), diffs n F x h = 0

def Along (Ω : Set Vel) (F G : Vel → ℝ) (w : Vel) : Prop :=
  ∀ x ∈ Ω, HasDerivAt (fun t : ℝ => F (x+t • w)) (G x) 0

lemma shift_add (F G : Vel → ℝ) (n : ℕ) (x : Vel) (h : Fin n → Vel) :
    diffs n (fun u => F u + G u) x h = diffs n F x h + diffs n G x h := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diffs,ih];ring

lemma shift_smul (F : Vel → ℝ) (r : ℝ) (n : ℕ) (x : Vel) (h : Fin n → Vel) :
    diffs n (fun u => r * F u) x h = r * diffs n F x h := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [diffs,ih,mul_sub]

lemma Van.plus (h : Van Ω n F) (h' : Van Ω n G) : Van Ω n (fun x => F x+G x) := by
  intro x hx
  filter_upwards [h x hx,h' x hx] with y hy hz
  rw [shift_add,hy,hz,zero_add]

lemma Van.scale (h : Van Ω n F) (r : ℝ) : Van Ω n (fun x => r*F x) := by
  intro x hx
  filter_upwards [h x hx] with y hy
  rw [shift_smul,hy,mul_zero]

lemma Van.flip (h : Van Ω n F) : Van Ω n (fun x => -F x) := by
  simpa only [neg_one_mul] using h.scale (-1)

lemma Van.of_eq (ho : IsOpen Ω) (h : Van Ω n F) (he : ∀ x ∈ Ω, G x = F x) :
    Van Ω n G := by
  have hh (n : ℕ) (x : Vel) (hx : x ∈ Ω) :
      ∀ᶠ z : Vel × (Fin n → Vel) in 𝓝 (x,0),
        diffs n G z.1 z.2 = diffs n F z.1 z.2 := by
    induction n with
    | zero =>
      filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds hx)]
        with z hz
      exact he _ hz
    | succ n ih =>
      have h₁ : Continuous (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1+z.2 0, Fin.tail z.2)) :=
        (continuous_fst.add ((continuous_apply _).comp continuous_snd)).prodMk
          (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)
      have h₂ : Continuous (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1, Fin.tail z.2)) :=
        continuous_fst.prodMk
          (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)
      have h₁' : Tendsto (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1+z.2 0, Fin.tail z.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
        simpa only [Pi.zero_apply,add_zero,show Fin.tail (0:Fin (n+1) → Vel)=0 from rfl]
          using h₁.tendsto (x,0)
      filter_upwards [h₁'.eventually ih,(h₂.tendsto (x,0)).eventually ih] with z h₁ h₂
      exact congrArg₂ (·-·) h₁ h₂
  intro x hx
  have ht : Continuous (fun z : Fin n → Vel => (x,z)) := continuous_const.prodMk continuous_id
  filter_upwards [(ht.tendsto 0).eventually (hh n x hx),h x hx] with z hz ht
  exact hz.trans ht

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
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma Along.diffs (ho : IsOpen Ω) (he : Along Ω F G w)
    (n : ℕ) {x : Vel} (hx : x ∈ Ω) :
    ∀ᶠ h in 𝓝 (0:Fin n → Vel),
      HasDerivAt (fun t : ℝ => Border.diffs n F (x+t • w) h)
        (Border.diffs n G x h) 0 := by
  have hh (n : ℕ) (x : Vel) (hx : x ∈ Ω) :
      ∀ᶠ z : Vel × (Fin n → Vel) in 𝓝 (x,0),
        HasDerivAt (fun t : ℝ => Border.diffs n F (z.1+t • w) z.2)
          (Border.diffs n G z.1 z.2) 0 := by
    induction n with
    | zero =>
      filter_upwards [continuous_fst.continuousAt.eventually (ho.mem_nhds hx)]
        with z hz
      exact he _ hz
    | succ n ih =>
      have h₁ : Continuous (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1+z.2 0, Fin.tail z.2)) :=
        (continuous_fst.add ((continuous_apply _).comp continuous_snd)).prodMk
          (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)
      have h₂ : Continuous (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1, Fin.tail z.2)) :=
        continuous_fst.prodMk
          (continuous_pi fun i : Fin n => (continuous_apply i.succ).comp continuous_snd)
      have h₁' : Tendsto (fun z : Vel × (Fin (n+1) → Vel) =>
          (z.1+z.2 0, Fin.tail z.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
        simpa only [Pi.zero_apply,add_zero,show Fin.tail (0:Fin (n+1) → Vel)=0 from rfl]
          using h₁.tendsto (x,0)
      filter_upwards [h₁'.eventually ih,(h₂.tendsto (x,0)).eventually ih] with z h₁ h₂
      change HasDerivAt (fun t : ℝ => Border.diffs n F (z.1+z.2 0+t • w) (Fin.tail z.2)) _ _ at h₁
      simpa only [Border.diffs,add_right_comm z.1 (z.2 0)] using! h₁.sub h₂
  have ht : Continuous (fun z : Fin n → Vel => (x,z)) :=
    continuous_const.prodMk continuous_id
  exact (ht.tendsto 0).eventually (hh n x hx)

lemma Van.drop (ho : IsOpen Ω) (hh : Van Ω (n+1) F) (hd : Along Ω F G w) :
    Van Ω n G := by
  intro x hx
  let g := fun z : (Fin n → Vel) × ℝ => (Fin.cons (z.2 • w) z.1 : Fin (n+1) → Vel)
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => simp only [g,Fin.cons_zero];fun_prop
    | succ i => simp only [g,Fin.cons_succ];fun_prop
  have hg : g (0,0) = 0 := by
    ext i
    cases i using Fin.cases <;> simp [g]
  have he := hc.tendsto (0,0)
  rw [hg] at he
  filter_upwards [(he.eventually (hh x hx)).curry_nhds,hd.diffs ho n hx] with h hh' hu
  have hk : (fun t : ℝ => diffs n F (x+t • w) h) =ᶠ[𝓝 0] fun _ => diffs n F x h := by
    filter_upwards [hh'] with t ht
    simpa only [g,diffs,Fin.cons_zero,Fin.tail_cons,sub_eq_zero] using ht
  exact hu.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hk)

lemma Van.zero_iff : Van Ω 0 F ↔ ∀ x ∈ Ω, F x = 0 := by
  constructor
  · intro h x hx
    exact (h x hx).self_of_nhds
  intro h x hx
  exact Eventually.of_forall fun _ => h x hx

lemma Van.reduce (ho : IsOpen Ω) (hh : Van Ω (3-n) F) (hd : Along Ω F G w) :
    Van Ω (3-(n+1)) G := by
  by_cases hn : n < 3
  · rw [show 3-n=3-(n+1)+1 by omega] at hh
    exact hh.drop ho hd
  rw [show 3-n=0 by omega,Van.zero_iff] at hh
  rw [show 3-(n+1)=0 by omega,Van.zero_iff]
  intro x hx
  have hc : Continuous (fun t : ℝ => x+t • w) := by fun_prop
  have ha := hc.tendsto 0
  rw [zero_smul,add_zero] at ha
  have he : (fun t : ℝ => F (x+t • w)) =ᶠ[𝓝 0] fun _ => 0 :=
    (ha.eventually (ho.mem_nhds hx)).mono fun _ ht => hh _ ht
  exact (hd x hx).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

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
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def spots : Set ℝ := {-2,-1,0,1,2}

def Third (f : ℝ → ℝ) :=
  f 2 - 3*f 1 + 3*f 0 - f (-1) = 0

def Pure (Ω : Set Vel) (F : Vel → ℝ) :=
  ∀ x w : Vel, (∀ a ∈ spots, x + a • w ∈ Ω) → Third (fun a => F (x+a • w))

def second (F : Vel → ℝ) (x w : Vel) := F (x+w) - 2*F x + F (x-w)

lemma opposite {a : ℝ} (h : a ∈ spots) : -a ∈ spots := by
  simp [spots] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [spots]

lemma Pure.back (hh : Pure Ω F) {x w : Vel} (hs : ∀ a ∈ spots, x+a • w ∈ Ω) :
    Third (fun a => F (x+(-a) • w)) := by
  simpa only [smul_neg,neg_smul] using
    hh x (-w) (fun a ha => by simpa only [smul_neg,neg_smul] using hs _ (opposite ha))

lemma grid (f : ℝ → ℝ → ℝ)
    (hx : ∀ j ∈ spots, Third (fun i => f i j))
    (hx' : ∀ j ∈ spots, Third (fun i => f (-i) j))
    (hy : ∀ i ∈ spots, Third (f i))
    (hy' : ∀ i ∈ spots, Third (fun j => f i (-j)))
    (hp : Third (fun i => f i i))
    (hp' : Third (fun i => f (-i) (-i)))
    (hm : Third (fun i => f i (-i)))
    (hm' : Third (fun i => f (-i) i)) :
    f 1 1-2*f 1 0+f 1 (-1) = f 0 1-2*f 0 0+f 0 (-1) := by
  have hw (i : ℝ) (hi : i ∈ spots) :
      f i 2-2*f i 0+f i (-2)=4*(f i 1-2*f i 0+f i (-1)) := by
    have hu := hy i hi
    have hv := hy' i hi
    simp only [Third,neg_neg,neg_zero] at hu hv
    linarith only [hu,hv]
  have h₀ : (0:ℝ) ∈ spots := by simp [spots]
  have h₁ : (1:ℝ) ∈ spots := by simp [spots]
  have h₂ : (2:ℝ) ∈ spots := by simp [spots]
  have a₀ := hx _ h₀
  have a₁ := hx _ h₁
  have a₂ := hx _ (opposite h₁)
  have b₀ := hx' _ h₀
  have b₁ := hx' _ h₁
  have b₂ := hx' _ (opposite h₁)
  simp only [Third,neg_neg,neg_zero] at a₀ a₁ a₂ b₀ b₁ b₂ hp hp' hm hm'
  linarith only [a₀,a₁,a₂,b₀,b₁,b₂,hp,hp',hm,hm',hw _ h₂,hw _ (opposite h₂)]

lemma Pure.step (hh : Pure Ω F) {x u v : Vel}
    (hs : ∀ i ∈ spots, ∀ j ∈ spots, x+i • u+j • v ∈ Ω) :
    second F (x+u) v = second F x v := by
  let f := fun i j : ℝ => F (x+i • u+j • v)
  have hx (j : ℝ) (hj : j ∈ spots) (i : ℝ) (hi : i ∈ spots) :
      x+j • v+i • u ∈ Ω := by rw [add_right_comm]; exact hs i hi j hj
  have hp (i : ℝ) (hi : i ∈ spots) : x+i • (u+v) ∈ Ω := by
    rw [smul_add,←add_assoc]
    exact hs i hi i hi
  have hm (i : ℝ) (hi : i ∈ spots) : x+i • (u-v) ∈ Ω := by
    simpa only [smul_add,smul_neg,sub_eq_add_neg,neg_smul,neg_add,add_assoc] using hs i hi _ (opposite hi)
  have he : f 1 1-2*f 1 0+f 1 (-1) = f 0 1-2*f 0 0+f 0 (-1) := by
    apply grid f
    · exact fun j hj => by simpa only [add_right_comm x (_ • v)] using hh _ _ (hx j hj)
    · exact fun j hj => by simpa only [add_right_comm x (_ • v)] using hh.back (hx j hj)
    · exact fun i hi => hh _ _ (hs i hi)
    · exact fun i hi => hh.back (hs i hi)
    · simpa only [smul_add,←add_assoc] using hh _ _ hp
    · simpa only [smul_add,←add_assoc] using hh.back hp
    · simpa only [f,smul_add,smul_neg,sub_eq_add_neg,neg_smul,neg_add,add_assoc] using hh _ _ hm
    · simpa only [f,smul_add,smul_neg,sub_eq_add_neg,neg_smul,neg_add,neg_neg,add_assoc] using hh.back hm
  simpa only [second,f,one_smul,neg_smul,zero_smul,add_zero,sub_eq_add_neg] using he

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
variable {F G H : Vel → ℝ} {α β y : ℝ}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

lemma spots_finite : spots.Finite := by simp [spots]

lemma Pure.local_second (hh : Pure Ω F) (ho : IsOpen Ω) {x : Vel} (hx : x ∈ Ω) :
    ∀ᶠ z : Vel × Vel × Vel in 𝓝 (x,0,0),
      second F (z.1+z.2.1) z.2.2 = second F z.1 z.2.2 := by
  have he : ∀ᶠ z : Vel × Vel × Vel in 𝓝 (x,0,0), ∀ i ∈ spots, ∀ j ∈ spots,
      z.1+i • z.2.1+j • z.2.2 ∈ Ω := by
    refine (eventually_all_finite spots_finite).mpr fun i _ =>
      (eventually_all_finite spots_finite).mpr fun j _ => ?_
    have ht : Continuous (fun z : Vel × Vel × Vel => z.1+i • z.2.1+j • z.2.2) :=
      by fun_prop
    exact (ht.tendsto (x,0,0)).eventually (ho.mem_nhds (by simpa using hx))
  exact he.mono fun _ hz => hh.step hz

lemma corners (F : Vel → ℝ) (x u v : Vel) :
    F (x+u+v)-F (x+u)-(F (x+v)-F x) =
      second F (x+(2:ℝ)⁻¹ • (u+v)) ((2:ℝ)⁻¹ • (u+v)) -
        second F (x+(2:ℝ)⁻¹ • (u+v)) ((2:ℝ)⁻¹ • (u-v)) := by
  unfold second
  rw [show x+(2:ℝ)⁻¹ • (u+v) + (2:ℝ)⁻¹ • (u+v) = x+u+v by module,
    add_sub_cancel_right,
    show x+(2:ℝ)⁻¹ • (u+v) + (2:ℝ)⁻¹ • (u-v) = x+u by module,
    show x+(2:ℝ)⁻¹ • (u+v) - (2:ℝ)⁻¹ • (u-v) = x+v by module]
  ring

lemma Pure.van (hh : Pure Ω F) (ho : IsOpen Ω) : Van Ω 3 F := by
  intro x hx
  let m := fun z : Fin 3 → Vel => (2:ℝ)⁻¹ • (z 1+z 2)
  let d := fun z : Fin 3 → Vel => (2:ℝ)⁻¹ • (z 1-z 2)
  have hc : Continuous m := by unfold m;fun_prop
  have hd : Continuous d := by unfold d;fun_prop
  have he (f : (Fin 3 → Vel) → Vel) (hf : Continuous f) (hz : f 0 = 0) :
      ∀ᶠ z in 𝓝 (0:Fin 3 → Vel), second F (x+z 0+m z) (f z) =
        second F (x+m z) (f z) := by
    have hu : Continuous (fun z : Fin 3 → Vel => (x+m z,z 0,f z)) := by fun_prop
    have ht := hu.tendsto 0
    simp only [Pi.zero_apply,m,smul_zero,add_zero,hz] at ht
    filter_upwards [ht.eventually (hh.local_second ho hx)] with z h
    rw [add_right_comm]
    exact h
  filter_upwards [he m hc (by simp [m]),he d hd (by simp [d])] with z hm hd'
  change (F (x+z 0+z 1+z 2)-F (x+z 0+z 1)-(F (x+z 0+z 2)-F (x+z 0))) -
    (F (x+z 1+z 2)-F (x+z 1)-(F (x+z 2)-F x)) = 0
  rw [corners,corners]
  exact sub_eq_zero.mpr (congrArg₂ (·-·) hm hd')

end Gravity.QEI.Border
