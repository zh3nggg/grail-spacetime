import Gpt.GravityAuditStationPin
import Gpt.GravityCone

/-!
For each ordered triple of phases, only one transverse relay
attains the direct delay. With a fixed station, this tests a
vector in the common kernel without comparing vertical origins.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a s b : ℝ} {x y z : FieldVec n}

theorem relay_le_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y) (has : a < s) (hsb : s < b)
    (hx : Y a = x) (hz : Y b = z) (y : FieldVec n) :
    flight (Reach (g D)) a s x y + flight (Reach (g D)) s b y z ≤
      flight (Reach (g D)) a b x z ↔ Y s = y := by
  let F := flight (Reach (g D))
  let p := co a 0 x
  let q := co s (F a s x y) y
  let r := co b (F a b x z) z
  have ha := (whole_iff_disconjugate hd hs).mp ⟨B,hb⟩
  have hp : Y (p u) = trans p := hx
  have hr : Y (r u) = trans r := hz
  have he : barrier B Y p = barrier B Y r := by
    rw [barrier_on_arc B hp,barrier_on_arc B hr]
    change 2 * (0 - x ⬝ᵥ deriv Y a / 2) =
      2 * (flight (Reach (g D)) a b x z - z ⬝ᵥ deriv Y b / 2)
    rw [flight_action hd hb hy (has.trans hsb) hx hz]
    ring
  constructor
  · intro h
    have hpq : Reach (g D) p q :=
      (flight_iff hd hb ha has x y 0 (F a s x y)).mpr (by rw [sub_zero])
    have hqr : Reach (g D) q r :=
      (flight_iff hd hb ha hsb y z (F a s x y) (F a b x z)).mpr
        (le_sub_iff_add_le.mpr ((add_comm _ _).le.trans h))
    have heq : barrier B Y p = barrier B Y q :=
      le_antisymm (hpq.barrier_le hd hb hy) ((hqr.barrier_le hd hb hy).trans he.ge)
    exact barrier_pins hd hs hb hy hp hpq heq
  · intro h
    rw [flight_action hd hb hy has hx h,flight_action hd hb hy hsb h hz,
      flight_action hd hb hy (has.trans hsb) hx hz]
    linarith

theorem relay_eq_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (hy : GlobalField D Y) (has : a < s) (hsb : s < b)
    (hx : Y a = x) (hz : Y b = z) (y : FieldVec n) :
    flight (Reach (g D)) a b x z =
      flight (Reach (g D)) a s x y + flight (Reach (g D)) s b y z ↔ Y s = y := by
  refine ⟨fun h => (relay_le_iff hd hs hb hy has hsb hx hz y).mp h.ge,fun h => ?_⟩
  rw [flight_action hd hb hy has hx h,flight_action hd hb hy hsb h hz,
    flight_action hd hb hy (has.trans hsb) hx hz]
  ring

def AdditiveReturn (F : Times n) (x : FieldVec n) : Prop :=
  ∀ a s b : ℝ, a < s → s < b → F a b x x = F a s x x + F s b x x

theorem additive_reset (F : Times n) (ψ : ℝ → FieldVec n → ℝ) (x : FieldVec n) :
    AdditiveReturn (reset F ψ) x ↔ AdditiveReturn F x := by
  unfold AdditiveReturn reset
  constructor <;> intro h a s b has hsb <;> linarith [h a s b has hsb]

theorem constant_field (hx : x ∈ common D) : GlobalField D (fun _ => x) := by
  refine ⟨contDiff_const,fun t => ?_⟩
  have he : deriv (fun _ : ℝ => x) = fun _ => 0 :=
    funext fun _ => (hasDerivAt_const _ _).deriv
  rw [he,show D t *ᵥ x = 0 from hx t,neg_zero]
  exact hasDerivAt_const _ _

theorem common_flight (hd : Continuous D) (hb : WholeBeam B D)
    (hx : x ∈ common D) (hab : a < b) : flight (Reach (g D)) a b x x = 0 := by
  rw [flight_action hd hb (constant_field hx) hab rfl rfl,
    (hasDerivAt_const b x).deriv,(hasDerivAt_const a x).deriv]
  simp

theorem additive_return_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (x : FieldVec n) :
    AdditiveReturn (flight (Reach (g D))) x ↔ x ∈ common D := by
  constructor
  · intro h
    change ∀ t, D t *ᵥ x = 0
    intro t
    have ha := (whole_iff_disconjugate hd hs).mp ⟨B,hb⟩
    have hab : t-1 < t+1 := by linarith
    obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hab (ha _ _) x x
    have he : Y =ᶠ[𝓝 t] (fun _ => x) := by
      filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with s hst
      exact (relay_eq_iff hd hs hb hy hst.1 hst.2 hx hz x).mp (h _ _ _ hst.1 hst.2)
    have hc : deriv (fun _ : ℝ => x) = fun _ => 0 :=
      funext fun _ => (hasDerivAt_const _ _).deriv
    have hh := he.deriv.deriv_eq
    rw [(hy.2 t).deriv,hc,(hasDerivAt_const _ _).deriv,he.eq_of_nhds,neg_eq_zero] at hh
    exact hh
  · intro hx a s b has hsb
    rw [common_flight hd hb hx (has.trans hsb),common_flight hd hb hx has,
      common_flight hd hb hx hsb,add_zero]

end Gravity.Plane
