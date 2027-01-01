import Gpt.GravityAuditStationRelay

/-!
A one-station relay on a single phase interval detects pointwise
annihilation throughout its interior in any disconjugate chart.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B E : ℝ → Mat n} {Y : ℝ → FieldVec n}
  {a s b : ℝ} {x : FieldVec n} {R T : Point n → Point n → Prop}

def Via (R : Point n → Point n → Prop) (x : FieldVec n) (a s b : ℝ) : Prop :=
  ∀ v w : ℝ, R (co a v x) (co b w x) →
    ∃ c : ℝ, R (co a v x) (co s c x) ∧ R (co s c x) (co b w x)

def RelayWindow (R : Point n → Point n → Prop) (x : FieldVec n) (a b : ℝ) : Prop :=
  ∀ s ∈ Ioo a b, Via R x a s b

theorem via_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (hy : GlobalField D Y) (has : a < s) (hsb : s < b) (hx : Y a = x) (hz : Y b = x) :
    Via (Reach (g D)) x a s b ↔ Y s = x := by
  have ha := (whole_iff_disconjugate hd hs).mp ⟨B,hb⟩
  have hab := has.trans hsb
  let F := flight (Reach (g D))
  constructor
  · intro h
    apply (relay_le_iff hd hs hb hy has hsb hx hz x).mp
    have hp : Reach (g D) (co a 0 x) (co b (F a b x x) x) :=
      (flight_iff hd hb ha hab x x _ _).mpr (by rw [sub_zero])
    obtain ⟨c,hac,hcb⟩ := h _ _ hp
    rw [flight_iff hd hb ha has,sub_zero] at hac
    rw [flight_iff hd hb ha hsb] at hcb
    exact (add_le_add hac hcb).trans (by change c + (F a b x x - c) ≤ F a b x x; linarith)
  · intro h v w hv
    have he := (relay_le_iff hd hs hb hy has hsb hx hz x).mpr h
    rw [flight_iff hd hb ha hab] at hv
    refine ⟨v + F a s x x,?_,?_⟩
    · rw [flight_iff hd hb ha has]
      unfold F
      linarith
    · rw [flight_iff hd hb ha hsb]
      unfold F
      linarith

theorem relay_window_iff (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ r t, ¬ Conjugate D r t) (hab : a < b) (x : FieldVec n) :
    RelayWindow (Reach (g D)) x a b ↔ ∀ t ∈ Ioo a b, D t *ᵥ x = 0 := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  constructor
  · intro h t ht
    obtain ⟨Y,hy,hx,hz⟩ := field_endpoints hd hab (ha _ _) x x
    have he : Y =ᶠ[𝓝 t] (fun _ => x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
      exact (via_iff hd hs hb hy hst.1 hst.2 hx hz).mp (h s hst)
    have hc : deriv (fun _ : ℝ => x) = fun _ => 0 :=
      funext fun _ => (hasDerivAt_const _ _).deriv
    have hh := he.deriv.deriv_eq
    rw [(hy.2 t).deriv,hc,(hasDerivAt_const _ _).deriv,he.eq_of_nhds,neg_eq_zero] at hh
    exact hh
  · intro h
    have hf : Field D (fun i _ => x i) a b := by
      intro i
      refine ⟨continuousOn_const,fun t ht => ⟨differentiableAt_const _,?_⟩⟩
      have hc : deriv (fun _ : ℝ => x i) = fun _ => 0 :=
        funext fun _ => (hasDerivAt_const _ _).deriv
      change HasDerivAt (deriv (fun _ : ℝ => x i)) (-(D t *ᵥ x) i) t
      rw [hc,h t ht]
      simpa using (hasDerivAt_const t (0:ℝ))
    obtain ⟨Y,hy,hY⟩ := hf.extend hd hab
    have he (t : ℝ) (ht : t ∈ Icc a b) : Y t = x := funext (hY t ht)
    intro s hst
    exact (via_iff hd hs hb hy hst.1 hst.2 (he a (left_mem_Icc.mpr hab.le))
      (he b (right_mem_Icc.mpr hab.le))).mpr (he s (Ioo_subset_Icc_self hst))

theorem Via.transfer (φ : ℝ ≃o ℝ) (A : ℝ → ℝ ≃o ℝ)
    (ht : ∀ s t v w, R (co s v x) (co t w x) ↔
      T (co (φ s) (A s v) x) (co (φ t) (A t w) x)) :
    Via R x a s b ↔ Via T x (φ a) (φ s) (φ b) := by
  constructor
  · intro hr v w h
    obtain ⟨v,rfl⟩ := (A a).surjective v
    obtain ⟨w,rfl⟩ := (A b).surjective w
    obtain ⟨c,hc,hc'⟩ := hr _ _ ((ht _ _ _ _).mpr h)
    exact ⟨A s c,(ht _ _ _ _).mp hc,(ht _ _ _ _).mp hc'⟩
  · intro hr v w h
    obtain ⟨c,hc,hc'⟩ := hr _ _ ((ht _ _ _ _).mp h)
    obtain ⟨c,rfl⟩ := (A s).surjective c
    exact ⟨c,(ht _ _ _ _).mpr hc,(ht _ _ _ _).mpr hc'⟩

theorem RelayWindow.transfer (φ : ℝ ≃o ℝ) (A : ℝ → ℝ ≃o ℝ)
    (ht : ∀ s t v w, R (co s v x) (co t w x) ↔
      T (co (φ s) (A s v) x) (co (φ t) (A t w) x)) :
    RelayWindow R x a b ↔ RelayWindow T x (φ a) (φ b) := by
  constructor
  · intro hr s hs
    obtain ⟨s,rfl⟩ := φ.surjective s
    exact (Via.transfer φ A ht).mp (hr s ⟨φ.lt_iff_lt.mp hs.1,φ.lt_iff_lt.mp hs.2⟩)
  · intro hr s hs
    exact (Via.transfer φ A ht).mpr (hr (φ s) ⟨φ.strictMono hs.1,φ.strictMono hs.2⟩)

end Gravity.Plane
