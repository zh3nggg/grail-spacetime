import Gpt.GravityFlightMesh

/-!
The transverse labels need a common calibration. The u-labels
may undergo any continuous strictly increasing relabeling, and
the v-origin can vary arbitrarily from one fiber to the next.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D B : ℝ → Mat n} {φ : ℝ → ℝ}
  {a b d : ℝ} {P : Grid} {ψ : ℝ → FieldVec n → ℝ}

def eventMap (φ : ℝ → ℝ) (ψ : ℝ → FieldVec n → ℝ) (p : Point n) : Point n :=
  co (φ (p u)) (p v - ψ (p u) (trans p)) (trans p)

def labeled (R : Point n → Point n → Prop) (φ : ℝ → ℝ)
    (ψ : ℝ → FieldVec n → ℝ) (p q : Point n) : Prop :=
  R (eventMap φ ψ p) (eventMap φ ψ q)

def tagged (F : Times n) (φ : ℝ → ℝ) (ψ : ℝ → FieldVec n → ℝ) : Times n :=
  reset (fun s t => F (φ s) (φ t)) ψ

theorem flight_labeled (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hs : StrictMono φ) (hab : a < b) (x z : FieldVec n) :
    flight (labeled (Reach (g D)) φ ψ) a b x z =
      tagged (flight (Reach (g D))) φ ψ a b x z := by
  let R := Reach (g D)
  have he : {c | labeled R φ ψ (co a 0 x) (co b c z)} =
      Ici (tagged (flight R) φ ψ a b x z) := by
    ext c
    simp only [labeled,eventMap,co,trans_co,R,mem_ofPred_eq,Set.mem_Ici,
      flight_iff hd hb ha (hs hab),tagged,reset]
    constructor <;> intro h <;> linarith
  exact (congrArg sInf he).trans csInf_Ici

def Fits (H F : Times n) (φ : ℝ → ℝ) (ψ : ℝ → FieldVec n → ℝ) : Prop :=
  ∀ a b, a < b → ∀ x y, H a b x y = tagged F φ ψ a b x y

theorem labeled_fits (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hφ : StrictMono φ) (ψ : ℝ → FieldVec n → ℝ) :
    Fits (flight (labeled (Reach (g D)) φ ψ)) (flight (Reach (g D))) φ ψ := by
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate hd hs).mpr ha
  exact fun _ _ hab => flight_labeled hd hb ha hφ hab

variable {H F : Times n}

theorem Fits.elapsed_eq (hf : Fits H F φ ψ) (hp : Fine a b d P) (i : Fin n) :
    elapsed H i P = elapsed F i (relabel φ P) := by
  unfold Gravity.Plane.elapsed
  apply sum_congr rfl
  intro k hk
  have hh := hf _ _ (hp.2.2 k (Nat.le_of_lt_succ (mem_range.mp hk))).1
  simp only [tick,crossDelay,hh,tagged,reset,relabel,Function.comp_apply]
  congr 2
  ring

theorem Fits.relay_eq (hf : Fits H F φ ψ) (hp : Fine a b d P) (i j : Fin n) :
    relay H i j P = relay F i j (relabel φ P) := by
  unfold Gravity.Plane.relay
  apply sum_congr rfl
  intro k hk
  have he := mem_range.mp hk
  have h₀ := hf _ _ (hp.2.2 k (by omega)).1
  have h₁ := hf _ _ (hp.2.2 (k+1) (by omega)).1
  simp only [splitDelay,h₀,h₁,tagged,reset,relabel,Function.comp_apply]
  ring

theorem Fits.limits {s t : ℝ} (hf : Fits H F φ ψ) (hc : Continuous φ) (hs : StrictMono φ)
    (i j : Fin n) (h₀ : Tendsto (elapsed F i) (meshes (φ a) (φ b)) (𝓝 s))
    (h₁ : Tendsto (relay F i j) (meshes (φ a) (φ b)) (𝓝 t)) :
    Tendsto (elapsed H i) (meshes a b) (𝓝 s) ∧ Tendsto (relay H i j) (meshes a b) (𝓝 t) := by
  have hp : ∀ᶠ P in meshes a b, Fine a b 1 P :=
    meshes_eventually.mpr ⟨1,one_pos,fun _ h => h⟩
  have he := meshes_relabel hc hs a b
  exact ⟨(h₀.comp he).congr' (hp.mono fun _ h => (hf.elapsed_eq h i).symm),
    (h₁.comp he).congr' (hp.mono fun _ h => (hf.relay_eq h i j).symm)⟩

end Gravity.Plane
