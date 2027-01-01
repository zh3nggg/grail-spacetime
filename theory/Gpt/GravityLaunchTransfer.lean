import Gpt.GravityLaunchCircuits
import Gpt.GravityAuditPolar

/-!
Equivalent finite list of cyclic tests in the absence of a dense relation. Auxiliary tags and normalization of the circuit functional have no effect.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

abbrev Records (S : Set StationPoint) :=
  {X : Set StationPoint | ∃ (W : Set Shot) (ψ : Coeff W), Relation S W ψ ∧ Prod.fst '' W = X}

theorem finite_records (hf : S.Finite) : (Records S).Finite := by
  apply hf.powerset.subset
  rintro X ⟨W,ψ,h,rfl⟩
  exact image_subset_iff.mpr (fun z hz => h.sites _ hz)

def globalRow (U : Set Shot) (φ : Coeff U) : (StationPoint → ℝ) →ₗ[ℝ] ℝ where
  toFun v := φ (fun i => v i.val.1)
  map_add' v w := φ.map_add (fun i => v i.val.1) (fun i => w i.val.1)
  map_smul' t v := φ.map_smul t (fun i => v i.val.1)

theorem row_zero (h : Relation S U φ) {v : StationPoint → ℝ} :
    globalRow U φ v = 0 ↔
      ∃ s : Level, ∀ z ∈ Prod.fst '' U, bary z ⬝ᵥ s = v z := by
  change φ (fun i => v i.val.1) = 0 ↔ _
  rw [← LinearMap.mem_ker,← h.ker]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s,?_⟩
    rintro z ⟨i,hi,rfl⟩
    exact congrFun hs ⟨i,hi⟩
  rintro ⟨s,hs⟩
  exact ⟨s,funext fun i => hs _ ⟨i.val,i.property,rfl⟩⟩

theorem same_orientation {x y : ℝ} (h : (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)) :
    ∃ c : ℝ, 0 < c ∧ x = c * y := by
  rcases lt_trichotomy y 0 with hy|hy|hy
  · exact ⟨x/y,div_pos_of_neg_of_neg (h.2.mpr hy) hy,(div_mul_cancel₀ _ hy.ne).symm⟩
  · subst y
    exact ⟨1,one_pos,by linarith [(h.1.not.mpr (lt_irrefl _)),(h.2.not.mpr (lt_irrefl _))]⟩
  exact ⟨x/y,div_pos (h.1.mpr hy) hy,(div_mul_cancel₀ _ hy.ne').symm⟩

theorem factor_off (φ : Coeff U) (v : StationPoint → ℤ) (σ : Pitch) (A : Mat 2) :
    globalRow U φ (fun z => residue A z - (v z:ℝ)*σ z) =
    projected φ A - φ (cells σ U (fun i => v i.val.1)) :=
  φ.map_sub _ _

theorem Relation.relabel {ψ : Coeff W} (h : Relation S U φ) (hw : Relation S W ψ)
    (he : Prod.fst '' U = Prod.fst '' W)
    (ha : agrees (group σ φ) (projected φ A) (projected φ B)) :
    agrees (group σ ψ) (projected ψ A) (projected ψ B) := by
  classical
  intro t ht
  obtain ⟨j,rfl⟩ := mem_group.mp ht
  let f : ↥W → StationPoint := fun i => i.val.1
  have hif : Function.Injective f :=
    fun i k hk => Subtype.ext (hw.distinct i.property k.property hk)
  let v : StationPoint → ℤ := Function.extend f j 0
  have hj : (fun i : ↥W => v i.val.1) = j := funext fun i => hif.extend_apply j 0 i
  let x (M : Mat 2) := fun z => residue M z - (v z:ℝ)*σ z
  have hx : (0 < globalRow U φ (x A) ↔ 0 < globalRow U φ (x B)) ∧
      (globalRow U φ (x A) < 0 ↔ globalRow U φ (x B) < 0) := by
    unfold x
    rw [factor_off φ _ σ A,factor_off φ _ σ B,sub_pos,sub_pos,sub_neg,sub_neg]
    exact ha _ (mem_group.mpr ⟨_,rfl⟩)
  obtain ⟨c,hc,hx⟩ := same_orientation hx
  have hy : globalRow U φ (x A - c • x B) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,← hx,sub_self]
  rw [row_zero h,he,← row_zero hw,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hy
  unfold x at hy
  rw [factor_off ψ _ σ A,factor_off ψ _ σ B,hj] at hy
  rw [← sub_pos (a := projected ψ A),← sub_pos (a := projected ψ B),
      ← sub_neg (a := projected ψ A),← sub_neg (a := projected ψ B),hy,
      mul_pos_iff_of_pos_left hc]
  simp [mul_neg_iff,hc,hc.not_gt]

theorem finite_mesh (hf : S.Finite) (hp : Positive σ S) (hn : ¬ fine σ S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (Q : ι → Moment.Test),
      (∀ i, 0 < p i) ∧
      (∀ i, ∀ M ∈ invisible S, Q i M = 0) ∧
      (∀ A B : Mat 2, criterion σ S A B ↔
        ∀ i, agrees (AddSubgroup.zmultiples (p i)) (Q i A) (Q i B)) := by
  classical
  let ι := ↥(Records S)
  let : Fintype ι := (finite_records hf).fintype
  have he : ∀ X : ι, ∃ (U : Set Shot) (φ : Coeff U), Relation S U φ ∧ Prod.fst '' U = X.val :=
    fun X => X.property
  choose U ψ hr hu using he
  have hh (X : ι) : ∃ t > (0:ℝ), group σ (ψ X) = AddSubgroup.zmultiples t :=
    ((hr X).dichotomy hp).resolve_left fun h => hn ⟨U X,ψ X,hr X,h⟩
  choose p ht hg using hh
  refine ⟨ι,inferInstance,p,fun X => projected (ψ X),ht,?_,?_⟩
  · intro X M hm
    obtain ⟨k,v,hv⟩ := hm
    let s : Level := ![-k/2,(M 0 0 - v 0 - k)/2,(M 1 1 - v 1 - k)/2]
    have hs : offsetTable (U X) M = affineTable (U X) s := by
      ext i
      change residue M i.val.1 = bary i.val.1 ⬝ᵥ s
      rw [residue,hv _ ((hr X).sites _ i.property)]
      simp [s,bary,dotProduct,Fin.sum_univ_succ]
      ring
    change ψ X (offsetTable (U X) M) = _
    rw [hs,affine_zero (hr X)]
  intro A B
  constructor
  · intro h X
    rw [← hg X]
    exact h _ _ (hr X)
  intro h W φ hw
  let X : ι := ⟨Prod.fst '' W,W,φ,hw,rfl⟩
  apply (hr X).relabel hw (hu X)
  rw [hg X]
  exact h X

end Gravity.Plane.Grid.Circuit
end

/-!
A finite pigeonhole argument avoids finitely many lattices with unrelated positive pitches. No commensurability among the different tests is needed.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

variable {ι : Type} [Fintype ι]

theorem finite_avoidance (A : ι → Set ℝ)
    (h : ∀ i, ∃ d > (0:ℝ), ∀ x ∈ A i, ∀ y ∈ A i, x < y → d ≤ y-x) :
    ∃ ε > (0:ℝ), ∀ R : ℝ, ∃ t ≥ R, ∀ i, ∀ x ∈ A i, ε ≤ |t-x| := by
  choose D hd hD using h
  let n := Fintype.card ι
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, ((n:ℝ)+1)*δ < D i := by
    refine eventually_all.mpr fun i => ?_
    have ht := (show Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul ((n:ℝ)+1)
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (hd i))
  obtain ⟨δ,hδ,he⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧
    ∀ i, ((n:ℝ)+1)*δ < D i from (Eventually.and self_mem_nhdsWithin he)).exists
  refine ⟨δ/4,by positivity,?_⟩
  intro R
  let t (j : Fin (n+1)) := R + (j.val:ℝ)*δ
  by_contra! hno
  have hbad (j : Fin (n+1)) : ∃ i, ∃ x ∈ A i, |t j-x| < δ/4 :=
    hno (t j) (le_add_of_nonneg_right (by positivity))
  choose f x hm hu using hbad
  have hj : Function.Injective f := by
    have step {j k : Fin (n+1)} (hj : j < k) (hk : f j = f k) : False := by
      have h₀ : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from hj)
      have h₁ : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have h₂ := mul_le_mul_of_nonneg_right h₀ hδ.le
      have h₃ := mul_le_mul_of_nonneg_right h₁ hδ.le
      have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hδ.le
      have hj' := abs_lt.mp (hu j)
      have hk' := abs_lt.mp (hu k)
      unfold t at hj' hk'
      have hl := hD (f k) (x j) (hk ▸ hm j) (x k) (hm k) (by linarith)
      linarith [he (f k)]
    intro j k h'
    rcases lt_trichotomy j k with hj|hj|hj
    · exact (step hj h').elim
    · exact hj
    exact (step hj h'.symm).elim
  have hn := Fintype.card_le_of_injective f hj
  rw [Fintype.card_fin] at hn
  exact Nat.not_succ_le_self n hn

def slices (p c : ℝ) : Set ℝ := {x | c*x ∈ AddSubgroup.zmultiples p ∧ c ≠ 0}

theorem slices_gap {p c : ℝ} (hp : 0 < p) :
    ∃ d > (0:ℝ), ∀ x ∈ slices p c, ∀ y ∈ slices p c, x < y → d ≤ y-x := by
  by_cases hc : c = 0
  · exact ⟨1,one_pos,fun _ h => (h.2 hc).elim⟩
  refine ⟨p/|c|,div_pos hp (abs_pos.mpr hc),?_⟩
  intro x hx y hy hxy
  have hu := (AddSubgroup.zmultiples p).sub_mem hy.1 hx.1
  rw [← mul_sub] at hu
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
  rw [zsmul_eq_mul] at hk
  have hn : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul] at hk
    exact mul_ne_zero hc (sub_pos.mpr hxy).ne' hk.symm
  have hh : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [div_le_iff₀ (abs_pos.mpr hc),mul_comm,← abs_of_pos (sub_pos.mpr hxy),
    ← abs_mul,← hk,abs_mul,abs_of_pos hp]
  exact le_mul_of_one_le_left hp.le hh

end Gravity.Plane.Grid.Circuit
end

/-!
For phase-matched short windows, a finite family of lattice thresholds admits simultaneous bypass sequences. Thresholds not moving at first order need signed control.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

variable {p ε : ℝ} {ι : Type} [Fintype ι]

theorem centered_alias (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hs : SameSigns a G H) (hl : L 1 = 0) (hp : 0 < p) :
    ∀ᶠ b in 𝓝[>] a, agrees (AddSubgroup.zmultiples p) (L (G b)) (L (H b)) := by
  have ht {D G : Tide} (h : SignalCurve D a G) :
      ∀ᶠ b in 𝓝[>] a, L (G b) ∈ Ioo (-p) p := by
    simpa using (centered_test h hl 0).eventually (Ioo_mem_nhds (neg_neg_of_pos hp) hp)
  have he : ∀ᶠ b in 𝓝[>] a, L (G b) < 0 ↔ L (H b) < 0 := by
    simpa [Settled] using hs (-L) (by simp [hl])
  filter_upwards [ht hg,ht hh,hs L hl,he] with b hb hb' h₀ h₁
  rw [agrees_cyclic hp]
  rcases lt_trichotomy (L (G b)) 0 with hn|hn|hn
  · exact Or.inr ⟨-1,by simpa using hb.1,by simpa using hn,by simpa using hb'.1,
      by simpa using h₁.mp hn⟩
  · have hh' : L (H b) = 0 :=
      le_antisymm (not_lt.mp (mt h₀.mpr hn.not_gt)) (not_lt.mp (mt h₁.mpr hn.not_lt))
    exact Or.inl ⟨by rw [hn]; exact AddSubgroup.zero_mem _,hn.trans hh'.symm⟩
  exact Or.inr ⟨0,by simpa using hn,by simpa using hb.2,
    by simpa using h₀.mp hn,by simpa using hb'.2⟩

theorem remainder (hg : SignalCurve D a G) (L : Moment.Test) :
    Tendsto (fun b => L (G b) - L 1 * (b-a)⁻¹) (𝓝[>] a) (𝓝 0) := by
  have ht := (time_right a).mul ((L.continuous_of_finiteDimensional.tendsto _).comp hg.2.1)
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with b hb
  change (b-a)*L (regularPart a G b) = _
  conv_rhs => rw [regular_decomposition G hb]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem almost (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hs : SameSigns a G H) (L : Moment.Test) (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] a, (∀ x ∈ slices p (L 1), ε ≤ |(b-a)⁻¹-x|) →
      agrees (AddSubgroup.zmultiples p) (L (G b)) (L (H b)) := by
  by_cases hn : L 1 = 0
  · exact (centered_alias hg hh hs hn hp).mono fun _ hb _ => hb
  have hp' := mul_pos (abs_pos.mpr hn) hε
  filter_upwards [(remainder hg L).abs.eventually (gt_mem_nhds (by simpa using hp' :
    |(0:ℝ)| < |L 1| * ε)),(remainder hh L).abs.eventually (gt_mem_nhds (by simpa using hp' :
      |(0:ℝ)| < |L 1| * ε))] with b h₁ h₂
  intro he s hs'
  have hv := mul_le_mul_of_nonneg_left (he (s/L 1)
    ⟨by rw [mul_div_cancel₀ _ hn]; exact hs',hn⟩) (abs_nonneg (L 1))
  rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hn] at hv
  obtain ⟨h₁,h₁'⟩ := abs_lt.mp h₁
  obtain ⟨h₂,h₂'⟩ := abs_lt.mp h₂
  rcases le_abs.mp hv with h|h
  · exact ⟨iff_of_true (by linarith) (by linarith),iff_of_false (by linarith) (by linarith)⟩
  exact ⟨iff_of_false (by linarith) (by linarith),iff_of_true (by linarith) (by linarith)⟩

theorem jointly (hg : SignalCurve D a G) (hh : SignalCurve E a H)
    (hs : SameSigns a G H) (Q : ι → Moment.Test) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ᶠ b in 𝓝[>] a, ∀ i, agrees (AddSubgroup.zmultiples (p i)) (Q i (G b)) (Q i (H b)) := by
  obtain ⟨ε,hε,he⟩ := finite_avoidance (fun i => slices (p i) (Q i 1)) (fun i => slices_gap (hp i))
  have ha : ∃ᶠ b in 𝓝[>] a, ∀ i, ∀ x ∈ slices (p i) (Q i 1), ε ≤ |(b-a)⁻¹-x| := by
    intro hn
    obtain ⟨r,hr,hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    have hu := sub_pos.mpr (show a < r from hr)
    obtain ⟨t,ht,ht'⟩ := he ((r-a)⁻¹+1)
    have ht₀ := lt_of_lt_of_le (lt_add_one (r-a)⁻¹) ht
    have ht₁ := (inv_pos.mpr hu).trans ht₀
    have hv : a + t⁻¹ ∈ Ioo a r := by
      exact ⟨lt_add_of_pos_right _ (inv_pos.mpr ht₁),by linarith [(inv_lt_comm₀ ht₁ hu).mpr ht₀]⟩
    exact hq hv (by simpa using ht')
  have hf := eventually_all.mpr fun i => almost hg hh hs (Q i) (hp i) hε
  exact (ha.and_eventually hf).mono fun _ h i => h.2 i (h.1 i)

end Gravity.Plane.Grid.Circuit
end

/-!
The bypass construction also transfers any previously known agreement for every fixed finite list to a non-dense grid, and yields all short-window agreement on a circle.
-/
noncomputable section
namespace Gravity.Plane.Grid.Circuit
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Module
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b c t d : ℝ} {M N A B : Mat 2} {D E G H : Tide}
  {L : Mat 2 →ₗ[ℝ] ℝ} {S : Set StationPoint} {β σ : Pitch} {z : StationPoint}
  {s y : Level} {U W : Set Shot} {φ : Coeff U}

/-- The non-dense branch inherits the settled sign agreement of
trace-free channels along arbitrarily short windows. -/
theorem bypass (hf : S.Finite) (hp : Positive σ S) (hn : ¬ fine σ S)
    (hg : SignalCurve D a G) (hh : SignalCurve E a H) (hs : SameSigns a G H) :
    (∃ᶠ b in 𝓝[>] a, Book σ D E S a b b) ∧
    (Cocircular S → ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) := by
  obtain ⟨ι,hi,p,Q,ht,hu,hv⟩ := finite_mesh hf hp hn
  let := hi
  constructor
  · have hx := jointly hg hh hs Q ht
    refine (hx.and_eventually (hg.2.2.and hh.2.2)).mono ?_
    rintro b ⟨hb,h₁,h₂⟩
    exact (fixed_iff hf hp h₁ h₂).mpr ((hv _ _).mpr hb)
  intro hc
  have hx := eventually_all.mpr fun i => centered_alias hg hh hs
    (hu i _ ((cocircular_iff _).mp hc)) (ht i)
  filter_upwards [hx,hg.2.2,hh.2.2] with b hb h₁ h₂
  exact (fixed_iff hf hp h₁ h₂).mpr ((hv _ _).mpr hb)

theorem signed_bypass (hf : S.Finite) (hp : Positive σ S) (hn : ¬ fine σ S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (ht : ∀ t, (E t).IsSymm) (h : EveryFinite D E a) :
    (∃ᶠ b in 𝓝[>] a, Book σ D E S a b b) ∧
    (Cocircular S → ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) := by
  obtain ⟨G,hg⟩ := signal_curve hd hs a
  obtain ⟨H,hh⟩ := signal_curve he ht a
  exact bypass hf hp hn hg hh ((finite_signs hg hh).mp h)

/-- The counterexample pair is chosen before the station set and grid. -/
theorem common_pair :
    ∃ D E : Tide, VacuumProfile D ∧ VacuumProfile E ∧
      (∀ a, D a ≠ 0 ∧ E a ≠ 0 ∧ E a = (1+a^2) • D a) ∧
      ¬ Invariant.MapsOnto D E ∧
      ∀ S : Set StationPoint, S.Finite → ∀ σ, Positive σ S → ¬ fine σ S →
      ∀ a, (∃ᶠ b in 𝓝[>] a, Book σ D E S a b b) ∧
        (Cocircular S → ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) := by
  let M := plusWave
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : M.trace = 0 := by norm_num [M,plusWave,trace_fin_two]
  have hm : M ≠ 0 := by
    intro he
    have hh := congrArg (fun N => N 0 0) he
    norm_num [M,plusWave] at hh
  let f := fun t : ℝ => t^2
  have hd := vacuum_polarized (f := fun _ => 1) hs hz contDiff_const
  have he := vacuum_polarized (f := fun t => 1+f t) hs hz (by unfold f; fun_prop)
  refine ⟨_,_,hd,he,?_,Invariant.no_constant_map (f := f) (x := 1) (y := 0)
    hm hd he (by simp [f]) (by simp [f]),?_⟩
  · intro a
    simp only [one_smul,f]
    exact ⟨hm,smul_ne_zero (by positivity) hm,trivial⟩
  intro S hf σ hp hn a
  exact signed_bypass hf hp hn hd.1.continuous hd.2.1 he.1.continuous he.2.1
    (scalar_alias hs hz hm (by unfold f; fun_prop) (sq_nonneg a))

end Gravity.Plane.Grid.Circuit
end

/-!
A fixed positive pitch at each transverse site. In both tests the receiver coordinate is the same on the two sides. In the weak test the catalogue need only match along a sequence of positive windows tending to zero.
-/
noncomputable section
namespace Gravity.Plane.Grid.Fixed
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Circuit
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode}
    {L : Moment.Test} {S : Set StationPoint} {T : Set ℝ} {σ : Pitch}

def Same (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) (D E : Tide) : Prop :=
  ∀ a ∈ T, match m with
    | .weak => ∃ᶠ b in 𝓝[>] a, Book σ D E S a b b
    | .full => ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b

def VacuumMaps (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Same m σ S T D E → Invariant.MapsOnto D E

def Vacuum (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, VacuumProfile D → VacuumProfile E → Same m σ S T D E → D = E

def SourceMaps (κ : ℝ) (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Same m σ S T D E → Invariant.MapsOnto D E

def Source (κ : ℝ) (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ (D E : Tide) (A B : MetricField 2), EnergySolution κ D A → EnergySolution κ E B →
    Same m σ S T D E → D = E ∧ A = B

def Determines (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) : Prop :=
  ∀ D E : Tide, Continuous D → (∀ t, (D t).IsSymm) →
    Continuous E → (∀ t, (E t).IsSymm) → Same m σ S T D E → D = E

def VacuumTest (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) :=
  Dense T ∧ HarmonicSites S ∧ (fine σ S ∨ (m = .full ∧ ¬ Cocircular S))

def SourceTest (m : Mode) (σ : Pitch) (S : Set StationPoint) (T : Set ℝ) :=
  Dense T ∧ Seventh.Resolving S ∧ (fine σ S ∨ m = .full)

theorem Same.weak (h : Same m σ S T D E) :
    ∀ a ∈ T, ∃ᶠ b in 𝓝[>] a, Book σ D E S a b b := by
  intro a ha
  cases m with
  | weak => exact h a ha
  | full => exact (show ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b from h a ha).frequently

theorem Same.of_catalogues (m : Mode) (σ : Pitch)
    (h : ∀ a ∈ T, ∀ᶠ b in 𝓝[>] a, Catalogue D E S a b b) :
    Same m σ S T D E := by
  intro a ha
  have hh := (h a ha).mono fun _ hb => exact_book σ hb
  cases m with
  | weak => exact hh.frequently
  | full => exact hh

theorem Same.complete (h : Same m σ S T D E) (hp : Positive σ S) (ht : Dense T)
    (h₁ : fine σ S ∨ m = .full ∧ ¬ Cocircular S)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm) : Moment.Complete D E S := by
  rcases h₁ with hi|⟨rfl,hc⟩
  · exact Moment.fine_complete ht hp hi h.weak hd hs he hu
  exact Moment.crossing_complete ht hp hc h

theorem VacuumTest.recovers (h : VacuumTest m σ S T) (hp : Positive σ S) :
    Vacuum m σ S T := by
  intro D E hd he hh
  have h₀ := hh.complete hp h.1 h.2.2 hd.1.continuous hd.2.1 he.1.continuous he.2.1
  exact h₀.vacuum hd.1.continuous hd.2.1 he.1.continuous he.2.1 h.2.1
    fun t => (((vacuum_profile_iff _).mp hd).2.2 t).trans
      (((vacuum_profile_iff _).mp he).2.2 t).symm

theorem SourceTest.determines (h : SourceTest m σ S T) (hp : Positive σ S) :
    Determines m σ S T := by
  intro D E hd hs he hu hh
  have h₀ := hh.complete hp h.1 (h.2.2.imp_right fun ht => ⟨ht,h.2.1.2.1⟩) hd hs he hu
  exact h₀.resolving hd hs he hu h.2.1

theorem Determines.source (h : Determines m σ S T) (hk : 0 < κ) :
    Source κ m σ S T := by
  intro D E A B hd he hh
  have hr := h D E hd.1.1.continuous hd.1.2 he.1.1.continuous he.1.2 hh
  refine ⟨hr,?_⟩
  rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hr]

theorem Vacuum.maps (h : Vacuum m σ S T) : VacuumMaps m σ S T := by
  intro D E hd he hh
  rw [h _ _ hd he hh]
  exact (Invariant.Isometric.refl E).onto

theorem Source.maps (h : Source κ m σ S T) : SourceMaps κ m σ S T := by
  intro D E A B hd he hh
  rw [(h _ _ _ _ hd he hh).1]
  exact (Invariant.Isometric.refl E).onto

theorem SourceMaps.vacuum (h : SourceMaps κ m σ S T) (hk : 0 < κ) :
    VacuumMaps m σ S T :=
  fun _ _ hd he hh => h _ _ _ _ (hd.energy hk) (he.energy hk) hh

end Gravity.Plane.Grid.Fixed
end

/-!
Necessity for dense phases and geometric identifiability. The nonconstant partner of the common vacuum example is independent of every schedule, station set and grid.
-/
noncomputable section
namespace Gravity.Plane.Grid.Fixed
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Circuit
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d κ : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode}
    {L : Moment.Test} {S : Set StationPoint} {T : Set ℝ} {σ : Pitch}

theorem VacuumMaps.dense (h : VacuumMaps m σ S T) : Dense T := by
  classical
  by_contra hn
  let k := fun a => if a ∈ T then (⊤ : ENat) else 0
  have ht : {a | k a = ⊤} = T := by ext a; by_cases ha : a ∈ T <;> simp [k,ha]
  obtain ⟨D,E,hd,he,hf,hr⟩ := finite_forever (n := k) (by rwa [ht])
  apply hf
  apply h _ _ hd he
  intro a ha
  have hi := ((hr a).1 (by simp [k,ha])).mono fun b hb =>
    shot_grid_iff.mp (hb (shotGrid σ S))
  cases m with
  | weak => exact hi.frequently
  | full => exact hi

theorem VacuumMaps.harmonic (h : VacuumMaps m σ S T) : HarmonicSites S := by
  by_contra hn
  obtain ⟨D,E,hd,he,_,hh,hne⟩ := vacuum_ambiguity hn
  have hm := h _ _ hd he (Same.of_catalogues m σ fun a _ => hh a)
  obtain ⟨U,L,hi⟩ := hm.linear hd.1 hd.2.1 he.1 he.2.1
  exact hne U L hi

theorem VacuumMaps.necessary (h : VacuumMaps m σ S T) (hf : S.Finite) (hp : Positive σ S) :
    VacuumTest m σ S T := by
  refine ⟨h.dense,h.harmonic,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  obtain ⟨D,E,hd,he,_,hu,hh⟩ := common_pair
  have hv := hh S hf σ hp hn
  cases m with
  | weak => exact (hu (h D E hd he fun a _ => (hv a).1)).elim
  | full => exact ⟨rfl,fun hc => hu (h D E hd he fun a _ => (hv a).2 hc)⟩

theorem SourceMaps.flat (h : SourceMaps κ m σ S T) (hk : 0 < κ)
    (hm : M.IsSymm) (hp : 0 ≤ M.trace)
    (hc : ∀ a, ∀ᶠ b in 𝓝[>] a, Catalogue (fun _ => M) 0 S a b b) : M = 0 := by
  have hd : RegularTide ∞ (fun _ => M) := ⟨contDiff_const,fun _ => hm⟩
  have he : RegularTide ∞ 0 := ⟨contDiff_const,fun _ => Matrix.isSymm_zero⟩
  obtain ⟨A,hA⟩ := hd.energy (fun _ => hp) hk
  obtain ⟨B,hB⟩ := he.energy (fun _ => by simp) hk
  have hi := h _ _ _ _ hB hA (Same.of_catalogues m σ fun a _ =>
    (hc a).mono fun _ hb => hb.symm)
  obtain ⟨U,L,hh⟩ := hi.linear he.1 he.2 hd.1 hd.2
  simpa using hh 0

theorem SourceMaps.resolving (h : SourceMaps κ m σ S T) (hk : 0 < κ) :
    Seventh.Resolving S := by
  have hf := (h.vacuum hk).harmonic
  refine ⟨hf,?_,?_⟩
  · intro hn
    exact one_ne_zero (h.flat hk Matrix.isSymm_one (by norm_num [trace_fin_two])
      (radial_catalogues ((cocircular_iff S).mp hn)))
  intro M hm hv hd
  by_cases hn : M.trace = 0
  · exact hf _ hm hn hv
  have hb' : (M.trace • M).IsSymm := by
    change (M.trace • M)ᵀ = _
    rw [transpose_smul,hm.eq]
  have hc : (M.trace • M).trace = M.trace^2 := by rw [trace_smul,smul_eq_mul,pow_two]
  have hx : (M.trace • M).det = 0 := by simp [hd]
  have hz := h.flat hk hb' (hc.symm ▸ sq_nonneg M.trace)
    (singular_catalogues hb' (by rw [hc]; exact pow_ne_zero _ hn) hx
      ((invisible S).smul_mem _ hv))
  exact (smul_eq_zero.mp hz).resolve_left hn

theorem SourceMaps.necessary (h : SourceMaps κ m σ S T) (hk : 0 < κ)
    (hf : S.Finite) (hp : Positive σ S) : SourceTest m σ S T := by
  have he := (h.vacuum hk).necessary hf hp
  exact ⟨he.1,h.resolving hk,he.2.2.imp_right And.left⟩

/-- All five recovery problems are classified jointly. The geometric
versions ask only for a surjective pointwise C³ pullback of the metric. -/
theorem classification (m : Mode) (T : Set ℝ) (hk : 0 < κ) (hf : S.Finite)
    (hp : Positive σ S) :
    (VacuumMaps m σ S T ↔ VacuumTest m σ S T) ∧
    (Vacuum m σ S T ↔ VacuumTest m σ S T) ∧
    (SourceMaps κ m σ S T ↔ SourceTest m σ S T) ∧
    (Source κ m σ S T ↔ SourceTest m σ S T) ∧
    (Determines m σ S T ↔ SourceTest m σ S T) :=
  ⟨⟨fun h => h.necessary hf hp,fun h => (h.recovers hp).maps⟩,
   ⟨fun h => h.maps.necessary hf hp,fun h => h.recovers hp⟩,
   ⟨fun h => h.necessary hk hf hp,fun h => ((h.determines hp).source hk).maps⟩,
   ⟨fun h => h.maps.necessary hk hf hp,fun h => (h.determines hp).source hk⟩,
   ⟨fun h => (h.source hk).maps.necessary hk hf hp,fun h => h.determines hp⟩⟩

end Gravity.Plane.Grid.Fixed
end

/-!
Two collinear arrays observed at disjoint dense sets of emission phases. The integer pitch is the same at every station and at every emission phase.
-/
noncomputable section
namespace Gravity.Plane.Grid.Triad
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d k r : ℝ} {M N A B : Mat 2} {D E G H : Tide} {n : ℕ}
    {L : Moment.Test} {S : Set StationPoint} {T U V : Set ℝ} {σ : Pitch} {P : Plan}

def axis (r : ℝ) : StationPoint := ![1,r]

def triad (r k : ℝ) : Set StationPoint := {0,axis r,k • axis r}

def family (r k : ℝ) := triad 0 k ∪ triad r k

def endpoints (r : ℝ) : Fin 2 → StationPoint := ![0,axis r]

def blend (k : ℝ) : DualRow (Fin 2) :=
  (1-k) • LinearMap.proj 0 + k • LinearMap.proj 1

def channel (r k : ℝ) : Moment.Test := probe (fun _ => 1) (endpoints r) (k • axis r) (blend k)

theorem free_pair (r k : ℝ) : Free (fun _ => 1) (triad r k) (endpoints r) := by
  constructor
  · intro j
    fin_cases j <;> simp [endpoints,triad]
  intro v
  refine ⟨![v 0,v 1,v 0],?_⟩
  ext i
  fin_cases i <;> simp [load,Frame.row,bary,axis,endpoints,dotProduct,Fin.sum_univ_succ]

theorem collinear (r k : ℝ) :
    Represents (fun _ => 1) (endpoints r) (k • axis r) (blend k) := by
  intro s
  simp [blend,Frame.row,load,bary,axis,endpoints,dotProduct,Fin.sum_univ_succ]
  ring

theorem channel_apply (r k : ℝ) (M : Mat 2) :
    channel r k M = k*(1-k)/2 * (axis r ⬝ᵥ (M *ᵥ axis r)) := by
  unfold channel
  rw [probe_apply]
  simp [Frame.shift,Frame.offset,off,residue,blend,axis,endpoints,dotProduct,mulVec,Fin.sum_univ_succ]
  ring

theorem nonzero (hk : k ≠ 0) (hk' : k ≠ 1) (r : ℝ) :
    channel r k 1 ≠ 0 := by
  rw [channel_apply]
  apply mul_ne_zero (div_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hk'.symm)) (by norm_num))
  simp [axis,dotProduct,Fin.sum_univ_succ]
  nlinarith [sq_nonneg r]

theorem mixed (h : Irrational k) : Mixed (blend k) := by
  exact ⟨![0,1],by simpa [blend] using h⟩

theorem read (h : Irrational k) (hg : Signal D a b A) (hh : Signal E a b B)
    (hb : Book (fun _ => 1) D E (triad r k) a b b) :
    channel r k A = channel r k B := by
  rw [channel,probe_apply,probe_apply]
  exact (free_pair r k).exact_row (fun _ _ => one_pos) (hb.both.1.included hg hh)
    (hb.both.2.included hh hg) (by simp [triad]) (collinear r k) (mixed h)

theorem seen (h : Irrational k) (hb : ∃ᶠ b in 𝓝[>] a,
    BinaryBook D E (shotGrid (fun _ => 1) (triad r k)) a b) :
    Moment.Observes D E (channel r k) a := by
  intro G H hg hh
  exact (hb.and_eventually (hg.2.2.and hh.2.2)).mono
    fun b h' => read h h'.2.1 h'.2.2 (shot_grid_iff.mp h'.1)

theorem seen_full (hk : k ≠ 0) (hk' : k ≠ 1) (hb : ∀ᶠ b in 𝓝[>] a,
    BinaryBook D E (shotGrid (fun _ => 1) (triad r k)) a b) :
    Moment.Observes D E (channel r k) a := by
  intro G H hg hh
  exact (free_pair r k).crossing (fun _ _ => one_pos) (by simp [triad]) (collinear r k)
    (nonzero hk hk' r) hg hh (hb.mono fun _ h => shot_grid_iff.mp h)

end Gravity.Plane.Grid.Triad
end

/-!
Any finite nonzero slope works, including arbitrarily small angular separation.
-/
noncomputable section
namespace Gravity.Plane.Grid.Triad
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d k r : ℝ} {M N A B : Mat 2} {D E G H : Tide} {n : ℕ}
    {L : Moment.Test} {S : Set StationPoint} {T U V : Set ℝ} {σ : Pitch} {P : Plan}

theorem channel_hidden {S : Set StationPoint} (h : triad r k ⊆ S)
    (hv : M ∈ invisible S) : channel r k M = 0 := by
  obtain ⟨x,v,hv⟩ := hv
  refine (free_pair r k).hidden (by simp [triad]) (collinear r k)
    (M := M) ⟨x,v,fun y hy => hv _ (h hy)⟩

theorem channel_zero (hk : k ≠ 0) (hk' : k ≠ 1) (h : channel r k M = 0) :
    axis r ⬝ᵥ (M *ᵥ axis r) = 0 := by
  rw [channel_apply] at h
  exact (mul_eq_zero.mp h).resolve_left
    (div_ne_zero (mul_ne_zero hk (sub_ne_zero.mpr hk'.symm)) (by norm_num))

theorem hidden_iff (hk : k ≠ 0) (hk' : k ≠ 1) :
    M ∈ invisible (family r k) ↔ channel 0 k M = 0 ∧ channel r k M = 0 := by
  constructor
  · intro hm
    exact ⟨channel_hidden subset_union_left hm,channel_hidden subset_union_right hm⟩
  rintro ⟨h₁,h₂⟩
  refine ⟨0,0,fun z hz => ?_⟩
  have hc : ∀ t, channel t k M = 0 → ∀ y ∈ triad t k, y ⬝ᵥ (M *ᵥ y) = (0:ℝ) := by
    intro t h y hy
    have hu := channel_zero hk hk' h
    rcases (show y = 0 ∨ y = axis t ∨ y = k • axis t from hy) with rfl|rfl|rfl
    · simp
    · exact hu
    rw [mulVec_smul,dotProduct_smul,smul_dotProduct,hu,smul_zero,smul_zero]
  simp only [dotProduct_zero,add_zero]
  exact hz.elim (hc _ h₁ _) (hc _ h₂ _)

theorem entries (hk : k ≠ 0) (hk' : k ≠ 1) (hr : r ≠ 0)
    (hm : M.IsSymm) (hv : M ∈ invisible (family r k)) :
    M 0 0 = 0 ∧ M 0 1 = M 1 0 ∧ 2 * M 0 1 + r * M 1 1 = 0 := by
  obtain ⟨hu,hv⟩ := (hidden_iff hk hk').mp hv
  have ha := channel_zero hk hk' hu
  have hb := channel_zero hk hk' hv
  simp [axis,mulVec,dotProduct,Fin.sum_univ_succ] at ha hb
  have hs : M 0 1 = M 1 0 := congrFun (congrFun hm.eq 1) 0
  refine ⟨ha,hs,?_⟩
  rw [ha,← hs] at hb
  apply (mul_eq_zero.mp (show r * (2*M 0 1 + r*M 1 1) = 0 by linarith)).resolve_left hr

theorem zero_symmetric (hm : M.IsSymm) (hv : M ∈ invisible (family r k))
    (hk : k ≠ 0) (hk' : k ≠ 1) (hr : r ≠ 0) (hz : M.trace = 0 ∨ M.det = 0) :
    M = 0 := by
  obtain ⟨ha,hs,hb⟩ := entries hk hk' hr hm hv
  have hx : M 0 1 = 0 := by
    rcases hz with ht|ht
    · simp [trace,Fin.sum_univ_succ,ha] at ht
      rw [ht] at hb
      linarith
    rw [det_fin_two,ha,← hs] at ht
    nlinarith
  have hy : M 1 1 = 0 :=
    (mul_eq_zero.mp (show r * M 1 1 = 0 by linarith)).resolve_left hr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,← hs,hx,hy]

theorem resolves (hk : k ≠ 0) (hk' : k ≠ 1) (hr : r ≠ 0) :
    Seventh.Resolving (family r k) := by
  refine ⟨fun _ hm ht hv => zero_symmetric hm hv hk hk' hr (Or.inl ht),?_,
    fun _ hm hv ht => zero_symmetric hm hv hk hk' hr (Or.inr ht)⟩
  intro hc
  exact nonzero hk hk' 0
    ((hidden_iff (r := r) hk hk').mp ((cocircular_iff _).mp hc)).1

theorem simultaneous (hk : k ≠ 0) (hk' : k ≠ 1) (hr : r ≠ 0)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (hu : ∀ t, (E t).IsSymm)
    (h₁ : Dense {a | Moment.Observes D E (channel 0 k) a})
    (h₂ : Dense {a | Moment.Observes D E (channel r k) a}) : D = E := by
  have hc : Moment.Complete D E (family r k) := by
    intro M h
    exact (hidden_iff hk hk').mpr
      ⟨h _ ⟨fun _ h' => channel_hidden subset_union_left h',h₁⟩,
       h _ ⟨fun _ h' => channel_hidden subset_union_right h',h₂⟩⟩
  exact hc.resolving hd hs he hu (resolves hk hk' hr)

end Gravity.Plane.Grid.Triad
end

/-!
Coupled lower bounds. Unlimited numbers of events at two sites and arbitrarily many sites with finite tables cannot compensate for one another, even in vacuum.
-/
noncomputable section
namespace Gravity.Plane.Grid.Triad
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d k r : ℝ} {M N A B : Mat 2} {D E G H : Tide} {n : ℕ}
    {L : Moment.Test} {S : Set StationPoint} {T U V : Set ℝ} {σ : Pitch} {P : Plan}

def localCounts (P : Plan) (m : ℝ → ENat) := ∀ a, (Prod.fst '' P a).encard ≤ m a

def enough (n m : ℝ → ENat) := {a | n a = ⊤ ∧ 3 ≤ m a}

theorem seen_on (hv : ∀ a, Prod.fst '' P a ⊆ S)
    (h : Catalogue D E S a b b) : BinaryBook D E (P a) a b := by
  obtain ⟨W,hw⟩ := h
  exact ⟨W,fun p z r hr => hw p z (hv a ⟨(z,r),hr,rfl⟩) r⟩

theorem geometric_harmonic (hv : ∀ a, Prod.fst '' P a ⊆ S) (hg : geometric P) :
    HarmonicSites S := by
  by_contra hn
  obtain ⟨D,E,hd,he,_,hh,hne⟩ := vacuum_ambiguity hn
  have hm := hg _ _ hd he (fun a => (hh a).mono fun _ hb => seen_on hv hb)
  obtain ⟨U,L,hi⟩ := hm.linear hd.1 hd.2.1 he.1 he.2.1
  exact hne U L hi

theorem interpolate (h : S.encard ≤ 2) (M : Mat 2) : VanishesModuloAffine S M := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hs : (S \ {x}).Subsingleton := by
      apply encard_le_one_iff_subsingleton.mp
      have hh := encard_sdiff_singleton_add_one hx
      exact (ENat.lt_add_one_iff (n := 1) (by simp)).mp (by
        rw [show (1:ENat)+1 = 2 by norm_num]
        have ht : (S \ {x}).encard ≠ ⊤ :=
          lt_top_iff_ne_top.mp ((encard_mono sdiff_subset).trans_lt (h.trans_lt (by exact_mod_cast WithTop.coe_lt_top (2:ℕ))))
        exact lt_of_lt_of_le ((ENat.add_one_le_iff ht).mp le_rfl) (hh.le.trans h))
    by_cases hn : (S \ {x}).Nonempty
    · obtain ⟨y,hy⟩ := hn
      have hxy : y ≠ x := hy.2
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
      let g := fun z : StationPoint => z ⬝ᵥ (M *ᵥ z)
      let d := (g y - g x)/(y i - x i)
      let v : StationPoint := Pi.single i d
      refine ⟨g x - x ⬝ᵥ v,v,?_⟩
      intro z hz
      by_cases hzx : z = x
      · subst z; exact (sub_add_cancel _ _).symm
      have he : z = y := hs ⟨hz,hzx⟩ hy
      subst z
      change g y = _
      simp only [v,dotProduct_single]
      have hp : d * (y i-x i) = g y - g x := div_mul_cancel₀ _ (sub_ne_zero.mpr hi)
      linarith
    refine ⟨x ⬝ᵥ (M *ᵥ x),0,?_⟩
    intro z hz
    have he : z = x := Classical.byContradiction fun he => hn ⟨z,hz,he⟩
    simp [he]
  exact ⟨0,0,fun z hz => (hn ⟨z,hz⟩).elim⟩

theorem too_few {W : Set Shot} (hc : (Prod.fst '' W).encard ≤ 2)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (hu : ∀ t, (E t).IsSymm) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, BinaryBook D E W a b := by
  obtain ⟨G,hg⟩ := signal_curve hd hs a
  obtain ⟨H,hh⟩ := signal_curve he hu a
  filter_upwards [hg.2.2,hh.2.2] with b h₁ h₂
  exact seen_on (P := fun _ => W) (S := Prod.fst '' W) (fun _ => Subset.rfl)
    (h₁.catalogue h₂ (interpolate hc _))

theorem geometric_joint {n m : ℝ → ENat} (hc : counts P n) (hl : localCounts P m)
    (hg : geometric P) : Dense (enough n m) := by
  by_contra hn
  classical
  let k := fun a => if 3 ≤ m a then n a else 0
  have ht : {a | k a = ⊤} = enough n m := by
    ext a
    by_cases ha : 3 ≤ m a <;> simp [k,enough,ha]
  obtain ⟨D,E,hd,he,hf,hr⟩ := finite_forever (n := k) (by rwa [ht])
  apply hf
  apply hg _ _ hd he
  intro a
  by_cases hh : 3 ≤ m a
  · by_cases ha : n a = ⊤
    · exact ((hr a).1 (by simp [k,hh,ha])).mono fun _ h => h _
    exact (hr a).2 _ (encard_lt_top_iff.mp ((hc a).trans_lt (lt_top_iff_ne_top.mpr ha)))
  exact too_few ((hl a).trans ((ENat.lt_add_one_iff (n := 2) (by simp)).mp
    (by norm_num; exact lt_of_not_ge hh))) hd.1.continuous hd.2.1 he.1.continuous he.2.1 a

end Gravity.Plane.Grid.Triad
end

/-!
A single unit-pitch schedule attains both spatial lower bounds, under joint limits on events and stations.
-/
noncomputable section
namespace Gravity.Plane.Grid.Triad
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d k r : ℝ} {M N A B : Mat 2} {D E G H : Tide} {n : ℕ}
    {L : Moment.Test} {S : Set StationPoint} {T U V : Set ℝ} {σ : Pitch} {P : Plan}

def sheet (r k : ℝ) := shotGrid (fun _ => 1) (triad r k)

open scoped Classical in
def alternating (U V : Set ℝ) (r k : ℝ) : Plan :=
  fun a => if a ∈ U then sheet 0 k else if a ∈ V then sheet r k else ∅

theorem triad_le (r k : ℝ) : (triad r k).encard ≤ 3 := by
  apply (encard_insert_le _ _).trans
  apply (add_le_add_left (encard_insert_le _ _) 1).trans
  rw [encard_singleton]
  norm_num

theorem family_le (r k : ℝ) : (family r k).encard ≤ 5 := by
  have he : family r k = insert (axis r) (insert (k • axis r) (triad 0 k)) := by
    ext z
    simp [family,triad]
  rw [he]
  apply (encard_insert_le _ _).trans
  apply (add_le_add_left (encard_insert_le _ _) 1).trans
  exact (add_le_add_left (add_le_add_left (triad_le 0 k) 1) 1).trans (by norm_num)

theorem family_size (hk : k ≠ 0) (hk' : k ≠ 1) (hr : r ≠ 0) :
    (family r k).encard = 5 :=
  (family_le r k).antisymm (resolves hk hk' hr).1.minimum

theorem sheet_support (r k : ℝ) : Prod.fst '' sheet r k = triad r k := by
  ext x
  exact ⟨fun ⟨_,h,h'⟩ => h' ▸ h.1,fun h => ⟨(x,0),⟨h,0,by simp⟩,rfl⟩⟩

theorem alternating_bounded {n m : ℝ → ENat} (h : U ∪ V ⊆ enough n m) (r k : ℝ) :
    counts (alternating U V r k) n ∧ localCounts (alternating U V r k) m ∧
    localCounts (alternating U V r k) (fun _ => 3) ∧
    ∀ a, Prod.fst '' alternating U V r k a ⊆ family r k := by
  classical
  have hh (a : ℝ) : (alternating U V r k a).encard ≤ n a ∧
      (Prod.fst '' alternating U V r k a).encard ≤ m a ∧
      (Prod.fst '' alternating U V r k a).encard ≤ 3 ∧
      Prod.fst '' alternating U V r k a ⊆ family r k := by
    by_cases hu : a ∈ U
    · obtain ⟨hn,hm⟩ := h (Or.inl hu)
      simp only [alternating,hu,ite_true,hn,sheet_support]
      exact ⟨le_top,(triad_le 0 k).trans hm,triad_le 0 k,subset_union_left⟩
    by_cases hv : a ∈ V
    · obtain ⟨hn,hm⟩ := h (Or.inr hv)
      simp only [alternating,hu,ite_false,hv,ite_true,hn,sheet_support]
      exact ⟨le_top,(triad_le r k).trans hm,triad_le r k,subset_union_right⟩
    simp [alternating,hu,hv]
  exact ⟨fun a => (hh a).1,fun a => (hh a).2.1,fun a => (hh a).2.2.1,fun a => (hh a).2.2.2⟩

theorem alternating_count (hu : U.Countable) (hv : V.Countable) (r k : ℝ) :
    {p : ℝ × Shot | p.2 ∈ alternating U V r k p.1}.Countable := by
  have hc : (family r k).Finite := by simp [family,triad]
  apply ((hu.union hv).prod (grid_countable hc (fun _ => 1))).mono
  rintro ⟨a,p⟩ hh
  change p ∈ alternating U V r k a at hh
  by_cases ha : a ∈ U
  · rw [alternating,ite_eq_left ha] at hh
    exact ⟨Or.inl ha,Or.inl hh.1,hh.2⟩
  by_cases hb : a ∈ V
  · rw [alternating,ite_eq_right ha,ite_eq_left hb] at hh
    exact ⟨Or.inr hb,Or.inr hh.1,hh.2⟩
  simp [alternating,ha,hb] at hh

theorem alternating_universal (hu : Dense U) (hv : Dense V) (hj : Disjoint U V)
    (hr : r ≠ 0) (hk : Irrational k) : universal (alternating U V r k) := by
  intro D E hd hs he ht h
  refine simultaneous (k := k) (hk.ne_int 0 ∘ (by simp : k = 0 → k = ((0:ℤ):ℝ)))
    (hk.ne_int 1 ∘ (by simp : k = 1 → k = ((1:ℤ):ℝ))) hr hd hs he ht (hu.mono ?_) (hv.mono ?_)
  · intro a ha
    apply seen hk
    simpa only [alternating,ha,ite_true,sheet] using h a
  intro a ha
  have hn := Set.disjoint_right.mp hj ha
  apply seen hk
  simpa only [alternating,hn,ite_false,ha,ite_true,sheet] using h a

theorem alternating_full (hu : Dense U) (hv : Dense V) (hj : Disjoint U V)
    (hr : r ≠ 0) (hk : k ≠ 0) (hk' : k ≠ 1)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E)
    (ht : ∀ t, (E t).IsSymm)
    (h : ∀ a, ∀ᶠ b in 𝓝[>] a, BinaryBook D E (alternating U V r k a) a b) : D = E := by
  refine simultaneous hk hk' hr hd hs he ht (hu.mono ?_) (hv.mono ?_)
  · intro a ha
    apply seen_full hk hk'
    simpa only [alternating,ha,ite_true,sheet] using h a
  intro a ha
  have hn := Set.disjoint_right.mp hj ha
  apply seen_full hk hk'
  simpa only [alternating,hn,ite_false,ha,ite_true,sheet] using h a

end Gravity.Plane.Grid.Triad
end

/-!
Simultaneous sharp bounds for three different resources.
-/
noncomputable section
namespace Gravity.Plane.Grid.Triad
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter Gravity.Plane.Grid.Frame
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b d k r : ℝ} {M N A B : Mat 2} {D E G H : Tide} {n : ℕ}
    {L : Moment.Test} {S : Set StationPoint} {T U V : Set ℝ} {σ : Pitch} {P : Plan}

def feasible (n m : ℝ → ENat) (B : ENat) (P : Plan) : Prop :=
  counts P n ∧ localCounts P m ∧ ∃ S : Set StationPoint,
    S.encard ≤ B ∧ ∀ a, Prod.fst '' P a ⊆ S

theorem lower_bound {n m : ℝ → ENat} {B : ENat} (hf : feasible n m B P) (hg : geometric P) :
    5 ≤ B ∧ Dense (enough n m) := by
  obtain ⟨hc,hl,S,hS,hv⟩ := hf
  exact ⟨(geometric_harmonic hv hg).minimum.trans hS,geometric_joint hc hl hg⟩

theorem optimal_schedule {n m : ℝ → ENat} {B : ENat} (hc : 5 ≤ B)
    (ht : Dense (enough n m)) (hr : r ≠ 0) (hk : Irrational k) :
    ∃ U V : Set ℝ, Dense U ∧ Dense V ∧ Disjoint U V ∧ U.Countable ∧ V.Countable ∧
      U ∪ V ⊆ enough n m ∧
      feasible n m B (alternating U V r k) ∧ localCounts (alternating U V r k) (fun _ => 3) ∧
      {p : ℝ × Shot | p.2 ∈ alternating U V r k p.1}.Countable ∧
      universal (alternating U V r k) := by
  obtain ⟨U,V,hu,hv,ha,hb,hs,hq,hj⟩ := split_launches ht
  have hw := union_subset hs hq
  obtain ⟨he,hl,hr',hp⟩ := alternating_bounded hw r k
  exact ⟨U,V,hu,hv,hj,ha,hb,hw,⟨he,hl,_,(family_le _ _).trans hc,hp⟩,
    hr',alternating_count ha hb _ _,alternating_universal hu hv hj hr hk⟩

/-- Event and station capacity must coincide on a dense set.
This includes designs with different station sets at each phase.
The necessary side asks only for vacuum recovery up to global
metric equivalence, with all sufficiently short windows. -/
theorem budget (n m : ℝ → ENat) (B : ENat) :
    ((∃ P, feasible n m B P ∧ geometric P) ↔ 5 ≤ B ∧ Dense (enough n m)) ∧
    ((∃ P, feasible n m B P ∧ localCounts P (fun _ => 3) ∧
      {p : ℝ × Shot | p.2 ∈ P p.1}.Countable ∧ universal P) ↔
      5 ≤ B ∧ Dense (enough n m)) := by
  have hi : 5 ≤ B ∧ Dense (enough n m) →
      ∃ P, feasible n m B P ∧ localCounts P (fun _ => 3) ∧
        {p : ℝ × Shot | p.2 ∈ P p.1}.Countable ∧ universal P := by
    rintro ⟨h,h'⟩
    obtain ⟨U,V,_,_,_,_,_,_,hf,hl,hc,hu⟩ :=
      optimal_schedule h h' one_ne_zero irrational_sqrt_two
    exact ⟨_,hf,hl,hc,hu⟩
  refine ⟨⟨fun ⟨_,hf,hg⟩ => lower_bound hf hg,?_⟩,
    ⟨fun ⟨_,hf,_,_,hu⟩ => lower_bound hf hu.geometric,hi⟩⟩
  intro h
  obtain ⟨P,hf,_,_,hu⟩ := hi h
  exact ⟨_,hf,hu.geometric⟩

theorem three_line_energy {κ : ℝ} {A B : MetricField 2} (hu : Dense U)
    (hv : Dense V) (hj : Disjoint U V) (hr : r ≠ 0) (hk : Irrational k)
    (hκ : 0 < κ) (hd : EnergySolution κ D A) (he : EnergySolution κ E B)
    (ht : trial (alternating U V r k) D E) : D = E ∧ A = B :=
  (alternating_universal hu hv hj hr hk).energy hκ hd he ht

end Gravity.Plane.Grid.Triad
end
