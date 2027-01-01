import Gpt.GravityLaunchGrid
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
For finite arrays, each occupied grid cell on a short receiver face
contains an open ball. Equality of attainable grid records alone is
enough to match the two faces bijectively.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem symbol_iff {p x y : ℝ} (hp : 0 < p) :
    Symbol p x y ↔ ⌊x/p⌋ = ⌊y/p⌋ := by
  constructor
  · intro h
    apply le_antisymm
    · exact Int.le_floor.mpr ((le_div_iff₀ hp).mpr
        ((h _).mp ((le_div_iff₀ hp).mp (Int.floor_le _))))
    exact Int.le_floor.mpr ((le_div_iff₀ hp).mpr
      ((h _).mpr ((le_div_iff₀ hp).mp (Int.floor_le _))))
  intro h i
  rw [← le_div_iff₀ hp,← le_div_iff₀ hp,← Int.le_floor,← Int.le_floor,h]

def codes (σ : Pitch) (S : Set StationPoint) (A : Mat 2) (s : Level) : ↥S → ℤ :=
  fun z => ⌊level A s z / σ z⌋

theorem level_translate (A : Mat 2) (s : Level) (z : StationPoint) (d : ℝ) :
    level A (s + fun _ => d) z = level A s z + d := by
  rw [level,level,dotProduct_add]
  have hi : bary z ⬝ᵥ (fun _ => d) = d := by
    simp [bary,dotProduct,Fin.sum_univ_succ]
    ring
  rw [hi,add_right_comm]

theorem open_cell (hf : S.Finite) (hp : Positive σ S) (A : Mat 2) (s : Level) :
    ∃ y : Level, ∀ᶠ x in 𝓝 y, codes σ S A x = codes σ S A s := by
  have he (z : ↥S) : ∀ᶠ d in 𝓝[>] (0:ℝ),
      level A s z + d < ((codes σ S A s z:ℝ)+1) * σ z := by
    have hh := (div_lt_iff₀ (hp z z.property)).mp (Int.lt_floor_add_one (level A s z / σ z))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hh))] with d hd
    exact (lt_sub_iff_add_lt'.mp hd)
  let := hf.fintype
  obtain ⟨d,hd,h₀⟩ := ((eventually_all.mpr he).and self_mem_nhdsWithin).exists
  change 0 < d at h₀
  let y := s + fun _ => d
  refine ⟨y,?_⟩
  have hu (z : ↥S) : ∀ᶠ x in 𝓝 y, codes σ S A x z = codes σ S A s z := by
    have hc : Continuous (fun x => level A x z) :=
      (continuous_const.dotProduct continuous_id).add continuous_const
    have h₁ : (codes σ S A s z:ℝ) * σ z < level A y z := by
      rw [show y = s + fun _ => d from rfl,level_translate]
      exact lt_of_le_of_lt ((le_div_iff₀ (hp z z.property)).mp (Int.floor_le _))
        (lt_add_of_pos_right _ h₀)
    have h₂ : level A y z < ((codes σ S A s z:ℝ)+1)*σ z := by
      rw [show y = s + fun _ => d from rfl,level_translate]
      exact hd z
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds h₁ h₂)] with x hx
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ (hp z z.property)).mpr hx.1.le,
      (div_lt_iff₀ (hp z z.property)).mpr hx.2⟩
  filter_upwards [eventually_all.mpr hu] with x hx
  exact funext hx

theorem pack {W : Type*} {f g : Level → W}
    (h : ∀ x, ∃ y, ∀ᶠ z in 𝓝 y, g z = f x) :
    ∃ u : Level → Level, Function.Injective u ∧ ∀ x, f x = g (u x) := by
  have hh (s : range f) : ∃ U : Level → Level, Function.Injective U ∧ ∀ y, g (U y) = s := by
    obtain ⟨w,x,rfl⟩ := s
    obtain ⟨c,hc⟩ := h x
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hc
    let H : OpenPartialHomeomorph Level Level := OpenPartialHomeomorph.univBall c r
    have h₁ (y : Level) : y ∈ H.source := by simp [H]
    have h₂ (y : Level) : H y ∈ Metric.ball c r := by
      rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact H.map_source (h₁ y)
    exact ⟨H,fun _ _ he => H.injOn (h₁ _) (h₁ _) he,fun y => hb (h₂ y)⟩
  choose U hU hV using hh
  let R (x : Level) : range f := ⟨f x,x,rfl⟩
  have hi (x) : f x = g (U (R x) x) := (hV (R x) x).symm
  refine ⟨fun x => U (R x) x,?_,hi⟩
  intro x y he
  change U (R x) x = U (R y) y at he
  have hf : R x = R y := Subtype.ext ((hi x).trans ((congrArg g he).trans (hi y).symm))
  rw [hf] at he
  exact hU _ he

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem codes_equal (hp : Positive σ S) :
    codes σ S A s = codes σ S B y ↔
      ∀ z ∈ S, Symbol (σ z) (level A s z) (level B y z) := by
  constructor
  · intro h z hz
    exact (symbol_iff (hp z hz)).mpr (congrFun h ⟨z,hz⟩)
  intro h
  funext z
  exact (symbol_iff (hp _ z.property)).mp (h _ z.property)

theorem code_embedding (hf : S.Finite) (hp : Positive σ S) (h : Included σ A B S) :
    ∃ U : Level → Level, Function.Injective U ∧ ∀ s, codes σ S A s = codes σ S B (U s) := by
  apply pack
  intro s
  obtain ⟨y,hy⟩ := h s
  rw [(codes_equal hp).mpr hy]
  exact open_cell hf hp B y

theorem code_bijection (hf : S.Finite) (hp : Positive σ S)
    (h : Included σ A B S) (h' : Included σ B A S) :
    ∃ U : Level ≃ Level, ∀ s, codes σ S A s = codes σ S B (U s) := by
  obtain ⟨F,hF,hf'⟩ := code_embedding hf hp h
  obtain ⟨G,hG,hg'⟩ := code_embedding hf hp h'
  obtain ⟨H,hH,hh⟩ := Function.Embedding.schroeder_bernstein_of_rel hF hG
    (fun s y => codes σ S A s = codes σ S B y) hf' (fun y => (hg' y).symm)
  exact ⟨Equiv.ofBijective H hH,hh⟩

theorem book_from_inclusions (hf : S.Finite) (hp : Positive σ S)
    (hg : Signal D a b A) (hh : Signal E a c B)
    (h : Included σ A B S) (h' : Included σ B A S) : Book σ D E S a b c := by
  obtain ⟨U,hU⟩ := record hg
  obtain ⟨V,hV⟩ := record hh
  obtain ⟨F,hF⟩ := code_bijection hf hp h h'
  refine ⟨(U.trans F).trans V.symm,?_⟩
  intro p z hz j
  simp only [hU,hV,Equiv.trans_apply,V.apply_symm_apply]
  exact (codes_equal hp).mp (hF _) z hz j

theorem attained_iff_book (hf : S.Finite) (hp : Positive σ S)
    (hg : Signal D a b A) (hh : Signal E a c B) :
    (Attained σ D E S a b c ∧ Attained σ E D S a c b) ↔ Book σ D E S a b c :=
  ⟨fun h => book_from_inclusions hf hp hg hh (h.1.included hg hh) (h.2.included hh hg),
    Book.both⟩

end Gravity.Plane.Grid
end

/-!
For periodic rational charts the attainable codes of a small positive
multiple of a fixed offset stabilize. Integer translations reduce the
calculation to finitely many convex feasibility sets.
-/
noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

def Periodic (σ : Pitch) (S : Set StationPoint) : Prop :=
  ∃ L > (0:ℝ), ∀ z ∈ S, ∀ i, ∃ m : ℤ, bary z i * L = (m:ℝ)*σ z

def raw (σ f : Pitch) (t : ℝ) (s : Level) (z : StationPoint) : ℝ :=
  (bary z ⬝ᵥ s + t*f z) / σ z

def address (σ f : Pitch) (S : Set StationPoint) (t : ℝ) (s : Level) : ↥S → ℤ :=
  fun z => ⌊raw σ f t s z⌋

def possible (σ f : Pitch) (S : Set StationPoint) (L : ℝ) (k : ↥S → ℤ) : Set ℝ :=
  {t | ∃ s ∈ Icc (0:Level) (fun _ => L), address σ f S t s = k}

theorem convex_possible (σ f : Pitch) (S : Set StationPoint) (L : ℝ) (k : ↥S → ℤ) :
    Convex ℝ (possible σ f S L k) := by
  rintro t ⟨x,hx,hx'⟩ r ⟨y,hy,hy'⟩ a b ha hb he
  refine ⟨a • x + b • y,(convex_Icc _ _) hx hy ha hb he,?_⟩
  funext z
  have hi : raw σ f t x z ∈ Ico (k z:ℝ) ((k z:ℝ)+1) :=
    Int.floor_eq_iff.mp (congrFun hx' z)
  have hj : raw σ f r y z ∈ Ico (k z:ℝ) ((k z:ℝ)+1) :=
    Int.floor_eq_iff.mp (congrFun hy' z)
  have hh := (convex_Ico (𝕜 := ℝ) _ _) hi hj ha hb he
  apply Int.floor_eq_iff.mpr
  rw [show raw σ f (a • t + b • r) (a • x + b • y) z =
    a • raw σ f t x z + b • raw σ f r y z by
    simp only [raw,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring]
  exact hh

theorem eventual_side {U : Set ℝ} (h : Convex ℝ U) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ U ↔ ∃ᶠ s in 𝓝[>] (0:ℝ), s ∈ U := by
  by_cases hv : ∃ᶠ s in 𝓝[>] (0:ℝ), s ∈ U
  · obtain ⟨r,hr,h₀⟩ := (hv.and_eventually self_mem_nhdsWithin).exists
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < r from h₀))] with t ht ht'
    obtain ⟨s,hs,hst⟩ := (hv.and_eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < t from ht)))).exists
    exact iff_of_true (h.ordConnected.out hs hr ⟨hst.le,ht'.le⟩) hv
  filter_upwards [not_frequently.mp hv] with t ht
  exact iff_of_false ht hv

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem finite_address (hf : S.Finite) (σ f : Pitch) (L : ℝ) :
    ∃ B : Set (↥S → ℤ), B.Finite ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:Level) (fun _ => L), address σ f S t s ∈ B := by
  let Ω := (Icc (0:ℝ) 1) ×ˢ (Icc (0:Level) (fun _ => L))
  have hk : IsCompact Ω := isCompact_Icc.prod isCompact_Icc
  have hh (z : ↥S) : ∃ J : Set ℤ, J.Finite ∧
      ∀ w ∈ Ω, ⌊raw σ f w.1 w.2 z⌋ ∈ J := by
    let F (w : ℝ × Level) := raw σ f w.1 w.2 z
    have hc : Continuous F :=
      ((continuous_const.dotProduct continuous_snd).add
        (continuous_fst.mul continuous_const)).div_const _
    obtain ⟨l,hl⟩ := (hk.image hc).bddBelow
    obtain ⟨r,hr⟩ := (hk.image hc).bddAbove
    refine ⟨Icc ⌊l⌋ ⌊r⌋,finite_Icc _ _,fun w hw => ?_⟩
    exact ⟨Int.floor_mono (hl ⟨w,hw,rfl⟩),Int.floor_mono (hr ⟨w,hw,rfl⟩)⟩
  let := hf.fintype
  choose J hfin hj using hh
  exact ⟨univ.pi J,Set.Finite.pi hfin,fun t ht s hs z _ => hj z (t,s) ⟨ht,hs⟩⟩

theorem finite_feasibility (hf : S.Finite) (σ f : Pitch) (L : ℝ) :
    ∃ e > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) e, ∀ s ∈ Ioo (0:ℝ) e, ∀ x ∈ Icc (0:Level) (fun _ => L),
      ∃ y ∈ Icc (0:Level) (fun _ => L), address σ f S s y = address σ f S t x := by
  obtain ⟨B,hB,hb⟩ := finite_address hf σ f L
  have hi : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k ∈ B,
      t ∈ possible σ f S L k ↔ ∃ᶠ s in 𝓝[>] (0:ℝ), s ∈ possible σ f S L k :=
    (eventually_all_finite hB).mpr fun k _ => eventual_side (convex_possible σ f S L k)
  obtain ⟨e,he,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hi.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)))
  refine ⟨e,he,?_⟩
  intro t ht s hs x hx
  have hk := hb t ⟨ht.1.le,(hu ht).2.le⟩ x hx
  exact ((hu hs).1 _ hk).mpr (((hu ht).1 _ hk).mp ⟨x,hx,rfl⟩)

theorem reduce_level {L : ℝ} (hl : 0 < L) (x : Level) :
    ∃ y ∈ Icc (0:Level) (fun _ => L), ∃ n : Fin 3 → ℤ, x = y + fun i => L*(n i:ℝ) := by
  let n (i) := ⌊x i/L⌋
  let y (i) := x i - L*(n i:ℝ)
  refine ⟨y,⟨?_,?_⟩,n,?_⟩
  · intro i
    exact sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hl).mp (Int.floor_le _))
  · intro i
    have hi := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (x i/L))
    change x i - L*(⌊x i/L⌋:ℝ) ≤ L
    linarith
  funext i
  exact (sub_add_cancel _ _).symm

theorem periodic_shift {L : ℝ}
    (hp : Positive σ S) (hr : ∀ z ∈ S, ∀ i, ∃ m : ℤ, bary z i * L = (m:ℝ)*σ z)
    (n : Fin 3 → ℤ) (f : Pitch) :
    ∃ g : ↥S → ℤ, ∀ t x,
      address σ f S t (x + fun i => L*(n i:ℝ)) = address σ f S t x + g := by
  choose m hm using (fun (z : ↥S) i => hr z z.property i)
  refine ⟨fun z => ∑ i, m z i * n i,?_⟩
  intro t x
  funext z
  change ⌊raw σ f t (x + fun i => L*(n i:ℝ)) z⌋ =
    ⌊raw σ f t x z⌋ + ∑ i, m z i * n i
  rw [← Int.floor_add_intCast]
  congr 1
  have hv : bary z.val ⬝ᵥ (fun i => L*(n i:ℝ)) =
      (↑(∑ i, m z i * n i):ℝ)*σ z := by
    rw [dotProduct,Int.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_mul,← mul_assoc,hm z i]
    ring
  rw [raw,raw,dotProduct_add,hv,add_right_comm,add_div,
    mul_div_cancel_right₀ _ (hp z z.property).ne']

theorem eventual_codes (hf : S.Finite) (hp : Positive σ S) (hr : Periodic σ S)
    (f : Pitch) :
    ∃ e > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) e, ∀ s ∈ Ioo (0:ℝ) e,
      ∀ x, ∃ y, address σ f S s y = address σ f S t x := by
  obtain ⟨L,hL,hj⟩ := hr
  obtain ⟨e,he,hu⟩ := finite_feasibility hf σ f L
  refine ⟨e,he,?_⟩
  intro t ht s hs x
  obtain ⟨x,hx,n,rfl⟩ := reduce_level hL x
  obtain ⟨y,_,hy⟩ := hu t ht s hs x hx
  obtain ⟨g,hg⟩ := periodic_shift hp hj n f
  exact ⟨y + fun i => L*(n i:ℝ),by rw [hg,hg,hy]⟩

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem adjusted (hc : Cocircular S) (h : PolarSpan M A)
    (h₁ : L 1 = 0) (h₂ : L M = -1) :
    ∃ r : Level, ∀ z ∈ S, residue A z = bary z ⬝ᵥ r + L A*(-residue M z) := by
  obtain ⟨k,hk⟩ := h
  have he := (free_split A).symm
  rw [hk] at he
  have hf : L A = -k := by
    conv_lhs => rw [he,map_add,map_smul,map_smul,h₁,h₂]
    simp
  have hv : VanishesModuloAffine S (A-k • M) := by
    rw [show A-k • M = halfTrace A • (1:Mat 2) by exact sub_eq_iff_eq_add'.mpr he]
    exact ((cocircular_iff S).mp hc).smul _
  obtain ⟨c,v,hh⟩ := hv
  let B := A-k • M
  refine ⟨![-c/2,(B 0 0-v 0-c)/2,(B 1 1-v 1-c)/2],?_⟩
  intro z hz
  have hi := hh z hz
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hi
  rw [hf]
  simp [bary,B,residue,dotProduct,mulVec,Fin.sum_univ_succ] at hi ⊢
  linear_combination -hi/2

theorem adjusted_codes (hc : Cocircular S) (h : PolarSpan M A)
    (h₁ : L 1 = 0) (h₂ : L M = -1) (σ : Pitch) :
    ∃ r : Level, ∀ x, codes σ S A x = address σ (fun z => -residue M z) S (L A) (x+r) := by
  obtain ⟨r,hr⟩ := adjusted hc h h₁ h₂
  refine ⟨r,?_⟩
  intro x
  funext z
  simp only [codes,address,raw,level,hr _ z.property,dotProduct_add,add_assoc]

theorem circular_shift (hp : Positive σ S) (hc : Cocircular S)
    (ha : PolarSpan M A) (hb : PolarSpan M B) (h₁ : L 1 = 0) (h₂ : L M = -1)
    (h : ∀ x, ∃ y, address σ (fun z => -residue M z) S (L B) y =
      address σ (fun z => -residue M z) S (L A) x) :
    Included σ A B S := by
  obtain ⟨r,hr⟩ := adjusted_codes hc ha h₁ h₂ σ
  obtain ⟨t,ht⟩ := adjusted_codes hc hb h₁ h₂ σ
  intro x
  obtain ⟨y,hy⟩ := h (x+r)
  exact ⟨y-t,(codes_equal hp).mp (by rw [hr,ht,sub_add_cancel,hy])⟩

theorem small_lag {f : ℝ → ℝ} (h : SignalCurve (fun t => f t • M) a G)
    (hp : 0 < f a) (h₁ : L 1 = 0) (h₂ : L M = -1) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] a, L (G b) ∈ Ioo (0:ℝ) ε := by
  have hi := h.lag (Or.inr ⟨h₁,h₂⟩) hp
  filter_upwards [hi.1.eventually (gt_mem_nhds he),hi.2] with b hb hh
  have hz : L 1 ≠ 1 := by rw [h₁]; norm_num
  exact ⟨by simpa [scaledLag,hz] using hh.1,by simpa [scaledLag,hz] using hb⟩

theorem circular_alias (hf : S.Finite) (hp : Positive σ S) (hr : Periodic σ S)
    (hc : Cocircular S) (hs : M.IsSymm) (hz : M.trace = 0) (hn : M ≠ 0)
    {f r : ℝ → ℝ} (h₁ : Continuous f) (h₂ : Continuous r) (ha : 0 < f a) (hb : 0 < r a) :
    ∀ᶠ b in 𝓝[>] a, Book σ (fun t => f t • M) (fun t => r t • M) S a b b := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  let L : Mat 2 →ₗ[ℝ] ℝ := -(u.comp freePart)
  have he : freePart M = M := by simp [freePart_apply,halfTrace_apply,hz]
  have hl : L 1 = 0 := by simp [L]
  have hl' : L M = -1 := by simp [L,he,hu]
  obtain ⟨e,he',hh⟩ := eventual_codes hf hp hr (fun z => -residue M z)
  obtain ⟨G,hG⟩ := signal_curve (h₁.smul continuous_const) (polarized_symm hs f) a
  obtain ⟨H,hH⟩ := signal_curve (h₂.smul continuous_const) (polarized_symm hs r) a
  filter_upwards [hG.2.2,hH.2.2,small_lag hG ha hl hl' he',small_lag hH hb hl hl' he']
    with b hg hh' ht hv
  have hx := hg.aligned hs hz hn
  have hy := hh'.aligned hs hz hn
  exact book_from_inclusions hf hp hg hh'
    (circular_shift hp hc hx hy hl hl' (hh _ ht _ hv))
    (circular_shift hp hc hy hx hl hl' (hh _ hv _ ht))

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem round_denominators (hz : z ∈ roundSites) (i : Fin 3) :
    ∃ n : ℤ, bary z i * 5 = (n:ℝ) := by
  simp only [roundSites,mem_insert_iff,mem_singleton_iff] at hz
  refine ⟨⌊bary z i * 5⌋,?_⟩
  rcases hz with h|h|h|h|h <;> subst z <;> fin_cases i <;> norm_num [bary]

theorem round_references : References roundSites := by
  intro i
  fin_cases i <;> simp [anchors,roundSites]

theorem round_finite : roundSites.Finite := by
  unfold roundSites
  simp

theorem split_periodic {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hi : ¬ Irrational (p/q)) : Periodic (splitPitch p q) roundSites := by
  rw [irrational_iff_ne_rational] at hi
  push Not at hi
  obtain ⟨i,j,hj,he⟩ := hi
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  rw [div_eq_div_iff hq.ne' hj'] at he
  refine ⟨5*(j:ℝ)^2*p,by positivity,?_⟩
  intro z hz k
  obtain ⟨n,hn⟩ := round_denominators hz k
  unfold splitPitch
  split
  · exact ⟨n*j^2,by push_cast; linear_combination (j:ℝ)^2*p*hn⟩
  exact ⟨n*j*i,by push_cast; linear_combination (j:ℝ)^2*p*hn + (n:ℝ)*(j:ℝ)*he⟩

theorem books_match (hw : Valid w)
    (h : ∀ a, ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) (T : Set ℝ) :
    Matches .full σ w (fun _ _ => 1) D E S T := by
  have he : pitch σ 1 = σ := by funext z; simp [pitch]
  intro a _
  constructor
  · intro U hU
    filter_upwards [h a,self_mem_nhdsWithin,hU] with b hb hb' hu
    exact ⟨b,hu,by simpa only [he] using hb,by simpa using hw a (b-a) (sub_pos.mpr hb')⟩
  intro U hU
  filter_upwards [h a,self_mem_nhdsWithin,hU] with b hb hb' hu
  refine ⟨b,hu,?_,by simpa using hw a (b-a) (sub_pos.mpr hb')⟩
  rw [he]
  obtain ⟨U,hU⟩ := hb
  refine ⟨U.symm,fun p z hz j => ?_⟩
  have hx := hU (U.symm p) z hz j
  rwa [U.apply_symm_apply,iff_comm] at hx

theorem no_short_grid (hf : S.Finite) (hp : Positive σ S) (hr : Periodic σ S)
    (hc : Cocircular S) :
    ∃ D E : Tide, VacuumProfile D ∧ VacuumProfile E ∧
      (∀ a, ∀ᶠ b in 𝓝[>] a, Book σ D E S a b b) ∧ ¬ Invariant.MapsOnto D E := by
  let M : Mat 2 := !![1,0;0,-1]
  have hs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hz : M.trace = 0 := by norm_num [M,trace_fin_two]
  have hn : M ≠ 0 := by
    intro he
    have hh := congrArg (fun N => N 0 0) he
    norm_num [M] at hh
  let f (t : ℝ) := t^2
  have hd := vacuum_polarized (f := fun _ => 1) hs hz contDiff_const
  have he := vacuum_polarized (f := fun t => 1+f t) hs hz (by unfold f; fun_prop)
  refine ⟨_,_,hd,he,fun a => ?_,Invariant.no_constant_map (f := f) (x := 1) (y := 0)
    hn hd he (by norm_num [f]) (by norm_num [f])⟩
  exact circular_alias hf hp hr hc hs hz hn continuous_const (by unfold f; fun_prop)
    one_pos (by unfold f; positivity)

end Gravity.Plane.Grid
end

noncomputable section
namespace Gravity.Plane.Grid
open Matrix Gravity.Parallel Axis Timing Seventh Gauge Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff


variable {a b c t d ε κ K : ℝ} {M N A B : Mat 2} {D E G H : Tide} {m : Mode} {n k : ℕ}
    {L : Mat 2 →ₗ[ℝ] ℝ} {F : Window} {S : Set StationPoint} {T : Set ℝ} {w δ r : Allowance}
    {β σ : Pitch} {z : StationPoint} {s y : Level}

theorem round_test (w : Allowance) (T : Set ℝ) :
    Gauge.VacuumCriterion .full w roundSites T ↔ Gauge.Fine .full w 1 T := by
  constructor
  · rintro (⟨h,_⟩|⟨_,h⟩|⟨_,_,h⟩)
    · obtain ⟨k,v,hv⟩ := (cocircular_iff _).mp round_circle
      exact False.elim (one_ne_zero (h 1 k v Matrix.isSymm_one hv).1)
    · exact h.lower (by decide)
    exact h
  exact fun h => Or.inr (Or.inr ⟨round_circle,round_count.ge,h⟩)

theorem round_sharp {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hw : Valid w) (T : Set ℝ) :
    (Vacuum .full (splitPitch p q) w (fun _ _ => 1) roundSites T ↔
      Irrational (p/q) ∧ Gauge.Fine .full w 1 T) ∧
    (VacuumMaps .full (splitPitch p q) w (fun _ _ => 1) roundSites T ↔
      Irrational (p/q) ∧ Gauge.Fine .full w 1 T) := by
  have hδ : Strict (fun _ _ => 1) := fun _ _ _ => one_pos
  by_cases hi : Irrational (p/q)
  · have hh := classification (m := .full) hw hδ one_pos round_finite
      (split_positive hp hq _) (fun _ => ⟨round_references,split_separated hi _⟩) T
    have hu := (mixed hw hδ one_pos round_finite round_references hp hq hi T).1
    rw [and_iff_right hi]
    have hv := hu.trans (round_test w T)
    exact ⟨hv,hh.2.2.2.1.trans hv⟩
  obtain ⟨D,E,hd,he,hb,hf⟩ := no_short_grid round_finite (split_positive hp hq _)
    (split_periodic hp hq hi) round_circle
  have hh := books_match hw hb T
  have hn : D ≠ E := by
    intro heq
    apply hf
    rw [heq]
    exact (Invariant.Isometric.refl E).onto
  exact ⟨⟨fun h => False.elim (hn (h D E hd he hh)),fun h => False.elim (hi h.1)⟩,
    ⟨fun h => False.elim (hf (h D E hd he hh)),fun h => False.elim (hi h.1)⟩⟩

end Gravity.Plane.Grid
end
