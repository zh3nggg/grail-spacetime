import Gpt.GravityAuditEmission

/-!
Here the constant nonzero polarization is supplied before the sites
are chosen. For the affine nuisance terms and the two accessible
quadratic coefficients, exactly five fixed lines are needed.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {a b κ : ℝ} {M A P : Mat 2} {D E G : ℝ → Mat 2}
  {S : Set (FieldVec 2)} {T : Set ℝ} {ρ σ : ℝ → ℝ} {L : Mat 2 →ₗ[ℝ] ℝ}

def PolarSites (S : Set (FieldVec 2)) (P : Mat 2) : Prop :=
  ∀ c d : ℝ, VanishesModuloAffine S (c • P + d • (1 : Mat 2)) → c = 0 ∧ d = 0

theorem PolarSites.visible (h : PolarSites S P) (ha : PolarSpan P A)
    (hm : VanishesModuloAffine S A) : A = 0 := by
  obtain ⟨c,hc⟩ := ha
  have he : c • P + halfTrace A • (1 : Mat 2) = A := by rw [← hc,free_split]
  obtain ⟨hx,hy⟩ := h c (halfTrace A) (he.symm ▸ hm)
  simpa only [hx,hy,zero_smul,add_zero] using he.symm

theorem polar_shadow (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0)
    (hq : ¬ PolarSites S P) : ∃ L, Shadow S P L := by
  unfold PolarSites at hq
  push Not at hq
  obtain ⟨c,d,hv,hh⟩ := hq
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  by_cases hc : c = 0
  · have hd : d ≠ 0 := hh hc
    have hm : VanishesModuloAffine S (1 : Mat 2) := by
      have h := hv.smul d⁻¹
      rwa [hc,zero_smul,zero_add,inv_smul_smul₀ hd] at h
    let L : Mat 2 →ₗ[ℝ] ℝ := -(u.comp freePart)
    have he : freePart P = P := by simp [freePart_apply,halfTrace_apply,hz]
    refine ⟨L,hs,hz,hn,Or.inr ⟨by simp [L],by simp [L,he,hu]⟩,?_⟩
    rintro A ⟨k,hk⟩ hl
    have h₀ : k = 0 := by simpa [L,hk,hu] using hl
    have heq := free_split A
    rw [hk,h₀,zero_smul,zero_add] at heq
    rw [← heq]
    exact hm.smul _
  let α := c⁻¹*d
  have hm : VanishesModuloAffine S (P + α • (1 : Mat 2)) := by
    have h := hv.smul c⁻¹
    rwa [smul_add,inv_smul_smul₀ hc,smul_smul] at h
  let L : Mat 2 →ₗ[ℝ] ℝ := halfTrace - α • (u.comp freePart)
  refine ⟨L,hs,hz,hn,Or.inl (by simp [L]),?_⟩
  rintro A ⟨k,hk⟩ hl
  have he : halfTrace A = α*k := by
    change halfTrace A - α • u (freePart A) = 0 at hl
    rw [hk,map_smul,hu,smul_eq_mul,smul_eq_mul,mul_one] at hl
    exact sub_eq_zero.mp hl
  have heq : A = k • (P + α • (1 : Mat 2)) := by
    conv_lhs => rw [← free_split A,hk,he]
    rw [smul_add,smul_smul,mul_comm k]
  rw [heq]
  exact hm.smul _

theorem PolarSites.affine (h : PolarSites S P) (hs : P.IsSymm) (hz : P.trace = 0)
    (k : ℝ) (r : FieldVec 2) (hr : ∀ z ∈ S, k + z ⬝ᵥ r = 0) :
    k = 0 ∧ r = 0 := by
  have hu : VanishesModuloAffine S ((r ⬝ᵥ r) • P + (r ⬝ᵥ (P *ᵥ r)) • (1 : Mat 2)) := by
    refine ⟨0,(-2*k) • (P *ᵥ r),?_⟩
    intro z hZ
    have hh := hr z hZ
    obtain ⟨h₁,h₂⟩ := trace_entries hs hz
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,h₁,h₂] at hh ⊢
    linear_combination 2*(z 0*(P 0 0*r 0+P 0 1*r 1)+z 1*(P 0 1*r 0-P 0 0*r 1))*hh
  have h₀ := (h _ _ hu).1
  have hr' : r = 0 := by
    simp [dotProduct,Fin.sum_univ_two] at h₀
    funext i
    fin_cases i <;> simp <;> nlinarith
  refine ⟨?_,hr'⟩
  by_contra hk
  have hx : VanishesModuloAffine S ((1:ℝ) • P + (0:ℝ) • (1 : Mat 2)) := by
    refine ⟨0,0,fun z hz => ?_⟩
    exact (hk (by simpa [hr'] using hr z hz)).elim
  exact one_ne_zero (h _ _ hx).1

abbrev PolarCode := ℝ × (FieldVec 2 × (ℝ × ℝ))

def polarEval (S : Set (FieldVec 2)) (P : Mat 2) : PolarCode →ₗ[ℝ] (↥S → ℝ) where
  toFun x z := x.2.2.1 * (z.val ⬝ᵥ (P *ᵥ z.val)) + x.2.2.2 * (z.val ⬝ᵥ z.val) -
    (x.1 + z.val ⬝ᵥ x.2.1)
  map_add' x y := by
    funext z
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,dotProduct_add]
    ring
  map_smul' c x := by
    funext z
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,dotProduct_smul,
      RingHom.id_apply]
    ring

theorem PolarSites.minimum (h : PolarSites S P) (hs : P.IsSymm) (hz : P.trace = 0) :
    5 ≤ S.encard := by
  classical
  by_cases hf : S.Finite
  · let := hf.fintype
    have hi : Function.Injective (polarEval S P) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨k,r,c,d⟩ hp
      have hv : VanishesModuloAffine S (c • P + d • (1 : Mat 2)) := by
        refine ⟨k,r,?_⟩
        intro z hZ
        rw [add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
          dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
        exact sub_eq_zero.mp (congrFun hp ⟨z,hZ⟩)
      obtain ⟨hc,hd⟩ := h _ _ hv
      have ha := h.affine hs hz k r (fun z hZ => by
        have hh := congrFun hp ⟨z,hZ⟩
        simp [polarEval,hc,hd] at hh ⊢
        linarith)
      rw [hc,hd,ha.1,ha.2]
      rfl
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    have he : 5 ≤ Fintype.card S := by simpa [PolarCode,FieldVec,Vec] using hh
    rw [Set.encard,ENat.card_eq_coe_fintype_card]
    exact_mod_cast he
  rw [Infinite.encard_eq hf]
  exact le_top

def straightFive : Set (FieldVec 2) := {![0,0],![1,0],![0,1],![2,0],![0,2]}
def cornerFive : Set (FieldVec 2) := {![0,0],![1,0],![0,1],![2,0],![1,1]}

theorem straightFive_good (hz : P.trace = 0) (hp : P 0 0 ≠ 0) : PolarSites straightFive P := by
  rintro c d ⟨k,r,h⟩
  have e₀ := h ![0,0] (by simp [straightFive])
  have e₁ := h ![1,0] (by simp [straightFive])
  have e₂ := h ![0,1] (by simp [straightFive])
  have e₃ := h ![2,0] (by simp [straightFive])
  have e₄ := h ![0,2] (by simp [straightFive])
  rw [trace_fin_two] at hz
  have ht : P 1 1 = -P 0 0 := by linarith
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two,ht] at e₀ e₁ e₂ e₃ e₄
  have hc : c * P 0 0 = 0 := by linarith
  exact ⟨(mul_eq_zero.mp hc).resolve_right hp,by linarith⟩

theorem cornerFive_good (hs : P.IsSymm) (hp : P 0 1 ≠ 0) : PolarSites cornerFive P := by
  rintro c d ⟨k,r,h⟩
  have e₀ := h ![0,0] (by simp [cornerFive])
  have e₁ := h ![1,0] (by simp [cornerFive])
  have e₂ := h ![0,1] (by simp [cornerFive])
  have e₃ := h ![2,0] (by simp [cornerFive])
  have e₄ := h ![1,1] (by simp [cornerFive])
  have ht : P 1 0 = P 0 1 := hs.apply 0 1
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two,ht] at e₀ e₁ e₂ e₃ e₄
  have hc : c * P 0 1 = 0 := by linarith
  have he := (mul_eq_zero.mp hc).resolve_right hp
  subst c
  exact ⟨rfl,by linarith⟩

theorem five_upper (x y z p q : FieldVec 2) :
    ({x,y,z,p,q} : Set (FieldVec 2)).encard ≤ 5 := by
  calc
    _ ≤ _ := encard_insert_le _ _
    _ ≤ _ := add_le_add_left (encard_insert_le _ _) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (encard_insert_le _ _) 1) 1) 1
    _ = _ := by rw [encard_singleton]; norm_num


theorem polar_five (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) :
    ∃ S, (S = straightFive ∨ S = cornerFive) ∧ S.encard = 5 ∧ PolarSites S P := by
  rcases trace_ne hs hz hn with hp|hp
  · have h := straightFive_good hz hp
    exact ⟨_,Or.inl rfl,le_antisymm (five_upper _ _ _ _ _) (h.minimum hs hz),h⟩
  have h := cornerFive_good hs hp
  exact ⟨_,Or.inr rfl,le_antisymm (five_upper _ _ _ _ _) (h.minimum hs hz),h⟩

/-- Under a prescribed polarization the matched data can be extended
to every transverse line on the same pair of short windows. -/
theorem PolarSites.upgrade (h : PolarSites S P) (hs : P.IsSymm) (hz : P.trace = 0)
    (hn : P ≠ 0) (κ : ℝ) (hr : Continuous ρ) (ht : Continuous σ)
    (hm : Asynchronous (emitter κ P ρ) (emitter κ P σ) S a)
    (U : Set (FieldVec 2)) : Asynchronous (emitter κ P ρ) (emitter κ P σ) U a := by
  have hD := biased_cont P (continuous_const (y := (1:ℝ)))
    (show Continuous (fun t => κ * ρ t / 2) from (continuous_const.mul hr).div_const _)
  have hE := biased_cont P (continuous_const (y := (1:ℝ)))
    (show Continuous (fun t => κ * σ t / 2) from (continuous_const.mul ht).div_const _)
  obtain ⟨G,hG⟩ := signal_curve hD (biased_symm hs _ _) a
  obtain ⟨H,hH⟩ := signal_curve hE (biased_symm hs _ _) a
  have hev : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), Signal (emitter κ P ρ) a p.1 (G p.1) ∧
      Signal (emitter κ P σ) a p.2 (H p.2) :=
    eventually_prod_iff.mpr ⟨_,hG.2.2,_,hH.2.2,fun {x} hx {y} hy => And.intro hx hy⟩
  unfold Asynchronous at hm ⊢
  apply (hm.and_eventually hev).mono
  rintro ⟨x,y⟩ ⟨hr,h₀,h₁⟩
  have hu := h.visible ((h₀.aligned_biased hs hz hn).sub
    (h₁.aligned_biased hs hz hn)) (h₀.gap h₁ hr)
  apply (h₀.catalogue h₁ (S := U) ?_).shared
  rw [hu]
  exact ⟨0,0,fun _ _ => by simp⟩

def FixedEmission (κ : ℝ) (P : Mat 2) (S : Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ ρ σ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ σ → (∀ t, 0 ≤ ρ t) → (∀ t, 0 ≤ σ t) →
    (∀ a ∈ T, Asynchronous (emitter κ P ρ) (emitter κ P σ) S a) → ρ = σ

def FixedEmissionCatalogues (κ : ℝ) (P : Mat 2) (S : Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ ρ σ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ σ → (∀ t, 0 < ρ t) → (∀ t, 0 < σ t) →
    (∀ a ∈ T, CoversShort (emitter κ P ρ) (emitter κ P σ) S a ∧
      CoversShort (emitter κ P σ) (emitter κ P ρ) S a) → ρ = σ

theorem FixedEmission.catalogues (h : FixedEmission κ P S T) :
    FixedEmissionCatalogues κ P S T :=
  fun ρ σ hr ht hp hq hm => h ρ σ hr ht (fun t => (hp t).le) (fun t => (hq t).le)
    (fun a ha => (hm a ha).1.asynchronous)

theorem PolarSites.recover (h : PolarSites S P) (hs : P.IsSymm) (hz : P.trace = 0)
    (hn : P ≠ 0) (hk : 0 < κ) (ht : Dense T) : FixedEmission κ P S T := by
  intro ρ σ hρ hσ hp hq hm
  have hd := emitter_energy hk hs hz hρ hp
  have he := emitter_energy hk hs hz hσ hq
  have hw : Dense (WeylActive (emitter κ P ρ)) := by
    rw [weyl_active_eq hd.tide]
    intro t
    apply subset_closure
    change freePart _ ≠ 0
    rwa [emitter_free hz]
  have hi := ((emission_sampling_iff hd hk (sum_quadratic 2) T).1.mpr ⟨ht,hw⟩) _ _ he
    (fun a ha => h.upgrade hs hz hn κ hρ.continuous hσ.continuous (hm a ha) _)
  funext t
  simpa only [radiation,axis_u] using hi t

theorem FixedEmissionCatalogues.sites (h : FixedEmissionCatalogues κ P S T)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) (hk : 0 < κ) : PolarSites S P := by
  by_contra hx
  obtain ⟨L,hl⟩ := polar_shadow hs hz hn hx
  obtain ⟨_,_,_,hh⟩ := hl.emitter_pair hk (ρ := fun _ => 1) (σ := fun _ => 2)
    contDiff_const contDiff_const (by intro; norm_num) (by intro; norm_num)
  have he := h _ _ contDiff_const contDiff_const (by intro; norm_num) (by intro; norm_num)
    (fun a _ => hh a)
  have hi := congrFun he 0
  norm_num at hi

theorem FixedEmissionCatalogues.dense (h : FixedEmissionCatalogues κ P S T) : Dense T := by
  intro x
  by_contra hx
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure T)ᶜ from hx))
  let f : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let ρ := fun _ : ℝ => (1:ℝ)
  let σ := fun t => 1 + f t
  have hp : ContDiff ℝ ∞ σ := contDiff_const.add f.contDiff
  have hi : ∀ t, 0 < σ t := fun _ => add_pos_of_pos_of_nonneg one_pos f.nonneg
  have hq : ρ = σ := by
    refine h _ _ contDiff_const hp (fun _ => one_pos) hi ?_
    intro a ha
    have hu : r ≤ dist a x := le_of_not_gt fun h' =>
      hb (Metric.mem_ball.mpr h') (subset_closure ha)
    have he : emitter κ P ρ =ᶠ[𝓝 a] emitter κ P σ := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist (continuous_const (y := x)))).mem_nhds
          (show a ∈ {t : ℝ | r/2 < dist t x} from by change r/2 < dist a x; linarith)] with t ht
      have hh : f t = 0 := f.zero_of_le_dist (le_of_lt ht)
      simp [emitter,biased,ρ,σ,hh]
    exact ⟨local_catalogues_eq he S,local_catalogues_eq he.symm S⟩
  have hf : f x = 1 := f.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]; exact f.rIn_pos.le)
  have hi := congrFun hq x
  norm_num [ρ,σ,hf] at hi

theorem fixed_emission_iff (hs : P.IsSymm) (hz : P.trace = 0)
    (hn : P ≠ 0) (hk : 0 < κ) (S : Set (FieldVec 2)) (T : Set ℝ) :
    (FixedEmission κ P S T ↔ PolarSites S P ∧ Dense T) ∧
    (FixedEmissionCatalogues κ P S T ↔ PolarSites S P ∧ Dense T) := by
  have h (hi : PolarSites S P ∧ Dense T) := hi.1.recover hs hz hn hk hi.2
  exact ⟨⟨fun g => ⟨g.catalogues.sites hs hz hn hk,g.catalogues.dense⟩,h⟩,
    ⟨fun g => ⟨g.sites hs hz hn hk,g.dense⟩,fun h₀ => (h h₀).catalogues⟩⟩

theorem fixed_emission_optimum (hs : P.IsSymm) (hz : P.trace = 0)
    (hn : P ≠ 0) (hk : 0 < κ) (ht : Dense T) :
    (∃ S, (S = straightFive ∨ S = cornerFive) ∧ S.encard = 5 ∧ FixedEmission κ P S T) ∧
    ∀ S, FixedEmissionCatalogues κ P S T → 5 ≤ S.encard := by
  obtain ⟨S,hu,hc,h⟩ := polar_five hs hz hn
  exact ⟨⟨S,hu,hc,h.recover hs hz hn hk ht⟩,
    fun _ hi => (hi.sites hs hz hn hk).minimum hs hz⟩

#print axioms polar_shadow
#print axioms PolarSites.minimum
#print axioms PolarSites.upgrade
#print axioms fixed_emission_iff
#print axioms fixed_emission_optimum


/-! Each launch can have its own sites. To project the two time-free
limits onto one entry, the record must determine the scalar part of
the source matrix and that entry of its trace-free part. -/

variable {i j : Fin 2} {X : ℝ → Set (FieldVec 2)}

def SeesEntry (S : Set (FieldVec 2)) (i j : Fin 2) : Prop :=
  ∀ M : Mat 2, M.IsSymm → VanishesModuloAffine S M →
    halfTrace M = 0 ∧ freePart M i j = 0

def chartEntry (i j : Fin 2) : Mat 2 →ₗ[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chartEntry_cont (i j : Fin 2) : Continuous (fun M : Mat 2 => M i j) :=
  (chartEntry i j).continuous_of_finiteDimensional

theorem SeesEntry.same (h : SeesEntry S i j)
    (h₁ : Signal D a b A) {c : ℝ} (h₂ : Signal E a c M)
    (hr : SharedReading D E S a b c) :
    halfTrace A = halfTrace M ∧ freePart A i j = freePart M i j := by
  obtain ⟨hl,hu⟩ := h _ (h₁.1.sub h₂.1) (h₁.gap h₂ hr)
  rw [map_sub] at hl
  rw [map_sub,Matrix.sub_apply] at hu
  exact ⟨sub_eq_zero.mp hl,sub_eq_zero.mp hu⟩

theorem Asynchronous.free_entry (h : Asynchronous D E S a) (hv : SeesEntry S i j)
    (hd : RegularTide 2 D) (he : RegularTide 2 E) :
    freePart (D a) i j = freePart (E a) i j := by
  obtain ⟨G,hG⟩ := signal_curve hd.1.continuous hd.2 a
  obtain ⟨H,hH⟩ := signal_curve he.1.continuous he.2 a
  have hi := ((chartEntry_cont i j).tendsto _).comp (hG.free_limit.comp
    (tendsto_fst : Tendsto Prod.fst (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a)))
  have hj := ((chartEntry_cont i j).tendsto _).comp (hH.free_limit.comp
    (tendsto_snd : Tendsto Prod.snd (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a)))
  apply tendsto_nhds_unique_of_frequently_eq hi hj
  unfold Asynchronous at h
  have hev : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), Signal D a p.1 (G p.1) ∧ Signal E a p.2 (H p.2) :=
    eventually_prod_iff.mpr ⟨_,hG.2.2,_,hH.2.2,fun {x} hx {y} hy => And.intro hx hy⟩
  apply (h.and_eventually hev).mono
  rintro ⟨x,y⟩ ⟨hr,h₀,h₁⟩
  obtain ⟨hu,hw⟩ := hv.same h₀ h₁ hr
  change tidalRead (G x) i j = tidalRead (H y) i j
  simp only [tidalRead,Matrix.smul_apply,hu,hw]

theorem Asynchronous.ricci_entry (h : Asynchronous D E S a) (hv : SeesEntry S i j)
    (hd : RegularTide 2 D) (he : RegularTide 2 E)
    (hw : ∀ t, freePart (D t) = freePart (E t)) :
    (halfTrace (D a) • freePart (D a)) i j = (halfTrace (E a) • freePart (E a)) i j := by
  obtain ⟨G,hG,hg⟩ := signal_with_tail hd.1 hd.2 a
  obtain ⟨H,hH,hh⟩ := signal_with_tail he.1 he.2 a
  have hi := ((chartEntry_cont i j).tendsto _).comp ((hG.corrected_limit (hd.2 a) hg).comp
    (tendsto_fst : Tendsto Prod.fst (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a)))
  have hj := ((chartEntry_cont i j).tendsto _).comp ((hH.corrected_limit (he.2 a) hh).comp
    (tendsto_snd : Tendsto Prod.snd (𝓝[>] a ×ˢ 𝓝[>] a) (𝓝[>] a)))
  have h₁ := free_deriv_equal (hd.1.differentiable (by simp)) (he.1.differentiable (by simp)) hw
  have hd' := hd.1
  have he' := he.1
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv] at hd' he'
  have h₂ := free_deriv_equal (hd'.2.2.differentiable (by simp)) (he'.2.2.differentiable (by simp)) h₁
  erw [h₂ a,h₁ a,hw a] at hi
  unfold Asynchronous at h
  have hev : ∀ᶠ p in (𝓝[>] a ×ˢ 𝓝[>] a), Signal D a p.1 (G p.1) ∧ Signal E a p.2 (H p.2) :=
    eventually_prod_iff.mpr ⟨_,hG.2.2,_,hH.2.2,fun {x} hx {y} hy => And.intro hx hy⟩
  have hu := tendsto_nhds_unique_of_frequently_eq hi hj (by
    apply (h.and_eventually hev).mono
    rintro ⟨x,y⟩ ⟨hr,h₀,h₃⟩
    obtain ⟨hu,hy⟩ := hv.same h₀ h₃ hr
    simp only [Function.comp_apply,correctedRead,Matrix.add_apply,Matrix.smul_apply,hu,hy])
  rw [hw]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hu ⊢
  have step (x y z w : ℝ) (heq : x / 15 * z - 1 / 60 * w = y / 15 * z - 1 / 60 * w) :
      x * z = y * z := by linarith
  exact step _ _ _ (freePart (deriv (deriv E) a) i j) hu

def EntryDense (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ i j, Dense {a | a ∈ T ∧ SeesEntry (X a) i j}

def VaryingMatch (D E : ℝ → Mat 2) (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ a ∈ T, Asynchronous D E (X a) a

theorem EntryDense.extend (h : EntryDense X T) (hd : Continuous D) (he : Continuous E)
    (hm : ∀ a ∈ T, ∀ i j, SeesEntry (X a) i j → D a i j = E a i j) :
    ∀ a, D a = E a := by
  intro a
  ext i j
  refine (isClosed_eq ((chartEntry_cont i j).comp hd)
    ((chartEntry_cont i j).comp he)).closure_subset_iff.mpr ?_ (h i j a)
  exact fun t ht => hm t ht.1 i j ht.2

theorem EntryDense.recover (h : EntryDense X T) (hd : RegularTide 2 D)
    (he : RegularTide 2 E) (hm : VaryingMatch D E X T) :
    (∀ a, freePart (D a) = freePart (E a)) ∧ EqOn D E (closure (nonScalar D)) := by
  have hc := freePart.continuous_of_finiteDimensional
  have ht := halfTrace.continuous_of_finiteDimensional
  have hw : ∀ a, freePart (D a) = freePart (E a) := h.extend
    (hc.comp hd.1.continuous) (hc.comp he.1.continuous)
    (fun a ha _ _ hv => (hm a ha).free_entry hv hd he)
  have hh : ∀ t, halfTrace (D t) • freePart (D t) = halfTrace (E t) • freePart (E t) := h.extend
    ((ht.comp hd.1.continuous).smul (hc.comp hd.1.continuous))
    ((ht.comp he.1.continuous).smul (hc.comp he.1.continuous))
    (fun a ha _ _ hv => (hm a ha).ricci_entry hv hd he hw)
  have hx : EqOn D E (nonScalar D) := by
    intro t ht
    have hz := hh t
    rw [← hw t] at hz
    have hy : halfTrace (D t) = halfTrace (E t) :=
      sub_eq_zero.mp ((smul_eq_zero.mp (show (halfTrace (D t)-halfTrace (E t)) • freePart (D t) = 0 by
        rw [sub_smul,hz,sub_self])).resolve_right ht)
    calc
      _ = _ := (free_split _).symm
      _ = _ := by rw [hw t,hy,free_split]
  exact ⟨hw,hx.of_subset_closure hd.1.continuous.continuousOn
    he.1.continuous.continuousOn subset_closure Subset.rfl⟩

def VaryingArray (κ : ℝ) (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ D E U Z, EnergySolution κ D U → EnergySolution κ E Z → Dense (WeylActive D) →
    VaryingMatch D E X T → D = E ∧ U = Z

theorem EntryDense.energy (h : EntryDense X T) (hk : 0 < κ) : VaryingArray κ X T := by
  intro D E U Z hd he hw hm
  rw [weyl_active_eq hd.tide] at hw
  have hh := (h.recover hd.tide he.tide hm).2
  have hx : D = E := funext fun a => hh (hw a)
  exact ⟨hx,by rw [(hd.geometry hk).2.2.2.2.1,(he.geometry hk).2.2.2.2.1,hx]⟩

/-! Two fixed five-line arrays are enough when their launch phases
are interleaved. The sampling sets can be countable even if T is not. -/

def diagonalFive : Set (FieldVec 2) :=
  {![0,0],![1,1],![-1,-1],![1,-1],![-1,1]}

theorem straight_entry (i : Fin 2) : SeesEntry straightFive i i := by
  rintro M _ ⟨k,r,h⟩
  have e₀ := h ![0,0] (by simp [straightFive])
  have e₁ := h ![1,0] (by simp [straightFive])
  have e₂ := h ![0,1] (by simp [straightFive])
  have e₃ := h ![2,0] (by simp [straightFive])
  have e₄ := h ![0,2] (by simp [straightFive])
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two] at e₀ e₁ e₂ e₃ e₄
  have hx : M 0 0 = 0 := by linarith
  have hy : M 1 1 = 0 := by linarith
  fin_cases i <;> simp [freePart_apply,halfTrace_apply,trace_fin_two,hx,hy]

theorem diagonal_entry (hij : i ≠ j) : SeesEntry diagonalFive i j := by
  rintro M hs ⟨k,r,h⟩
  have e₀ := h ![0,0] (by simp [diagonalFive])
  have e₁ := h ![1,1] (by simp [diagonalFive])
  have e₂ := h ![-1,-1] (by simp [diagonalFive])
  have e₃ := h ![1,-1] (by simp [diagonalFive])
  have e₄ := h ![-1,1] (by simp [diagonalFive])
  have ht : M 1 0 = M 0 1 := hs.apply 0 1
  norm_num [dotProduct,Matrix.mulVec,Fin.sum_univ_two,ht] at e₀ e₁ e₂ e₃ e₄
  have hx : M 0 1 = 0 := by linarith
  have hy : halfTrace M = 0 := by rw [halfTrace_apply,trace_fin_two]; linarith
  refine ⟨hy,?_⟩
  rw [freePart_apply,hy,zero_smul,sub_zero]
  fin_cases i <;> fin_cases j <;> simp_all

open TopologicalSpace in
theorem split_launches (ht : Dense T) :
    ∃ U V : Set ℝ, Dense U ∧ Dense V ∧ U.Countable ∧ V.Countable ∧
      U ⊆ T ∧ V ⊆ T ∧ Disjoint U V := by
  classical
  have hb := isBasis_countableBasis ℝ
  obtain ⟨W,hW,_,_⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : ℝ)) isOpen_univ
  let : Nonempty (↥(countableBasis ℝ) × Bool) := ⟨⟨⟨W,hW⟩,false⟩⟩
  obtain ⟨q,hq⟩ := exists_surjective_nat (↥(countableBasis ℝ) × Bool)
  have pick (n : ℕ) (u : ∀ m : ℕ, m < n → ℝ) :
      ∃ x ∈ (q n).1.val, x ∈ T ∧ ∀ m (h : m < n), x ≠ u m h := by
    let f := fun i : Fin n => u i.val i.isLt
    obtain ⟨x,hx,hy,hz⟩ := (ht.sdiff_finite (finite_range f)).inter_open_nonempty _
      (isOpen_of_mem_countableBasis (q n).1.property)
      (nonempty_of_mem_countableBasis (q n).1.property)
    exact ⟨x,hx,hy,fun m h he => hz ⟨⟨m,h⟩,he.symm⟩⟩
  choose sel hsel using pick
  let seq := fun n => Nat.strongRecOn (motive := fun _ => ℝ) n sel
  have he (n : ℕ) : seq n = sel n (fun m _ => seq m) := Nat.strongRecOn_eq sel n
  have hi (n : ℕ) : seq n ∈ (q n).1.val ∧ seq n ∈ T ∧ ∀ m < n, seq n ≠ seq m := by
    rw [he n]
    exact hsel n (fun m _ => seq m)
  have hj : Function.Injective seq := by
    intro m n e
    rcases lt_trichotomy m n with hl|hl|hl
    · exact ((hi n).2.2 m hl e.symm).elim
    · exact hl
    exact ((hi m).2.2 n hl e).elim
  let chooseSet := fun b : Bool => seq '' {n | (q n).2 = b}
  have hd (b : Bool) : Dense (chooseSet b) := by
    rw [hb.dense_iff]
    intro Z hZ _
    obtain ⟨n,hn⟩ := hq (⟨Z,hZ⟩,b)
    have hx := (hi n).1
    rw [hn] at hx
    exact ⟨seq n,hx,⟨n,show (q n).2 = b from by rw [hn],rfl⟩⟩
  have hc (b : Bool) : (chooseSet b).Countable := (countable_range seq).mono
    (image_subset_range _ _)
  have hs (b : Bool) : chooseSet b ⊆ T := by
    rintro _ ⟨n,_,rfl⟩
    exact (hi n).2.1
  refine ⟨_,_,hd true,hd false,hc _,hc _,hs _,hs _,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨m,hm,rfl⟩ ⟨n,hn,heq⟩
  change (q m).2 = true at hm
  change (q n).2 = false at hn
  rw [hj heq,hm] at hn
  contradiction

open scoped Classical in
def alternating (U V : Set ℝ) (t : ℝ) : Set (FieldVec 2) :=
  if t ∈ U then straightFive else if t ∈ V then diagonalFive else ∅

theorem alternating_dense {U V : Set ℝ} (hu : Dense U) (hv : Dense V) (hu' : U ⊆ T)
    (hv' : V ⊆ T) (h : Disjoint U V) : EntryDense (alternating U V) T := by
  intro i j
  by_cases hij : i = j
  · subst j
    apply hu.mono
    intro t ht
    exact ⟨hu' ht,by simpa [alternating,ht] using straight_entry i⟩
  apply hv.mono
  intro t ht
  have hx : t ∉ U := fun hh => Set.disjoint_left.mp h hh ht
  exact ⟨hv' ht,by simpa [alternating,ht,hx] using diagonal_entry hij⟩

#print axioms Asynchronous.ricci_entry
#print axioms EntryDense.recover
#print axioms split_launches
#print axioms alternating_dense

def VaryingEmission (κ : ℝ) (P : Mat 2) (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ ρ σ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ σ → (∀ t, 0 ≤ ρ t) → (∀ t, 0 ≤ σ t) →
    (∀ a ∈ T, Asynchronous (emitter κ P ρ) (emitter κ P σ) (X a) a) → ρ = σ

def VaryingEmissionCatalogues (κ : ℝ) (P : Mat 2) (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :=
  ∀ ρ σ : ℝ → ℝ, ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ σ → (∀ t, 0 < ρ t) → (∀ t, 0 < σ t) →
    (∀ a ∈ T, CoversShort (emitter κ P ρ) (emitter κ P σ) (X a) a ∧
      CoversShort (emitter κ P σ) (emitter κ P ρ) (X a) a) → ρ = σ

theorem VaryingEmission.catalogues (h : VaryingEmission κ P X T) :
    VaryingEmissionCatalogues κ P X T :=
  fun ρ σ hr ht hp hq hm => h ρ σ hr ht (fun t => (hp t).le) (fun t => (hq t).le)
    (fun a ha => (hm a ha).1.asynchronous)

theorem varying_recover (h : Dense {a | a ∈ T ∧ PolarSites (X a) P}) (hs : P.IsSymm) (hz : P.trace = 0)
    (hn : P ≠ 0) (hk : 0 < κ) : VaryingEmission κ P X T := by
  intro ρ σ hρ hσ hp hq hm
  have hd := emitter_energy hk hs hz hρ hp
  have he := emitter_energy hk hs hz hσ hq
  have hw : Dense (WeylActive (emitter κ P ρ)) := by
    rw [weyl_active_eq hd.tide]
    intro t
    apply subset_closure
    change freePart _ ≠ 0
    rwa [emitter_free hz]
  have hi := ((emission_sampling_iff hd hk (sum_quadratic 2) _).1.mpr ⟨h,hw⟩) _ _ he
    (fun a ha => ha.2.upgrade hs hz hn κ hρ.continuous hσ.continuous (hm a ha.1) _)
  funext t
  simpa only [radiation,axis_u] using hi t

theorem VaryingEmissionCatalogues.dense (h : VaryingEmissionCatalogues κ P X T)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) (hk : 0 < κ) :
    Dense {a | a ∈ T ∧ PolarSites (X a) P} := by
  intro x
  by_contra hx
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure {a | a ∈ T ∧ PolarSites (X a) P})ᶜ from hx))
  let f : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let ρ := fun _ : ℝ => (1:ℝ)
  let σ := fun t => 1 + f t
  have hp : ContDiff ℝ ∞ σ := contDiff_const.add f.contDiff
  have hi : ∀ t, 0 < σ t := fun _ => add_pos_of_pos_of_nonneg one_pos f.nonneg
  have hq : ρ = σ := by
    refine h _ _ contDiff_const hp (fun _ => one_pos) hi ?_
    intro a ha
    by_cases hsite : PolarSites (X a) P
    case neg =>
      obtain ⟨L,hl⟩ := polar_shadow hs hz hn hsite
      obtain ⟨_,_,_,hh⟩ := hl.emitter_pair hk (ρ := ρ) (σ := σ) contDiff_const hp
        (fun _ => zero_le_one) (fun t => (hi t).le)
      exact hh a
    have hu : r ≤ dist a x := le_of_not_gt fun h' =>
      hb (Metric.mem_ball.mpr h') (subset_closure ⟨ha,hsite⟩)
    have he : emitter κ P ρ =ᶠ[𝓝 a] emitter κ P σ := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.dist (continuous_const (y := x)))).mem_nhds
          (show a ∈ {t : ℝ | r/2 < dist t x} from by change r/2 < dist a x; linarith)] with t ht
      have hh : f t = 0 := f.zero_of_le_dist (le_of_lt ht)
      simp [emitter,biased,ρ,σ,hh]
    exact ⟨local_catalogues_eq he (X a),local_catalogues_eq he.symm (X a)⟩
  have hf : f x = 1 := f.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_self]; exact f.rIn_pos.le)
  have hi := congrFun hq x
  norm_num [ρ,σ,hf] at hi


theorem varying_emission_iff (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) (hk : 0 < κ)
    (X : ℝ → Set (FieldVec 2)) (T : Set ℝ) :
    (VaryingEmission κ P X T ↔ Dense {a | a ∈ T ∧ PolarSites (X a) P}) ∧
    (VaryingEmissionCatalogues κ P X T ↔ Dense {a | a ∈ T ∧ PolarSites (X a) P}) := by
  exact ⟨⟨fun h => h.catalogues.dense hs hz hn hk,fun h => varying_recover h hs hz hn hk⟩,
    ⟨fun h => h.dense hs hz hn hk,fun h => (varying_recover h hs hz hn hk).catalogues⟩⟩

theorem VaryingArray.positive (h : VaryingArray κ X T) (hk : 0 < κ)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) :
    VaryingEmissionCatalogues κ P X T := by
  intro ρ σ hρ hσ hp hq hm
  have hd := emitter_energy hk hs hz hρ (fun t => (hp t).le)
  have he := emitter_energy hk hs hz hσ (fun t => (hq t).le)
  have hw : Dense (WeylActive (emitter κ P ρ)) := by
    rw [weyl_active_eq hd.tide]
    intro t
    apply subset_closure
    change freePart _ ≠ 0
    rwa [emitter_free hz]
  have heq := (h _ _ _ _ hd he hw (fun a ha => (hm a ha).1.asynchronous)).2
  funext t
  have hx := congrArg (fun A : MetricField 2 => A (axis 2 t) u u) heq
  simpa only [radiation,axis_u] using hx

theorem VaryingEmissionCatalogues.cost (h : VaryingEmissionCatalogues κ P X T) (hk : 0 < κ)
    (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0)
    {B : ℝ → ℕ∞} (hb : ∀ a, (X a).encard ≤ B a) : Dense {a | a ∈ T ∧ 5 ≤ B a} := by
  apply (h.dense hs hz hn hk).mono
  intro a ha
  exact ⟨ha.1,(ha.2.minimum hs hz).trans (hb a)⟩

/-- An arbitrary per-phase budget works even for unknown polarization exactly
when at least five lines can be used on a dense set of admissible phases.
The construction is supported on only countably many phases. -/
theorem launch_budget_iff (hs : P.IsSymm) (hz : P.trace = 0) (hn : P ≠ 0) (hk : 0 < κ)
    (B : ℝ → ℕ∞) (T : Set ℝ) :
    ((∃ X : ℝ → Set (FieldVec 2), (∀ a, (X a).encard ≤ B a) ∧ {a | X a ≠ ∅}.Countable ∧
         EntryDense X T ∧ VaryingArray κ X T) ↔ Dense {a | a ∈ T ∧ 5 ≤ B a}) ∧
    ((∃ X : ℝ → Set (FieldVec 2), (∀ a, (X a).encard ≤ B a) ∧
         VaryingEmissionCatalogues κ P X T) ↔ Dense {a | a ∈ T ∧ 5 ≤ B a}) := by
  have h (hd : Dense {a | a ∈ T ∧ 5 ≤ B a}) :
      ∃ X : ℝ → Set (FieldVec 2), (∀ a, (X a).encard ≤ B a) ∧ {a | X a ≠ ∅}.Countable ∧
        EntryDense X T ∧ VaryingArray κ X T := by
    obtain ⟨U,V,hu,hv,cu,cv,hU,hV,hj⟩ := split_launches hd
    have he := alternating_dense hu hv (T := T) (fun _ ha => (hU ha).1) (fun _ ha => (hV ha).1) hj
    refine ⟨alternating U V,?_,?_,he,he.energy hk⟩
    · intro a
      by_cases ha : a ∈ U
      · rw [alternating,ite_eq_left ha]
        exact (five_upper _ _ _ _ _).trans (hU ha).2
      by_cases hb : a ∈ V
      · rw [alternating,ite_eq_right ha,ite_eq_left hb]
        exact (five_upper _ _ _ _ _).trans (hV hb).2
      simp [alternating,ha,hb]
    · apply (cu.union cv).mono
      intro a ha
      by_contra hx
      simp only [Set.mem_union,not_or] at hx
      exact ha (by simp [alternating,hx.1,hx.2])
  refine ⟨⟨?_,h⟩,⟨?_,?_⟩⟩
  · rintro ⟨X,hb,_,_,ha⟩
    exact (ha.positive hk hs hz hn).cost hk hs hz hn hb
  · rintro ⟨X,hb,ha⟩
    exact ha.cost hk hs hz hn hb
  · intro hd
    obtain ⟨X,hb,_,_,ha⟩ := h hd
    exact ⟨X,hb,ha.positive hk hs hz hn⟩

#print axioms varying_emission_iff
#print axioms launch_budget_iff


/-- For entrywise dense panels even recovery of a given model's axis
density alone has exactly the same obstruction as full recovery. -/
theorem EntryDense.pointwise_iff (h : EntryDense X T) (hk : 0 < κ)
    {A : MetricField 2} (hd : EnergySolution κ D A) :
    ((∀ E B, EnergySolution κ E B → VaryingMatch D E X T → D = E ∧ A = B) ↔
      Dense (WeylActive D)) ∧
    ((∀ E B, EnergySolution κ E B → (∀ a ∈ T, CoversShort D E (X a) a ∧
      CoversShort E D (X a) a) → ∀ t, A (axis 2 t) u u = B (axis 2 t) u u) ↔
      Dense (WeylActive D)) := by
  let I := ∀ E B, EnergySolution κ E B → VaryingMatch D E X T → D = E ∧ A = B
  let J := ∀ E B, EnergySolution κ E B → (∀ a ∈ T, CoversShort D E (X a) a ∧
      CoversShort E D (X a) a) → ∀ t, A (axis 2 t) u u = B (axis 2 t) u u
  have hi : Dense (WeylActive D) → I := fun hw E B he hm => h.energy hk D E A B hd he hw hm
  have hj : I → J := by
    intro g E B he hm t
    rw [(g E B he (fun a ha => (hm a ha).1.asynchronous)).2]
  have hw : J → Dense (WeylActive D) := by
    intro g x
    by_contra hx
    obtain ⟨E,B,_,he,_,_,_,_,_,hh,hc⟩ := hidden_energy (T := T) (x := x) hd hk one_pos (Or.inr hx)
    have hg := g E B he (fun a ha => hc (X a) a ha) x
    linarith
  exact ⟨⟨fun g => hw (hj g),hi⟩,⟨hw,fun g => hj (hi g)⟩⟩

#print axioms EntryDense.pointwise_iff

end Gravity.Plane
