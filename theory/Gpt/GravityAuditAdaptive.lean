import Gpt.GravityLaunch

/-!
Sequential recovery from calibrated emission lines.
A decision rule can be arbitrary in every previous exact real reply.
Only the response as a function of the unknown local coordinates,
for each fixed question, is assumed C¹. The geometric test uses a bounded number
of exact replies. Plans may repeat a line. Each independent scan starts
with empty history. The comparison event in PostTest is supplied only
after the late receiver scan. This does not settle a joint protocol
that queries both receivers and steers from both sets of replies.

The general dimension lemma concerns exact recovery. A stronger
continuous version follows from the Hurewicz dimension-lowering theorem
on compacta. We give an independent C¹ proof using only local inverses
and linear algebra. For the distinct approximation problem see Ullrich,
arXiv:2610.33781.
-/
noncomputable section
namespace Gravity.Plane.Adaptive
open Module Filter Set Metric
open scoped Topology

universe ux ui
variable {X : Type ux} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {I : Type ui} {k : ℕ}

abbrev Plan (I : Type ui) (k : ℕ) := Fin k → List ℝ → I

def after (P : Plan I (k+1)) (r : ℝ) : Plan I k :=
  fun i ys => P i.succ (r :: ys)

def replies : {k : ℕ} → Plan I k → (I → ℝ) → Fin k → ℝ
  | 0, _, _ => Fin.elim0
  | _k+1, P, f => Fin.cons (α := fun _ => ℝ) (f (P 0 []))
      (replies (after P (f (P 0 []))) f)

theorem replies_same {P : Plan I (k+1)} {f g : I → ℝ} {r : ℝ}
    (hf : f (P 0 []) = r) (hg : g (P 0 []) = r)
    (h : replies (after P r) f = replies (after P r) g) : replies P f = replies P g := by
  rw [replies,replies,hf,hg,h]

theorem fixed_replies (s : Fin k → I) (f : I → ℝ) :
    replies (fun i _ => s i) f = fun i => f (s i) := by
  induction k with
  | zero => exact funext (fun j => Fin.elim0 j)
  | succ k ih =>
    rw [replies,show after (fun i _ => s i) (f (s 0)) = (fun i _ => s i.succ) from rfl,ih]
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- At a regular point of a scalar observation, an open part of its
level set admits an injective C¹ parametrization over the derivative's
kernel. No continuity of the chooser of the next query is needed. -/
theorem level_patch {U : Set X} {p : X} {f : X → ℝ} {A : X →L[ℝ] ℝ}
    (ho : IsOpen U) (hp : p ∈ U) (hc : ContDiffAt ℝ 1 f p)
    (ha : HasFDerivAt f A p) (hn : A ≠ 0) :
    ∃ (V : Set A.toLinearMap.ker) (φ : A.toLinearMap.ker → X),
      IsOpen V ∧ V.Nonempty ∧ MapsTo φ V U ∧ ContDiffOn ℝ 1 φ V ∧
      InjOn φ V ∧ ∀ z ∈ V, f (φ z) = f p := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨B,hB⟩ := Defect.splitting A
  obtain ⟨y,hy⟩ : ∃ y, A y ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  have he (r : ℝ) : A (B r) = r := by
    have hh := hB ((r/A y) • y)
    rwa [map_smul,smul_eq_mul,div_mul_cancel₀ _ hy] at hh
  let H (x : X) := x + B (f x - A x)
  have heq (x : X) : A (H x) = f x := by simp only [H,map_add,he]; abel
  have hc' : ContDiffAt ℝ 1 H p :=
    contDiffAt_id.add (B.contDiff.contDiffAt.comp p
      (hc.sub A.contDiff.contDiffAt))
  let J := ContinuousLinearEquiv.refl ℝ X
  have hh : HasFDerivAt H (J : X →L[ℝ] X) p := by
    apply ((hasFDerivAt_id p).fun_add (B.hasFDerivAt.comp p
      (ha.fun_sub A.hasFDerivAt))).congr_fderiv
    ext x
    simp [J]
  let g := hc'.localInverse hh one_ne_zero
  have hg : ContDiffAt ℝ 1 g (H p) := hc'.to_localInverse hh one_ne_zero
  have hg₀ : g (H p) = p := hc'.localInverse_apply_image hh one_ne_zero
  have hg₁ : ∀ᶠ z in 𝓝 (H p), H (g z) = z :=
    (hc'.hasStrictFDerivAt hh one_ne_zero).eventually_right_inverse
  have hg₂ : ∀ᶠ z in 𝓝 (H p), g z ∈ U :=
    hg.continuousAt.eventually (ho.eventually_mem (hg₀.symm ▸ hp))
  let K := A.toLinearMap.ker
  let L : K →L[ℝ] X := K.subtype.toContinuousLinearMap
  let e (x : K) := H p + L x
  have hce : ContDiff ℝ 1 e := contDiff_const.add L.contDiff
  have ht : Tendsto e (𝓝 0) (𝓝 (H p)) := by
    simpa [e] using hce.continuous.tendsto 0
  let W := {x : K | H (g (e x)) = e x ∧ g (e x) ∈ U ∧ ContDiffAt ℝ 1 g (e x)}
  have hw : W ∈ 𝓝 (0:K) := by
    filter_upwards [ht.eventually hg₁, ht.eventually hg₂, ht.eventually (hg.eventually (by simp))]
    exact fun _ h h' h'' => ⟨h,h',h''⟩
  refine ⟨interior W,g ∘ e,isOpen_interior,⟨0,mem_interior_iff_mem_nhds.mpr hw⟩,?_,?_,?_,?_⟩
  · intro x hx
    exact (show x ∈ W from interior_subset hx).2.1
  · intro x hx
    have h := (show x ∈ W from interior_subset hx).2.2
    exact (h.comp x hce.contDiffAt).contDiffWithinAt
  · intro x hx y hy hxy
    have h₁ := (show x ∈ W from interior_subset hx).1
    have h₂ := (show y ∈ W from interior_subset hy).1
    have he' : e x = e y := h₁.symm.trans ((congrArg H hxy).trans h₂)
    exact Subtype.ext (add_left_cancel he')
  intro x hx
  have h₁ := (show x ∈ W from interior_subset hx).1
  have hf : A (L x) = 0 := x.property
  change f (g (e x)) = _
  rw [← heq,h₁]
  unfold e
  rw [map_add,hf,add_zero,heq]

/-- At least the ambient dimension many scalar queries are needed
for identification, even if later questions depend arbitrarily on
the entire earlier transcript. -/
theorem reply_dimension (k : ℕ) :
    ∀ {X : Type ux} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      {U : Set X} (P : Plan I k) (R : X → I → ℝ),
      IsOpen U → U.Nonempty → (∀ i, ContDiffOn ℝ 1 (fun x => R x i) U) →
      InjOn (fun x => replies P (R x)) U → finrank ℝ X ≤ k := by
  induction k with
  | zero =>
    intro X _ _ _ U P R ho hn _ hi
    have h₀ : InjOn (fun _ : X => (0 : Fin 0 → ℝ)) U :=
      fun x hx y hy _ => hi hx hy (funext (fun j => Fin.elim0 j))
    simpa using smooth_injection_dim ho hn contDiffOn_const h₀
  | succ k ih =>
    intro X _ _ _ U P R ho hn hc hi
    let j := P 0 []
    let f (x : X) := R x j
    by_cases hr : ∃ p ∈ U, fderiv ℝ f p ≠ 0
    · obtain ⟨p,hp,ha⟩ := hr
      have hcp : ContDiffAt ℝ 1 f p := (hc j).contDiffAt (ho.mem_nhds hp)
      let A := fderiv ℝ f p
      obtain ⟨V,φ,hV,hne,hm,hd,hφ,hf⟩ := level_patch ho hp hcp
        hcp.differentiableAt_one.hasFDerivAt ha
      have hdim : finrank ℝ A.toLinearMap.ker ≤ k := by
        apply ih (after P (f p)) (R ∘ φ) hV hne
        · exact fun i => (hc i).comp hd hm
        intro x hx y hy hxy
        exact hφ hx hy (hi (hm hx) (hm hy) (replies_same (hf _ hx) (hf _ hy) hxy))
      have hs := A.toLinearMap.finrank_range_add_finrank_ker
      have he : finrank ℝ A.toLinearMap.range ≤ 1 := by
        simpa using Submodule.finrank_le A.toLinearMap.range
      omega
    push Not at hr
    obtain ⟨p,hp⟩ := hn
    obtain ⟨r,hp',hB⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hp)
    have hdiff : DifferentiableOn ℝ f (ball p r) :=
      ((hc j).differentiableOn (by simp)).mono hB
    have hz : EqOn (fderiv ℝ f) 0 (ball p r) := fun x hx => hr x (hB hx)
    have hfix (x : X) (hx : x ∈ ball p r) : f x = f p :=
      IsOpen.is_const_of_fderiv_eq_zero isOpen_ball (convex_ball p r).isPreconnected
        hdiff hz hx (mem_ball_self hp')
    apply Nat.le_succ_of_le
    apply ih (after P (f p)) R isOpen_ball ⟨p,mem_ball_self hp'⟩ (fun i => (hc i).mono hB)
    intro x hx y hy hxy
    exact hi (hB hx) (hB hy) (replies_same (hfix _ hx) (hfix _ hy) hxy)

open Matrix Gravity.Parallel Axis
open scoped Matrix.Norms.Operator

variable {n : ℕ} {a b c d t v w : ℝ} {D E : ℝ → Mat n} {x y : FieldVec n}
  {p : LaunchCode n}

abbrev Early (n : ℕ) (a : ℝ) := {l : Sender n // l.1 ≤ a}

def answer (a : ℝ) (D : ℝ → Mat n) (b : ℝ) (x : FieldVec n) (v : ℝ)
    (l : Early n a) : ℝ := latest D l.val.1 b x v l.val.2

def record (P : Plan (Early n a) k) (D : ℝ → Mat n)
    (b : ℝ) (x : FieldVec n) (v : ℝ) : Fin k → ℝ :=
  replies P (answer a D b x v)

/-- Exact recovery of the entire launch profile of a single receiver.
The receiver phase may vary across models. -/
def Recovers (P : Plan (Early n a) k) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    ∀ b c, a < b → a < c → ∀ x y v w,
      record P D b x v = record P E c y w → latest D a b x v = latest E a c y w

/-- A new independent scan for each receiver. The plan is shared,
but the replies for one receiver cannot steer the other scan. -/
def Orders (P : Plan (Early n a) k) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    ∀ b c b' c', a < b → a < c → a < b' → a < c' → ∀ x x' y y' v v' w w',
    record P D b x v = record P E b' x' v' → record P D c y w = record P E c' y' w' →
      (Reach (g D) (co b v x) (co c w y) ↔ Reach (g E) (co b' v' x') (co c' w' y'))

/-- A restricted problem with compact disturbances, a fixed reception
time, and a comparison event specified after the scan. -/
def PostTest (P : Plan (Early n a) k) : Prop :=
  ∀ D E : ℝ → Mat n, Observed D → Observed E →
    (∀ s, EchoExterior a s → D s = 0) → (∀ s, EchoExterior a s → E s = 0) →
    ∀ x y v w, record P D (a+3) x v = record P E (a+3) y w →
      ∀ z r, Reach (g D) (co (a+1) r z) (co (a+3) v x) ↔
        Reach (g E) (co (a+1) r z) (co (a+3) w y)

variable {P : Plan (Early n a) k}

theorem Recovers.orders (h : Recovers P) (i : Fin n) : Orders P := by
  intro D E hd he b c b' c' hab hac hab' hac' x x' y y' v v' w w' h₁ h₂
  rw [latest_order_iff i hd.smooth.continuous hd.symm hd.no_pair hab hac,
    latest_order_iff i he.smooth.continuous he.symm he.no_pair hab' hac',
    h D E hd he b b' hab hab' _ _ _ _ h₁,h D E hd he c c' hac hac' _ _ _ _ h₂]

theorem Orders.post (h : Orders P) : PostTest P := by
  intro D E hd he hf hg x y v w hr z r
  have heq : answer a D (a+1) z r = answer a E (a+1) z r := by
    funext l
    have hu : EqOn D E (Icc l.val.1 (a+1)) := by
      intro s hs
      have hh : EchoExterior a s := Or.inl (by linarith [hs.2])
      exact (hf s hh).trans (hg s hh).symm
    rw [answer,answer,latest,latest,flight_replace hu]
  exact h D E hd he (a+1) (a+3) (a+1) (a+3) (by linarith) (by linarith) (by linarith) (by linarith)
    z z x y r r v w (congrArg (replies P) heq) hr

theorem PostTest.implies (h : PostTest P) (hd : Observed D) (he : Observed E)
    (hf : ∀ s, EchoExterior a s → D s = 0) (hg : ∀ s, EchoExterior a s → E s = 0)
    (hr : record P D (a+3) x v = record P E (a+3) y w) :
    latest D a (a+3) x v = latest E a (a+3) y w := by
  have hu : a < a+3 := by linarith
  have hs : SameLaunch D E univ a (a+3) (a+3) x y v w := by
    intro z _ r
    have h₁ : a < a+1 := by linarith
    have h₂ : a+1 < a+3 := by linarith
    rw [exact_relay hd h₁ h₂,exact_relay he h₁ h₂]
    refine exists_congr fun s => exists_congr fun t =>
      and_congr ?_ (h D E hd he hf hg _ _ _ _ hr s t)
    have hi := (echo_initial hf).trans (echo_initial hg).symm
    exact reach_eq_on (p := co a r z) (q := co (a+1) t s) hi
  exact funext fun z => (sameLaunch_iff hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair hu hu).mp hs (mem_univ z)

def codeAnswer (a : ℝ) (p : LaunchCode n) (l : Early n a) :=
  earlierRead p (a-l.val.1) l.val.2

theorem answer_code (hd : Observed D) (hf : ∀ s, EchoExterior a s → D s = 0)
    (hv : latest D a (a+3) x v = codeForm p)
    (hs : d ≤ 1/6) (hp : p ∈ codeDomain n d) :
    answer a D (a+3) x v = codeAnswer a p := by
  funext l
  have ht : l.val.1 < a+3 := by linarith [l.property]
  have hh (r : ℝ) : r ≤ answer a D (a+3) x v l ↔ r ≤ codeAnswer a p l :=
    (latest_iff hd.smooth.continuous hd.symm hd.no_pair ht l.val.2 x r v).symm.trans
      (reads_earlier hd hf hv hs hp l.property l.val.2 r)
  exact le_antisymm ((hh _).mp le_rfl) ((hh _).mpr le_rfl)

theorem PostTest.minimum (h : PostTest P) : Nat.choose (n+2) 2 ≤ k := by
  obtain ⟨d,h₀,h₁,hf⟩ := code_realization (n := n) a
  have hi : InjOn (fun p => replies P (codeAnswer a p)) (codeDomain n d) := by
    intro p hp q hq hrec
    obtain ⟨D,x,v,hd,hD,hv⟩ := hf p hp
    obtain ⟨E,y,w,he,hE,hw⟩ := hf q hq
    have hr : record P D (a+3) x v = record P E (a+3) y w := by
      rw [record,record,answer_code hd hD hv h₁ hp,answer_code he hE hw h₁ hq]
      exact hrec
    apply codeForm_injective n
    rw [← hv,← hw]
    exact h.implies hd he hD hE hr
  have hc (i : Early n a) : ContDiffOn ℝ 1 (fun p => codeAnswer a p i) (codeDomain n d) :=
    fun p hp => (earlier_smooth h₁ hp (sub_nonneg.mpr i.property) i.val.2).contDiffWithinAt
  have hh := reply_dimension k P (codeAnswer a) (codeDomain_open n d) (codeDomain_nonempty n h₀)
    hc hi
  simpa only [LaunchCode,Module.finrank_pi,PairIndex,Sym2.card,Fintype.card_option,
    Fintype.card_fin] using hh

/-- Below the threshold there are matching entire late transcripts but
opposite causal verdicts for some common postselected earlier event. -/
theorem collision (P : Plan (Early n a) k) (hk : k < Nat.choose (n+2) 2) :
    ∃ (D E : ℝ → Mat n) (x y : FieldVec n) (v w : ℝ) (z : FieldVec n) (r : ℝ),
      Observed D ∧ Observed E ∧
      (∀ s, EchoExterior a s → D s = 0) ∧ (∀ s, EchoExterior a s → E s = 0) ∧
      record P D (a+3) x v = record P E (a+3) y w ∧
      ¬ (Reach (g D) (co (a+1) r z) (co (a+3) v x) ↔
         Reach (g E) (co (a+1) r z) (co (a+3) w y)) := by
  by_contra h
  have hp : PostTest P := by
    intro D E hd he hf hg x y v w hr z r
    by_contra hb
    exact h ⟨D,E,x,y,v,w,z,r,hd,he,hf,hg,hr,hb⟩
  exact hk.not_ge hp.minimum

theorem standard_plan (n : ℕ) (a : ℝ) :
    ∃ P : Plan (Early n a) (Nat.choose (n+2) 2), Recovers P := by
  let e : Fin (Nat.choose (n+2) 2) ≃ PairIndex n :=
    (Fintype.equivFinOfCardEq (by simp [PairIndex,Sym2.card])).symm
  let L : Fin (Nat.choose (n+2) 2) → Early n a :=
    fun i => ⟨(a,markerSum n (e i)),le_rfl⟩
  refine ⟨fun i _ => L i,?_⟩
  intro D E hd he b c hab hac x y v w hrec
  have hm : SameLaunch D E (sumSites n) a b c x y v w := by
    apply (sameLaunch_iff hd.smooth.continuous hd.symm hd.no_pair
      he.smooth.continuous he.symm he.no_pair hab hac).mpr
    intro z hz
    obtain ⟨i,rfl⟩ := hz
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [record,record,fixed_replies,fixed_replies] at hrec
    exact congrFun hrec j
  exact (continuation (sum_quadratic n) hd.smooth.continuous hd.symm hd.no_pair
    he.smooth.continuous he.symm he.no_pair hab hac hm).1

theorem optimum (i : Fin n) (a : ℝ) :
    (∃ P : Plan (Early n a) (Nat.choose (n+2) 2), Recovers P ∧ Orders P ∧ PostTest P) ∧
    ∀ k, ∀ P : Plan (Early n a) k, PostTest P → Nat.choose (n+2) 2 ≤ k := by
  obtain ⟨P,hP⟩ := standard_plan n a
  exact ⟨⟨P,hP,hP.orders i,(hP.orders i).post⟩,fun _ _ h => h.minimum⟩

#print axioms reply_dimension
#print axioms PostTest.minimum
#print axioms collision
#print axioms optimum

end Gravity.Plane.Adaptive
