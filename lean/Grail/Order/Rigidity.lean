import Grail.Order.Topology

/-!
# Unlabelled order isomorphisms and the unique full extension
-/

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {φ ψ : ℝ ≃o ℝ}
  {p q : Point n}

def swapNull (n : ℕ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => co (p v) (p u) (trans p)
    map_add' := by intro x y; funext i; cases i <;> rfl
    map_smul' := by intro a x; funext i; cases i <;> rfl }

theorem swapNull_involutive (n : ℕ) : Function.Involutive (swapNull n) := by
  intro p
  funext i
  cases i <;> rfl

theorem swapNull_pair (p x y : Point n) :
    pair (g 0) (swapNull n p) (swapNull n x) (swapNull n y) = pair (g 0) p x y := by
  rw [pair_formula,pair_formula]
  change profile 0 (swapNull n p) * x v * y v - x v * y u - x u * y v + trans x ⬝ᵥ trans y = _
  simp [profile]
  ring

theorem future.swap {k : Point n} (h : future (g 0) p k) :
    future (g 0) (swapNull n p) (swapNull n k) := by
  refine ⟨?_,by rw [swapNull_pair]; exact h.2.1,fun _ => h.1⟩
  change 0 ≤ k v
  rcases h.1.eq_or_lt with hu|hu
  · exact h.2.2 hu.symm
  have hh := h.2.1
  simp only [pair_formula,profile,Pi.zero_apply,zero_mulVec,dotProduct_zero,
    neg_zero,zero_mul] at hh
  by_contra! hv
  nlinarith [mul_neg_of_pos_of_neg hu hv,self_nonneg (trans k)]

theorem Reach.swap_flat (h : Reach (g 0) p q) :
    Reach (g 0) (swapNull n p) (swapNull n q) := by
  obtain ⟨a,b,P,hab,rfl,rfl,hP,ht⟩ := h
  have hK := (isCompact_Icc.image_of_continuousOn hP.continuousOn)
  have hc : ContDiff ℝ 1 (swapNull n) := (swapNull n).contDiff
  obtain ⟨K,hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hc.locallyLipschitz.locallyLipschitzOn
  refine ⟨a,b,swapNull n ∘ P,hab,rfl,rfl,
    hfK.comp_absolutelyContinuousOnInterval (mapsTo_image P _) hP,?_⟩
  filter_upwards [ht] with t hs
  obtain ⟨k,hk,hv⟩ := hs
  exact ⟨_,(swapNull n).hasFDerivAt.comp_hasDerivAt t hk,hv.swap⟩

theorem swapNull_reach (p q : Point n) :
    Reach (g 0) p q ↔ Reach (g 0) (swapNull n p) (swapNull n q) := by
  refine ⟨Reach.swap_flat,fun h => ?_⟩
  have hh := h.swap_flat
  rwa [swapNull_involutive n p,swapNull_involutive n q] at hh

def switchInputs (T : SheetMap n) : SheetMap n :=
  fun x => (Equiv.prodComm ℝ ℝ).trans (T x)

theorem switchInputs_iff :
    SheetMatch 0 E (switchInputs T) ↔ SheetMatch 0 E T := by
  constructor
  · rintro h x y ⟨s,v⟩ ⟨t,w⟩
    exact (swapNull_reach _ _).trans (h x y (v,s) (w,t))
  · rintro h x y ⟨s,v⟩ ⟨t,w⟩
    exact (swapNull_reach _ _).trans (h x y (v,s) (w,t))

theorem Interchanged.switch (h : Interchanged T φ ψ) : Straight (switchInputs T) φ ψ :=
  fun a b => h b a

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n}

def SwappedMap (T : SheetMap n) (c d b : ℝ) : Prop :=
  ∀ (x : Station n) s v, T x (s,v) = (c*v+d,c⁻¹*s+b)

theorem SwappedMap.iff_standard {c d b : ℝ} :
    SwappedMap T c d b ↔ StandardMap (switchInputs T) c d b :=
  ⟨fun h x s v => h x v s,fun h x s v => h x v s⟩

theorem sheet_rigidity (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    SheetMatch D E T ↔
    ∃ c d b : ℝ, 0 < c ∧
      ((D = changeClock c d E ∧ StandardMap T c d b) ∨
       (D = 0 ∧ E = 0 ∧ SwappedMap T c d b)) := by
  constructor
  · intro h
    obtain ⟨φ,ψ,hφ|hφ⟩ := h.origin_law hd hs he ht
    · obtain ⟨c,d,b,hc,hz,hw⟩ := hφ.standard h i hd hs he ht
      exact ⟨c,d,b,hc,Or.inl ⟨hz,hw⟩⟩
    · obtain ⟨rfl,rfl⟩ := hφ.flat h hd hs he ht
      obtain ⟨c,d,b,hc,_,hw⟩ := hφ.switch.standard (switchInputs_iff.mpr h) i hd hs he ht
      exact ⟨c,d,b,hc,Or.inr ⟨rfl,rfl,SwappedMap.iff_standard.mpr hw⟩⟩
  · rintro ⟨c,d,b,hc,⟨hz,hw⟩|⟨rfl,rfl,hw⟩⟩
    · exact hw.match_sheet hc hz
    · exact switchInputs_iff.mp ((SwappedMap.iff_standard.mp hw).match_sheet hc
        (by funext t; simp [changeClock]))

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {T : SheetMap n} {c d b : ℝ}

def ChartExtension (D E : ℝ → Mat n) (T : SheetMap n) (F : Point n ≃ Point n)
    (L : Point n →L[ℝ] Point n) : Prop :=
  (∀ (x : Station n) p, F (atLabel x p) = atLabel x (T x p)) ∧
  ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
  (∀ p, HasFDerivAt F L p) ∧
  (∀ p x y, pair (g E) (F p) (L x) (L y) = pair (g D) p x y) ∧
  ∀ p q, Reach (g D) p q ↔ Reach (g E) (F p) (F q)

def clockEquiv (n : ℕ) (hc : 0 < c) (d b : ℝ) : Point n ≃ Point n where
  toFun := clockEvent c d b
  invFun := clockEvent c⁻¹ (-(c⁻¹*d)) (-(c*b))
  left_inv := clockEvent_left hc d b
  right_inv := clockEvent_right hc d b

def swapEquiv (n : ℕ) : Point n ≃ Point n where
  toFun := swapNull n
  invFun := swapNull n
  left_inv := swapNull_involutive n
  right_inv := swapNull_involutive n

theorem StandardMap.extension (h : StandardMap T c d b) (hc : 0 < c)
    (hz : D = changeClock c d E) :
    ChartExtension D E T (clockEquiv n hc d b) (clockLinear n c) := by
  refine ⟨?_,clockEvent_smooth n c d b,clockEvent_smooth n c⁻¹ _ _,
    clockEvent_deriv c d b,clockEvent_pair hc hz b,clockEvent_reach hc hz b⟩
  rintro x ⟨s,v⟩
  rw [h]
  rfl

theorem SwappedMap.extension (h : SwappedMap T c d b) (hc : 0 < c) :
    ChartExtension 0 0 T ((swapEquiv n).trans (clockEquiv n hc d b))
      ((clockLinear n c).comp (swapNull n)) := by
  have hz : (0 : ℝ → Mat n) = changeClock c d 0 := by funext t; simp [changeClock]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro x ⟨s,v⟩
    rw [h]
    rfl
  · exact (clockEvent_smooth n c d b).comp (swapNull n).contDiff
  · exact (swapNull n).contDiff.comp (clockEvent_smooth n c⁻¹ (-(c⁻¹*d)) (-(c*b)))
  · intro p
    exact (clockEvent_deriv c d b (swapNull n p)).comp p (swapNull n).hasFDerivAt
  · intro p x y
    exact (clockEvent_pair hc hz b (swapNull n p) (swapNull n x) (swapNull n y)).trans
      (swapNull_pair p x y)
  · intro p q
    exact (swapNull_reach p q).trans (clockEvent_reach hc hz b _ _)

theorem sheet_extension_iff (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    SheetMatch D E T ↔ ∃ F L, ChartExtension D E T F L := by
  constructor
  · intro h
    obtain ⟨c,d,b,hc,⟨hz,hw⟩|⟨rfl,rfl,hw⟩⟩ := (sheet_rigidity i hd hs he ht).mp h
    · exact ⟨_,_,hw.extension hc hz⟩
    · exact ⟨_,_,hw.extension hc⟩
  · rintro ⟨F,L,h₁,_,_,_,_,hr⟩ x y p q
    rw [hr,h₁,h₁]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n m : ℕ} {D : ℝ → Mat n} {E : ℝ → Mat m} {φ ψ : ℝ ≃o ℝ}
  {V : Station n → FieldVec m} {A : SheetMap n}

theorem Alignment.placed (h : Alignment D E (fun x : Station n => x.val) V A)
    (hv : V (origin n) = 0) (hj : Function.Injective V) (hu : ∃ x, V x ⬝ᵥ V x = 1)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    (placedFrame V)ᵀ * placedFrame V = 1 := by
  obtain ⟨φ,ψ,hp|hp⟩ := (h.anchor (o := origin n) rfl hv).origin_law hd hs he ht
  · have hh := h.phase rfl hv Subtype.val_injective hj hp hd he
    exact h.orthogonal hh hv hd hs he ht hu
  · have hk := (h.reverse_kernels (o := origin n) rfl hv hp hd hs he ht).1
    have hz : D = 0 := by
      funext t
      ext i j
      have hh : D t *ᵥ Pi.single j 1 = 0 := hk (marker j) t
      simpa [Matrix.mulVec_single] using congrFun hh i
    subst D
    have h' : Alignment 0 E (fun x : Station n => x.val) V (switchInputs A) := by
      intro x y p q
      exact (swapNull_reach (atLabel x.val p) (atLabel y.val q)).trans
        (h x y (p.2,p.1) (q.2,q.1))
    have hi (a b : ℝ) : switchInputs A (origin n) (a,b) = (φ a,ψ b) := hp b a
    have hh := h'.phase rfl hv Subtype.val_injective hj hi hd he
    exact h'.orthogonal hh hv hd hs he ht hu

theorem standard_sheets {F : Record (stations n) ≃ Record (stations m)}
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    ∃ (σ : Station n ≃ Station m) (A : Station n → Label ≃ₜ Label),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Permuted D E σ A := by
  let : TotallyDisconnectedSpace (Station n) := station_disconnected n
  let : TotallyDisconnectedSpace (Station m) := station_disconnected m
  exact h.sheets hd hs he ht

theorem OrderMatch.dimension {F : Record (stations n) ≃ Record (stations m)}
    (h : OrderMatch D E F) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) : n = m := by
  obtain ⟨σ,_⟩ := standard_sheets h hd hs he ht
  have hh := Nat.card_congr σ
  rw [station_card,station_card] at hh
  exact Nat.succ.inj hh

variable {H : ℝ → Mat n} {σ : Station n ≃ Station n}
  {L : Station n → Label ≃ₜ Label} {Q : Mat n} {a : FieldVec n}

theorem Permuted.orthogonal (h : Permuted D H σ L) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    ∃ Q : Mat n, ∃ a : FieldVec n, Qᵀ * Q = 1 ∧ (∀ t, H t *ᵥ a = 0) ∧
      ∀ x, (σ x).val = Q *ᵥ x.val + a := by
  let a := (σ (origin n)).val
  let V (x : Station n) := (σ x).val - a
  have ha : ∀ t, H t *ᵥ a = 0 :=
    image_of_origin hd hs he ht (L (origin n)) (h (origin n) (origin n))
  have hv : V (origin n) = 0 := sub_self _
  have hj : Function.Injective V := fun x y h' => σ.injective
    (Subtype.ext (sub_left_inj.mp h'))
  have hu : ∃ x, V x ⬝ᵥ V x = 1 := by
    obtain ⟨y,hy⟩ := station_one_dist (σ (origin n)) i
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨x,hy⟩
  have h₀ : Alignment D H (fun x : Station n => x.val) V (fun x => (L x).toEquiv) := by
    intro x y p q
    exact (h x y p q).trans (shift_reach ht ha _ _ _ _)
  refine ⟨placedFrame V,a,h₀.placed hv hj hu hd hs he ht,ha,?_⟩
  intro x
  rw [placedFrame_apply hv]
  exact (sub_add_cancel _ _).symm

def SitePlacement (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) : Prop :=
  ∀ x, (σ x).val = Q *ᵥ x.val + a

theorem SitePlacement.label (hp : SitePlacement σ Q a) (x : Station n) (p : Label) :
    spatial Q a (atLabel x p) = atLabel (σ x) p := by
  rw [spatial_eq,atLabel,atLabel,trans_co,hp x]
  rfl

theorem SitePlacement.match_iff (hp : SitePlacement σ Q a) (ht : ∀ t, (H t).IsSymm)
    (hQ : Qᵀ * Q = 1) (ha : ∀ t, H t *ᵥ a = 0) :
    (∀ x y p q, Reach (g D) (atLabel x.val p) (atLabel y.val q) ↔
      Reach (g H) (atLabel (σ x) (A x p)) (atLabel (σ y) (A y q))) ↔
    SheetMatch D (inFrame Q H) A := by
  unfold SheetMatch
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun p => forall_congr' fun q =>
    iff_congr Iff.rfl (by rw [spatial_reach ht hQ ha,hp.label,hp.label])

variable {F : Record (stations n) ≃ Record (stations n)}

theorem OrderMatch.normalize (h : OrderMatch D H F) (i : Fin n)
    (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    ∃ (σ : Station n ≃ Station n) (A : SheetMap n) (Q : Mat n) (a : FieldVec n),
      (∀ x p, F (x,p) = (σ x,A x p)) ∧ Qᵀ * Q = 1 ∧ (∀ t, H t *ᵥ a = 0) ∧
        SitePlacement σ Q a ∧ SheetMatch D (inFrame Q H) A := by
  obtain ⟨σ,L,hr,hp⟩ := standard_sheets h hd hs he ht
  obtain ⟨Q,a,hQ,ha,h₀⟩ := hp.orthogonal i hd hs he ht
  have hl : SitePlacement σ Q a := h₀
  exact ⟨σ,fun x => (L x).toEquiv,Q,a,hr,hQ,ha,hl,(hl.match_iff ht hQ ha).mp hp⟩

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {F : Record (stations n) ≃ Record (stations n)}
  {σ : Station n ≃ Station n} {Q : Mat n} {a : FieldVec n} {c d b : ℝ}

theorem inFrame_zero (Q : Mat n) : inFrame Q 0 = 0 := by
  funext t
  simp [inFrame]

theorem inFrame_zero_iff (hQ : Qᵀ * Q = 1) : inFrame Q E = 0 ↔ E = 0 := by
  constructor
  · intro h
    rw [← inFrame_inverse hQ E,h,inFrame_zero]
  · rintro rfl
    exact inFrame_zero _

theorem order_rigidity (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    OrderMatch D E F ↔
      ∃ (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) (c d b : ℝ),
        Qᵀ * Q = 1 ∧ SitePlacement σ Q a ∧ (∀ t, E t *ᵥ a = 0) ∧ 0 < c ∧
        ((D = changeClock c d (inFrame Q E) ∧
          ∀ x s v, F (x,s,v) = (σ x,c*s+d,c⁻¹*v+b)) ∨
         (D = 0 ∧ E = 0 ∧ ∀ x s v, F (x,s,v) = (σ x,c*v+d,c⁻¹*s+b))) := by
  constructor
  · intro h
    obtain ⟨σ,A,Q,a,hr,hQ,ha,hp,h₀⟩ := h.normalize i hd hs he ht
    obtain ⟨c,d,b,hc,h₁⟩ := (sheet_rigidity i hd hs (inFrame_cont he Q)
      (inFrame_symm ht Q)).mp h₀
    refine ⟨σ,Q,a,c,d,b,hQ,hp,ha,hc,?_⟩
    rcases h₁ with ⟨heq,hA⟩|⟨heq,hz,hA⟩
    · exact Or.inl ⟨heq,fun x s v => by rw [hr,hA]⟩
    · exact Or.inr ⟨heq,(inFrame_zero_iff hQ).mp hz,fun x s v => by rw [hr,hA]⟩
  · rintro ⟨σ,Q,a,c,d,b,hQ,hp,ha,hc,⟨heq,hF⟩|⟨rfl,rfl,hF⟩⟩
    · rintro ⟨x,s,v⟩ ⟨y,t,w⟩
      rw [hF,hF]
      let p := atLabel x.val (s,v)
      let q := atLabel y.val (t,w)
      have hh := (clockEvent_reach hc heq b p q).trans (spatial_reach ht hQ ha _ _)
      change Reach (g D) p q ↔ Reach (g E) (spatial Q a (atLabel x.val (c*s+d,c⁻¹*v+b)))
        (spatial Q a (atLabel y.val (c*t+d,c⁻¹*w+b))) at hh
      rw [hp.label,hp.label] at hh
      exact hh
    · rintro ⟨x,s,v⟩ ⟨y,t,w⟩
      rw [hF,hF]
      let p := atLabel x.val (s,v)
      let q := atLabel y.val (t,w)
      have hz : (0 : ℝ → Mat n) = changeClock c d (inFrame Q 0) := by
        funext t
        simp [inFrame_zero,changeClock]
      have hh := ((swapNull_reach p q).trans (clockEvent_reach hc hz b _ _)).trans
        (spatial_reach ht hQ ha _ _)
      change Reach (g 0) p q ↔ Reach (g 0) (spatial Q a (atLabel x.val (c*v+d,c⁻¹*s+b)))
        (spatial Q a (atLabel y.val (c*w+d,c⁻¹*t+b))) at hh
      rw [hp.label,hp.label] at hh
      exact hh

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {D E : ℝ → Mat n} {F : Record (stations n) ≃ Record (stations n)}
  {σ : Station n ≃ Station n} {A : SheetMap n} {Q : Mat n} {a : FieldVec n}

def spatialEquiv (hQ : Qᵀ * Q = 1) (a : FieldVec n) : Point n ≃ Point n where
  toFun := spatial Q a
  invFun := spatial Qᵀ (-(Qᵀ *ᵥ a))
  left_inv := spatial_left hQ a
  right_inv := spatial_right hQ a

def ExtendsOrder (D E : ℝ → Mat n) (F : Record (stations n) ≃ Record (stations n))
    (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n) : Prop :=
  (∀ x, I (event x) = event (F x)) ∧
  ContDiff ℝ ∞ I ∧ ContDiff ℝ ∞ I.symm ∧
  (∀ p, HasFDerivAt I L p) ∧
  (∀ p x y, pair (g E) (I p) (L x) (L y) = pair (g D) p x y) ∧
  ∀ p q, Reach (g D) p q ↔ Reach (g E) (I p) (I q)

theorem SitePlacement.extend {I : Point n ≃ Point n} {L : Point n →L[ℝ] Point n}
    (hp : SitePlacement σ Q a) (ht : ∀ t, (E t).IsSymm) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) (hh : ∀ x p, F (x,p) = (σ x,A x p))
    (hi : ChartExtension D (inFrame Q E) A I L) :
    ExtendsOrder D E F (I.trans (spatialEquiv hQ a)) ((spatialLinear Q).comp L) := by
  obtain ⟨hl,hm,hn,hd,hg,hr⟩ := hi
  refine ⟨?_,(spatial_smooth Q a).comp hm,hn.comp (spatial_smooth Qᵀ (-(Qᵀ *ᵥ a))),?_,?_,?_⟩
  · rintro ⟨x,p⟩
    rw [hh]
    change spatial Q a (I (atLabel x.val p)) = atLabel (σ x) (A x p)
    rw [hl,hp.label]
  · intro p
    exact (spatial_deriv Q a (I p)).comp p (hd p)
  · intro p x y
    exact (spatial_pair ht hQ ha (I p) (L x) (L y)).trans (hg p x y)
  · intro p q
    exact (hr p q).trans (spatial_reach ht hQ ha _ _)

theorem order_extension_iff (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous E) (ht : ∀ t, (E t).IsSymm) :
    OrderMatch D E F ↔ ∃ I L, ExtendsOrder D E F I L := by
  constructor
  · intro h
    obtain ⟨σ,A,Q,a,hh,hQ,ha,hp,h₀⟩ := h.normalize i hd hs he ht
    obtain ⟨I,L,hi⟩ := (sheet_extension_iff i hd hs (inFrame_cont he Q)
      (inFrame_symm ht Q)).mp h₀
    exact ⟨_,_,hp.extend ht hQ ha hh hi⟩
  · rintro ⟨I,L,h₁,_,_,_,_,hr⟩ x y
    unfold observedOrder
    rw [hr,h₁,h₁]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {S : Set (FieldVec n)}
  {a b v w : ℝ} {x y : FieldVec n} {p q : Point n}

def FullSites (S : Set (FieldVec n)) : Prop :=
  S.Nonempty ∧ ∀ z : FieldVec n,
    (∀ x ∈ S, ∀ y ∈ S, (x-y) ⬝ᵥ z = 0) → z = 0

theorem standard_full (n : ℕ) : FullSites (stations n) := by
  refine ⟨stations_nonempty n,?_⟩
  intro z h
  funext i
  have hh := h (basis i) (basis_station i) 0 (zero_station n)
  rw [sub_zero,basis_dot] at hh
  exact hh

def pastSample (D : ℝ → Mat n) (S : Set (FieldVec n)) (p : Point n) : Set (Record S) :=
  {z | Reach (g D) (event z) p}

theorem some_sender (hd : Continuous D) (hu : a < p u) (x : FieldVec n) :
    ∃ r, Reach (g D) (co a r x) p := by
  obtain ⟨s,hs⟩ := fibers_rise hd hu x (trans p) 0
  have hh := (reach_translate (D := D) _ _ (p v-s)).mp hs
  have hv : s + (p v-s) = p v := by ring
  exact ⟨p v-s,by simpa only [co,trans_co,zero_add,hv,co_trans] using hh⟩

theorem past_phase_le (hd : Continuous D) (hn : S.Nonempty)
    (h : pastSample D S p ⊆ pastSample D S q) : p u ≤ q u := by
  by_contra! hu
  obtain ⟨a,ha,hb⟩ := exists_between hu
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr⟩ := some_sender hd hb x
  have hh : Reach (g D) (co a r x) q := h (show (⟨x,hx⟩,a,r) ∈ pastSample D S p from hr)
  exact ha.not_ge hh.u_le

theorem past_equation (hd : Continuous D) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (h : ∀ z ∈ S, ∀ r, Reach (g D) (co a r z) (co b v x) ↔
      Reach (g D) (co a r z) (co b w y)) (z : FieldVec n) (hz : z ∈ S) :
    flight (Reach (g D)) a b z x - flight (Reach (g D)) a b z y = v-w := by
  let F := flight (Reach (g D))
  have hh (r : ℝ) : F a b z x ≤ v-r ↔ F a b z y ≤ w-r := by
    rw [← flight_iff hd hb ha hab,← flight_iff hd hb ha hab]
    exact h z hz r
  have h₁ := (hh (v-F a b z x)).mp (by linarith)
  have h₂ := (hh (w-F a b z y)).mpr (by linarith)
  change F a b z x - F a b z y = _
  linarith

theorem one_phase_separates (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (hb : WholeBeam B D) (ha : ∀ a b, ¬ Conjugate D a b) (hab : a < b)
    (hf : FullSites S)
    (h : ∀ z ∈ S, ∀ r, Reach (g D) (co a r z) (co b v x) ↔
      Reach (g D) (co a r z) (co b w y)) : x = y ∧ v = w := by
  obtain ⟨X,hX,h₀,h₁⟩ := field_endpoints hd hab (ha _ _) 0 x
  obtain ⟨Y,hY,h₂,h₃⟩ := field_endpoints hd hab (ha _ _) 0 y
  have ht := past_equation hd hb ha hab h
  have hl : deriv X a - deriv Y a = 0 := by
    apply hf.2
    intro z hz t ht'
    have h₄ (s : FieldVec n) (hs' : s ∈ S) :
        s ⬝ᵥ (deriv X a - deriv Y a) =
        flight (Reach (g D)) a b 0 x - flight (Reach (g D)) a b 0 y - (v-w) := by
      have h₅ := cross_initial hd hs hb ha hX hab h₀ h₁ s
      have h₆ := cross_initial hd hs hb ha hY hab h₂ h₃ s
      unfold crossDelay at h₅ h₆
      rw [dotProduct_sub]
      linarith [ht s hs']
    rw [sub_dotProduct,h₄ z hz,h₄ t ht',sub_self]
  have he := (sub_global hX hY).vanish (s := a) hd (by rw [h₀,h₂,sub_self])
    (by rw [sub_velocity hX hY,hl])
  have heq : x = y := by simpa only [h₁,h₃,Pi.zero_apply,sub_eq_zero] using congrFun he b
  obtain ⟨z,hz⟩ := hf.1
  have hh := ht z hz
  rw [heq,sub_self] at hh
  exact ⟨heq,sub_eq_zero.mp hh.symm⟩

theorem past_separates (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hf : FullSites S) :
    Function.Injective (pastSample D S) := by
  intro p q hh
  have hu := le_antisymm (past_phase_le hd hf.1 hh.le) (past_phase_le hd hf.1 hh.ge)
  obtain ⟨l,r,E,hr,he,ht,h₀,hi⟩ := patch_model hd hs (p u)
  obtain ⟨a,ha,hab⟩ := exists_between hr.1
  obtain ⟨B,hb⟩ := (whole_iff_disconjugate he ht).mpr h₀
  have hp : EqOn D E (Icc a (p u)) := hi.mono (Icc_subset_Ioo ha hr.2)
  have hm (z : FieldVec n) (hz : z ∈ S) (s : ℝ) :
      Reach (g E) (co a s z) (co (p u) (p v) (trans p)) ↔
        Reach (g E) (co a s z) (co (p u) (q v) (trans q)) := by
    rw [← reach_eq_on (p := co a s z) (q := co (p u) (p v) (trans p)) hp,
        ← reach_eq_on (p := co a s z) (q := co (p u) (q v) (trans q)) hp,
        co_trans,hu,co_trans]
    exact Set.ext_iff.mp hh (⟨z,hz⟩,a,s)
  obtain ⟨hx,hv⟩ := one_phase_separates he ht hb h₀ hab hf hm
  exact (co_trans p).symm.trans (by rw [hu,hv,hx,co_trans])

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n m : ℕ} {S : Set (FieldVec n)} {T : Set (FieldVec m)}
  {D : ℝ → Mat n} {E : ℝ → Mat m} {F : Record S ≃ Record T}

def SourceMatch (D : ℝ → Mat n) (E : ℝ → Mat m) (F : Record S ≃ Record T)
    (I : Point n → Point m) : Prop :=
  ∀ x p, Reach (g D) (event x) p ↔ Reach (g E) (event (F x)) (I p)

theorem SourceMatch.unique {I J : Point n → Point m} (h : SourceMatch D E F I)
    (k : SourceMatch D E F J) (he : Continuous E) (ht : ∀ t, (E t).IsSymm) (hf : FullSites T) :
    I = J := by
  funext p
  apply past_separates he ht hf
  ext y
  obtain ⟨x,rfl⟩ := F.surjective y
  exact (h x p).symm.trans (k x p)

variable {H : ℝ → Mat n} {U : Record (stations n) ≃ Record (stations n)}
  {I : Point n ≃ Point n} {L : Point n →L[ℝ] Point n}

theorem ExtendsOrder.source (h : ExtendsOrder D H U I L) :
    SourceMatch D H U I := by
  intro x p
  rw [h.2.2.2.2.2,h.1]

theorem ExtendsOrder.unique (h : ExtendsOrder D H U I L)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) {J : Point n → Point n}
    (hj : SourceMatch D H U J) : J = I :=
  hj.unique h.source he ht (standard_full n)

theorem unique_order_extension (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    OrderMatch D H U ↔ ∃ (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n),
      ExtendsOrder D H U I L ∧ SourceMatch D H U I ∧
        ∀ J : Point n → Point n, SourceMatch D H U J → J = I := by
  constructor
  · intro h
    obtain ⟨I,L,hi⟩ := (order_extension_iff i hd hs he ht).mp h
    exact ⟨I,L,hi,hi.source,fun _ hj => hi.unique he ht hj⟩
  · rintro ⟨I,L,hi,_⟩
    exact (order_extension_iff i hd hs he ht).mpr ⟨I,L,hi⟩

theorem unlabelled_classification (i : Fin n) (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (he : Continuous H) (ht : ∀ t, (H t).IsSymm) :
    OrderMatch D H U ↔
      (∃ (σ : Station n ≃ Station n) (Q : Mat n) (a : FieldVec n) (c d b : ℝ),
        Qᵀ * Q = 1 ∧ SitePlacement σ Q a ∧ (∀ t, H t *ᵥ a = 0) ∧ 0 < c ∧
        ((D = changeClock c d (inFrame Q H) ∧
          ∀ x s v, U (x,s,v) = (σ x,c*s+d,c⁻¹*v+b)) ∨
         (D = 0 ∧ H = 0 ∧ ∀ x s v, U (x,s,v) = (σ x,c*v+d,c⁻¹*s+b)))) ∧
      (∃ (I : Point n ≃ Point n) (L : Point n →L[ℝ] Point n),
        ExtendsOrder D H U I L ∧ SourceMatch D H U I ∧
          ∀ J : Point n → Point n, SourceMatch D H U J → J = I) := by
  rw [← order_rigidity i hd hs he ht,← unique_order_extension i hd hs he ht,and_self]

end Gravity.Plane
end

noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E : ℝ → Mat n} {σ : Station n ≃ Station n}
  {Q : Mat n} {a : FieldVec n}

theorem SitePlacement.center (h : SitePlacement σ Q a) : (σ (origin n)).val = a := by
  have hh := h (origin n)
  change _ = Q *ᵥ (0 : FieldVec n) + a at hh
  rwa [mulVec_zero,zero_add] at hh

theorem SitePlacement.dist (h : SitePlacement σ Q a) (hQ : Qᵀ * Q = 1) (x y : Station n) :
    ((σ x).val - (σ y).val) ⬝ᵥ ((σ x).val - (σ y).val) =
      (x.val - y.val) ⬝ᵥ (x.val - y.val) := by
  rw [h x,h y,add_sub_add_right_eq_sub,← mulVec_sub,frame_dot hQ]

theorem SitePlacement.unit (h : SitePlacement σ Q a) (hQ : Qᵀ * Q = 1) (x : Station n) :
    (x.val - a) ⬝ᵥ (x.val - a) ≤ 1 := by
  obtain ⟨x,rfl⟩ := σ.surjective x
  rw [← h.center,h.dist hQ]
  rcases station_cases x with rfl|⟨j,rfl⟩
  · simp
  · change (basis j - 0) ⬝ᵥ (basis j - 0) ≤ 1
    rw [sub_zero,basis_dot]
    simp [basis]

theorem SitePlacement.nonzero (h : SitePlacement σ Q a) (hQ : Qᵀ * Q = 1)
    (hz : a ≠ 0) : ∀ i, basis i = a := by
  rcases station_cases (σ (origin n)) with he|⟨j,he⟩
  · exact (hz (h.center.symm.trans (congrArg Subtype.val he))).elim
  have ha : a = basis j := h.center.symm.trans (congrArg Subtype.val he)
  intro i
  by_cases hij : i = j
  · rw [hij,ha]
  have hh := h.unit hQ (marker i)
  change (basis i-a) ⬝ᵥ (basis i-a) ≤ 1 at hh
  rw [ha,sub_dotProduct,basis_dot,basis_dot] at hh
  norm_num [basis,hij,Ne.symm hij] at hh

theorem SitePlacement.shift_exception (h : SitePlacement σ Q a) (hQ : Qᵀ * Q = 1)
    (ha : ∀ t, E t *ᵥ a = 0) : a = 0 ∨ (n = 1 ∧ E = 0) := by
  by_cases hz : a = 0
  · exact Or.inl hz
  have hh := h.nonzero hQ hz
  right
  constructor
  · have hi : ∃ j : Fin n, True := by
      rcases station_cases (σ (origin n)) with he|⟨j,_⟩
      · exact (hz (h.center.symm.trans (congrArg Subtype.val he))).elim
      · exact ⟨j,trivial⟩
    obtain ⟨j,_⟩ := hi
    have hu : Subsingleton (Fin n) :=
      ⟨fun i j => marker_injective n (Subtype.ext ((hh i).trans (hh j).symm))⟩
    have he := Fintype.card_le_one_iff_subsingleton.mpr hu
    rw [Fintype.card_fin] at he
    exact le_antisymm he (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j.isLt))
  · funext t
    ext i j
    have he : E t *ᵥ basis j = 0 := by rw [hh j,ha]
    simpa [basis,Matrix.mulVec_single] using congrFun he i

theorem SitePlacement.permutation (h : SitePlacement σ Q 0) :
    σ (origin n) = origin n ∧ ∃ π : Equiv.Perm (Fin n),
      ∀ i, σ (marker i) = marker (π i) ∧ Q *ᵥ basis i = basis (π i) := by
  have hh : σ (origin n) = origin n := Subtype.ext h.center
  have he (i : Fin n) : ∃ j : Fin n, σ (marker i) = marker j := by
    rcases station_cases (σ (marker i)) with hu|hu
    · exact (marker_ne_origin i (σ.injective (hu.trans hh.symm))).elim
    · exact hu
  choose π hπ using he
  have hi : Function.Injective π := by
    intro i j hij
    apply marker_injective n
    apply σ.injective
    rw [hπ,hπ,hij]
  refine ⟨hh,Equiv.ofBijective π (Finite.injective_iff_bijective.mp hi),?_⟩
  intro i
  refine ⟨hπ i,?_⟩
  have hr := h (marker i)
  rw [hπ i,add_zero] at hr
  exact hr.symm

end Gravity.Plane
end
