import Gpt.GravityLineAxis
import Gpt.GravityLineChannel

/-!
Every positive definite quadratic form, up to scale, occurs as
a gap at two prescribed delays 1 and 2. Thus for all single-phase
launches the ellipsoid obstruction is exact, even if one tests for
counterexamples only among constant nonpositive profiles.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology ContDiff

variable {n : ℕ} {a b : ℝ} {M Q : Mat n} {d x : FieldVec n}
  {D : ℝ → Mat n} {S : Set (FieldVec n)}

theorem rotated_channel_nonpos (Q : Mat n) (d : FieldVec n) (t : ℝ) (x : FieldVec n) :
    x ⬝ᵥ (inFrame Q (channelProfile d) t *ᵥ x) ≤ 0 := by
  rw [inFrame,inFrame_dot]
  exact channel_nonpos _ _ _

theorem rotated_channel_observed (Q : Mat n) (d : FieldVec n) :
    Observed (inFrame Q (channelProfile d)) := by
  have hc : ContDiff ℝ ∞ (inFrame Q (channelProfile d)) :=
    contDiff_const (c := inFrame Q (channelProfile d) 0)
  refine (observed_iff _).mpr ⟨hc,inFrame_symm (channel_symmetric d) Q,?_⟩
  intro a b
  exact no_conjugate_of_nonpos hc.continuous (fun t _ => rotated_channel_nonpos Q d t)

theorem rotated_flight (hs : ∀ t, (D t).IsSymm) (hQ : Qᵀ * Q = 1)
    (a b : ℝ) (x : FieldVec n) :
    flight (Reach (g (inFrame Q D))) a b x 0 =
      flight (Reach (g D)) a b (Q *ᵥ x) 0 := by
  unfold flight
  apply congrArg sInf
  ext s
  simp only [Set.mem_ofPred_eq,spatial_reach hs hQ (a := 0) (by simp),spatial_eq,
    trans_co,mulVec_zero,add_zero]
  rfl

theorem rotated_gap {r : FieldVec n} {k : ℝ} (hQ : Qᵀ * Q = 1)
    (hd : ∀ i, 0 < d i) (he : ∀ i, channelRate (d i) 1 - channelRate (d i) 2 = k * r i)
    (a : ℝ) (x : FieldVec n) :
    flight (Reach (g (inFrame Q (channelProfile d)))) a (a+1) x 0 -
      flight (Reach (g (inFrame Q (channelProfile d)))) a (a+2) x 0 =
      k * (x ⬝ᵥ ((Qᵀ * diagonal r * Q) *ᵥ x)) := by
  rw [rotated_flight (channel_symmetric d) hQ,rotated_flight (channel_symmetric d) hQ,
    channel_arrival hd (by linarith),channel_arrival hd (by linarith),add_sub_cancel_left,
    add_sub_cancel_left,inFrame_dot,← dotProduct_sub,← sub_mulVec]
  have hh : diagonal (fun i => channelRate (d i) 1) -
      diagonal (fun i => channelRate (d i) 2) = k • diagonal r := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [he]
    · simp [hij]
  rw [hh,smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem prescribe_gap (hs : M.IsSymm)
    (hp : ∀ x : FieldVec n, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) (a : ℝ) :
    ∃ (N : Mat n) (k : ℝ), 0 < k ∧ Observed (fun _ => N) ∧
      (∀ x : FieldVec n, x ⬝ᵥ (N *ᵥ x) ≤ 0) ∧
      ∀ x : FieldVec n, flight (Reach (g (fun _ => N))) a (a+1) x 0 -
        flight (Reach (g (fun _ => N))) a (a+2) x 0 = k * (x ⬝ᵥ (M *ᵥ x)) := by
  obtain ⟨Q,r,hQ,hM,hr⟩ := positive_diagonalization hs hp
  obtain ⟨k,d,hk,hd,he⟩ := simultaneous_channels hr
  refine ⟨inFrame Q (channelProfile d) 0,k,hk,rotated_channel_observed Q d,
    rotated_channel_nonpos Q d 0,?_⟩
  intro x
  rw [hM]
  exact rotated_gap hQ (fun i => zero_lt_one.trans_le (hd i)) he a x

theorem OnEllipsoid.alias (he : OnEllipsoid S) (a : ℝ) :
    ∃ (N : Mat n), Observed (fun _ => N) ∧
      (∀ x : FieldVec n, x ⬝ᵥ (N *ᵥ x) ≤ 0) ∧
      ∃ x y v w, EqualReads (fun _ => N) (launch a S) (a+1) (a+2) x y v w := by
  obtain ⟨M,k,r,hs,hp,h⟩ := he
  obtain ⟨N,c,_,hn,h₀,hh⟩ := prescribe_gap hs hp a
  refine ⟨N,hn,h₀,(affineRead_iff hn.smooth.continuous hn.symm hn.no_pair
    (by linarith) (by linarith)).mp ?_⟩
  refine ⟨c*k,c • r,?_⟩
  intro x hx
  rw [hh,h x hx,mul_add,dotProduct_smul,smul_eq_mul]

theorem single_launch_universal (S : Set (FieldVec n)) (a : ℝ) :
    (∀ D : ℝ → Mat n, Continuous D → (∀ t, (D t).IsSymm) →
      (∀ b c, ¬ Conjugate D b c) → ResolvesOver D (launch a S) (Ioi a)) ↔
      FullSites S ∧ ¬ OnEllipsoid S := by
  constructor
  · intro h
    have hc : Continuous (0 : ℝ → Mat n) := continuous_const
    have hs : ∀ t, ((0 : ℝ → Mat n) t).IsSymm := fun _ => by simp [Matrix.IsSymm]
    have ha : ∀ b c, ¬ Conjugate (0 : ℝ → Mat n) b c :=
      fun _ _ => no_conjugate_of_nonpos hc (fun _ _ _ => by simp)
    refine ⟨((launch_range_iff hc hs ha nonempty_Ioi (fun _ ht => ht)).mp
      (h _ hc hs ha)).1,?_⟩
    intro he
    obtain ⟨N,hn,_,x,y,v,w,hh⟩ := he.alias a
    have heq := (h _ hn.smooth.continuous hn.symm hn.no_pair
      _ (show a < a+1 by linarith) _ (show a < a+2 by linarith) x y v w hh).1
    change a+1=a+2 at heq
    linarith
  · exact fun ⟨hf,he⟩ _ hd hs ha => resolves_of_no_ellipsoid hd hs ha hf he a

theorem constant_test_iff (S : Set (FieldVec n)) (a : ℝ) :
    (∀ N : Mat n, N.IsSymm → (∀ x : FieldVec n, x ⬝ᵥ (N *ᵥ x) ≤ 0) →
      ResolvesOver (fun _ => N) (launch a S) ({a+1,a+2} : Set ℝ)) ↔
      FullSites S ∧ ¬ OnEllipsoid S := by
  constructor
  · intro h
    have hc : Continuous (fun _ : ℝ => (0 : Mat n)) := continuous_const
    have hs : ∀ t, ((fun _ : ℝ => (0 : Mat n)) t).IsSymm := fun _ => by simp [Matrix.IsSymm]
    have ha : ∀ b c, ¬ Conjugate (fun _ : ℝ => (0 : Mat n)) b c :=
      fun _ _ => no_conjugate_of_nonpos hc (fun _ _ _ => by simp)
    refine ⟨(resolving_launch_iff hc hs ha (show a < a+1 by linarith)).mp
      ((h _ (hs 0) (fun _ => by simp)).atPhase (Or.inl rfl)),?_⟩
    intro he
    obtain ⟨N,hn,h₀,x,y,v,w,hh⟩ := he.alias a
    have heq := (h N (hn.symm 0) h₀ _ (Or.inl rfl) _ (Or.inr rfl) x y v w hh).1
    linarith
  · rintro ⟨hf,he⟩ N hs hn
    have hc : Continuous (fun _ : ℝ => N) := continuous_const
    have ha : ∀ b c, ¬ Conjugate (fun _ : ℝ => N) b c :=
      fun _ _ => no_conjugate_of_nonpos hc (fun _ _ => hn)
    have hi : ({a+1,a+2} : Set ℝ) ⊆ Ioi a := by
      rintro x (hx|hx)
      · rw [show x = a+1 from hx]
        exact show a < a+1 by linarith
      · rw [show x = a+2 from hx]
        exact show a < a+2 by linarith
    exact fun _ hb _ hc' => resolves_of_no_ellipsoid hc (fun _ => hs) ha hf he a _ (hi hb) _ (hi hc')

end Gravity.Plane
