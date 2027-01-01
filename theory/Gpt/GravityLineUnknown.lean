import Gpt.GravityLineRange
import Gpt.GravityPointRows

/-!
Sharp sender count if the receiving phase is unknown and may
take two or more values. Even arbitrary choices of the earlier
phases do not beat n+2 senders. A standard launch enlarged by
one antipode works for the entire future of its common phase.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

variable {n : ℕ} {D E B : ℝ → Mat n} {a b c v w : ℝ} {S : Set (FieldVec n)}
  {x y z e : FieldVec n} {L : Set (Sender n)} {T : Set ℝ}

def siteEvaluation (S : Set (FieldVec n)) : (FieldVec n × ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun p z := p.2 + z.val ⬝ᵥ p.1
  map_add' p q := by
    funext z
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,dotProduct_add]
    ring
  map_smul' c p := by
    funext z
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,dotProduct_smul,
      smul_eq_mul,mul_add]

theorem FullSites.eval_injective (hf : FullSites S) : Function.Injective (siteEvaluation S) := by
  intro p q hh
  have he (z : FieldVec n) (hz : z ∈ S) :
      p.2 + z ⬝ᵥ p.1 = q.2 + z ⬝ᵥ q.1 := congrFun hh ⟨z,hz⟩
  have hi : p.1 = q.1 := by
    apply sub_eq_zero.mp
    apply hf.2
    intro x hx y hy
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub]
    linarith [he x hx,he y hy]
  obtain ⟨x,hx⟩ := hf.1
  have hl := he x hx
  rw [hi] at hl
  exact Prod.ext hi (add_right_cancel hl)

theorem FullSites.interpolate (hf : FullSites S) (hc : S.encard ≤ ((n+1 : ℕ) : ENat))
    (f : FieldVec n → ℝ) : ∃ (k : ℝ) (r : FieldVec n), ∀ z ∈ S, f z = k + z ⬝ᵥ r := by
  classical
  have hfin := finite_of_encard_le_coe hc
  let : Fintype S := hfin.fintype
  have hh : Fintype.card S = n+1 := by
    have hu := hf.card_gt
    rw [Set.encard,ENat.card_eq_coe_fintype_card] at hu hc
    have he : n < Fintype.card S := by exact_mod_cast hu
    have hi : Fintype.card S ≤ n+1 := by exact_mod_cast hc
    exact le_antisymm hi he
  have hd : Module.finrank ℝ (FieldVec n × ℝ) = Module.finrank ℝ (↥S → ℝ) := by
    simp only [Module.finrank_prod,FieldVec,Module.finrank_pi,Module.finrank_self,
      Fintype.card_fin,hh]
  obtain ⟨p,hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    hf.eval_injective (fun z => f z)
  exact ⟨p.2,p.1,fun z hz => (congrFun hp ⟨z,hz⟩).symm⟩

theorem unknown_lower_bound (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (hu : BeforePhase L b)
    (hb : b ∈ T) (hc : c ∈ T) (hbc : b < c) (h : ResolvesOver D L T) :
    ((n+1 : ℕ) : ENat) < L.encard := by
  by_contra! hL
  obtain ⟨a,hab,S,hf,rfl⟩ := (small_resolving_iff hd hs ha hu hL).mp (h.atPhase hb)
  have he : Function.Injective (fun x : FieldVec n => (a,x)) := fun _ _ h => congrArg Prod.snd h
  rw [launch,he.encard_image] at hL
  have hi : AffineRead D S a b c := hf.interpolate hL
    (fun z => flight (Reach (g D)) a b z 0 - flight (Reach (g D)) a c z 0)
  obtain ⟨x,y,v,w,hr⟩ := (affineRead_iff hd hs ha hab (hab.trans hbc)).mp hi
  exact hbc.ne (h _ hb _ hc _ _ _ _ hr).1

def augmentedSites (i : Fin n) : Set (FieldVec n) :=
  insert (-(basis i)) (stations n)

theorem augmented_full (i : Fin n) : FullSites (augmentedSites i) := by
  refine ⟨⟨0,Or.inr (zero_station n)⟩,?_⟩
  intro z hz
  exact (standard_full n).2 z (fun x hx y hy => hz x (Or.inr hx) y (Or.inr hy))

theorem augmented_count (i : Fin n) (a : ℝ) :
    (launch a (augmentedSites i)).encard = ((n+2 : ℕ) : ENat) := by
  have hn : -(basis i) ∉ stations n := by
    rintro (hh|⟨j,hh⟩)
    · exact marker_ne_origin i (Subtype.ext (neg_eq_zero.mp hh))
    · have hi := congrFun hh i
      by_cases he : i=j
      · subst j
        norm_num [basis] at hi
      · norm_num [basis,he] at hi
  have he : Function.Injective (fun x : FieldVec n => (a,x)) := fun _ _ h => congrArg Prod.snd h
  have hc : (stations n).encard = ((n+1 : ℕ) : ENat) := by
    let : Fintype (Station n) := Fintype.ofEquiv _ (station_equiv n)
    rw [Set.encard,ENat.card_eq_coe_fintype_card,← Nat.card_eq_fintype_card,station_card]
  rw [launch,he.encard_image,augmentedSites,encard_insert_of_notMem hn,hc]
  exact_mod_cast (show n+1+1 = n+2 by rfl)

theorem augmented_recovers (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (i : Fin n) (a : ℝ) :
    ResolvesOver D (launch a (augmentedSites i)) (Ioi a) := by
  apply opposite_range hd hs ha nonempty_Ioi (fun _ ht => ht) (augmented_full i)
    (x := basis i) (fun h => marker_ne_origin i (Subtype.ext h))
  · exact Or.inr (zero_station n)
  · exact Or.inr (basis_station i)
  · exact Or.inl rfl

theorem unknown_optimum (hd : Continuous D) (hs : ∀ t, (D t).IsSymm)
    (ha : ∀ a b, ¬ Conjugate D a b) (i : Fin n) (a : ℝ) :
    (launch a (augmentedSites i)).encard = ((n+2 : ℕ) : ENat) ∧
    ResolvesOver D (launch a (augmentedSites i)) (Ioi a) ∧
    ∀ K : Set (Sender n), (∀ l ∈ K, l.1 ≤ a) → ResolvesOver D K (Ioi a) →
      ((n+1 : ℕ) : ENat) < K.encard := by
  refine ⟨augmented_count i a,augmented_recovers hd hs ha i a,?_⟩
  intro K hK h
  exact unknown_lower_bound hd hs ha (b := a+1) (c := a+2)
    (fun l hl => (hK l hl).trans_lt (by linarith)) (show a < a+1 by linarith)
    (show a < a+2 by linarith) (by linarith) h

end Gravity.Plane
