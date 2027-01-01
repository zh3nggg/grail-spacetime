import Gpt.GravityAuditOrigins
import Gpt.GravityAuditFiniteLimit
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.LiminfLimsup

/-!
For any first-countable observable with a two-ended exceptional-set
limit, that limit occurs as a cluster point of the unpruned samples
at every origin outside a countable union of closed null sets.
-/
noncomputable section
namespace Gravity
open MeasureTheory Set Filter Parallel
open scoped ENNReal Topology

variable {Γ : ℝ → ℝ → Prop}

theorem SmallOrigins.iUnion {S : ℕ → Set ℝ} (h : ∀ i, SmallOrigins (S i)) :
    SmallOrigins (⋃ i, S i) := by
  choose K hc hz hs using h
  refine ⟨fun j => K j.unpair.1 j.unpair.2,fun j => hc _ _,fun j => hz _ _,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs i hi)
  exact mem_iUnion.mpr ⟨Nat.pair i j,by simpa using hj⟩

theorem small_no_hits (hc : Cofinal Γ) {P : ℝ × ℝ → Prop}
    (hp : ∀ᶠ p in affineEnd ×ˢ affineEnd, P p) :
    SmallOrigins {h | ¬ ∃ᶠ p in cutFilter (translated Γ h), P p} := by
  obtain ⟨S,hs,T,ht,hst⟩ := eventually_prod_iff.mp hp
  obtain ⟨a,A,ha,ma,hA⟩ := eventually_affineEnd.mp hs
  obtain ⟨b,B,hb,mb,hB⟩ := eventually_affineEnd.mp ht
  apply (captured_small hc ha hb ma mb).mono
  intro h hh
  have hn : ∀ᶠ p in cutFilter (translated Γ h), ¬ P p := not_not.mp hh
  obtain ⟨r,hr⟩ := cut_eventually.mp hn
  apply (translated_tail (Γ := Γ) (P := fun u v => u ∈ A ∨ v ∈ B) h).mp
  refine ⟨max r (max a b),?_⟩
  rintro u v ⟨huv,hu,hv⟩
  obtain ⟨hu,hu'⟩ := max_le_iff.mp hu
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  by_contra! h
  exact hr u v ⟨huv,hu,hv⟩
    (hst (hA u ((le_max_left a b).trans hu') h.1)
      (hB v ((le_max_right a b).trans hv') h.2))

theorem small_missing_cluster {X : Type*} [TopologicalSpace X] {q : X}
    [(𝓝 q).IsCountablyGenerated] {f : ℝ × ℝ → X}
    (hc : Cofinal Γ) (ht : Tendsto f (affineEnd ×ˢ affineEnd) (𝓝 q)) :
    SmallOrigins {h | ¬ MapClusterPt q (cutFilter (translated Γ h)) f} := by
  obtain ⟨U,hU⟩ := (𝓝 q).exists_antitone_basis
  have hh (i : ℕ) :
      SmallOrigins {h | ¬ ∃ᶠ p in cutFilter (translated Γ h), f p ∈ U i} :=
    small_no_hits hc (ht.eventually (hU.toHasBasis.mem_of_mem trivial))
  apply (SmallOrigins.iUnion hh).mono
  intro h hbad
  by_contra hn
  apply hbad
  exact hU.toHasBasis.mapClusterPt_iff_frequently.mpr fun i _ =>
    Classical.byContradiction fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩)

theorem small_unbracketed {f : ℝ × ℝ → EReal} {q : EReal}
    (hc : Cofinal Γ) (ht : Tendsto f (affineEnd ×ˢ affineEnd) (𝓝 q)) :
    SmallOrigins {h | ¬ (liminf f (cutFilter (translated Γ h)) ≤ q ∧
                           q ≤ limsup f (cutFilter (translated Γ h)))} := by
  apply (small_missing_cluster hc ht).mono
  exact fun _ hh hm => hh ⟨hm.liminf_le,hm.le_limsup⟩

end Gravity
