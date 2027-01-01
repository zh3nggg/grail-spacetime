import Gpt.RootMarkChain

/-!
The end gaps pin opposite values. Every unit gap passes equality to
the next mark, so the complete set of marks is infeasible.
-/
noncomputable section
namespace Gravity.Windows.Widths.Chain
open Set
open Triple (observation)
variable {ι : Type*} {N i j : ℕ} {u v : ℝ} {a : ι → ℕ} {V : ι → ℝ}

def Edge (N i j : ℕ) (u v : ℝ) :=
  observation.Contacts (X N j-X N i) (Y N j-Y N i) v u

theorem Edge.force_start (h : 2 ≤ N) (p : Edge N 0 1 u v) :
    u = 1+observation.e ∧ u = v := by
  obtain ⟨hl,hy⟩ := start h
  unfold Edge at p
  rw [hl,hy] at p
  obtain ⟨hv,he⟩ := p.top (by norm_num [observation]) rfl
  exact ⟨hv.symm.trans (he (by norm_num [observation])),hv.symm⟩

theorem Edge.force_finish (h : 2 ≤ N) (he : N%2 = 0) (p : Edge N (N-1) N u v) :
    v = 1-observation.e ∧ u = v := by
  obtain ⟨hl,hy⟩ := finish h he
  unfold Edge at p
  rw [hl,hy] at p
  obtain ⟨hv,hv'⟩ := p.bottom (by norm_num [observation]) rfl
  exact ⟨hv' (by norm_num [observation]),hv.symm⟩

theorem Edge.propagate (h : 2 ≤ N) (he : N%2 = 0)
    (hj : i+1 ≤ N) (p : Edge N i (i+1) u v) : u=v := by
  by_cases hh : i=0
  · subst i
    exact (p.force_start h).2
  rcases hj.eq_or_lt with h₁|h₁
  · have hh' : i=N-1 := by omega
    rw [h₁,hh'] at p
    exact (p.force_finish h he).2
  obtain ⟨hl,hy⟩ := step (by omega : 0 < i) h₁
  unfold Edge at p
  rw [hl] at p
  rcases hy with hy|hy
  · exact (p.bottom le_rfl (by rw [hy,mul_one])).1.symm
  exact (p.top le_rfl (by rw [hy,mul_one])).1.symm

def Full (N : ℕ) (a : ι → ℕ) := ∀ i ≤ N, ∃ t, a t = i

theorem impossible (h : 2 ≤ N) (he : N%2 = 0) (ha : Full N a)
    (p : observation.Tangent (X N ∘ a) (Y N ∘ a) V) : False := by
  have work (i : ℕ) (hi : i+1 ≤ N) (r s : ι) (hr : a r = i) (hs : a s = i+1) :
      Edge N i (i+1) (V r) (V s) := by
    have hc : X N i < X N (i+1) := by linarith [spacing (Nat.lt_succ_self i) hi]
    have w := p.contact s r (by simpa only [Function.comp_apply,hr,hs] using hc)
    simpa only [Edge,Function.comp_apply,hr,hs] using w
  have same (i : ℕ) (hi : i≤N) : ∀ t, a t = i → V t = 1+observation.e := by
    induction i with
    | zero =>
      intro t ht
      obtain ⟨s,hs⟩ := ha 1 (by omega)
      exact ((work 0 (by omega) t s ht hs).force_start h).1
    | succ i ih =>
      intro t ht
      obtain ⟨s,hs⟩ := ha i (by omega)
      exact ((work i hi s t hs ht).propagate h he hi).symm.trans (ih (by omega) s hs)
  obtain ⟨r,hr⟩ := ha (N-1) (by omega)
  obtain ⟨t,ht⟩ := ha N le_rfl
  have ht' : N-1+1=N := by omega
  have w := work (N-1) ht'.le r t hr (ht.trans ht'.symm)
  rw [ht'] at w
  have bad := (same _ le_rfl t ht).symm.trans (w.force_finish h he).1
  norm_num [observation] at bad

#print axioms impossible
end Gravity.Windows.Widths.Chain
