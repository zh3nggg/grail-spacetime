import Gpt.GravityFlightGrid
import Gpt.GravityFlightError

/-!
Two measured sums over arbitrary, possibly nonuniform, meshes. The
boundary velocities cost O(mesh), the interior errors O(mesh²).
Both sums use only the order of the marks and arrival values.
-/
noncomputable section
namespace Gravity.Plane
open Matrix Gravity.Parallel Axis Set MeasureTheory Finset
open scoped Matrix.Norms.Operator

variable {n : ℕ} {D B : ℝ → Mat n} {a b d K : ℝ} {P : Grid}

def elapsed (F : Times n) (i : Fin n) (P : Grid) :=
  ∑ k ∈ range (P.n+1), tick F (basis i) (P.mark k) (P.mark (k+1))

def relay (F : Times n) (i j : Fin n) (P : Grid) :=
  ∑ k ∈ range P.n, splitDelay F (basis j) (basis i)
    (P.mark k) (P.mark (k+1)) (P.mark (k+2))

theorem Fine.cell (h : Fine a b d P) (hk : 0 ≤ K) (hm : K*d^2 ≤ 1/12)
    {k : ℕ} (hi : k ≤ P.n) : K*(P.mark (k+1)-P.mark k)^2 ≤ 1/12 := by
  obtain ⟨hl,hu⟩ := h.2.2 k hi
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hl).le hu 2) hk).trans hm

theorem Fine.sum_control (h : Fine a b d P) (g T : ℕ → ℝ)
    (C : ℝ) (hc : 0 ≤ C)
    (he : ∀ k ≤ P.n, |g k - (T (k+1) - T k)| ≤ C * (P.mark (k+1) - P.mark k)^3) :
    |(∑ k ∈ range (P.n+1), g k) - (T (P.n+1)-T 0)| ≤ C*d^2*(b-a) := by
  rw [← sum_range_sub T,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ k ∈ range (P.n+1), C*d^2*(P.mark (k+1)-P.mark k) := by
      refine sum_le_sum fun k hk => ?_
      have hi := Nat.le_of_lt_succ (mem_range.mp hk)
      obtain ⟨hl,hu⟩ := h.2.2 k hi
      apply (he k hi).trans
      rw [pow_succ _ 2,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_pos.mpr hl).le hu 2) hc)
        (sub_pos.mpr hl).le
    _ = _ := by rw [← mul_sum,sum_range_sub,h.1,h.2.1]

theorem relay_telescope (N : ℕ) (g L R : ℕ → ℝ) (h : ∀ k < N, g k = L (k+1) - R k) :
    (∑ k ∈ range N, g k) = (∑ k ∈ range (N+1), (L k - R k)) - L 0 + R N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ _ (N+1),h N (by omega),ih (fun k hk => h k (by omega))]
    ring

theorem elapsed_error (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K*d^2 ≤ 1/12)
    (hp : Fine a b d P) (i : Fin n) :
    |elapsed (flight (Reach (g D))) i P - (b-a)| ≤ 12*K * d^2 * (b-a) := by
  have he := hp.sum_control
    (fun k => tick (flight (Reach (g D))) (basis i) (P.mark k) (P.mark (k+1)))
    P.mark (12*K) (by positivity) (fun k hi =>
      (tick_short hd hs hb ha (hp.2.2 k hi).1 hk (fun s ht => h s (hp.sub hi ht))
        (hp.cell hk hm hi) i).2)
  rwa [hp.1,hp.2.1] at he

theorem relay_error (hd : Continuous D) (hs : ∀ t, (D t).IsSymm) (hb : WholeBeam B D)
    (ha : ∀ a b, ¬ Conjugate D a b) (hk : 0 ≤ K)
    (h : ∀ s ∈ Icc a b, ‖D s‖ ≤ K) (hm : K*d^2 ≤ 1/12)
    (hp : Fine a b d P) (i j : Fin n) :
    |relay (flight (Reach (g D))) i j P - tidalEntry D i j a b| ≤
      6*K^2 * d^2 * (b-a) + 12*K*d := by
  have hx (k : ℕ) (hi : k ≤ P.n) :=
    field_endpoints hd (hp.2.2 k hi).1 (ha _ _) (basis j) (basis j)
  choose! Y hY hY₀ hY₁ using hx
  let L (k : ℕ) := deriv (Y k) (P.mark k) i
  let R (k : ℕ) := deriv (Y k) (P.mark (k+1)) i
  let T (k : ℕ) := tidalEntry D i j a (P.mark k)
  have he (k : ℕ) (hi : k ≤ P.n) :
      |L k - R k - (T (k+1) - T k)| ≤ 6*K^2 * (P.mark (k+1) - P.mark k)^3 := by
    have hh : T k + tidalEntry D i j (P.mark k) (P.mark (k+1)) = T (k+1) :=
      entry_split hd i j _ _ _
    rw [← hh,add_sub_cancel_left]
    exact return_entry hd (hY k hi) (hp.2.2 k hi).1 hk
      (fun s ht => h s (hp.sub hi ht)) ((hp.cell hk hm hi).trans (by norm_num))
      i j (hY₀ k hi) (hY₁ k hi)
  have hw (k : ℕ) (hi : k ≤ P.n) (s : ℝ) (ht : s ∈ Icc (P.mark k) (P.mark (k+1))) :
      |deriv (Y k) s i| ≤ 6*K*d := by
    have hl := (return_bounds (hY k hi) (hp.2.2 k hi).1
      (by rw [hY₀ k hi]; exact basis_norm j) ((hY₁ k hi).trans (hY₀ k hi).symm)
      hk (fun t hr => h t (hp.sub hi hr)) ((hp.cell hk hm hi).trans (by norm_num)) ht).1
    exact (norm_le_pi_norm (deriv (Y k) s) i).trans
      (hl.trans (mul_le_mul_of_nonneg_left (hp.2.2 k hi).2 (by positivity)))
  have hL : |L 0| ≤ 6*K*d := hw 0 (Nat.zero_le _) _
    (left_mem_Icc.mpr (hp.2.2 0 (Nat.zero_le _)).1.le)
  have hR : |R P.n| ≤ 6*K*d := hw P.n le_rfl _ (right_mem_Icc.mpr (hp.2.2 _ le_rfl).1.le)
  have hh := hp.sum_control (fun k => L k - R k) T (6*K^2) (by positivity) he
  have h₀ : T 0 = 0 := by simp [T,tidalEntry,hp.1]
  have h₁ : T (P.n+1) = tidalEntry D i j a b := by simp only [T,hp.2.1]
  rw [h₀,h₁,sub_zero] at hh
  unfold relay
  rw [relay_telescope P.n _ L R]
  · rw [abs_le] at hh hL hR ⊢
    constructor <;> linarith
  · intro k hi
    have h₁ : k ≤ P.n := by omega
    have h₂ : k+1 ≤ P.n := by omega
    simpa only [basis_dot,L,R] using split_velocity hd hs hb ha (hY k h₁) (hY (k+1) h₂)
      (hp.2.2 k h₁).1 (hp.2.2 (k+1) h₂).1 (hY₀ k h₁) (hY₁ k h₁)
      (hY₀ (k+1) h₂) (hY₁ (k+1) h₂) (basis i)

end Gravity.Plane
