module

public import Mathlib.Data.Nat.Choose.Lucas

/-! Split a surviving Lucas index at an arbitrary base-three position. -/

@[expose] public section

namespace Chung

private lemma digit (n k : ℕ) :
    ¬ 3 ∣ n.choose k ↔
      (¬ 3 ∣ (n % 3).choose (k % 3)) ∧ ¬ 3 ∣ (n / 3).choose (k / 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := n) (k := k)
  rw [h.dvd_iff (dvd_refl 3), Nat.prime_three.dvd_mul, not_or]

private lemma bound {n k : ℕ} (h : ¬ 3 ∣ n.choose k) : k ≤ n := by
  by_contra! hk
  exact h (by rw [Nat.choose_eq_zero_of_lt hk]; exact dvd_zero _)

/-- The top block gives an upper bound, while the low block still survives Lucas. -/
theorem split_at (a d : ℕ) {v k : ℕ} (hv : v < 3^d)
    (h : ¬ 3 ∣ (a * 3^d + v).choose k) :
    ∃ i ≤ a, ∃ r ≤ v, k = i * 3^d + r ∧ ¬ 3 ∣ v.choose r := by
  induction d generalizing v k with
  | zero =>
    have hv' : v = 0 := by simpa using hv
    subst v
    refine ⟨k, ?_, 0, le_rfl, by simp, by decide⟩
    simpa using bound h
  | succ d ih =>
    rw [pow_succ] at hv
    simp only [pow_succ, ← Nat.mul_assoc] at h ⊢
    obtain ⟨h₀,h₁⟩ := (digit _ _).mp h
    rw [show (a * 3^d * 3 + v) % 3 = v % 3 by omega] at h₀
    rw [show (a * 3^d * 3 + v) / 3 = a * 3^d + v / 3 by omega] at h₁
    have low := bound h₀
    obtain ⟨i,hi,r,hr,hk,hr'⟩ := ih (by omega) h₁
    refine ⟨i, hi, r * 3 + k % 3, by omega, by omega, ?_⟩
    rw [digit, show (r * 3 + k % 3) % 3 = k % 3 by omega,
      show (r * 3 + k % 3) / 3 = r by omega]
    exact ⟨h₀,hr'⟩

end Chung
