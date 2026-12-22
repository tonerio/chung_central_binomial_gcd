module

public import Chung.SharpThree

/-!
# An elementary logarithmic lower bound for the number of odd exceptions

The crossing argument can be normalized before it begins. Thus a *fixed* bound on
the overshoot time suffices, independent of the initial exponent. No prime gap theorem,
distribution result or assumption about the primality of a recurrence is required.
-/

@[expose] public section
namespace Arxiv.«2612.11603».OddExceptions

local notation "U₀" => (387421549 : ℚ)
local notation "R₀" => (U₀ ^ 2 / 3 ^ 36)

private theorem fast_prime : Nat.Prime 387421549 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 387421549 - 1 = 2 * 2 * 3 * 883 * 36563 by decide] at hd
  have h₁ : Nat.Prime 883 := by norm_num
  have h₂ : Nat.Prime 36563 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h₁,
    Nat.prime_dvd_prime_iff_eq hq h₂] at hd
  rcases hd with (((rfl | rfl) | rfl) | rfl) | rfl <;> reduce_mod_char <;> decide

-- Append one decimal digit to a certified exponent. Only small powers are evaluated.
private lemma push {k : ℕ} {a : ℚ} (ha : a < R₀ ^ k) (h : 0 ≤ a)
    (t : ℕ) (b : ℚ) (hb : b < a ^ 10 * R₀ ^ t) : b < R₀ ^ (k * 10 + t) := by
  rw [pow_add, pow_mul]
  exact hb.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h ha.le _) (by positivity))

private theorem ratio_growth : U₀ < R₀ ^ 3613802 := by
  have h₁ : (10000164163839648 : ℚ) / 10^16 < R₀ ^ 3 := by norm_num
  have h₂ := push h₁ (by positivity) 6 (10001970143953968 / 10^16) (by norm_num)
  have h₃ := push h₂ (by positivity) 1 (10019773744205982 / 10^16) (by norm_num)
  have h₄ := push h₃ (by positivity) 3 (10199673695435466 / 10^16) (by norm_num)
  have h₅ := push h₄ (by positivity) 8 (12186578595768640 / 10^16) (by norm_num)
  have h₆ := push h₅ (by positivity) 0 (72246687177624361 / 10^16) (by norm_num)
  exact push h₆ (by positivity) 2 U₀ (by norm_num)

/-- For every scale x, a bounded shift k gives an interval containing a prime power. -/
theorem normalized_bridge (x : ℕ) (hx : 0 < x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 3613802 ∧ ∃ Q : ℕ, IsPrimePow Q ∧
      177147 * (x * (3 ^ 36) ^ k) < Q ∧ Q ≤ 177148 * (x * (3 ^ 36) ^ k) := by
  have hR : 1 < R₀ := by norm_num
  have hU : 1 < U₀ := by norm_num
  have hX : (1 : ℚ) ≤ 177147 * x := by exact_mod_cast (by omega : 1 ≤ 177147 * x)
  obtain ⟨e, he, he'⟩ := exists_nat_pow_near hX hU
  have hpos : 0 < U₀ ^ e := by positivity
  have hlo : 1 ≤ 177147 * x / U₀ ^ e := (one_le_div hpos).mpr he
  have hhi : 177147 * x / U₀ ^ e < U₀ := (div_lt_iff₀ hpos).mpr (by rw [← pow_succ']; exact he')
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hlo hR
  have hbound : m < 3613802 :=
    (pow_lt_pow_iff_right₀ hR).mp ((hm.trans_lt hhi).trans ratio_growth)
  have h₁ : 177147 * x < U₀ ^ e * R₀ ^ (m + 1) := by
    rw [mul_comm (U₀ ^ e)]
    exact (div_lt_iff₀ hpos).mp hm'
  have h₂ : U₀ ^ e * R₀ ^ (m + 1) ≤ 177148 * x := by
    have hle : U₀ ^ e * R₀ ^ m ≤ 177147 * x := by
      rw [mul_comm]; exact (le_div_iff₀ hpos).mp hm
    calc
      _ = U₀ ^ e * R₀ ^ m * R₀ := by rw [pow_succ R₀ m, mul_assoc]
      _ ≤ 177147 * x * R₀ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (177147 * R₀) * x := by ring
      _ ≤ 177148 * x := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_add, lt_div_iff₀ (by positivity), mul_assoc] at h₁
  rw [div_pow, ← mul_div_assoc, ← pow_mul, ← pow_add, div_le_iff₀ (by positivity), mul_assoc] at h₂
  refine ⟨m + 1, by omega, hbound, 387421549 ^ (e + 2 * (m + 1)),
    fast_prime.isPrimePow.pow (by omega), ?_, ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂

/-- Every 3,613,802 consecutive positive j contain an exception with t = 34 + 36j. -/
theorem bounded_gaps (M : ℕ) :
    ∃ j : ℕ, M < j ∧ j ≤ M + 3613802 ∧
    let n := 177148 * 3 ^ (34 + 36 * j) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  obtain ⟨k, hk, hu, Q, hQ, h₁, h₂⟩ := normalized_bridge (3 ^ (34 + 36 * M)) (by positivity)
  let j := M + k
  have hx : 3 ^ (34 + 36 * j) = 3 ^ (34 + 36 * M) * (3 ^ 36) ^ k := by
    unfold j
    rw [mul_add, ← add_assoc, pow_add _ (34 + 36 * M), pow_mul _ 36 k]
  rw [← hx] at h₁ h₂
  have h5 := ((show 3 ^ 36 ≡ 1 [MOD 5] by decide).pow j).mul_left (3 ^ 34)
  have h19 := ((show 3 ^ 36 ≡ 1 [MOD 19] by decide).pow j).mul_left (3 ^ 34)
  rw [one_pow, mul_one, ← pow_mul, ← pow_add] at h5 h19
  refine ⟨j, by unfold j; omega, by unfold j; omega, ?_⟩
  exact family (34 + 36 * j) _ _ (by omega) rfl rfl h5 h19
    ⟨Q, hQ, h₁, h₂.trans (Nat.le_add_right _ 3)⟩

/-- At least B exceptions occur below the indicated exponential cutoff, for every B. -/
theorem logarithmic_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = B ∧ ∀ n ∈ S,
      n ≤ 177148 * 3 ^ (34 + 36 * (3613802 * B)) + 3 ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  have hmono : StrictMono (fun j : ℕ => 177148 * 3 ^ (34 + 36 * j) + 3 : ℕ → ℕ) := by
    intro i j hij
    have h := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : 34 + 36 * i < 34 + 36 * j)
    dsimp
    omega
  induction B with
  | zero => exact ⟨∅, by simp⟩
  | succ B ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    obtain ⟨j, hj, hj', hrow⟩ := bounded_gaps (3613802 * B)
    let n := 177148 * 3 ^ (34 + 36 * j) + 3
    have hlt : 177148 * 3 ^ (34 + 36 * (3613802 * B)) + 3 < n := hmono hj
    have hle : n ≤ 177148 * 3 ^ (34 + 36 * (3613802 * (B + 1))) + 3 :=
      hmono.monotone (show j ≤ 3613802 * (B + 1) by omega)
    have hnot : n ∉ S := fun h => hlt.not_ge (hS n h).1
    refine ⟨insert n S, by rw [Finset.card_insert_of_notMem hnot, hcard], ?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hm
    · obtain ⟨hn, ho, hnp, _, _, _, hne⟩ := hrow
      exact ⟨hle, hn, ho, hnp, hne⟩
    · exact ⟨(hS _ hm).1.trans (hlt.le.trans hle), (hS _ hm).2⟩

end Arxiv.«2612.11603».OddExceptions
