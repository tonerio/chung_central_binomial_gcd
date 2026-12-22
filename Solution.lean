module

public import Chung

@[expose] public section

open Arxiv.«2612.11603»
namespace Chung

/-- Three free parameters. The middle index witnesses nonemptiness.
The actual gcd has an extra factor of three, and the predicted value misses nine. -/
theorem gcdCoprimeBand_odd_family (a b c : ℕ) :
    let n := 2 * 3 ^ (212427 + 5887440 * (a + b + c)) +
      3 ^ (66 + 5887440 * (a + b)) + 3 ^ (42 + 5887440 * a) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    (soule n < n / 2 ∧ n / 2 < n - soule n ∧ n.Coprime (n / 2)) ∧
    3 * n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact family a b c

/-- Infinitely many odd counterexamples to Chung's Conjecture 5.2. -/
theorem gcdCoprimeBand_odd_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  apply Set.infinite_of_forall_exists_gt
  intro r
  obtain ⟨n,h,hn,ho,hp,hf⟩ := beyond r
  exact ⟨n, ⟨hn,ho,hp,hf⟩, h⟩

/-- The negation of the universal assertion in Conjecture 5.2. -/
theorem not_gcdCoprimeBand_odd :
    ¬ ∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n := by
  intro h
  obtain ⟨n,_,hn,ho,hp,hf⟩ := beyond 0
  exact hf (h n hn ho hp)

/-- A cubic lower bound in the number of ternary digits. -/
theorem cubic_logarithmic_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = (B+3).choose 3 ∧ ∀ n ∈ S,
      n < 3 ^ (212428 + 5887440*B) ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
        3 * n ∣ gcdCoprimeBand n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact simplex_count B

/-- An independently covered progression: two factors of three, but not three. -/
theorem sharp_bounded_gaps (M : ℕ) :
    ∃ j : ℕ, M < j ∧ j ≤ M + 3613802 ∧
    let n := 177148 * 3 ^ (34 + 36 * j) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact OddExceptions.bounded_gaps M

theorem logarithmic_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = B ∧ ∀ n ∈ S,
      n ≤ 177148 * 3 ^ (34 + 36 * (3613802 * B)) + 3 ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact OddExceptions.logarithmic_count B

/-- Dyadic witnesses in packets of L+1 at every positive sampling cadence.
The stride and waiting bound are independent of the starting phase B. -/
theorem every_cadence (q L : ℕ) (hq : 0 < q) :
    ∃ d C : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ k ≤ C, ∀ i : ℕ, i ≤ L →
      let j := B + q * (k + i*d)
      let s := 6 + 84*j
      let n := 3^(s+15) + 3^s + 3
      (∃ r : ℕ, 3^(s+15) < 2^r ∧ 2^r < n) ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
        gcdCoprimeBand n ≠ 0 ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact Packets.every_cadence q L hq

/-- The base-five family defeats both the original and the tripled formula. -/
theorem gcdCoprimeBand_five_infinite :
    Set.Infinite {n : ℕ | (∃ j : ℕ, n = (5^30 + 1) * 5^(49 + 1386*j) + 5) ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      5 * n ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n)} := by
  simpa only [Nat.mul_comm 5] using Five.infinitely_many

/-- The initial quinary row is itself an exception. -/
theorem five_seed :
    let n := 5^79 + 5^49 + 5
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 5 ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n) := by
  exact Five.concrete

/-- The exact 22-digit input, the top prime, the gap, and the full 44-digit gcd. -/
theorem gcdCoprimeBand_exact :
    let n := 3^45 + 3^34 + 3
    n = 2954329383732533365215 ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      largestPrimePower n = 2954329383732533365103 ∧
      distinguishedPrime n = 2954329383732533365103 ∧ soule n = 112 ∧
      gcdCoprimeBand n = 3 * (n * distinguishedPrime n) ∧
      gcdCoprimeBand n = 26184186322756351136912428394595506505276435 := by
  obtain ⟨hn,ho,hp,_⟩ := OddExceptions.concrete
  exact ⟨rfl, hn, ho, hp, Exact.largest, Exact.base, Exact.threshold, Exact.triple, Exact.value⟩

/-- The even question on p. 11: the midpoint neighbor is an admissible index. -/
theorem gcdCoprimeBand_even_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ r : ℕ, n ≠ 2^r + 2) ∧
      (soule n < n/2-1 ∧ n/2-1 < n-soule n ∧ n.Coprime (n/2-1)) ∧
      3*n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  exact EvenRows.infinitely_many

/-- A whole class of positive instances. -/
theorem binary_equality (a n : ℕ) (ha : 0 < a) (hn : n = 2^(a+1) + 1) (hp : ¬ IsPrimePow n) :
    gcdCoprimeBand n = n * distinguishedPrime n := by
  exact Ordinary.formula ha hn hp

theorem gcdCoprimeBand_equality_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n = n * distinguishedPrime n} := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n,h,hn,ho,hp,he⟩ := Ordinary.unbounded M
  exact ⟨n, ⟨hn,ho,hp,he⟩, h⟩

/-- Not even an eventual constant multiple works. -/
theorem no_eventual_multiplier (c M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ c * (n * distinguishedPrime n) := by
  exact Ordinary.no_eventual_multiplier c M

/-- The obstruction persists for arbitrary real multipliers. -/
theorem no_real_multiplier (c : ℝ) (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      (gcdCoprimeBand n : ℝ) ≠ c * ↑(n * distinguishedPrime n) := by
  by_cases h : c = 1
  · obtain ⟨n,⟨_,hn,ho,hp,_,_,_,hne,_⟩,hlt⟩ := gcdCoprimeBand_five_infinite.exists_gt M
    refine ⟨n,hlt,hn,ho,hp,?_⟩
    rw [h,one_mul]
    exact_mod_cast hne
  obtain ⟨n,hM,hn,ho,hp,he⟩ := Ordinary.unbounded M
  refine ⟨n,hM,hn,ho,hp,?_⟩
  have pos : 0 < n * distinguishedPrime n := Nat.mul_pos (by omega) (Nat.minFac_pos _)
  have nz : (↑(n * distinguishedPrime n) : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  intro hc
  apply h
  exact mul_right_cancel₀ nz (by rw [← hc, he, one_mul])

end Chung
