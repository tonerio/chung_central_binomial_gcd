/-
Copyright 2026 tonerio.
The four definitions in namespace `Arxiv.«2612.11603»` and their documentation are copied
from Formal Conjectures, revision e688457d92e4b8e29c5b1d9929df72c01d00191a,
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

/-!
Definitions from Formal Conjectures, CentralBinomialGcd.lean,
revision e688457d92e4b8e29c5b1d9929df72c01d00191a.
-/

@[expose] public section

namespace Arxiv.«2612.11603»

/-- The largest prime power not exceeding `n`. -/
noncomputable def largestPrimePower (n : ℕ) : ℕ :=
  sSup {m | m ≤ n ∧ IsPrimePow m}

/-- The prime $p$ with $p^e$ the largest prime power not exceeding `n`. -/
noncomputable def distinguishedPrime (n : ℕ) : ℕ :=
  (largestPrimePower n).minFac

/-- Soulé's threshold $b(n) = n - p^e$, where $p^e$ is the largest prime power not exceeding
`n`. -/
noncomputable def soule (n : ℕ) : ℕ :=
  n - largestPrimePower n

/-- The gcd of the binomial coefficients $C(n, k)$ with $b(n) < k < n - b(n)$ and
$\gcd(n, k) = 1$. -/
noncomputable def gcdCoprimeBand (n : ℕ) : ℕ :=
  ((Finset.Ioo (soule n) (n - soule n)).filter (Nat.Coprime n)).gcd (n.choose ·)

end Arxiv.«2612.11603»

open Arxiv.«2612.11603»
namespace Chung

set_option warn.sorry false

/-- Three free parameters. The middle index witnesses nonemptiness.
The actual gcd has an extra factor of three, and the predicted value misses nine. -/
theorem gcdCoprimeBand_odd_family (a b c : ℕ) :
    let n := 2 * 3 ^ (212427 + 5887440 * (a + b + c)) +
      3 ^ (66 + 5887440 * (a + b)) + 3 ^ (42 + 5887440 * a) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    (soule n < n / 2 ∧ n / 2 < n - soule n ∧ n.Coprime (n / 2)) ∧
    3 * n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  sorry

/-- Infinitely many odd counterexamples to Chung's Conjecture 5.2. -/
theorem gcdCoprimeBand_odd_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  sorry

/-- The negation of the universal assertion in Conjecture 5.2. -/
theorem not_gcdCoprimeBand_odd :
    ¬ ∀ n : ℕ, 2 < n → Odd n → ¬ IsPrimePow n →
      gcdCoprimeBand n = n * distinguishedPrime n := by
  sorry

/-- A cubic lower bound in the number of ternary digits. -/
theorem cubic_logarithmic_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = (B+3).choose 3 ∧ ∀ n ∈ S,
      n < 3 ^ (212428 + 5887440*B) ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
        3 * n ∣ gcdCoprimeBand n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  sorry

/-- An independently covered progression: two factors of three, but not three. -/
theorem sharp_bounded_gaps (M : ℕ) :
    ∃ j : ℕ, M < j ∧ j ≤ M + 3613802 ∧
    let n := 177148 * 3 ^ (34 + 36 * j) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  sorry

theorem logarithmic_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = B ∧ ∀ n ∈ S,
      n ≤ 177148 * 3 ^ (34 + 36 * (3613802 * B)) + 3 ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  sorry

/-- Dyadic witnesses in packets of L+1 at every positive sampling cadence.
The stride and waiting bound are independent of the starting phase B. -/
theorem every_cadence (q L : ℕ) (hq : 0 < q) :
    ∃ d C : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ k ≤ C, ∀ i : ℕ, i ≤ L →
      let j := B + q * (k + i*d)
      let s := 6 + 84*j
      let n := 3^(s+15) + 3^s + 3
      (∃ r : ℕ, 3^(s+15) < 2^r ∧ 2^r < n) ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
        gcdCoprimeBand n ≠ 0 ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  sorry

/-- The base-five family defeats both the original and the tripled formula. -/
theorem gcdCoprimeBand_five_infinite :
    Set.Infinite {n : ℕ | (∃ j : ℕ, n = (5^30 + 1) * 5^(49 + 1386*j) + 5) ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      5 * n ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n)} := by
  sorry

/-- The initial quinary row is itself an exception. -/
theorem five_seed :
    let n := 5^79 + 5^49 + 5
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 5 ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n) := by
  sorry

/-- The exact 22-digit input, the top prime, the gap, and the full 44-digit gcd. -/
theorem gcdCoprimeBand_exact :
    let n := 3^45 + 3^34 + 3
    n = 2954329383732533365215 ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      largestPrimePower n = 2954329383732533365103 ∧
      distinguishedPrime n = 2954329383732533365103 ∧ soule n = 112 ∧
      gcdCoprimeBand n = 3 * (n * distinguishedPrime n) ∧
      gcdCoprimeBand n = 26184186322756351136912428394595506505276435 := by
  sorry

/-- The even question on p. 11: the midpoint neighbor is an admissible index. -/
theorem gcdCoprimeBand_even_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ r : ℕ, n ≠ 2^r + 2) ∧
      (soule n < n/2-1 ∧ n/2-1 < n-soule n ∧ n.Coprime (n/2-1)) ∧
      3*n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  sorry

/-- A whole class of positive instances. -/
theorem binary_equality (a n : ℕ) (ha : 0 < a) (hn : n = 2^(a+1) + 1) (hp : ¬ IsPrimePow n) :
    gcdCoprimeBand n = n * distinguishedPrime n := by
  sorry

theorem gcdCoprimeBand_equality_infinite :
    Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n = n * distinguishedPrime n} := by
  sorry

/-- Not even an eventual constant multiple works. -/
theorem no_eventual_multiplier (c M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ c * (n * distinguishedPrime n) := by
  sorry

/-- The obstruction persists for arbitrary real multipliers. -/
theorem no_real_multiplier (c : ℝ) (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      (gcdCoprimeBand n : ℝ) ≠ c * ↑(n * distinguishedPrime n) := by
  sorry

end Chung
