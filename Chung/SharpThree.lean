module

public import Chung.Arithmetic

/-!
# Sharp ternary obstructions
Write x = 3^t, t = 34 + 36j. For N = (3^11+1)x + 3, the two interior clusters in Lucas's theorem
are obstructed by 5 and 19. A fixed ratio of prime powers supplies arbitrarily large j for which
the largest prime power below N is strictly above 3^(t+11). No conjecture on primes is used.
-/

@[expose] public section
namespace Arxiv.«2612.11603».OddExceptions

/-! ## Two modular obstructions -/

private theorem lucas_step {n j : ℕ} (h : ¬ 3 ∣ n.choose j) :
    j % 3 ≤ n % 3 ∧ ¬ 3 ∣ (n / 3).choose (j / 3) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := n) (k := j)
  have h' := mt (hm.dvd_iff (dvd_refl 3)).mpr h
  constructor
  · by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at h'
    exact h' (dvd_zero _)
  · exact fun hv => h' (dvd_mul_of_dvd_right hv _)

/-- If the upper row ends with r ternary zeros, so must any surviving lower index. -/
private theorem lucas_zeros (r u v : ℕ) (h : ¬ 3 ∣ (3 ^ r * u).choose v) :
    ∃ w, v = 3 ^ r * w ∧ ¬ 3 ∣ u.choose w := by
  induction r generalizing v with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact ⟨v, by simp, h⟩
  | succ r ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨h₀, h₁⟩ := lucas_step h
    rw [Nat.mul_mod_right] at h₀
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] at h₁
    obtain ⟨w, hw, hw'⟩ := ih _ h₁
    refine ⟨w, ?_, hw'⟩
    rw [pow_succ', mul_assoc, ← hw]
    omega

/-- Lucas leaves four clusters of three indices. Here 177147 = 3^11. -/
private theorem clusters (t x j : ℕ) (ht : 0 < t) (hx : x = 3 ^ t)
    (h : ¬ 3 ∣ Nat.choose (177148 * x + 2) j) :
    ∃ d : ℕ, (d = 0 ∨ d = 1 ∨ d = 177147 ∨ d = 177148) ∧
      x * d ≤ j ∧ j ≤ x * d + 2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ] at hx
  have h₀ := (lucas_step h).2
  rw [show (177148 * x + 2) / 3 = 3 ^ s * 177148 by omega] at h₀
  obtain ⟨d, hd, hd'⟩ := lucas_zeros s 177148 (j / 3) h₀
  obtain ⟨hd₀, hd₁⟩ := lucas_step hd'
  obtain ⟨u, hu, hu'⟩ := lucas_zeros 10 1 (d / 3) hd₁
  have hu₁ : u ≤ 1 := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hu'
    exact hu' (dvd_zero _)
  refine ⟨d, ?_, ?_⟩
  · norm_num at hd₀ hu
    omega
  · rw [hx, mul_right_comm]
    omega

/-- The two interior clusters meet multiples of 5, 19, 3 in opposite orders. -/
private theorem blocked {t x j : ℕ} (ht : 0 < t) (hx : x = 3 ^ t)
    (h3 : 3 ∣ x) (h5 : x % 5 = 4) (h19 : x % 19 = 17)
    (lo : 2 < j + 1) (hi : j + 1 < 177148 * x + 3 - 2)
    (hc : Nat.Coprime (177148 * x + 3) (j + 1)) :
    3 ∣ Nat.choose (177148 * x + 2) j := by
  by_contra h
  obtain ⟨d, hd, hl, hr⟩ := clusters t x j ht hx h
  have c3 : ¬ 3 ∣ j + 1 := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
    (by omega) h' hc
  have c5 : ¬ 5 ∣ j + 1 := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5)
    (by omega) h' hc
  have c19 : ¬ 19 ∣ j + 1 := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 19)
    (by omega) h' hc
  rcases hd with rfl | rfl | rfl | rfl <;> omega

/-! ## The band, its distinguished prime and a nonempty witness -/

private theorem not_prime_power {x : ℕ} (h3 : 3 ∣ x) (h5 : x % 5 = 4) :
    ¬ IsPrimePow (177148 * x + 3) := by
  intro h
  have hu := isPrimePow_iff_unique_prime_dvd.mp h
  have e : (3 : ℕ) = 5 := hu.unique ⟨Nat.prime_three, by omega⟩ ⟨by decide, by omega⟩
  omega

private theorem prev_not_prime_power {x : ℕ} (hx : 0 < x) : ¬ IsPrimePow (177148 * x + 2) := by
  intro h
  obtain ⟨p, a, hp, _, he⟩ := (isPrimePow_nat_iff _).mp h
  have hd : 2 ∣ p ^ a := by omega
  obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow hd)
  have ha : 2 ≤ a := by
    by_contra! hlt
    have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have : 2 ^ 2 ∣ 2 ^ a := pow_dvd_pow 2 ha
  rw [he] at this
  omega

/-- The near prime power excludes the base 3, without needing to identify the actual maximum. -/
private theorem band {t x n : ℕ} (hx : x = 3 ^ t) (hn : n = 177148 * x + 3)
    (hnp : ¬ IsPrimePow n) (near : ∃ Q : ℕ, IsPrimePow Q ∧ 177147 * x < Q ∧ Q ≤ n) :
    2 ≤ soule n ∧ soule n ≤ x + 2 ∧ ¬ 3 ∣ distinguishedPrime n := by
  have xpos : 0 < x := hx ▸ (by positivity : 0 < 3 ^ t)
  obtain ⟨Q, hQ, hlt, hle⟩ := near
  have hbd : BddAbove {m | m ≤ n ∧ IsPrimePow m} := ⟨n, fun _ hm => hm.1⟩
  have hmem : Q ∈ {m | m ≤ n ∧ IsPrimePow m} := ⟨hle, hQ⟩
  have hlow : 177147 * x < largestPrimePower n := hlt.trans_le (le_csSup hbd hmem)
  have hmax : largestPrimePower n ≤ n ∧ IsPrimePow (largestPrimePower n) :=
    Nat.sSup_mem ⟨Q, hmem⟩ hbd
  have hhigh : largestPrimePower n ≤ n - 2 := by
    have h₁ : largestPrimePower n ≠ n := fun e => hnp (e ▸ hmax.2)
    have h₂ : largestPrimePower n ≠ 177148 * x + 2 := fun e => prev_not_prime_power xpos (e ▸ hmax.2)
    omega
  rw [soule, distinguishedPrime]
  refine ⟨by omega, by omega, ?_⟩
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.minFac_prime hmax.2.ne_one)).mp hd
  have hp := hmax.2.minFac_pow_factorization_eq
  generalize (largestPrimePower n).factorization (largestPrimePower n).minFac = a at hp
  rw [← he] at hp
  rcases le_or_gt a (11 + t) with ha | ha
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) ha
    rw [pow_add, ← hx] at h
    norm_num at h
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show 11 + t + 1 ≤ a from ha)
    rw [pow_succ, pow_add, ← hx] at h
    norm_num at h
    omega

/-- The elementary identity k C(n,k) = n C(n-1,k-1) transfers the obstruction to the gcd. -/
private theorem extra_factor {t x n : ℕ} (ht : 0 < t) (hx : x = 3 ^ t)
    (hn : n = 177148 * x + 3) (h3 : 3 ∣ x) (h5 : x % 5 = 4) (h19 : x % 19 = 17)
    (hb : 2 ≤ soule n) : n * 3 ∣ gcdCoprimeBand n := by
  have hstop := fun j => blocked (j := j) ht hx h3 h5 h19
  clear h5 h19 ht hx
  rw [gcdCoprimeBand]
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hmem, hc⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hmem
  cases k with
  | zero => omega
  | succ j =>
    have hcop : Nat.Coprime 3 (j + 1) := Nat.Coprime.of_dvd_left (by omega : 3 ∣ n) hc
    apply (hc.mul_left hcop).dvd_of_dvd_mul_right
    rw [hn] at hc
    rw [show n = 177148 * x + 2 + 1 by omega, ← Nat.add_one_mul_choose_eq]
    exact Nat.mul_dvd_mul_left _ (hstop j (by omega) (by omega) hc)

/-- When the lower index is 1 modulo d, a carry forces d to divide n. -/
private theorem carry_one {n k d : ℕ} (hkn : k ≤ n) (hd : 1 < d) (hk : k % d = 1)
    (hc : d ≤ k % d + (n - k) % d) : d ∣ n := by
  have hlt := Nat.mod_lt (n - k) (by omega : 0 < d)
  have he : k % d + (n - k) % d = d := by omega
  apply Nat.dvd_of_mod_eq_zero
  calc
    n % d = (k + (n - k)) % d := by rw [Nat.add_sub_of_le hkn]
    _ = 0 := by rw [Nat.add_mod, he, Nat.mod_self]

/-- At k = 3^(t+10) + 1, only the first and last ternary carries are possible. -/
private theorem two_carries {t x n : ℕ} (ht : 2 ≤ t) (hx : x = 3 ^ t)
    (hn : n = 177148 * x + 3) : ¬ 27 ∣ n.choose (59049 * x + 1) := by
  have xpos : 0 < x := by rw [hx]; positivity
  have hkn : 59049 * x + 1 ≤ n := by omega
  have hlog : Nat.log 3 n < 12 + t := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_add, ← hx]
    norm_num
    omega
  have h9 : ¬ 9 ∣ n := by
    have hd : 3 ^ 2 ∣ x := hx ▸ pow_dvd_pow 3 ht
    omega
  intro hd
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.choose_pos hkn).ne').mp
    (show 3 ^ 3 ∣ n.choose (59049 * x + 1) from hd)
  rw [Nat.factorization_choose Nat.prime_three hkn hlog] at h
  suffices hle : (Finset.Ico 1 (12 + t) |>.filter fun i => 3 ^ i ≤
      (59049 * x + 1) % 3 ^ i + (n - (59049 * x + 1)) % 3 ^ i).card ≤ 2 by omega
  apply le_trans (b := ({1, 11 + t} : Finset ℕ).card) (Finset.card_le_card ?_)
  · exact Finset.card_insert_le _ _ |>.trans (by simp)
  intro i hi
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! hnmem
  have hd₁ : 1 < 3 ^ i := one_lt_pow₀ (by decide) (by omega)
  have hd₂ : 3 ^ i ∣ 59049 * x := by
    rw [hx, show 59049 = 3 ^ 10 by decide, ← pow_add]
    exact pow_dvd_pow 3 (by omega)
  have hk : (59049 * x + 1) % 3 ^ i = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd₂, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd₁]
  exact h9 (dvd_trans (pow_dvd_pow 3 (by omega : 2 ≤ i)) (carry_one hkn hd₁ hk hc))

/-- k = 3^10 x + 1 is coprime to n since n = 3k + x. In particular the band is nonempty. -/
theorem sharp {t n x : ℕ} (ht : 2 ≤ t) (hx : x = 3 ^ t) (hn : n = 177148 * x + 3)
    (hb : soule n ≤ x + 2) : ¬ 27 ∣ gcdCoprimeBand n := by
  have xpos : 0 < x := by rw [hx]; positivity
  intro h
  apply two_carries ht hx hn
  rw [gcdCoprimeBand] at h
  refine h.trans (Finset.gcd_dvd (b := 59049 * x + 1) (Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩))
  rw [show n = x + 3 * (59049 * x + 1) by omega, Nat.coprime_add_mul_right_left,
    Nat.coprime_mul_right_add_right]
  exact Nat.coprime_one_right _

/-- A whole arithmetic progression of exponents, subject only to an explicit prime-power interval. -/
theorem family (t x n : ℕ) (ht : 2 ≤ t) (hx : x = 3 ^ t) (hn : n = 177148 * x + 3)
    (h5 : x % 5 = 4) (h19 : x % 19 = 17)
    (near : ∃ Q : ℕ, IsPrimePow Q ∧ 177147 * x < Q ∧ Q ≤ n) :
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  have ht' : 0 < t := by omega
  have h3 : 3 ∣ x := by rw [hx]; exact dvd_pow_self _ ht'.ne'
  have hnp : ¬ IsPrimePow n := by rw [hn]; exact not_prime_power h3 h5
  obtain ⟨hb, hb', hp⟩ := band hx hn hnp near
  have hdiv := extra_factor ht' hx hn h3 h5 h19 hb
  have hu := sharp ht hx hn hb'
  clear h3 h5 h19
  refine ⟨by omega, Nat.odd_iff.mpr (by omega), hnp, ?_, hdiv, hu, ?_⟩
  · exact fun e => hu (e.symm ▸ dvd_zero _)
  intro heq
  rw [heq] at hdiv
  exact hp (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) hdiv)

/-- A separate small certificate makes the very first member (t = 34) explicit. -/
private theorem cube_prime : Nat.Prime 14348909 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 14348909 - 1 = 2 * 2 * 7 * 31 * 61 * 271 by decide] at hd
  have h7 : Nat.Prime 7 := by decide
  have h31 : Nat.Prime 31 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h271 : Nat.Prime 271 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq h7, Nat.prime_dvd_prime_iff_eq hq h31,
    Nat.prime_dvd_prime_iff_eq hq h61, Nat.prime_dvd_prime_iff_eq hq h271] at hd
  rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> reduce_mod_char <;> decide

/-- An explicit exception beyond the previously public singletons. -/
theorem concrete :
    let n := 2954329383732533365215
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  intro n
  apply family 34 (3 ^ 34) n (by decide) rfl (by rfl) (by decide) (by decide)
  exact ⟨14348909 ^ 3, cube_prime.isPrimePow.pow (by decide : 3 ≠ 0), by decide, by unfold n; decide⟩

/-! ## A fixed ratio of prime powers -/

/-- A small Pratt certificate for the only prime used to produce the infinite family. -/
theorem bridge_prime : Nat.Prime 387420629 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 387420629 - 1 = 2 * 2 * 7 * 29 * 167 * 2857 by decide] at hd
  have h7 : Nat.Prime 7 := by decide
  have h29 : Nat.Prime 29 := by decide
  have h167 : Nat.Prime 167 := by norm_num
  have h2857 : Nat.Prime 2857 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq h7, Nat.prime_dvd_prime_iff_eq hq h29,
    Nat.prime_dvd_prime_iff_eq hq h167, Nat.prime_dvd_prime_iff_eq hq h2857] at hd
  rcases hd with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> reduce_mod_char <;> decide

/-- Multiplying the scale by a power of 3^36 preserves the two modular obstructions.
The ratio (387420629^2)/(3^36) steps across the desired threshold with small overshoot. -/
theorem bridge (x : ℕ) (hx : 0 < x) : ∃ k : ℕ, 0 < k ∧
    177147 * (x * (3 ^ 36) ^ k) < (387420629 ^ 2) ^ k ∧
    (387420629 ^ 2) ^ k ≤ 177148 * (x * (3 ^ 36) ^ k) := by
  let R := (387420629 : ℚ) ^ 2 / 3 ^ 36
  have hR : 1 < R := by norm_num [R]
  have hU : 177147 * R ≤ 177148 := by norm_num [R]
  have hX : (1 : ℚ) ≤ 177147 * x := by exact_mod_cast (by omega : 1 ≤ 177147 * x)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hX hR
  have hub : R ^ (m + 1) ≤ 177148 * x := by
    calc
      R ^ (m + 1) = R ^ m * R := pow_succ _ _
      _ ≤ 177147 * x * R := mul_le_mul_of_nonneg_right hm (by linarith)
      _ = 177147 * R * x := by ring
      _ ≤ 177148 * x := mul_le_mul_of_nonneg_right hU (by positivity)
  unfold R at hm' hub
  rw [div_pow, lt_div_iff₀ (by positivity), mul_assoc] at hm'
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc] at hub
  refine ⟨m + 1, by omega, ?_, ?_⟩
  · exact_mod_cast hm'
  · exact_mod_cast hub

private theorem residues (j : ℕ) : 3 ^ (34 + 36 * j) % 5 = 4 ∧ 3 ^ (34 + 36 * j) % 19 = 17 := by
  rw [pow_add, pow_mul]
  have h5 := ((show 3 ^ 36 ≡ 1 [MOD 5] by decide).pow j).mul_left (3 ^ 34)
  have h19 := ((show 3 ^ 36 ≡ 1 [MOD 19] by decide).pow j).mul_left (3 ^ 34)
  rw [one_pow, mul_one] at h5 h19
  exact ⟨h5, h19⟩

/-- Every lower bound is beaten by an exception with a nonempty band and an extra factor 3. -/
theorem unbounded (M : ℕ) : ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    gcdCoprimeBand n ≠ 0 ∧ n * 3 ∣ gcdCoprimeBand n ∧ ¬ 27 ∣ gcdCoprimeBand n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  obtain ⟨k, hk, hl, hu⟩ := bridge (3 ^ (34 + 36 * M)) (by positivity)
  let t := 34 + 36 * (M + k)
  let x := 3 ^ t
  have hx : x = 3 ^ (34 + 36 * M) * (3 ^ 36) ^ k := by
    unfold x t
    rw [mul_add, ← add_assoc, pow_add _ (34 + 36 * M), pow_mul _ 36 k]
  rw [← hx] at hl hu
  obtain ⟨h5, h19⟩ := residues (M + k)
  refine ⟨177148 * x + 3, ?_, family t x _ (by unfold t; omega) rfl rfl h5 h19 ?_⟩
  · have htx : t < x := Nat.lt_pow_self (by decide : 1 < 3)
    unfold t at htx
    omega
  · exact ⟨(387420629 ^ 2) ^ k, (bridge_prime.isPrimePow.pow (by decide : 2 ≠ 0)).pow hk.ne',
      hl, by omega⟩

end Arxiv.«2612.11603».OddExceptions
