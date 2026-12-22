module

public import Chung.Arithmetic

/-!
# A different infinite family of odd exceptions, now at the prime 5

N = 5^(79 + 1386j) + 5^(49 + 1386j) + 5. This time an extra factor 5 is forced.
Consequently even the proposed replacement G(N) = 3 N p fails infinitely often. There is no
appeal to the earlier mod-3 exception theorem, only to the same upstream definitions.
-/

@[expose] public section
namespace Arxiv.«2612.11603».Five

-- A = 5^30, B = 5^29 and M = 8 · 25 · 3 · 19 · 23 · 43.
local notation "A₅" => (931322574615478515625 : ℕ)
local notation "B₅" => (186264514923095703125 : ℕ)
local notation "M₅" => (11274600 : ℕ)

private theorem step {n j : ℕ} (h : ¬ 5 ∣ n.choose j) :
    j % 5 ≤ n % 5 ∧ ¬ 5 ∣ (n / 5).choose (j / 5) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 5) (n := n) (k := j)
  have h' := mt (hm.dvd_iff (dvd_refl 5)).mpr h
  constructor
  · by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at h'
    exact h' (dvd_zero _)
  · exact fun hv => h' (dvd_mul_of_dvd_right hv _)

private theorem zeros (r u v : ℕ) (h : ¬ 5 ∣ (5 ^ r * u).choose v) :
    ∃ w, v = 5 ^ r * w ∧ ¬ 5 ∣ u.choose w := by
  induction r generalizing v with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact ⟨v, by simp, h⟩
  | succ r ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨h₀, h₁⟩ := step h
    rw [Nat.mul_mod_right] at h₀
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 5)] at h₁
    obtain ⟨w, hw, hw'⟩ := ih _ h₁
    refine ⟨w, ?_, hw'⟩
    rw [pow_succ', mul_assoc, ← hw]
    omega

/-- Four clusters, each now of size five. -/
private theorem support {t x j : ℕ} (ht : 0 < t) (hx : x = 5 ^ t)
    (h : ¬ 5 ∣ Nat.choose ((A₅ + 1) * x + 4) j) :
    ∃ d : ℕ, (d = 0 ∨ d = 1 ∨ d = A₅ ∨ d = A₅ + 1) ∧
      d * x ≤ j ∧ j ≤ d * x + 4 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [pow_succ] at hx
  have h₀ := (step h).2
  rw [show ((A₅ + 1) * x + 4) / 5 = 5 ^ s * (A₅ + 1) by omega] at h₀
  obtain ⟨d, hd, hd'⟩ := zeros s (A₅ + 1) (j / 5) h₀
  obtain ⟨hd₀, hd₁⟩ := step hd'
  obtain ⟨u, hu, hu'⟩ := zeros 29 1 (d / 5) hd₁
  have hu₁ : u ≤ 1 := by
    by_contra! hlt
    rw [Nat.choose_eq_zero_of_lt hlt] at hu'
    exact hu' (dvd_zero _)
  refine ⟨d, ?_, ?_⟩
  · norm_num at hd₀ hu
    omega
  · rw [mul_comm d, hx, mul_right_comm]
    omega

private theorem residues (j : ℕ) : 5 ^ (49 + 1386 * j) ≡ 5702525 [MOD M₅] := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Nat.mul_succ, ← add_assoc, pow_add _ (49 + 1386 * j)]
    exact (ih.mul_right (5 ^ 1386)).trans (by decide +kernel)

private theorem nres {x n : ℕ} (hv : x ≡ 5702525 [MOD M₅]) (hn : n = (A₅ + 1) * x + 5) :
    n ≡ 3546255 [MOD M₅] := by
  rw [hn]
  exact ((hv.mul_left (A₅ + 1)).add_right 5).trans (by decide +kernel)

/-- At x+c the divisors are 3,19,23,3,5; at Ax+c they are 3,23,19,3,5. -/
private theorem interior {d x n j : ℕ} (hd : d = 1 ∨ d = A₅)
    (hv : x ≡ 5702525 [MOD M₅]) (hn : n ≡ 3546255 [MOD M₅])
    (hl : d * x ≤ j) (hr : j ≤ d * x + 4) : ¬ Nat.Coprime n (j+1) := by
  have cert : ∀ u : Fin 5, ∃ p ∈ Finset.Icc 2 23,
      p ∣ M₅ ∧ p ∣ 3546255 ∧ p ∣ d * 5702525 + (u.val + 1) := by
    rcases hd with rfl | rfl <;> decide +kernel
  let u : Fin 5 := ⟨j - d * x, by omega⟩
  obtain ⟨p, hp, hM, hpn, hpk⟩ := cert u
  have e : j + 1 = d * x + (u.val + 1) := by change j + 1 = d * x + (j - d * x + 1); omega
  rw [e]
  exact Nat.not_coprime_of_dvd_of_dvd (Finset.mem_Icc.mp hp).1 ((hn.dvd_iff hM).mpr hpn)
    ((((hv.mul_left d).add_right (u.val + 1)).dvd_iff hM).mpr hpk)

private theorem blocked {t x n j : ℕ} (ht : 0 < t) (hx : x = 5 ^ t)
    (hn : n = (A₅ + 1) * x + 5) (hv : x ≡ 5702525 [MOD M₅])
    (lo : 4 < j + 1) (hi : j + 1 < n - 4) (hc : Nat.Coprime n (j + 1)) :
    5 ∣ Nat.choose ((A₅ + 1) * x + 4) j := by
  by_contra h
  obtain ⟨d, hd, hl, hr⟩ := support ht hx h
  have hm := nres hv hn
  rcases hd with rfl | hd | hd | rfl
  · rw [show j + 1 = 5 by omega] at hc
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 5)
      ((hm.dvd_iff (by decide : 5 ∣ M₅)).mpr (by decide)) (dvd_refl _) hc
  · exact interior (.inl hd) hv hm hl hr hc
  · exact interior (.inr hd) hv hm hl hr hc
  · omega

/-! ## Four excluded integers at the very top -/

private theorem two_factors {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) : ¬ IsPrimePow n := by
  intro h
  exact hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp,hpn⟩ ⟨hq,hqn⟩)

private theorem residue_of_pow {p m a b : ℕ} (hp : p % m = a)
    (hab : a * a % m = b) (hba : b * a % m = a) (r : ℕ) (hr : 0 < r) :
    p ^ r % m = a ∨ p ^ r % m = b := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · exact Or.inl (by rw [h, zero_add, pow_one, hp])
    rw [pow_succ, Nat.mul_mod, hp]
    rcases ih (by omega) with e | e
    · exact Or.inr (by rw [e, hab])
    · exact Or.inl (by rw [e, hba])

private theorem top_four {n : ℕ} (hbig : 10 < n) (hm : n ≡ 3546255 [MOD M₅]) :
    ¬ IsPrimePow n ∧ ¬ IsPrimePow (n - 1) ∧ ¬ IsPrimePow (n - 2) ∧ ¬ IsPrimePow (n - 3) := by
  have h3 : 3 ∣ n := (hm.dvd_iff (by decide : 3 ∣ M₅)).mpr (by decide)
  have h5 : 5 ∣ n := (hm.dvd_iff (by decide : 5 ∣ M₅)).mpr (by decide)
  have h8 : n % 8 = 7 := hm.of_dvd (by decide : 8 ∣ M₅)
  have h43 : n % 43 = 2 := hm.of_dvd (by decide : 43 ∣ M₅)
  clear hm
  have hlast : ¬ IsPrimePow (n - 3) := by
    clear h43 h5
    exact two_factors Nat.prime_two Nat.prime_three (by decide) (by omega) (by omega)
  refine ⟨two_factors Nat.prime_three (by decide : Nat.Prime 5) (by decide) h3 h5,
    ?_, ?_, hlast⟩
  · clear h43 h3 h5
    intro h
    obtain ⟨p,a,hp,_,he⟩ := (isPrimePow_nat_iff _).mp h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow (by omega : 2 ∣ p ^ a))
    have ha : 2 ≤ a := by
      by_contra! hlt
      have : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have : 2 ^ 2 ∣ 2 ^ a := pow_dvd_pow 2 ha
    rw [he] at this
    omega
  · clear h3 h5
    intro h
    obtain ⟨p,a,hp,ha,he⟩ := (isPrimePow_nat_iff _).mp h
    have pp : Nat.Prime 43 := by norm_num
    have hd : 43 ∣ p ^ a := by
      rw [he]
      clear h8
      omega
    clear h43
    obtain rfl := (Nat.prime_dvd_prime_iff_eq pp hp).mp (pp.dvd_of_dvd_pow hd)
    clear hd
    have := residue_of_pow (by decide : 43 % 8 = 3) (by decide : 3 * 3 % 8 = 1) (by decide) a ha
    rw [he] at this
    omega

private theorem band {t x n : ℕ} (hx : x = 5 ^ t) (hn : n = (A₅ + 1) * x + 5)
    (hm : n ≡ 3546255 [MOD M₅]) (near : ∃ Q : ℕ, IsPrimePow Q ∧ A₅ * x < Q ∧ Q ≤ n) :
    ¬ IsPrimePow n ∧ 4 ≤ soule n ∧ soule n ≤ x + 4 ∧ ¬ 5 ∣ distinguishedPrime n := by
  have hxpos : 0 < x := by rw [hx]; positivity
  obtain ⟨h₀, h₁, h₂, h₃⟩ := top_four (by omega : 10 < n) hm
  obtain ⟨Q, hQ, hlt, hle⟩ := near
  have hbd : BddAbove {m | m ≤ n ∧ IsPrimePow m} := ⟨n, fun _ h => h.1⟩
  have hmem : Q ∈ {m | m ≤ n ∧ IsPrimePow m} := ⟨hle, hQ⟩
  have hlow : A₅ * x < largestPrimePower n := hlt.trans_le (le_csSup hbd hmem)
  have hmax : largestPrimePower n ≤ n ∧ IsPrimePow (largestPrimePower n) :=
    Nat.sSup_mem ⟨Q, hmem⟩ hbd
  have hhigh : largestPrimePower n ≤ n - 4 := by
    have h0 : largestPrimePower n ≠ n := fun e => h₀ (e ▸ hmax.2)
    have h1 : largestPrimePower n ≠ n - 1 := fun e => h₁ (e ▸ hmax.2)
    have h2 : largestPrimePower n ≠ n - 2 := fun e => h₂ (e ▸ hmax.2)
    have h3 : largestPrimePower n ≠ n - 3 := fun e => h₃ (e ▸ hmax.2)
    omega
  rw [soule, distinguishedPrime]
  refine ⟨h₀, by omega, by omega, ?_⟩
  intro hd
  have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5)
    (Nat.minFac_prime hmax.2.ne_one)).mp hd
  have hp := hmax.2.minFac_pow_factorization_eq
  generalize (largestPrimePower n).factorization (largestPrimePower n).minFac = a at hp
  rw [← he] at hp
  rcases le_or_gt a (30 + t) with ha | ha
  · have h := Nat.pow_le_pow_right (by decide : 0 < 5) ha
    rw [pow_add, ← hx] at h
    norm_num at h
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0 < 5) (show 30 + t + 1 ≤ a from ha)
    rw [pow_succ, pow_add, ← hx] at h
    norm_num at h
    omega

private theorem forced {t x n : ℕ} (ht : 0 < t) (hx : x = 5 ^ t)
    (hn : n = (A₅ + 1) * x + 5) (hv : x ≡ 5702525 [MOD M₅])
    (hb : 4 ≤ soule n) : n * 5 ∣ gcdCoprimeBand n := by
  have h5 := ((nres hv hn).dvd_iff (by decide : 5 ∣ M₅)).mpr (by decide)
  have hstop := fun j => blocked (j := j) ht hx hn hv
  clear hv ht hx
  rw [gcdCoprimeBand]
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hmem, hc⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp hmem
  cases k with
  | zero => exact (Nat.not_lt_zero _ lo).elim
  | succ j =>
    have hcop : Nat.Coprime 5 (j + 1) := Nat.Coprime.of_dvd_left h5 hc
    apply (hc.mul_left hcop).dvd_of_dvd_mul_right
    have h := hstop j (hb.trans_lt lo) (hi.trans_le (Nat.sub_le_sub_left hb n)) hc
    rw [show n = (A₅ + 1) * x + 4 + 1 from hn, ← Nat.add_one_mul_choose_eq]
    exact Nat.mul_dvd_mul_left _ h

private theorem no_middle_carry {n k i : ℕ} (hkn : k ≤ n) (hn : ¬ 25 ∣ n)
    (hi : 2 ≤ i) (hk : k % 5 ^ i = 1) : ¬ 5 ^ i ≤ k % 5 ^ i + (n-k) % 5 ^ i := by
  intro h
  have hlt := Nat.mod_lt (n-k) (by positivity : 0 < 5 ^ i)
  have e : k % 5 ^ i + (n-k) % 5 ^ i = 5 ^ i := by omega
  apply hn
  apply dvd_trans (pow_dvd_pow 5 hi)
  apply Nat.dvd_of_mod_eq_zero
  calc
    n % 5 ^ i = (k + (n-k)) % 5 ^ i := by rw [Nat.add_sub_of_le hkn]
    _ = 0 := by rw [Nat.add_mod, e, Nat.mod_self]

/-- The band is nonempty and the exponent is sharp: n = 5k + x at k = 5^(t+29) + 1. -/
theorem sharp {t x n : ℕ} (hx : x = 5 ^ t) (hn : n = (A₅ + 1) * x + 5)
    (hm : n ≡ 3546255 [MOD M₅]) (hb : soule n ≤ x + 4) : ¬ 125 ∣ gcdCoprimeBand n := by
  have h25 : ¬25 ∣ n := mt (hm.dvd_iff (by decide : 25 ∣ M₅)).mp (by decide)
  clear hm
  have hxpos : 0 < x := by rw [hx]; positivity
  have hk : B₅ * x + 1 ≤ n := by omega
  have hcop : Nat.Coprime n (B₅ * x + 1) := by
    rw [show n = x + 5 * (B₅ * x + 1) by omega, Nat.coprime_add_mul_right_left,
      Nat.coprime_mul_right_add_right]
    exact Nat.coprime_one_right _
  have hdiv : gcdCoprimeBand n ∣ n.choose (B₅ * x + 1) := by
    rw [gcdCoprimeBand]
    apply Finset.gcd_dvd (b := B₅ * x + 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hcop⟩
  have hlog : Nat.log 5 n < 31 + t := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_add, ← hx]
    norm_num
    omega
  intro hbad
  have hp : Nat.Prime 5 := by decide
  have h := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mp
    (show 5 ^ 3 ∣ n.choose (B₅ * x + 1) from hbad.trans hdiv)
  rw [Nat.factorization_choose hp hk hlog] at h
  apply Nat.not_lt_of_ge (show 2 ≤ 2 from le_rfl)
  apply lt_of_lt_of_le (show 2 < 3 by decide)
  apply h.trans
  apply le_trans (b := ({1, 30 + t} : Finset ℕ).card) (Finset.card_le_card ?_)
  · exact Finset.card_insert_le _ _ |>.trans (by simp)
  intro i hi
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra! hv
  have hd : 5 ^ i ∣ B₅ * x := by
    rw [hx, show B₅ = 5 ^ 29 by decide, ← pow_add]
    exact pow_dvd_pow 5 (by omega)
  have hlt : 1 < 5 ^ i := one_lt_pow₀ (by decide) (by omega)
  apply no_middle_carry hk h25 (by omega : 2 ≤ i) _ hc
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private theorem family {t x n : ℕ} (ht : 0 < t) (hx : x = 5 ^ t)
    (hn : n = (A₅ + 1) * x + 5) (hv : x ≡ 5702525 [MOD M₅])
    (near : ∃ Q : ℕ, IsPrimePow Q ∧ A₅ * x < Q ∧ Q ≤ n) :
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 5 ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n) := by
  have hm := nres hv hn
  obtain ⟨hnp, hb, hb', hp⟩ := band hx hn hm near
  have hd := forced ht hx hn hv hb
  have hu := sharp hx hn hm hb'
  have ho := Nat.odd_iff.mpr (show n % 2 = 1 from hm.of_dvd (by decide : 2 ∣ M₅))
  clear hm hv
  refine ⟨by omega, ho, hnp, fun e => hu (e.symm ▸ dvd_zero _), hd, hu, ?_, ?_⟩
  · intro he
    rw [he] at hd
    exact hp (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) hd)
  · intro he
    rw [he, mul_left_comm 3] at hd
    exact hp ((by decide : Nat.Coprime 5 3).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) hd))

private theorem prime108 : Nat.Prime 108510671 := by
  refine lucas_primality _ 11 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 108510671 - 1 = 2 * 5 * 827 * 13121 by decide] at hd
  have h5 : Nat.Prime 5 := by decide
  have ha : Nat.Prime 827 := by norm_num
  have hb : Nat.Prime 13121 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, or_assoc,
    Nat.prime_dvd_prime_iff_eq hq h5, Nat.prime_dvd_prime_iff_eq hq ha,
    Nat.prime_dvd_prime_iff_eq hq hb] at hd
  obtain rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem square_prime : Nat.Prime 4067383956680332078411439983 := by
  refine lucas_primality _ 5 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 4067383956680332078411439983 - 1 =
    2 * 3 * 337 * 3581 * 5281 * 10477 * 93563 * 108510671 by decide] at hd
  have h337 : Nat.Prime 337 := by norm_num
  have h3581 : Nat.Prime 3581 := by norm_num
  have h5281 : Nat.Prime 5281 := by norm_num
  have h10477 : Nat.Prime 10477 := by norm_num
  have h93563 : Nat.Prime 93563 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, or_assoc,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h337,
    Nat.prime_dvd_prime_iff_eq hq h3581, Nat.prime_dvd_prime_iff_eq hq h5281,
    Nat.prime_dvd_prime_iff_eq hq h10477, Nat.prime_dvd_prime_iff_eq hq h93563,
    Nat.prime_dvd_prime_iff_eq hq prime108] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

/-- A 56-digit example requiring no asymptotic argument. -/
theorem concrete :
    let n := 16543612251060553497445937409793259575963020324707031255
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 5 ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n) := by
  intro n
  apply family (t := 49) (x := 5 ^ 49) (n := n) (by decide) rfl rfl (residues 0)
  exact ⟨4067383956680332078411439983 ^ 2, square_prime.isPrimePow.pow (by decide : 2 ≠ 0),
    by decide, by unfold n; decide⟩

/-! ## An explicit step for the much narrower 5-adic family -/

private theorem small_prime : Nat.Prime 109357769372557 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 109357769372557 - 1 = 2 * 2 * 3 * 5903 * 34421 * 44851 by decide] at hd
  have ha : Nat.Prime 5903 := by norm_num
  have hb : Nat.Prime 34421 := by norm_num
  have hc : Nat.Prime 44851 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, or_assoc,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq ha,
    Nat.prime_dvd_prime_iff_eq hq hb, Nat.prime_dvd_prime_iff_eq hq hc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

local notation "V₅" => (227373675443232059478759769291 : ℕ)

theorem bridge_prime : Nat.Prime V₅ := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show V₅ - 1 = 2 * 3 * 5 * 41 * 3221 * 19699 * 26641 * 109357769372557 by decide] at hd
  have p5 : Nat.Prime 5 := by decide
  have p41 : Nat.Prime 41 := by norm_num
  have p3221 : Nat.Prime 3221 := by norm_num
  have p19699 : Nat.Prime 19699 := by norm_num
  have p26641 : Nat.Prime 26641 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two, or_assoc,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq p5,
    Nat.prime_dvd_prime_iff_eq hq p41, Nat.prime_dvd_prime_iff_eq hq p3221,
    Nat.prime_dvd_prime_iff_eq hq p19699, Nat.prime_dvd_prime_iff_eq hq p26641,
    Nat.prime_dvd_prime_iff_eq hq small_prime] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem bridge (x : ℕ) (hx : 0 < x) : ∃ k : ℕ, 0 < k ∧
    A₅ * (x * (5 ^ 1386) ^ k) < (V₅ ^ 33) ^ k ∧
    (V₅ ^ 33) ^ k ≤ (A₅ + 1) * (x * (5 ^ 1386) ^ k) := by
  let R := (V₅ : ℚ) ^ 33 / 5 ^ 1386
  have hR : 1 < R := by
    unfold R
    rw [one_lt_div (by positivity)]
    exact_mod_cast (by decide +kernel : 5 ^ 1386 < V₅ ^ 33)
  have hU : (A₅ : ℚ) * R ≤ (A₅ + 1 : ℕ) := by
    unfold R
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : A₅ * V₅ ^ 33 ≤ (A₅ + 1) * 5 ^ 1386)
  have hX : (1 : ℚ) ≤ A₅ * x := by exact_mod_cast (by omega : 1 ≤ A₅ * x)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hX hR
  have hub : R ^ (m + 1) ≤ ((A₅ + 1 : ℕ) : ℚ) * x := by
    calc
      R ^ (m + 1) = R ^ m * R := pow_succ _ _
      _ ≤ A₅ * x * R := mul_le_mul_of_nonneg_right hm (le_trans zero_le_one hR.le)
      _ = (A₅ : ℚ) * R * x := mul_right_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hU (by positivity)
  unfold R at hm' hub
  rw [div_pow, lt_div_iff₀ (by positivity), mul_assoc] at hm'
  rw [div_pow, div_le_iff₀ (by positivity), mul_assoc] at hub
  refine ⟨m + 1, by omega, ?_, ?_⟩
  · exact_mod_cast hm'
  · exact_mod_cast hub

/-- Infinitely many odd counterexamples at 5, including failures of the threefold correction. -/
theorem infinitely_many :
    {n : ℕ | (∃ j : ℕ, n = (5^30 + 1) * 5^(49 + 1386*j) + 5) ∧
      2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      n * 5 ∣ gcdCoprimeBand n ∧ ¬ 125 ∣ gcdCoprimeBand n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ 3 * (n * distinguishedPrime n)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨k,hk,hl,hu⟩ := bridge (5 ^ (49 + 1386 * M)) (by positivity)
  let t := 49 + 1386 * (M+k)
  let x := 5 ^ t
  let n := (A₅ + 1) * x + 5
  have ht : 0 < t := by unfold t; omega
  have hx : x = 5 ^ (49 + 1386 * M) * (5 ^ 1386) ^ k := by
    unfold x t
    rw [mul_add, ← add_assoc, pow_add _ (49 + 1386 * M), pow_mul _ 1386 k]
  rw [← hx] at hl hu
  have hmod : x ≡ 5702525 [MOD M₅] := residues (M+k)
  have hn : n = (A₅ + 1) * x + 5 := rfl
  have near : ∃ Q : ℕ, IsPrimePow Q ∧ A₅ * x < Q ∧ Q ≤ n :=
    ⟨(V₅ ^ 33) ^ k, (bridge_prime.isPrimePow.pow (by decide : 33 ≠ 0)).pow hk.ne', hl,
      hu.trans (Nat.le_add_right _ 5)⟩
  refine ⟨n, ⟨⟨M+k, rfl⟩, family ht rfl hn hmod near⟩, ?_⟩
  have ht' : t < x := Nat.lt_pow_self (by decide : 1 < 5)
  have hMt : M < t := by unfold t; omega
  omega

end Arxiv.«2612.11603».Five
