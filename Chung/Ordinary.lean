module

public import Chung.SharpThree

/-!
# No eventual constant multiplier

An infinite positive control: the original equality holds on n = 2^(10m + 5) + 1.
Combined with the infinitely many odd exceptions, this excludes *every* constant
multiple as an eventual replacement for the proposed formula.
-/

@[expose] public section
namespace Arxiv.«2612.11603».Ordinary

private theorem top {n a : ℕ} (ha : 0 < a) (hn : n = 2 ^ a + 1) (hp : ¬ IsPrimePow n) :
    soule n = 1 ∧ distinguishedPrime n = 2 := by
  have he : largestPrimePower n = 2 ^ a := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨by omega, Nat.prime_two.isPrimePow.pow ha.ne'⟩, ?_⟩
    rintro m ⟨hl, hm⟩
    have hne : m ≠ n := fun e => hp (e ▸ hm)
    omega
  rw [soule, distinguishedPrime, he, Nat.prime_two.pow_minFac ha.ne']
  exact ⟨by omega, rfl⟩

private theorem lower {n a : ℕ} (hn : n = 2 ^ (a+1) + 1)
    (hb : soule n = 1) (ho : Odd n) : n * 2 ∣ gcdCoprimeBand n := by
  rw [gcdCoprimeBand, hb]
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hw
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr ho).symm
  · apply hc.dvd_of_dvd_mul_right
    cases k with
    | zero => omega
    | succ j => rw [hn, ← Nat.add_one_mul_choose_eq]; exact dvd_mul_right _ _
  · cases k with
    | zero => omega
    | succ j =>
      rw [hn, Nat.choose_succ_succ]
      exact dvd_add (Nat.prime_two.dvd_choose_pow (by omega) (by omega))
        (Nat.prime_two.dvd_choose_pow (by omega) (by omega))

private theorem one_carry {n a : ℕ} (hn : n = 2 ^ (a+1) + 1) :
    ¬ 4 ∣ n.choose (2 ^ a) := by
  have hpos : 0 < 2 ^ a := by positivity
  rw [pow_succ] at hn
  have hk : 2 ^ a ≤ n := by omega
  have hlog : Nat.log 2 n < a+2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [pow_succ, pow_succ]
    omega
  intro hd
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mp
    (show 2 ^ 2 ∣ n.choose (2 ^ a) from hd)
  rw [Nat.factorization_choose Nat.prime_two hk hlog] at h
  refine (show ¬ 2 ≤ 1 by decide) (h.trans ?_)
  apply le_trans (b := ({a+1} : Finset ℕ).card) (Finset.card_le_card ?_) (by simp)
  intro i hi
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  have hu := (Finset.mem_Ico.mp hi).2
  apply Finset.mem_singleton.mpr
  by_contra he
  have hd' : 2 ^ i ∣ 2 ^ a := pow_dvd_pow 2 (by omega)
  rw [Nat.mod_eq_zero_of_dvd hd', zero_add] at hc
  exact (Nat.mod_lt _ (by positivity : 0 < 2 ^ i)).not_ge hc

/-- The k=2 coefficient leaves only factors of 2, and the k=2^a coefficient caps that part. -/
theorem formula {a n : ℕ} (ha : 0 < a) (hn : n = 2 ^ (a+1) + 1) (hp : ¬ IsPrimePow n) :
    gcdCoprimeBand n = n * distinguishedPrime n := by
  have hpow : 1 < 2 ^ a := one_lt_pow₀ (by decide) ha.ne'
  have ho : Odd n := ⟨2 ^ a, by rw [hn, pow_succ, mul_comm]⟩
  obtain ⟨hb, hbase⟩ := top (Nat.succ_pos a) hn hp
  have hl := lower hn hb ho
  rw [hbase]
  apply Nat.dvd_antisymm _ hl
  have pick (k : ℕ) (h : 1 < k) (hu : k < n-1) (hc : Nat.Coprime n k) :
      gcdCoprimeBand n ∣ n.choose k := by
    rw [gcdCoprimeBand, hb]
    exact Finset.gcd_dvd (b := k) (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h,hu⟩,hc⟩)
  have h2 := (Nat.coprime_two_left.mpr ho).symm
  have hval := one_carry hn
  have hbin : n.choose 2 = n * 2 ^ a := by
    have h := Nat.add_one_mul_choose_eq (2 ^ (a+1)) 1
    rw [Nat.choose_one_right, pow_succ] at h
    rw [hn, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by rw [← h, Nat.mul_assoc])
  rw [pow_succ] at hn
  have hu := pick 2 (by decide) (by omega) h2
  rw [hbin] at hu
  have hw := pick (2^a) hpow (by omega) (h2.pow_right a)
  obtain ⟨d,hd⟩ := (dvd_mul_right n 2).trans hl
  rw [hd] at hu hw ⊢
  have hd' := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) hu
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
  rw [hs] at hw ⊢
  have hs1 : s ≤ 1 := by
    by_contra! hg
    exact hval ((pow_dvd_pow 2 (show 2 ≤ s from hg)).trans ((dvd_mul_left _ _).trans hw))
  exact Nat.mul_dvd_mul_left n (by simpa using pow_dvd_pow 2 hs1)

/-- Ordinary rows occur arbitrarily far out, not only below the first exception. -/
theorem unbounded (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧ gcdCoprimeBand n = n * distinguishedPrime n := by
  let n := 2 ^ (10*M+5) + 1
  have hbig : 10*M+5 < 2 ^ (10*M+5) := Nat.lt_two_pow_self
  have h33 : 33 ∣ n := by
    have he := (((show 2^10 ≡ 1 [MOD 33] by decide).pow M).mul_right (2^5)).add_right 1
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at he
    exact (he.dvd_iff (dvd_refl 33)).mpr (by decide)
  have hp : ¬ IsPrimePow n := by
    intro h
    have hu := isPrimePow_iff_unique_prime_dvd.mp h
    have he : (3 : ℕ) = 11 := hu.unique ⟨Nat.prime_three, dvd_trans (by decide) h33⟩
      ⟨by decide, dvd_trans (by decide) h33⟩
    omega
  have ho : Odd n := ⟨2 ^ (10*M+4), by unfold n; rw [pow_succ, mul_comm]⟩
  exact ⟨n, by unfold n; omega, by unfold n; omega, ho, hp,
    formula (a := 10*M+4) (by omega) rfl hp⟩

/-- For any fixed natural multiplier c the formula fails above every threshold. -/
theorem no_eventual_multiplier (c M : ℕ) :
    ∃ n : ℕ, M < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
      gcdCoprimeBand n ≠ c * (n * distinguishedPrime n) := by
  by_cases h : c = 1
  · obtain ⟨n,hM,hn,ho,hp,_,_,_,hne⟩ := OddExceptions.unbounded M
    exact ⟨n,hM,hn,ho,hp,by simpa [h] using hne⟩
  obtain ⟨n,hM,hn,ho,hp,he⟩ := unbounded M
  refine ⟨n,hM,hn,ho,hp,?_⟩
  have hpos : 0 < n * distinguishedPrime n := Nat.mul_pos (by omega) (Nat.minFac_pos _)
  intro hc
  apply h
  exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← hc, he, one_mul])

end Arxiv.«2612.11603».Ordinary
