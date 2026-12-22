module

public import Chung.Definitions
public import Mathlib.NumberTheory.Bertrand

/-! Locate the band by Bertrand's postulate, not a short-interval estimate. -/

@[expose] public section

open Arxiv.«2612.11603»

namespace Chung

private theorem not_power {x : ℕ} (hx : 2 < x) (hr : x % 4 = 2) : ¬ IsPrimePow x := by
  intro h
  obtain ⟨p, d, hp, hd, hpow⟩ := (isPrimePow_nat_iff x).mp h
  have htwo : 2 ∣ p^d := by rw [hpow]; omega
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow htwo)
  subst p
  have hd' : 2 ≤ d := by
    by_contra! hlt
    rw [show d = 1 by omega, pow_one] at hpow
    omega
  have h4 : 4 ∣ x := hpow ▸ (pow_dvd_pow 2 hd')
  omega

theorem band {n : ℕ} (hn : 11 ≤ n) (hr : n % 8 = 3) (hpp : ¬ IsPrimePow n) :
    IsPrimePow (largestPrimePower n) ∧ largestPrimePower n ≤ n ∧
    n / 2 + 1 < largestPrimePower n ∧ 2 ≤ soule n := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  let S := {x : ℕ | x ≤ n ∧ IsPrimePow x}
  have hb : BddAbove S := ⟨n, fun _ h => h.1⟩
  have hs : p ∈ S := ⟨by omega, hp.isPrimePow⟩
  have hpl : p ≤ largestPrimePower n := le_csSup hb hs
  obtain ⟨hu,hw⟩ : largestPrimePower n ∈ S := Nat.sSup_mem ⟨p,hs⟩ hb
  have h₁ : largestPrimePower n ≠ n :=
    fun h => hpp (h ▸ hw)
  have h₂ : largestPrimePower n ≠ n - 1 :=
    fun h => not_power (x := n-1) (by omega) (by omega) (h ▸ hw)
  have h₃ : largestPrimePower n ≠ n / 2 + 1 :=
    fun h => not_power (x := n/2+1) (by omega) (by omega) (h ▸ hw)
  exact ⟨hw, hu, by omega, by unfold soule; omega⟩

theorem midpoint {n : ℕ} (hr : n % 8 = 3) (hu : largestPrimePower n ≤ n)
    (hl : n / 2 + 1 < largestPrimePower n) :
    soule n < n / 2 ∧ n / 2 < n - soule n ∧ n.Coprime (n / 2) := by
  unfold soule
  refine ⟨by omega, by omega, ?_⟩
  have c := (Nat.coprime_add_mul_right_left 1 (n/2) 2).mpr (Nat.coprime_one_left _)
  rwa [show 1 + 2 * (n/2) = n by omega] at c

theorem base_ne_three {n e : ℕ} (hp : IsPrimePow (largestPrimePower n))
    (hl : 3^e < largestPrimePower n) (hu : largestPrimePower n < 3^(e+1)) :
    ¬ 3 ∣ distinguishedPrime n := by
  obtain ⟨p,d,hp',hd,heq⟩ := (isPrimePow_nat_iff _).mp hp
  unfold distinguishedPrime
  rw [← heq, hp'.pow_minFac hd.ne']
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp h
  subst p
  rw [← heq, Nat.pow_lt_pow_iff_right (by decide : 1 < 3)] at hl hu
  omega

end Chung
