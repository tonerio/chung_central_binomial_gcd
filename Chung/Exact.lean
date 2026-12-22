module

public import Chung.SharpThree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Fin.VecNotation

/-!
# Exact gcd for the first row of the new family

This independent strengthening is not needed to refute the conjecture. For n = 3^45 + 3^34 + 3
we determine the actual maximum prime power and the full gcd, not just its 3-adic obstruction.
We check no large binomial coefficient by expansion. The upper bound uses a different admissible
index for each candidate prime, with a single symbolic argument for all but five primes.
-/

@[expose] public section
namespace Arxiv.«2612.11603».Exact

local notation "N₀" => (2954329383732533365215 : ℕ)
local notation "P₀" => (2954329383732533365103 : ℕ)
local notation "L₀" => (10366068013096608299 : ℕ)

/-! ## Short primality certificates -/

private theorem p1727881 : Nat.Prime 1727881 := by
  refine lucas_primality _ 29 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 1727881 - 1 = 2 * 2 * 2 * 3 * 5 * 7 * 11 * 11 * 17 by decide] at hd
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h5,
    Nat.prime_dvd_prime_iff_eq hq h7, Nat.prime_dvd_prime_iff_eq hq h11,
    Nat.prime_dvd_prime_iff_eq hq h17, or_self, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem p45971 : Nat.Prime 45971262352933 := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 45971262352933 - 1 = 2 * 2 * 3 * 7 * 23 * 47 * 293 * 1727881 by decide] at hd
  have h7 : Nat.Prime 7 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have h47 : Nat.Prime 47 := by norm_num
  have h293 : Nat.Prime 293 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h7,
    Nat.prime_dvd_prime_iff_eq hq h23, Nat.prime_dvd_prime_iff_eq hq h47,
    Nat.prime_dvd_prime_iff_eq hq h293, Nat.prime_dvd_prime_iff_eq hq p1727881, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem p14771 : Nat.Prime 1477164691866266682551 := by
  refine lucas_primality _ 41 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 1477164691866266682551 - 1 = 2 * 5 * 5 * 281 * 2287 * 45971262352933 by decide] at hd
  have h5 : Nat.Prime 5 := by norm_num
  have h281 : Nat.Prime 281 := by norm_num
  have h2287 : Nat.Prime 2287 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq h5, Nat.prime_dvd_prime_iff_eq hq h281,
    Nat.prime_dvd_prime_iff_eq hq h2287, Nat.prime_dvd_prime_iff_eq hq p45971, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

theorem prime_P : Nat.Prime P₀ := by
  refine lucas_primality _ 5 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show P₀ - 1 = 2 * 1477164691866266682551 by decide] at hd
  rw [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq p14771] at hd
  obtain rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem p8539961 : Nat.Prime 8539961 := by
  refine lucas_primality _ 6 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 8539961 - 1 = 2 * 2 * 2 * 5 * 11 * 13 * 1493 by decide] at hd
  have h5 : Nat.Prime 5 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h1493 : Nat.Prime 1493 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq h5, Nat.prime_dvd_prime_iff_eq hq h11,
    Nat.prime_dvd_prime_iff_eq hq h13, Nat.prime_dvd_prime_iff_eq hq h1493, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

private theorem p32639 : Nat.Prime 32639730943 := by
  refine lucas_primality _ 5 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 32639730943 - 1 = 2 * 3 * 7 * 7 * 13 * 8539961 by decide] at hd
  have h7 : Nat.Prime 7 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h7,
    Nat.prime_dvd_prime_iff_eq hq h13, Nat.prime_dvd_prime_iff_eq hq p8539961, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

theorem prime_L : Nat.Prime L₀ := by
  refine lucas_primality _ 2 (by reduce_mod_char) ?_
  intro q hq hd
  rw [show L₀ - 1 = 2 * 23 * 1487 * 4643 * 32639730943 by decide] at hd
  have h23 : Nat.Prime 23 := by norm_num
  have h1487 : Nat.Prime 1487 := by norm_num
  have h4643 : Nat.Prime 4643 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq h23, Nat.prime_dvd_prime_iff_eq hq h1487,
    Nat.prime_dvd_prime_iff_eq hq h4643, Nat.prime_dvd_prime_iff_eq hq p32639, or_assoc] at hd
  obtain rfl | rfl | rfl | rfl | rfl := hd <;> reduce_mod_char <;> decide

/-! ## Excluding the 112 integers above P -/

private theorem failed_fermat (n : ℕ) (hne : (2 : ZMod n) ≠ 0)
    (h : (2 : ZMod n) ^ (n - 1) ≠ 1) : ¬ n.Prime := by
  intro hp
  let _ : Fact n.Prime := ⟨hp⟩
  exact h (ZMod.pow_card_sub_one_eq_one hne)

private theorem gap_composite (i : Fin 112) : ¬ Nat.Prime (N₀ - i.val) := by
  let ds : Fin 112 → ℕ := ![3, 2, 0, 4, 71, 2, 3, 8, 11, 2, 5, 4, 9, 2, 0, 16,
    101, 2, 3, 4, 5, 2, 61, 8, 3, 2, 0, 4, 0, 2, 27, 64, 23, 2, 7, 4, 3, 2, 19, 8,
    25, 2, 3, 4, 643493, 2, 13, 16, 9, 2, 5, 4, 11, 2, 3, 8, 0, 2, 17, 4, 3, 2, 7, 32,
    83, 2, 9, 4, 8467, 2, 5, 8, 3, 2, 11, 4, 7, 2, 3, 16, 5, 2, 3739, 4, 81, 2, 53, 8,
    1753, 2, 3, 4, 17, 2, 103, 128, 3, 2, 13, 4, 5, 2, 9, 8, 7, 2, 0, 4, 3, 2, 5, 16]
  have h : ∀ j : Fin 112, (ds j ∣ N₀ - j.val ∧ 1 < ds j ∧ ds j < N₀ - j.val) ∨
      j.val = 2 ∨ j.val = 14 ∨ j.val = 26 ∨ j.val = 28 ∨ j.val = 56 ∨ j.val = 106 := by
    unfold ds
    decide +kernel
  rcases h i with ⟨hd, h₁, h₂⟩ | e | e | e | e | e | e
  · exact Nat.not_prime_of_dvd_of_ne hd h₁.ne' h₂.ne
  all_goals
    rw [e]
    apply failed_fermat _ (by decide)
    reduce_mod_char
    decide

/-- Integer root brackets simultaneously exclude *all* proper powers in the gap. -/
private theorem gap_power {p e : ℕ} (hp : 2 ≤ p) (h : P₀ < p ^ e) (hle : p ^ e ≤ N₀) : e = 1 := by
  have he : e < 72 := by
    by_contra! hge
    have := (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans (Nat.pow_le_pow_left hp e)
    omega
  let ds : Fin 70 → ℕ := ![54353743051, 14348933, 233138, 19683, 3787, 1167, 482, 243,
    140, 89, 61, 44, 34, 27, 21, 18, 15, 13, 11, 10, 9, 8, 7, 7, 6, 6, 5, 5, 5, 4, 4,
    4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
  have htab : ∀ i : Fin 70, ds i ^ (i.val + 2) ≤ P₀ ∧ N₀ < (ds i + 1) ^ (i.val + 2) := by
    unfold ds
    decide +kernel
  by_cases h0 : e = 0
  · rw [h0, pow_zero] at h
    omega
  by_contra h1
  let i : Fin 70 := ⟨e - 2, by omega⟩
  have hb := htab i
  rw [show i.val + 2 = e by change e - 2 + 2 = e; omega] at hb
  rcases le_or_gt p (ds i) with h₁ | h₁
  · exact h.not_ge ((Nat.pow_le_pow_left h₁ e).trans hb.1)
  · exact hb.2.not_ge ((Nat.pow_le_pow_left h₁ e).trans hle)

theorem largest : largestPrimePower N₀ = P₀ := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨by decide, prime_P.isPrimePow⟩, ?_⟩
  rintro m ⟨hm, hpp⟩
  by_contra! h
  obtain ⟨p, e, hp, _, rfl⟩ := (isPrimePow_nat_iff m).mp hpp
  have he := gap_power hp.two_le h hm
  rw [he, pow_one] at h hm
  have hv := gap_composite ⟨N₀ - p, by omega⟩
  change ¬ Nat.Prime (N₀ - (N₀ - p)) at hv
  rw [Nat.sub_sub_self hm] at hv
  exact hv hp

theorem threshold : soule N₀ = 112 := by rw [soule, largest]

theorem base : distinguishedPrime N₀ = P₀ := by rw [distinguishedPrime, largest, prime_P.minFac_eq]

/-! ## A single witness for all other primes -/

private theorem no_carry_at_top_power {n q r : ℕ} (hq : q.Prime) (hr : q ^ r ≤ n)
    (hu : n < q ^ (r + 1)) : (n.choose (q ^ r)).factorization q = 0 := by
  have hpos : 0 < n := (Nat.pow_pos hq.pos).trans_le hr
  rw [Nat.factorization_choose hq hr (Nat.log_lt_of_lt_pow hpos.ne' hu), Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro i hi
  have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
  rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow q hir), zero_add]
  exact (Nat.mod_lt _ (Nat.pow_pos hq.pos)).not_ge

private theorem upper_at {q k : ℕ} (hk : 112 < k) (hu : k < P₀) (hc : Nat.Coprime N₀ k) :
    (gcdCoprimeBand N₀).factorization q ≤ (Nat.choose N₀ k).factorization q := by
  have hdiv : gcdCoprimeBand N₀ ∣ Nat.choose N₀ k := by
    rw [gcdCoprimeBand, threshold]
    apply Finset.gcd_dvd (b := k)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hk, hu⟩, hc⟩
  have hcpos := Nat.choose_pos (by omega : k ≤ N₀)
  have hG := OddExceptions.concrete.2.2.2.1
  exact (Nat.factorization_le_iff_dvd hG hcpos.ne').mpr hdiv q

private theorem other_prime {q : ℕ} (hq : q.Prime) (hn : ¬ q ∣ N₀) (hne : q ≠ P₀) :
    (gcdCoprimeBand N₀).factorization q = 0 := by
  by_cases h : N₀ < q
  · exact Nat.eq_zero_of_le_zero ((upper_at (q := q) (k := 127) (by decide) (by decide)
      (by decide)).trans_eq (Nat.factorization_choose_eq_zero_of_lt h))
  let r := Nat.log q N₀
  have hr : q ^ r ≤ N₀ := Nat.pow_log_le_self q (by decide)
  have hu : N₀ < q ^ (r + 1) := Nat.lt_pow_succ_log_self hq.one_lt _
  have hrpos : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_add, pow_one] at hu
    exact h hu
  have hqr : q ≤ q ^ r := Nat.le_of_dvd (Nat.pow_pos hq.pos) (dvd_pow_self q hrpos)
  have hlow : 112 < q ^ r := by
    by_contra! hsmall
    rw [pow_succ] at hu
    have hle := Nat.mul_le_mul hsmall (hqr.trans hsmall)
    omega
  have hhigh : q ^ r < P₀ := by
    have hbd : BddAbove {m | m ≤ N₀ ∧ IsPrimePow m} := ⟨N₀, fun _ hm => hm.1⟩
    have hmax : q ^ r ≤ largestPrimePower N₀ := le_csSup hbd ⟨hr, hq.isPrimePow.pow hrpos⟩
    rw [largest] at hmax
    refine lt_of_le_of_ne hmax ?_
    intro e
    apply hne
    exact (Nat.prime_dvd_prime_iff_eq hq prime_P).mp (e ▸ dvd_pow_self q hrpos)
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm.pow_right r
  exact Nat.eq_zero_of_le_zero ((upper_at hlow hhigh hc).trans_eq (no_carry_at_top_power hq hr hu))

private theorem upper : gcdCoprimeBand N₀ ∣ N₀ * 3 * P₀ := by
  have hG := OddExceptions.concrete.2.2.2.1
  apply (Nat.factorization_prime_le_iff_dvd hG (by decide)).mp
  intro q hq
  by_cases hd : q ∣ N₀ * P₀
  · have hlow : 1 ≤ (N₀ * 3 * P₀).factorization q := by
      apply (hq.dvd_iff_one_le_factorization (by decide)).mp
      exact hd.trans (by decide)
    have h₃ : Nat.Prime 3 := Nat.prime_three
    have h₅ : Nat.Prime 5 := by decide
    have h₁₉ : Nat.Prime 19 := by norm_num
    rw [show N₀ = 3 * 5 * 19 * L₀ by decide] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq h₃, Nat.prime_dvd_prime_iff_eq hq h₅,
      Nat.prime_dvd_prime_iff_eq hq h₁₉, Nat.prime_dvd_prime_iff_eq hq prime_L,
      Nat.prime_dvd_prime_iff_eq hq prime_P, or_assoc] at hd
    have h127 := upper_at (q := q) (k := 127) (by decide) (by decide) (by decide)
    obtain rfl | rfl | rfl | rfl | rfl := hd
    · have h27 := OddExceptions.concrete.2.2.2.2.2.1
      have hlt : (gcdCoprimeBand N₀).factorization 3 < 3 :=
        lt_of_not_ge fun h => h27 ((h₃.pow_dvd_iff_le_factorization hG).mpr h)
      have hl : 2 ≤ (N₀ * 3 * P₀).factorization 3 :=
        (h₃.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
      exact (Nat.le_of_lt_succ hlt).trans hl
    · apply h127.trans
      apply le_trans _ hlow
      rw [Nat.factorization_choose h₅ (by decide : 127 ≤ N₀) (Nat.log_lt_of_lt_pow (by decide)
        (by decide : N₀ < 5 ^ 31))]
      decide +kernel
    · apply h127.trans
      apply le_trans _ hlow
      rw [Nat.factorization_choose h₁₉ (by decide : 127 ≤ N₀) (Nat.log_lt_of_lt_pow (by decide)
        (by decide : N₀ < 19 ^ 17))]
      decide +kernel
    · exact h127.trans ((Nat.factorization_choose_le_one (by decide : N₀ < L₀ ^ 2)).trans hlow)
    · exact h127.trans ((Nat.factorization_choose_le_one (by decide : N₀ < P₀ ^ 2)).trans hlow)
  · rw [other_prime hq (fun h => hd (dvd_mul_of_dvd_left h _))
      (fun h => hd (h.symm ▸ Nat.dvd_mul_left P₀ N₀))]
    exact Nat.zero_le _

private theorem lower : N₀ * 3 * P₀ ∣ gcdCoprimeBand N₀ := by
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime (N₀ * 3) P₀)
    OddExceptions.concrete.2.2.2.2.1
  rw [gcdCoprimeBand, threshold]
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1
  exact prime_P.dvd_choose hu (by omega) (by decide)

/-- The exact gcd, not just a strict divisibility obstruction. -/
theorem value : gcdCoprimeBand 2954329383732533365215 =
    26184186322756351136912428394595506505276435 := Nat.dvd_antisymm upper lower

/-- The quotient of the true value by Chung's proposed value is exactly three. -/
theorem triple : gcdCoprimeBand N₀ = 3 * (N₀ * distinguishedPrime N₀) := by
  rw [value, base]

end Arxiv.«2612.11603».Exact
