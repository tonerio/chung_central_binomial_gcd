module

public import Chung.Band
public import Chung.Interior

/-! A uniform extra factor of three, and an explicit unbounded family. -/

@[expose] public section

open Arxiv.«2612.11603»

namespace Chung

private theorem multiply {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hd : 3 ∣ n) (hcop : n.Coprime k) (hu : 3 ∣ (n-1).choose (k-1)) :
    3 * n ∣ n.choose k := by
  apply ((hcop.of_dvd_left hd).mul_left hcop).dvd_of_dvd_mul_right
  have hc := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at hc
  rw [← hc, Nat.mul_comm 3 n]
  exact Nat.mul_dvd_mul_left _ hu

private theorem miss {n p : ℕ} (h : n % 9 = 3) (hp : ¬ 3 ∣ p) :
    ¬ 9 ∣ n * p := by
  have hd : 3 ∣ n := by omega
  obtain ⟨m,hm⟩ := hd
  intro hprod
  rw [hm, Nat.mul_assoc] at hprod
  have hx : 3 ∣ m*p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hprod
  exact (show ¬ 3 ∣ m by omega) ((Nat.prime_three.dvd_mul.mp hx).resolve_right hp)

theorem certified {e s t n : ℕ} (he : s < e) (hs : t < s) (ht : 2 ≤ t)
    (ha : 3^e ≡ 2108293427 [MOD modulus]) (hb : 3^s ≡ 5333084969 [MOD modulus])
    (hc : 3^t ≡ 1118974569 [MOD modulus])
    (hn : n = 2*3^e + 3^s + 3^t + 3) :
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    (soule n < n / 2 ∧ n / 2 < n - soule n ∧ n.Coprime (n / 2)) ∧
    3 * n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  obtain ⟨h₀,h₁,h₂⟩ := size_bounds he hs ht
  have hsize : 11 ≤ n := by omega
  have hres : n ≡ sieve [MOD modulus] := hn.symm ▸ total_residue ha hb hc
  have h8 : n % 8 = 3 :=
    (Nat.ModEq.of_dvd (by decide : 8 ∣ modulus) hres).trans (by decide : sieve ≡ 3 [MOD 8])
  have h5 := (hres.dvd_iff (by decide : 5 ∣ modulus)).mpr (by decide)
  have h9 : n % 9 = 3 := by
    have h9e : 9 ∣ 3^e := pow_dvd_pow 3 (show 2 ≤ e by omega)
    have h9s : 9 ∣ 3^s := pow_dvd_pow 3 (show 2 ≤ s by omega)
    have h9t : 9 ∣ 3^t := pow_dvd_pow 3 ht
    omega
  have h3 : 3 ∣ n := by omega
  have hpp : ¬ IsPrimePow n := by
    intro h
    have huniq := isPrimePow_iff_unique_prime_dvd.mp h
    have : 3 = 5 := huniq.unique ⟨Nat.prime_three,h3⟩ ⟨by decide,h5⟩
    omega
  obtain ⟨hpow,hu,hl,hgap⟩ := band hsize h8 hpp
  have hbase := base_ne_three (e := e) hpow (by omega) (by rw [pow_succ]; omega)
  have hg : 3 * n ∣ gcdCoprimeBand n := by
    apply Finset.dvd_gcd
    intro k hk
    obtain ⟨hband,hcop⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ioo.mp hband
    apply multiply (by omega) (by omega) h3 hcop
    exact interior he hs ht ha hb hc hn h3 (by omega) (by omega) hcop
  have hmiss := miss h9 hbase
  refine ⟨by omega, Nat.odd_iff.mpr (by omega), hpp, midpoint h8 hu hl, hg, hmiss, ?_⟩
  intro heq
  apply hmiss
  rw [← heq]
  exact dvd_trans (Nat.mul_dvd_mul_left 3 h3) hg

theorem family (a b c : ℕ) :
    let n := 2 * 3 ^ (212427 + 5887440 * (a + b + c)) +
      3 ^ (66 + 5887440 * (a + b)) + 3 ^ (42 + 5887440 * a) + 3
    2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    (soule n < n / 2 ∧ n / 2 < n - soule n ∧ n.Coprime (n / 2)) ∧
    3 * n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  exact certified (by omega) (by omega) (by omega) (top_residue (a+b+c))
    (mid_residue (a+b)) (low_residue a) rfl

theorem beyond (r : ℕ) : ∃ n : ℕ, r < n ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  obtain ⟨hn,ho,hp,_,_,_,hf⟩ := family 0 0 r
  refine ⟨_, ?_, hn, ho, hp, hf⟩
  have h := Nat.lt_pow_self (n := 212427 + 5887440 * (0 + 0 + r)) (by decide : 1 < 3)
  omega

end Chung
