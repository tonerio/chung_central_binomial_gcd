module

public import Chung.Definitions
import all Chung.Family
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-! The separate even question after Conjecture 5.3, not the 2^r+2 case. -/

open Arxiv.«2612.11603» Chung

namespace Chung.EvenRows

private lemma congruence (j : ℕ) :
    3^(67+420*j) ≡ 1110987 [MOD 1968120] := by
  have h : 3^420 ≡ 1 [MOD 218680] := by
    rw [show (420 : ℕ) = 210 + 210 by decide, pow_add]
    decide +kernel
  have h₀ : 3^65 ≡ 123443 [MOD 218680] := by decide +kernel
  have h₁ : 3^(65+420*j) ≡ 123443 [MOD 218680] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow,mul_one] using h₀.mul (h.pow j)
  rw [show 67+420*j = 2+(65+420*j) by omega, pow_add]
  exact h₁.mul_left' 9

private lemma table : ∀ (i : Fin 3) (j : Fin 2) (l : Fin 3),
    Nat.Coprime 330 (i.val * 207 + j.val * 243 + l.val + 1) →
      (i.val = 0 ∧ j.val = 0 ∧ l.val = 0) ∨
      (i.val = 2 ∧ j.val = 1 ∧ l.val = 1) := by decide +kernel

private lemma interior {n e k : ℕ} (he : 67 ≤ e)
    (hn : n = 2*3^e + 3^25 + 3) (ha : 3^e ≡ 1110987 [MOD 1968120])
    (hd : 330 ∣ n) (hk : 2 ≤ k) (hk' : k+2 ≤ n) (hc : n.Coprime k) :
    3 ∣ (n-1).choose (k-1) := by
  have size : 3^26 ≤ 3^e := Nat.pow_le_pow_right (by decide) (by omega)
  have hr : 3^e ≡ 207 [MOD 330] :=
    (Nat.ModEq.of_dvd (by decide : 330 ∣ 1968120) ha).trans (by decide)
  have hb : 3^25 ≡ 243 [MOD 330] := by decide +kernel
  have cop := hc.of_dvd_left hd
  clear ha hd hc
  by_contra h
  rw [show n-1 = 2*3^e + (3^25+2) by omega] at h
  obtain ⟨i,hi,u,_,hu,hu'⟩ := split_at 2 e (by omega) h
  rw [← one_mul (3^25)] at hu'
  obtain ⟨j,hj,l,hl,heq,_⟩ := split_at 1 25 (by decide) hu'
  have key : k = i * 3^e + j * 3^25 + l + 1 := by omega
  have hmod := (((hr.mul_left i).add (hb.mul_left j)).add (Nat.ModEq.refl l)).add
    (Nat.ModEq.refl 1)
  rw [key, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
    show _ % 330 = _ % 330 from hmod, ← Nat.gcd_rec] at cop
  rcases table ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨l, by omega⟩ cop with ht|ht
  · obtain ⟨rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ l = 0 := ht
    simp only [zero_mul] at key
    omega
  · obtain ⟨rfl,rfl,rfl⟩ : i = 2 ∧ j = 1 ∧ l = 1 := ht
    simp only [one_mul] at key
    omega

private lemma residues {n e : ℕ} (ha : 3^e ≡ 1110987 [MOD 1968120])
    (hn : n = 2*3^e + 3^25 + 3) :
    330 ∣ n ∧ n % 9 = 3 ∧ n % 4 = 0 ∧ ¬ IsPrimePow (n/2+1) := by
  have hr : n ≡ 1394580 [MOD 1968120] := by
    rw [hn]
    exact (((ha.mul_left 2).add (Nat.ModEq.refl (3^25))).add (Nat.ModEq.refl 3)).trans
      (by decide +kernel)
  have h₁ := (hr.dvd_iff (by decide : 330 ∣ 1968120)).mpr (by decide)
  have h₂ : n % 9 = 3 := Nat.ModEq.of_dvd (by decide : 9 ∣ 1968120) hr
  have h₃ : n % 4 = 0 := Nat.ModEq.of_dvd (by decide : 4 ∣ 1968120) hr
  have h₄ := ((hr.add (Nat.ModEq.refl 2)).dvd_iff
    (by decide : 994 ∣ 1968120)).mpr (by decide)
  refine ⟨h₁,h₂,h₃,?_⟩
  clear hr ha hn h₁ h₂
  have hd : 497 ∣ n/2+1 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    (by rw [show 2 * (n/2+1) = n+2 by omega]; exact h₄)
  intro h
  have : 7 = 71 := (isPrimePow_iff_unique_prime_dvd.mp h).unique
    ⟨by norm_num,dvd_trans (by decide : 7 ∣ 497) hd⟩
    ⟨by norm_num,dvd_trans (by decide : 71 ∣ 497) hd⟩
  omega

private theorem core {e n : ℕ} (he : 67 ≤ e) (ha : 3^e ≡ 1110987 [MOD 1968120])
    (hn : n = 2*3^e + 3^25 + 3) :
    2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ r : ℕ, n ≠ 2^r + 2) ∧
    (soule n < n / 2 - 1 ∧ n / 2 - 1 < n - soule n ∧ n.Coprime (n / 2 - 1)) ∧
    3*n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  have size : 3^26 ≤ 3^e := Nat.pow_le_pow_right (by decide) (le_trans (by decide : 26 ≤ 67) he)
  obtain ⟨hd,h9,h4,hmid⟩ := residues ha hn
  have inside := fun {k : ℕ} => interior (k := k) he hn ha hd
  have h3 := dvd_trans (by decide : 3 ∣ 330) hd
  clear ha hd
  have hpp : ¬ IsPrimePow n := by
    intro h
    have := (isPrimePow_iff_unique_prime_dvd.mp h).unique
      ⟨Nat.prime_two,by omega⟩ ⟨Nat.prime_three,h3⟩
    omega
  have hshape : ∀ r : ℕ, n ≠ 2^r + 2 := by
    intro r h
    have hr : 2 ≤ r := by
      by_contra! hh
      interval_cases r <;> omega
    have : 4 ∣ 2^r := pow_dvd_pow 2 hr
    omega
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  let S := {x : ℕ | x ≤ n ∧ IsPrimePow x}
  have hb : BddAbove S := ⟨n, fun _ h => h.1⟩
  have hs : p ∈ S := ⟨by omega,hp.isPrimePow⟩
  have hpl : p ≤ largestPrimePower n := le_csSup hb hs
  obtain ⟨hu,hw⟩ : largestPrimePower n ∈ S := Nat.sSup_mem ⟨p,hs⟩ hb
  have h₁ : largestPrimePower n ≠ n := fun h => hpp (h ▸ hw)
  have h₂ : largestPrimePower n ≠ n/2+1 := fun h => hmid (h ▸ hw)
  have hbase := base_ne_three (e := e) hw (by omega) (by rw [pow_succ]; omega)
  have hcop : n.Coprime (n/2-1) := by
    have h := (Nat.coprime_add_mul_right_left 2 (n/2-1) 2).mpr
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
    rwa [show 2 + 2 * (n/2-1) = n by omega] at h
  have hg : 3*n ∣ gcdCoprimeBand n := by
    apply Finset.dvd_gcd
    intro k hk
    obtain ⟨hband,hc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ioo.mp hband
    unfold soule at hk₁ hk₂
    exact multiply (by omega) (by omega) h3 hc (inside (k := k) (by omega) (by omega) hc)
  have hmiss := miss (n := n) (by omega) hbase
  refine ⟨by omega,Nat.even_iff.mpr (by omega),hpp,hshape,
    ⟨by unfold soule; omega,by unfold soule; omega,hcop⟩,hg,hmiss,?_⟩
  intro h
  exact hmiss (h ▸ dvd_trans (Nat.mul_dvd_mul_left 3 h3) hg)

public theorem infinitely_many :
    Set.Infinite {n : ℕ | 2 < n ∧ Even n ∧ ¬ IsPrimePow n ∧ (∀ r : ℕ, n ≠ 2^r + 2) ∧
      (soule n < n/2-1 ∧ n/2-1 < n-soule n ∧ n.Coprime (n/2-1)) ∧
      3*n ∣ gcdCoprimeBand n ∧ ¬ 9 ∣ n * distinguishedPrime n ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  apply Set.infinite_of_forall_exists_gt
  intro j
  have h := core (e := 67+420*j) (by omega) (congruence j) rfl
  have := Nat.lt_pow_self (n := 67+420*j) (by decide : 1 < 3)
  exact ⟨_,h,by omega⟩

end Chung.EvenRows
