module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-! A six-prime congruence certificate for the interior Lucas masks. -/

@[expose] public section

namespace Chung

/-- 5 × 11 × 17 × 19 × 53 × 1259. -/
def sieve : ℕ := 1185405155

/-- Include 8 to control the parity of the two neighbors of the band. -/
def modulus : ℕ := 8 * sieve

-- Repeated squaring keeps every closed computation small even at this period.
private def reduce3 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n => ((reduce3 f (n / 2))^2 * 3^(n % 2)) % modulus

private lemma reduce3_spec (f n : ℕ) (hn : n < 2^f) :
    3^n ≡ reduce3 f n [MOD modulus] := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, reduce3, Nat.ModEq.refl]
  | succ f ih =>
    rw [pow_succ] at hn
    have h := ih (n / 2) (by omega)
    rw [reduce3]
    have heq : 3^n = (3^(n / 2))^2 * 3^(n % 2) := by
      rw [← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega]
    rw [heq]
    exact ((h.pow 2).mul_right _).trans (Nat.mod_modEq _ _).symm

private theorem period : 3^5887440 ≡ 1 [MOD modulus] :=
  (reduce3_spec 23 _ (by decide)).trans (by decide +kernel)

private theorem extend {n a : ℕ} (h : 3^n ≡ a [MOD modulus]) (j : ℕ) :
    3^(n + 5887440*j) ≡ a [MOD modulus] := by
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using h.mul (period.pow j)

theorem top_residue (j : ℕ) :
    3^(212427 + 5887440*j) ≡ 2108293427 [MOD modulus] :=
  extend ((reduce3_spec 18 _ (by decide)).trans (by decide +kernel)) j

theorem mid_residue (j : ℕ) :
    3^(66 + 5887440*j) ≡ 5333084969 [MOD modulus] :=
  extend (by decide +kernel) j

theorem low_residue (j : ℕ) :
    3^(42 + 5887440*j) ≡ 1118974569 [MOD modulus] :=
  extend (by decide +kernel) j

variable {A B C : ℕ}

theorem total_residue
    (ha : A ≡ 2108293427 [MOD modulus]) (hb : B ≡ 5333084969 [MOD modulus])
    (hc : C ≡ 1118974569 [MOD modulus]) :
    2*A+B+C+3 ≡ sieve [MOD modulus] :=
  ((((ha.mul_left 2).add hb).add hc).add (Nat.ModEq.refl 3)).trans (by decide +kernel)

/-- Both edge pairs are allowed. The offsets 1 and 2 at the other ten
positions are all obstructed. This check has just 24 inputs. -/
private theorem table : ∀ (i : Fin 3) (j h l : Fin 2),
    Nat.Coprime sieve (i.val * 2108293427 + j.val * 5333084969 +
      h.val * 1118974569 + l.val + 1) →
    (i.val = 0 ∧ j.val = 0 ∧ h.val = 0) ∨ (i.val = 2 ∧ j.val = 1 ∧ h.val = 1) := by
  decide +kernel

theorem edge_of_coprime
    (ha : A ≡ 2108293427 [MOD modulus]) (hb : B ≡ 5333084969 [MOD modulus])
    (hc : C ≡ 1118974569 [MOD modulus])
    {i j h l : ℕ} (hi : i ≤ 2) (hj : j ≤ 1) (hh : h ≤ 1) (hl : l ≤ 1)
    (hcop : Nat.Coprime (2*A+B+C+3) (i*A + j*B + h*C + l + 1)) :
    (i = 0 ∧ j = 0 ∧ h = 0) ∨ (i = 2 ∧ j = 1 ∧ h = 1) := by
  have hd : sieve ∣ modulus := dvd_mul_left _ _
  have hn := ((total_residue ha hb hc).dvd_iff hd).mpr (dvd_refl sieve)
  have hx := Nat.Coprime.of_dvd_left hn hcop
  have hr := Nat.ModEq.of_dvd hd
    (((((ha.mul_left i).add (hb.mul_left j)).add (hc.mul_left h)).add
      (Nat.ModEq.refl l)).add (Nat.ModEq.refl 1))
  apply table ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨h,by omega⟩ ⟨l,by omega⟩
  change Nat.Coprime sieve (i * 2108293427 + j * 5333084969 + h * 1118974569 + l + 1)
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, ← show _ % sieve = _ % sieve from hr,
    ← Nat.gcd_rec]
  exact hx

end Chung
