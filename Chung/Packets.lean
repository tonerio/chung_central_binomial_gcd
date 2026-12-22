module

public import Chung.Definitions
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases

/-! Dyadic witnesses and bounded waits in any fixed subsampling of the exponent. -/

@[expose] public section
namespace Chung.Packets
open Arxiv.«2612.11603»
open Real

theorem log_ratio : Irrational (log 3 / log 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  intro h
  obtain ⟨q,hq⟩ := h
  have hp : (0:ℝ) < (q:ℝ) := hq.symm ▸ div_pos h3 h2
  have hnum := Rat.num_pos.mpr (show 0 < q by exact_mod_cast hp)
  have hd := q.den_pos
  have he : (3:ℝ)^q.den = (2:ℝ)^q.num.toNat := by
    apply Real.log_injOn_pos (by change (0:ℝ) < _; positivity) (by change (0:ℝ) < _; positivity)
    rw [log_pow,log_pow]
    rw [Rat.cast_def, div_eq_div_iff (by positivity) (by positivity)] at hq
    have eq : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hnum.le
    rw [eq]
    linarith
  have hn : (3:ℕ)^q.den = (2:ℕ)^q.num.toNat := by exact_mod_cast he
  have hx : 2 ∣ (3:ℕ)^q.den := hn.symm ▸ dvd_pow_self _ (by omega)
  exact (by decide : ¬ (2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hx)

/-- Incommensurable steps hit any interval modulo p, even after an arbitrary offset. -/
theorem rotate {a p : ℝ} (hp : 0 < p) (h : Irrational (a/p))
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) (ha : 0 ≤ a) :
    ∃ k r : ℕ, u + k*a < r*p ∧ r*p < u + k*a + v := by
  let : Fact (0 < p) := ⟨hp⟩
  have hd : DenseRange (fun k : ℕ => k • (a : AddCircle p)) :=
    (denseRange_zsmul_iff_nsmul (G := AddCircle p) (x := (a : AddCircle p))).mp (AddCircle.denseRange_zsmul_coe_iff.mpr h)
  have hpre : Dense (QuotientAddGroup.mk (s := AddSubgroup.zmultiples p) ⁻¹'
      Set.range (fun k : ℕ => k • (a : AddCircle p))) :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  obtain ⟨t,⟨k,hk⟩,hlt,hgt⟩ := hpre.exists_between (show -u-v < -u by linarith)
  change k • (a : AddCircle p) = (t : AddCircle p) at hk
  rw [← AddCircle.coe_nsmul] at hk
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hk)
  rw [zsmul_eq_mul,nsmul_eq_mul] at hi
  have hpos : 0 < (i:ℝ) * p := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha]
  have hnn : (0:ℤ) ≤ i := by exact_mod_cast (pos_of_mul_pos_left hpos hp.le).le
  have eq : (i.toNat : ℝ) = i := by exact_mod_cast Int.toNat_of_nonneg hnn
  exact ⟨k,i.toNat,by rw [eq]; linarith,by rw [eq]; linarith⟩

def s (j : ℕ) := 6+84*j
def e (j : ℕ) := s j+15
def N (j : ℕ) := 3^(e j) + 3^(s j) + 3

theorem hits (B : ℕ) : ∃ j r : ℕ, B ≤ j ∧ 3^e j < 2^r ∧ 2^r < N j := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have ih : Irrational (84*log 3/log 2) := by
    rw [mul_div_assoc]
    exact_mod_cast log_ratio.natCast_mul (m := 84) (by decide)
  let c : ℝ := 1 + 1/3^15
  have hc : 1 < c := by unfold c; norm_num
  obtain ⟨k,r,hk,hr⟩ := rotate h2 ih (e B * log 3) (log c)
    (by positivity) (log_pos hc) (by positivity)
  let j := B+k
  have he : (e j:ℝ) * log 3 = e B * log 3 + (k:ℝ)*(84*log 3) := by
    unfold j e s
    push_cast
    ring
  refine ⟨j,r,by unfold j; omega,?_,?_⟩
  · suffices (3:ℝ)^e j < 2^r by exact_mod_cast this
    rwa [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow, he]
  · have ht : (2:ℝ)^r < (3:ℝ)^e j*c := by
      have hc' : 0 < c := by linarith
      rwa [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) hc'.ne',
        log_pow, log_pow, he]
    have heq : (3:ℝ)^e j*c = 3^e j + 3^s j := by
      unfold c e
      rw [pow_add]
      ring
    rw [heq] at ht
    have hb : (2:ℕ)^r < 3^e j + 3^s j := by exact_mod_cast ht
    unfold N
    omega

section Lucas
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem strip {a k t : ℕ} (ht : t < 3) (h : ¬3 ∣ Nat.choose (a*3+t) k) :
    k%3 ≤ t ∧ ¬3 ∣ Nat.choose a (k/3) := by
  have H := mt (Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := a*3+t) (p := 3) (k := k) |>.dvd_iff (dvd_refl 3)).mpr h
  rw [show (a*3+t)%3=t by omega, show (a*3+t)/3=a by omega] at H
  constructor
  · by_contra! hk
    exact H (by rw [Nat.choose_eq_zero_of_lt hk, zero_mul]; exact dvd_zero _)
  · exact fun hd => H (dvd_mul_of_dvd_right hd _)

theorem stripZeros (i : ℕ) {a k : ℕ} (h : ¬3 ∣ Nat.choose (a*3^i) k) :
    ∃ j : ℕ, k = j * 3^i ∧ ¬3 ∣ Nat.choose a j := by
  induction i generalizing k with
  | zero => exact ⟨k,by simp,by simpa using h⟩
  | succ i ih =>
    rw [pow_succ,← mul_assoc] at h
    obtain ⟨hz,hk⟩ := strip (t:=0) (by decide) h
    obtain ⟨j,hj,ha⟩ := ih hk
    exact ⟨j,by rw [pow_succ,← mul_assoc,← hj]; omega,ha⟩

theorem digit {i a k t : ℕ} (hi : 0 < i) (ht : t < 3)
    (h : ¬3 ∣ Nat.choose (a * 3^i + t) k) :
    ∃ j l : ℕ, k = j*3^i + l ∧ l ≤ t ∧ ¬3 ∣ Nat.choose a j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [pow_succ,← mul_assoc] at h
  obtain ⟨hl,hk⟩ := strip ht h
  obtain ⟨j,hj,ha⟩ := stripZeros i hk
  exact ⟨j,k%3,by rw [pow_succ,← mul_assoc,← hj]; omega,hl,ha⟩

theorem support (j k : ℕ) (h : ¬3 ∣ Nat.choose (N j-1) k) :
    ∃ a b c : ℕ, a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 2 ∧ k = a*3^e j + b*3^s j + c := by
  have eq : N j-1 = (1*3^15+1)*3^s j+2 := by
    unfold N e
    rw [pow_add, add_mul, one_mul, one_mul, mul_comm (3^15)]
    omega
  rw [eq] at h
  obtain ⟨u,c,hk,hc,hu⟩ := digit (by unfold s; omega) (by decide) h
  obtain ⟨a,b,ha,hb,hd⟩ := digit (by decide) (by decide) hu
  have hle : a ≤ 1 := by
    by_contra! hgt
    exact hd (by rw [Nat.choose_eq_zero_of_lt hgt]; exact dvd_zero _)
  refine ⟨a,b,c,hle,hb,hc,?_⟩
  rw [hk,ha,e,pow_add]
  ring
end Lucas

/-- Fixed residues, despite the two unbounded ternary positions. -/
theorem periodic (m : ℕ) (h : 3^84 ≡ 1 [MOD m]) (j : ℕ) :
    3^s j ≡ 3^6 [MOD m] ∧ 3^e j ≡ 3^21 [MOD m] := by
  have hs : 3^s j ≡ 3^6 [MOD m] := by
    unfold s
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (Nat.ModEq.refl (3^6)).mul (h.pow j)
  exact ⟨hs,by rw [e,pow_add]; exact hs.mul (Nat.ModEq.refl (3^15))⟩

theorem residues (j : ℕ) :
    N j % 9 = 3 ∧ N j % 8 = 7 ∧ 5 ∣ N j ∧ 43 ∣ N j ∧
    5 ∣ 3^s j+1 ∧ 43 ∣ 3^s j+2 ∧ 3 ∣ 3^e j ∧ 3 ∣ 3^s j := by
  obtain ⟨a,b⟩ := periodic 5 (by decide) j
  obtain ⟨c,d⟩ := periodic 43 (by decide) j
  obtain ⟨u,v⟩ := periodic 8 (by decide) j
  have h₁ : 9 ∣ 3^s j := pow_dvd_pow 3 (show 2 ≤ s j by unfold s; omega)
  have h₂ : 9 ∣ 3^e j := pow_dvd_pow 3 (show 2 ≤ e j by unfold e; omega)
  unfold N
  refine ⟨by omega,?_,?_,?_,?_,?_,by omega,by omega⟩
  · change 3^e j + 3^s j + 3 ≡ 7 [MOD 8]
    exact ((v.add u).add (Nat.ModEq.refl 3)).trans (by decide)
  · exact Nat.modEq_zero_iff_dvd.mp (((b.add a).add (Nat.ModEq.refl 3)).trans (by decide))
  · exact Nat.modEq_zero_iff_dvd.mp (((d.add c).add (Nat.ModEq.refl 3)).trans (by decide))
  · exact Nat.modEq_zero_iff_dvd.mp ((a.add (Nat.ModEq.refl 1)).trans (by decide))
  · exact Nat.modEq_zero_iff_dvd.mp ((c.add (Nat.ModEq.refl 2)).trans (by decide))

theorem common_factor {n k p : ℕ} (hp : 1 < p) (hn : p ∣ n) (hk : p ∣ k) :
    ¬Nat.Coprime n k := by
  intro h
  have hd := Nat.dvd_gcd hn hk
  rw [h.gcd_eq_one,Nat.dvd_one] at hd
  omega

theorem blocked (j k : ℕ) (hl : 3 ≤ k) (hu : k+3 ≤ N j) (hc : Nat.Coprime (N j) k) :
    3 ∣ Nat.choose (N j-1) (k-1) := by
  by_contra hn
  obtain ⟨a,b,c,ha,hb,hd,hk⟩ := support j (k-1) hn
  obtain ⟨h9,_,h5,h43,h51,h432,he,hs⟩ := residues j
  have h3 : 3 ∣ N j := by omega
  have casesK : 3 ∣ k ∨ k = 3^s j + 1 ∨ k = 3^s j + 2 ∨
      N j - k = 3^s j + 1 ∨ N j - k = 3^s j + 2 := by
    clear * - ha hb hd hk hl hu he hs
    unfold N at *
    interval_cases a <;> interval_cases b <;> simp only [zero_mul,one_mul] at hk <;> omega
  rcases casesK with h | h | h | h | h
  · exact common_factor (by decide) h3 h hc
  · exact common_factor (by decide) h5 (h.symm ▸ h51) hc
  · exact common_factor (by decide) h43 (h.symm ▸ h432) hc
  · have hf : 5 ∣ k := by clear * - h51 h h5 hu; omega
    exact common_factor (by decide) h5 hf hc
  · have hf : 43 ∣ k := by clear * - h432 h h43 hu; omega
    exact common_factor (by decide) h43 hf hc

theorem nine (j k : ℕ) (hl : 3 ≤ k) (hu : k+3 ≤ N j) (hc : Nat.Coprime (N j) k) :
    9 ∣ Nat.choose (N j) k := by
  have h9 := (residues j).1
  have h3 : 3 ∣ N j := by omega
  have hco : Nat.Coprime 9 k := (hc.of_dvd_left h3).pow_left 2
  apply hco.dvd_of_dvd_mul_right
  have h := Nat.add_one_mul_choose_eq (N j-1) (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ N j by omega),Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  rw [← h]
  exact Nat.mul_dvd_mul h3 (blocked j k hl hu hc)

private theorem even_obstruction {z : ℕ} (hz : z % 8 = 6) : ¬IsPrimePow z := by
  intro h
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp h
  have hf : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (n := k) (by rw [he]; omega)
  have heq := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hf
  subst p
  have h2 : 2 ≤ k := by
    by_contra! hn
    rw [show k=1 by omega, pow_one] at he
    omega
  have hx : 4 ∣ z := by rw [← he]; exact pow_dvd_pow 2 h2
  omega

theorem no_pp (j : ℕ) : ¬IsPrimePow (N j) ∧ ¬IsPrimePow (N j-1) := by
  obtain ⟨h9,h8,h5,_⟩ := residues j
  constructor
  · intro h
    obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff _).mp h
    have h₁ : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (n := k) (by rw [he]; omega)
    have h₂ : 5 ∣ p := (show Nat.Prime 5 by decide).dvd_of_dvd_pow (n := k) (he.symm ▸ h5)
    have heq := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h₁
    rw [heq] at h₂
    exact (by decide : ¬ (5:ℕ) ∣ 3) h₂
  · exact even_obstruction (by clear * - h8; omega)

private theorem other_base {L a : ℕ} (hpp : IsPrimePow L)
    (hgt : 3^a < L) (hpow : L < 3^(a+1)) : ¬ 3 ∣ L.minFac := by
  intro hd
  have h1 : 1 ≤ 3^a := Nat.one_le_pow _ _ (by decide)
  have hp : Nat.Prime L.minFac := Nat.minFac_prime (by omega)
  have h := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
  have hx := hpp.minFac_pow_factorization_eq
  rw [h] at hx
  have ht : 3^a < 3^L.factorization 3 := by rw [hx]; exact hgt
  have hu : 3^L.factorization 3 < 3^(a+1) := by rw [hx]; exact hpow
  have ht' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp ht
  have hu' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hu
  omega

theorem fails (j m : ℕ) (hm : IsPrimePow m) (lo : 3^e j < m) (hi : m ≤ N j) :
    9 ∣ gcdCoprimeBand (N j) ∧ ¬ 9 ∣ N j * distinguishedPrime (N j) := by
  let S := {z : ℕ | z ≤ N j ∧ IsPrimePow z}
  have hb : BddAbove S := ⟨N j,fun _ hz => hz.1⟩
  have hmem : m ∈ S := ⟨hi,hm⟩
  let L := largestPrimePower (N j)
  have hL : L ∈ S := Nat.sSup_mem ⟨m,hmem⟩ hb
  have hgt : 3^e j < L := lt_of_lt_of_le lo (le_csSup hb hmem)
  have hle : L ≤ N j := hL.1
  have hpp : IsPrimePow L := hL.2
  have hbe : 2 ≤ soule (N j) := by
    have h₁ : L ≠ N j := fun h => (no_pp j).1 (h ▸ hpp)
    have h₂ : L ≠ N j-1 := fun h => (no_pp j).2 (h ▸ hpp)
    change 2 ≤ N j - L
    omega
  constructor
  · apply Finset.dvd_gcd
    intro k hk
    obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl,hu⟩ := Finset.mem_Ioo.mp hs
    exact nine j k (by omega) (by omega) hc
  · have hpow : L < 3^(e j+1) := by
      have hs := Nat.pow_lt_pow_right (by decide : 1 < 3) (show s j < e j by unfold e; omega)
      have he := Nat.lt_pow_self (n := e j) (by decide : 1 < 3)
      have ha : 15 ≤ e j := by unfold e; omega
      unfold N at hle
      rw [pow_succ]
      omega
    have hne := other_base hpp hgt hpow
    intro heq
    have h9 := (residues j).1
    have h₃ : N j ≡ 3 [MOD 9] := h9
    have hd := ((h₃.mul_right L.minFac).dvd_iff (dvd_refl _)).mp heq
    have hd' : 3 ∣ L.minFac := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd
    exact hne hd'

/-- The middle index witnesses actual band membership. The gcd is not the empty gcd. -/
theorem inhabited_band (j m : ℕ) (hm : IsPrimePow m) (lo : 3^e j < m) (hi : m ≤ N j) :
    gcdCoprimeBand (N j) ≠ 0 := by
  have hb : BddAbove {z : ℕ | z ≤ N j ∧ IsPrimePow z} := ⟨N j,fun _ hz => hz.1⟩
  have hm' : m ≤ largestPrimePower (N j) := le_csSup hb ⟨hi,hm⟩
  have h : N j + 1 < 2*largestPrimePower (N j) := by
    have hA : 3^(s j+1) ≤ 3^e j :=
      Nat.pow_le_pow_right (by decide) (by unfold e; omega)
    rw [pow_succ] at hA
    have hB : 2 ≤ 3^s j := by
      have := Nat.lt_pow_self (n := s j) (by decide : 1 < 3)
      have hs : 6 ≤ s j := by unfold s; omega
      omega
    have hN : N j = 3^e j + 3^s j + 3 := rfl
    omega
  let k := N j/2
  have hn : N j = k*2+1 := by have := (residues j).2.1; unfold k; omega
  have hc : Nat.Coprime (N j) k := by
    rw [hn, Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_left_add_left]
    exact (Nat.coprime_one_left k).gcd_eq_one
  unfold gcdCoprimeBand
  refine Finset.gcd_ne_zero_iff.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ?_,hc⟩,
    (Nat.choose_pos (by omega)).ne'⟩
  have h8 := (residues j).2.1
  unfold soule
  omega

theorem beyond (B : ℕ) : ∃ n : ℕ, B < n ∧ 2 < n ∧ Odd n ∧ ¬IsPrimePow n ∧
    gcdCoprimeBand n ≠ 0 ∧ 9 ∣ gcdCoprimeBand n ∧ ¬9 ∣ n * distinguishedPrime n ∧
    gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  obtain ⟨j,r,hj,hl,hu⟩ := hits B
  have ht : e j < 3^e j := Nat.lt_pow_self (by decide)
  have hje : j < e j := by unfold e s; omega
  have hr : 0 < r := by by_contra! h; rw [show r=0 by omega,pow_zero] at hl; omega
  have hm := (isPrimePow_nat_iff _).mpr ⟨2,r,Nat.prime_two,hr,rfl⟩
  obtain ⟨h₁,h₂⟩ := fails j _ hm hl hu.le
  have h8 := (residues j).2.1
  exact ⟨N j,by omega,by omega,Nat.odd_iff.mpr (by omega),(no_pp j).1,
    inhabited_band j _ hm hl hu.le,h₁,h₂, fun h => h₂ (h ▸ h₁)⟩

theorem infinite_failures :
    Set.Infinite {n : ℕ | 2 < n ∧ Odd n ∧ ¬IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
                          gcdCoprimeBand n ≠ n * distinguishedPrime n} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  obtain ⟨n,hn,h2,ho,hp,hb,_,_,hf⟩ := beyond B
  exact hn.not_ge (hB (show 2 < n ∧ Odd n ∧ ¬IsPrimePow n ∧ gcdCoprimeBand n ≠ 0 ∧
      gcdCoprimeBand n ≠ n * distinguishedPrime n from ⟨h2,ho,hp,hb,hf⟩))

/-- Syndetic recurrences in packets: a fixed stride d and a uniform waiting
bound C work from *every* nonnegative phase u, for an arbitrarily long packet.
Use a small return from below, then count turns before crossing. -/
theorem bursts {a p v : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hv : 0 < v)
    (ih : Irrational (a/p)) (L : ℕ) :
    ∃ d C : ℕ, 0 < d ∧ ∀ u : ℝ, 0 ≤ u → ∃ k ≤ C, ∀ i : ℕ, i ≤ L →
      ∃ r : ℕ, u + ((k+i*d : ℕ):ℝ)*a < r*p ∧
        r*p < u + ((k+i*d : ℕ):ℝ)*a + v := by
  have hl : 0 < (L:ℝ)+1 := by positivity
  have ht : 0 < min p (v/((L:ℝ)+1)) := lt_min hp (div_pos hv hl)
  obtain ⟨d,b,h₁,h₂⟩ := rotate hp ih 0 _ le_rfl ht ha
  let δ := b*p-d*a
  have hd : 0 < δ := by unfold δ; linarith
  have hsmall : δ < min p (v/((L:ℝ)+1)) := by unfold δ; linarith
  have hs := (lt_div_iff₀ hl).mp (hsmall.trans_le (min_le_right _ _))
  have hstep : 0 < d := by
    by_contra! h
    have bp : 0 < (b:ℝ)*p := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) ha]
    have bh : 1 ≤ b := by
      by_contra! hb
      rw [show b=0 by omega,Nat.cast_zero,zero_mul] at bp
      exact lt_irrefl _ bp
    have hx := hsmall.trans_le (min_le_left _ _)
    unfold δ at hx
    rw [show d=0 by omega,Nat.cast_zero,zero_mul] at hx
    have hb : (1:ℝ) ≤ b := by exact_mod_cast bh
    linarith [mul_le_mul_of_nonneg_right hb hp.le]
  refine ⟨d,(⌊p/δ⌋₊+1)*d,hstep,?_⟩
  intro u hu
  let m := ⌊u/p⌋₊
  have hlo : m*p ≤ u := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hu hp.le))
  have hhi : u < ((m:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  let x := u-m*p
  have h0 : 0 ≤ x := sub_nonneg.mpr hlo
  have hpx : x ≤ p := by unfold x; linarith
  let n := ⌊x/δ⌋₊
  have hn : n ≤ ⌊p/δ⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hpx hd.le)
  have low : n*δ ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg h0 hd.le))
  have high : x < ((n:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨(n+1)*d,Nat.mul_le_mul_right _ (Nat.succ_le_succ hn),?_⟩
  intro i hi
  refine ⟨m+(n+1+i)*b,?_⟩
  have ii : (i:ℝ)*δ ≤ (L:ℝ)*δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le
  have ip := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hd.le
  have hq : ((m+(n+1+i)*b : ℕ):ℝ)*p - (u + (((n+1)*d+i*d : ℕ):ℝ)*a) =
      ((n:ℝ)+1+i)*δ-x := by
    unfold δ x
    push_cast
    ring
  constructor <;> linarith only [hq,ii,low,high,ip,hs]

/-- Even after *arbitrary fixed subsampling* of the exponent index, whole
arithmetic progressions of failures with dyadic witnesses start within a
uniform number of samples. d,C depend on cadence and length, NOT on B.
No assertion of bounded gaps in n itself. -/
theorem every_cadence (q L : ℕ) (hq : 0 < q) :
    ∃ d C : ℕ, 0 < d ∧ ∀ B : ℕ, ∃ k ≤ C, ∀ i : ℕ, i ≤ L →
      let j := B+q*(k+i*d)
      (∃ r : ℕ, 3^e j < 2^r ∧ 2^r < N j) ∧ 2 < N j ∧ Odd (N j) ∧ ¬IsPrimePow (N j) ∧
        gcdCoprimeBand (N j) ≠ 0 ∧ gcdCoprimeBand (N j) ≠ N j * distinguishedPrime (N j) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have ih : Irrational (((84*q:ℕ):ℝ)*log 3/log 2) := by
    rw [mul_div_assoc]
    exact log_ratio.natCast_mul (by positivity)
  let c : ℝ := 1 + 1/3^15
  have hc : 1 < c := by unfold c; norm_num
  obtain ⟨d,C,hd,hh⟩ := bursts h2 (by positivity) (log_pos hc) ih L
  refine ⟨d,C,hd,fun B => ?_⟩
  obtain ⟨k,hk,H⟩ := hh (e B*log 3) (by positivity)
  refine ⟨k,hk,fun i hi => ?_⟩
  let j := B+q*(k+i*d)
  obtain ⟨r,hl,hu⟩ := H i hi
  have he : (e j:ℝ)*log 3 = e B*log 3 + ((k+i*d:ℕ):ℝ)*(((84*q:ℕ):ℝ)*log 3) := by
    unfold j e s
    push_cast
    ring
  rw [← he] at hl hu
  have lo : 3^e j < 2^r := by
    suffices (3:ℝ)^e j < 2^r by exact_mod_cast this
    rwa [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
  have upper : 2^r < N j := by
    have ht : (2:ℝ)^r < (3:ℝ)^e j*c := by
      have hc' : 0 < c := by linarith
      rwa [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) hc'.ne',
        log_pow, log_pow]
    have eq : (3:ℝ)^e j*c = 3^e j + 3^s j := by unfold c e; rw [pow_add]; ring
    rw [eq] at ht
    have hb : (2:ℕ)^r < 3^e j + 3^s j := by exact_mod_cast ht
    unfold N
    omega
  have hx : e j < 3^e j := Nat.lt_pow_self (by decide)
  have hr : 0 < r := by by_contra! h; rw [show r=0 by omega,pow_zero] at lo; omega
  have hm := (isPrimePow_nat_iff _).mpr ⟨2,r,Nat.prime_two,hr,rfl⟩
  have h8 := (residues j).2.1
  obtain ⟨h₁,h₂⟩ := fails j _ hm lo upper.le
  exact ⟨⟨r,lo,upper⟩,show 2 < N j by omega, Nat.odd_iff.mpr (show N j % 2 = 1 by omega),
    (no_pp j).1,inhabited_band j _ hm lo upper.le,fun h => h₂ (h ▸ h₁)⟩

end Chung.Packets
