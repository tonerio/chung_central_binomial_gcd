module

public import Chung.Family
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! Counting the whole simplex of admissible exponent triples, not just a ray. -/

@[expose] public section
open Arxiv.«2612.11603»
namespace Chung

private theorem recover {n i j : ℕ} (a : 3^i ≤ n) (b : n < 3^i * 3)
    (c : 3^j ≤ n) (d : n < 3^j * 3) : i = j := by
  rw [← pow_succ] at b d
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (a.trans_lt d)
  have h' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (c.trans_lt b)
  omega

private theorem decode {e s t E S T : ℕ}
    (he : s < e) (hs : t < s) (ht : 2 ≤ t) (hE : S < E) (hS : T < S) (hT : 2 ≤ T)
    (h : 2*3^e + 3^s + 3^t + 3 = 2*3^E + 3^S + 3^T + 3) :
    e = E ∧ s = S ∧ t = T := by
  obtain ⟨ha,hb,hc⟩ := size_bounds he hs ht
  obtain ⟨hA,hB,hC⟩ := size_bounds hE hS hT
  have ee : e = E := recover (n := 2*3^e + 3^s + 3^t + 3)
    (by omega) (by omega) (by omega) (by omega)
  subst E
  have ss : s = S := recover (n := 3^s + 3^t) (by omega) (by omega) (by omega) (by omega)
  subst S
  exact ⟨rfl, rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) (show 3^t = 3^T by omega)⟩

/-- Stars and bars: i < j < k correspond to (i, j-i-1, k-j-1). -/
theorem simplex_count (B : ℕ) :
    ∃ S : Finset ℕ, S.card = (B+3).choose 3 ∧ ∀ n ∈ S,
      n < 3 ^ (212428 + 5887440*B) ∧ 2 < n ∧ Odd n ∧ ¬ IsPrimePow n ∧
        3 * n ∣ gcdCoprimeBand n ∧ gcdCoprimeBand n ≠ n * distinguishedPrime n := by
  let T := (Finset.range (B+3)).powersetCard 3
  let f (x : ↥T) := x.val.orderEmbOfFin (Finset.mem_powersetCard.mp x.property).2
  let g (x : ↥T) := 2 * 3 ^ (212427 + 5887440 * (f x 2 - 2)) +
    3 ^ (66 + 5887440 * (f x 1 - 1)) + 3 ^ (42 + 5887440 * f x 0) + 3
  have steps (x : ↥T) : f x 0 < f x 1 ∧ f x 1 < f x 2 ∧ f x 2 < B + 3 :=
    ⟨(f x).strictMono (by decide), (f x).strictMono (by decide),
      Finset.mem_range.mp ((Finset.mem_powersetCard.mp x.property).1
        (Finset.orderEmbOfFin_mem _ _ 2))⟩
  have unique : Function.Injective g := by
    intro x y h
    obtain ⟨a,b,_⟩ := steps x
    obtain ⟨c,d,_⟩ := steps y
    unfold g at h
    obtain ⟨he,hs,ht⟩ := decode (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) h
    have same : ⇑(f x) = ⇑(f y) := by
      funext i
      fin_cases i
      · exact (show f x 0 = f y 0 by omega)
      · exact (show f x 1 = f y 1 by omega)
      · exact (show f x 2 = f y 2 by omega)
    apply Subtype.ext
    exact (Finset.image_orderEmbOfFin_univ _ _).symm.trans
      ((congrArg (fun u : Fin 3 → ℕ => Finset.univ.image u) same).trans
        (Finset.image_orderEmbOfFin_univ _ _))
  refine ⟨T.attach.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ unique, Finset.card_attach]
    simp [T]
  intro n hn
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨a,b,c⟩ := steps x
  have row := family (f x 0) (f x 1 - f x 0 - 1) (f x 2 - f x 1 - 1)
  rw [show f x 0 + (f x 1 - f x 0 - 1) + (f x 2 - f x 1 - 1) = f x 2 - 2 by omega,
      show f x 0 + (f x 1 - f x 0 - 1) = f x 1 - 1 by omega] at row
  obtain ⟨h₂,ho,hp,_,hd,_,hne⟩ := row
  refine ⟨?_, h₂,ho,hp,hd,hne⟩
  obtain ⟨ha,hb,hc⟩ := size_bounds (e := 212427 + 5887440 * (f x 2 - 2))
    (s := 66 + 5887440 * (f x 1 - 1)) (t := 42 + 5887440 * f x 0)
    (by omega) (by omega) (by omega)
  have h := Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 212427 + 5887440 * (f x 2 - 2) + 1 ≤ 212428 + 5887440*B by omega)
  rw [pow_succ] at h
  unfold g
  omega

end Chung
