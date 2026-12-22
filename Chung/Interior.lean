module

public import Chung.Cover
public import Chung.Lucas

/-! A ternary obstruction on the full interval [3, n-3], before cutting the band. -/

@[expose] public section

namespace Chung

theorem size_bounds {e s t : ℕ} (he : s < e) (hs : t < s) (ht : 2 ≤ t) :
    9 ≤ 3^t ∧ 3^t * 3 ≤ 3^s ∧ 3^s * 3 ≤ 3^e := by
  have step (a b : ℕ) (h : a < b) : 3^a * 3 ≤ 3^b := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  exact ⟨Nat.pow_le_pow_right (n := 3) (by decide) ht, step _ _ hs, step _ _ he⟩

theorem interior {e s t n k : ℕ} (he : s < e) (hs : t < s) (ht : 2 ≤ t)
    (ha : 3^e ≡ 2108293427 [MOD modulus]) (hb : 3^s ≡ 5333084969 [MOD modulus])
    (hc : 3^t ≡ 1118974569 [MOD modulus])
    (hn : n = 2*3^e + 3^s + 3^t + 3) (h3 : 3 ∣ n)
    (hk : 3 ≤ k) (hk' : k + 3 ≤ n) (hcop : n.Coprime k) :
    3 ∣ (n-1).choose (k-1) := by
  obtain ⟨h₀,h₁,h₂⟩ := size_bounds he hs ht
  by_contra h
  rw [show n-1 = 2*3^e + (3^s + (3^t + 2)) by omega] at h
  obtain ⟨i,hi,u,_,hu,hud⟩ := split_at 2 e (by omega) h
  rw [← one_mul (3^s)] at hud
  obtain ⟨j,hj,v,_,hv,hvd⟩ := split_at 1 s (by omega) hud
  rw [← one_mul (3^t)] at hvd
  obtain ⟨a,hh,l,hl,heq,_⟩ := split_at 1 t (by omega) hvd
  have key : k = i * 3^e + j * 3^s + a * 3^t + l + 1 := by omega
  have hl' : l ≤ 1 := by
    by_contra! hbig
    have hd (x d : ℕ) (hpos : d ≠ 0) : 3 ∣ x * 3^d :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 hpos) _
    have hx := dvd_add (dvd_add (hd i e (by omega)) (hd j s (by omega))) (hd a t (by omega))
    apply Nat.prime_three.coprime_iff_not_dvd.mp (hcop.of_dvd_left h3)
    rw [key, add_assoc _ l 1, show l + 1 = 3 by omega]
    exact dvd_add hx (dvd_refl _)
  rw [hn, key] at hcop
  rcases edge_of_coprime ha hb hc hi hj hh hl' hcop with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · simp only [zero_mul] at key
    omega
  · simp only [one_mul] at key
    omega

end Chung
