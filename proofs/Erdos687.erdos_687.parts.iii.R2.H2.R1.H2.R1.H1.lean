import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1

/-!
# Proof of `Erdos687.erdos_687.parts.iii.R2.H2.R1.H2.R1.H1`

Proves `k₁ ≤ k₂` power-lifting `x ^ (k₁ + 1) ≤ B ^ k₁ → x ^ (k₂ + 1) ≤ B ^ k₂` (`1 ≤ k₁`, `1 ≤ x`)
and extracts `2 ≤ x` from the covering at `1`.
-/

private lemma pow_lift {x B k₁ k₂ : ℕ} (hx : 1 ≤ x) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂)
    (h : x ^ (k₁ + 1) ≤ B ^ k₁) : x ^ (k₂ + 1) ≤ B ^ k₂ := by
  have hpow : (x ^ (k₂ + 1)) ^ k₁ ≤ (B ^ k₂) ^ k₁ := by
    calc
      (x ^ (k₂ + 1)) ^ k₁ = x ^ (k₁ * k₂ + k₁) := by rw [← pow_mul]; congr 1; ring
      _ ≤ x ^ (k₁ * k₂ + k₂) := Nat.pow_le_pow_right hx (by omega)
      _ = (x ^ (k₁ + 1)) ^ k₂ := by rw [← pow_mul]; congr 1; ring
      _ ≤ (B ^ k₁) ^ k₂ := Nat.pow_le_pow_left h k₂
      _ = (B ^ k₂) ^ k₁ := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left hk₁.ne').mp hpow

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1_H2_R1.H1 := by
  intro hdyad k hk
  obtain ⟨J, hJ⟩ := hdyad k
  refine ⟨J, fun j hj x hx a hcov => ?_⟩
  have h1mem : 1 ∈ Finset.Icc 1 (2 ^ (12 * j)) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ (by norm_num)⟩
  obtain ⟨p, hpx, hp_prime, _⟩ := hcov 1 h1mem
  have hx2 : 2 ≤ x := hp_prime.two_le.trans hpx
  have hk_le : k ≤ 2 ^ (k + 1) :=
    (Nat.le_succ k).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k + 1)))
  exact hJ j hj x hx2 (pow_lift (by omega) hk hk_le hx) a hcov
