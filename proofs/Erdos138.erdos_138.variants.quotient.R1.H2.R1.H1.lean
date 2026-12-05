import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1

/-!
# Proof of `Erdos138.erdos_138.variants.quotient.R1.H2.R1.H1`

Uses `coloring_restrict_avoid` to lift any `M ≤ 2 ^ (M + 1)` to dyadic blowup factors and
enforces `2 ≤ k` by taking `max K 2`.
-/

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R1.H1 := by
  intro hdyad M
  obtain ⟨K, hK⟩ := hdyad M
  refine ⟨max K 2, fun k hk hc => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left K 2) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hk
  obtain ⟨c', hc'⟩ := hK k hkK hk2 hc
  have hM_le : M * Erdos138.W k ≤ 2 ^ (M + 1) * Erdos138.W k :=
    Nat.mul_le_mul_right _
      ((Nat.le_succ M).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := M + 1))))
  exact OMA.R_Erdos138_erdos_138_variants_quotient_R1.coloring_restrict_avoid hM_le c' hc'
