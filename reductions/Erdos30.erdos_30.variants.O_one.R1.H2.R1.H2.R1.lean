import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1

namespace OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (M k : ℕ) (B : Finset ℕ), 1 ≤ k → M < 4 * k ^ 2 →
    B ⊆ Finset.Icc 1 M → IsSidon (B : Set ℕ) → B.card = 2 * k →
    4 * k ^ 2 ≤ M + 4 * k * (Nat.sqrt (2 * k) + 1) + 2 * k

def H2 : Prop :=
  ∃ c : ℕ, ∀ M k : ℕ, 441 ≤ k → M < 4 * k ^ 2 →
    4 * k ^ 2 ≤ M + 4 * k * (Nat.sqrt (2 * k) + 1) + 2 * k →
    (∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧ IsSidon (B : Set ℕ) ∧ B.card = 2 * k ∧
      1 ∈ B ∧ M ∈ B ∧
      2 * (B.filter (· ≤ M / 2)).card < 3 * k ∧
      2 * (B.filter (M / 2 < ·)).card < 3 * k ∧
      k < (B.filter (fun x ↦ M / 4 < x ∧ x ≤ 3 * M / 4)).card) →
    4 * k ^ 2 ≤ M + c * (2 * k)

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨c, hc⟩
  refine ⟨c, fun M k hk hM hB ↦ ?_⟩
  rcases hB with ⟨B, hBsub, hSid, hcard, hrest⟩
  have hlb := h1 M k B (by omega) hM hBsub hSid hcard
  exact hc M k hk hM hlb ⟨B, hBsub, hSid, hcard, hrest⟩

end OMA.R_Erdos30_erdos_30_variants_O_one_R1_H2_R1_H2_R1
