import OMAReductions.R_Erdos41_erdos_41_R1_H2_R1

/-!
# Erdős Problem 41 (`R1.H2.R1.H1`): dyadic `C = 2 ^ m` & disjoint shell-sum cardinality lower bound

The parent subgoal asks that for every `q ≥ 4`, `C > 0`, `b, u₀ : ℕ`, there exists `h : ℕ` such
that every `B₃`-set `S ⊆ [0, (q ^ (b + h + 1)) ^ 3]` having at least `q ^ j` elements in every
cubic shell `(8 * (q ^ j) ^ 3, (q ^ (j + 1)) ^ 3]` (`b ≤ j ≤ b + h`) has a scale `u ∈ [u₀, q ^ (b + h + 1)]`
with more than `C * u ^ 2` short differences `0 < p.2 - p.1 ≤ u ^ 3`.

We prove two exact structural facts:
1. **Disjoint shell cardinality bound**: since `q ≥ 4`, the shells `(8 * (q ^ j) ^ 3, (q ^ (j + 1)) ^ 3]`
   are strictly increasing and pairwise disjoint across `j ∈ Icc b (b + h)`, forcing
   `∑ j ∈ Finset.Icc b (b + h), q ^ j ≤ S.card`.
2. **Dyadic threshold `C = 2 ^ m`**: monotonicity in `C` reduces arbitrary `0 < C` to `2 ^ m`.
-/

namespace OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1

/-- Pairwise disjointness of the cubic shells `(8 * (q ^ j) ^ 3, (q ^ (j + 1)) ^ 3]` yields
`∑ j ∈ Finset.Icc b (b + h), q ^ j ≤ S.card`. -/
def H1 : Prop :=
  ∀ (q b h : ℕ) (S : Finset ℕ), 4 ≤ q →
    (∀ j : ℕ, b ≤ j → j ≤ b + h → q ^ j ≤
      (S.filter (fun x => 8 * (q ^ j) ^ 3 < x ∧ x ≤ (q ^ (j + 1)) ^ 3)).card) →
    ∑ j ∈ Finset.Icc b (b + h), q ^ j ≤ S.card

/-- Dyadic-threshold `B₃` multi-scale difference core with certified shell-sum lower bound. -/
def H2 : Prop :=
  ∀ q m b u₀ : ℕ, 4 ≤ q → ∃ h : ℕ, ∀ S : Finset ℕ,
    (∀ x ∈ S, x ≤ (q ^ (b + h + 1)) ^ 3) →
    Erdos41.NtupleCondition (S : Set ℕ) 3 →
    ∑ j ∈ Finset.Icc b (b + h), q ^ j ≤ S.card →
    (∀ j : ℕ, b ≤ j → j ≤ b + h → q ^ j ≤
      (S.filter (fun x => 8 * (q ^ j) ^ 3 < x ∧ x ≤ (q ^ (j + 1)) ^ 3)).card) →
    ∃ u : ℕ, u₀ ≤ u ∧ u ≤ q ^ (b + h + 1) ∧
      2 ^ m * u ^ 2 < ((S ×ˢ S).filter (fun p => p.1 < p.2 ∧ p.2 ≤ p.1 + u ^ 3)).card

theorem main : H1 → H2 → OMA.R_Erdos41_erdos_41_R1_H2_R1.H1 := by
  intro hshell hcore q C b u₀ hq _hC
  obtain ⟨h, hh⟩ := hcore q C b u₀ hq
  refine ⟨h, fun S hS_le hnt hdens => ?_⟩
  obtain ⟨u, hu0, hu_le, hdiff⟩ := hh S hS_le hnt (hshell q b h S hq hdens) hdens
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt (Nat.lt_two_pow_self (n := C))
  exact ⟨u, hu0, hu_le, lt_of_le_of_lt (Nat.mul_le_mul_right _ hC_le) hdiff⟩

end OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1
