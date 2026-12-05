import OMAReductions.R_Erdos41_erdos_41_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos41.erdos_41.R1.H2.R1.H1.R1.H1`

Proves pairwise disjointness of the cubic shells `(8 * (q ^ j) ^ 3, (q ^ (j + 1)) ^ 3]` for
`q ≥ 4`, deducing `∑ j ∈ Finset.Icc b (b + h), q ^ j ≤ S.card`.
-/

theorem OMA.solution : OMA.R_Erdos41_erdos_41_R1_H2_R1_H1_R1.H1 := by
  intro q b h S hq hdens
  let shell : ℕ → Finset ℕ := fun j =>
    S.filter (fun x => 8 * (q ^ j) ^ 3 < x ∧ x ≤ (q ^ (j + 1)) ^ 3)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc b (b + h) : Set ℕ) shell := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [shell, Finset.mem_filter] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : q ^ (j₁ + 1) ≤ q ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
      have hcube : (q ^ (j₁ + 1)) ^ 3 ≤ (q ^ j₂) ^ 3 := Nat.pow_le_pow_left hpow 3
      omega
    · have hpow : q ^ (j₂ + 1) ≤ q ^ j₁ := Nat.pow_le_pow_right (by omega) hlt
      have hcube : (q ^ (j₂ + 1)) ^ 3 ≤ (q ^ j₁) ^ 3 := Nat.pow_le_pow_left hpow 3
      omega
  have hsub : (Finset.Icc b (b + h)).biUnion shell ⊆ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    exact (Finset.mem_filter.mp hxj).1
  calc
    ∑ j ∈ Finset.Icc b (b + h), q ^ j
      ≤ ∑ j ∈ Finset.Icc b (b + h), (shell j).card := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        exact hdens j hj.1 hj.2
    _ = ((Finset.Icc b (b + h)).biUnion shell).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card hsub
