import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n K hcard huniq
  have hdisj : Set.PairwiseDisjoint (K : Set (Finset (Fin n))) (fun A => A.offDiag) := by
    intro A hA B hB hAB
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [Finset.mem_offDiag] at hpA hpB
    rcases huniq p.1 p.2 hpA.2.2 with ⟨C, _, hCu⟩
    have hAC : A = C := hCu A ⟨hA, hpA.1, hpA.2.1⟩
    have hBC : B = C := hCu B ⟨hB, hpB.1, hpB.2.1⟩
    exact hAB (hAC.trans hBC.symm)
  have hcov : K.biUnion (fun A => A.offDiag) = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, _, _, _, hne⟩; exact hne
    · intro hne
      rcases huniq i j hne with ⟨A, ⟨hA, hi, hj⟩, _⟩
      exact ⟨A, hA, hi, hj, hne⟩
  have hsum : ∑ A ∈ K, A.card * (A.card - 1) = n * (n - 1) := by
    have h1 : (K.biUnion (fun A => A.offDiag)).card = ∑ A ∈ K, A.offDiag.card :=
      Finset.card_biUnion hdisj
    rw [hcov] at h1
    have h2 : (Finset.univ : Finset (Fin n)).offDiag.card = n * (n - 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.add_sub_cancel]
    have h3 : ∀ A ∈ K, A.offDiag.card = A.card * (A.card - 1) := fun A _ => by
      rw [Finset.offDiag_card]
      cases h : A.card with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.add_sub_cancel]
    rw [h2, Finset.sum_congr rfl h3] at h1
    exact h1.symm
  refine ⟨hsum, ?_⟩
  calc 2 * K.card = ∑ _A ∈ K, 2 := by simp [mul_comm]
    _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          refine Finset.sum_le_sum fun A hA => ?_
          have h2 : 2 ≤ A.card := hcard A hA
          have h1 : 1 ≤ A.card - 1 := by omega
          nlinarith
    _ = n * (n - 1) := hsum
