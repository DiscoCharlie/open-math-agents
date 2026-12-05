import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  intro w hw1 hind hL
  have hsum_split : (∑ p : Fin 8, w (Sum.inl p)) + (∑ t : Fin 8, w (Sum.inr t)) = 1 := by
    simpa [Fintype.sum_sum_type] using hw1
  have hR : (∑ t : Fin 8, w (Sum.inr t)) < 1 / 2 := by linarith
  have hpig : ∃ p : Fin 8, 1 / 16 < w (Sum.inl p) := by
    by_contra hall
    push_neg at hall
    have hle : ∑ p : Fin 8, w (Sum.inl p) ≤ ∑ _p : Fin 8, (1 / 16 : ℝ) :=
      Finset.sum_le_sum fun p _ => hall p
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    norm_num at hle
    linarith
  refine ⟨hR, hpig, fun z => ?_⟩
  have hirr : ∀ x : Fin 8 ⊕ Fin 8, ¬ (match x, x with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))) := by
    intro x
    rcases x with p | p <;> fin_cases p <;> decide
  have h1 := hind {z} (by
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    exact hirr z)
  simpa using h1
