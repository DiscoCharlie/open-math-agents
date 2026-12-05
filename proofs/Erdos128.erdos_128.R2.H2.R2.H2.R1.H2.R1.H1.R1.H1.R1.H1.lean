import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro w hw1 hbal hind hL
  have hsum_split : (∑ p : Fin 8, w (Sum.inl p)) + (∑ t : Fin 8, w (Sum.inr t)) = 1 := by
    simpa [Fintype.sum_sum_type] using hw1
  have hR : 1 / 2 ≤ ∑ t : Fin 8, w (Sum.inr t) := by linarith
  have hR_expand : ∑ t : Fin 8, w (Sum.inr t) =
      (w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7)) +
      (w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6)) := by
    rw [Fin.sum_univ_eight]
    ring
  have hhalf : 1 / 4 ≤ w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) := by
    linarith
  refine ⟨hR, hhalf, fun z => ?_⟩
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
