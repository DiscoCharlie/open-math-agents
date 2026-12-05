import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1_H4_R1

private lemma mod256_compress : ∀ t : Fin 64,
    (4 * t.val + 3) % 16 ≠ 3 →
    (4 * t.val + 3) % 32 ≠ 11 → (4 * t.val + 3) % 32 ≠ 23 →
    (4 * t.val + 3) ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) →
    27 ≤ 4 * t.val + 3 ∧ (4 * t.val + 3) ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro n hn h4 h16 h32 h256
  let t : Fin 64 := ⟨(n % 256) / 4, by omega⟩
  have hteq : 4 * t.val + 3 = n % 256 := by dsimp [t]; omega
  have ht16 : (4 * t.val + 3) % 16 ≠ 3 := by
    have h1 : (4 * t.val + 3) % 16 = n % 16 := by omega
    rw [h1]
    intro heq
    exact h16 (by simp [heq])
  have ht32a : (4 * t.val + 3) % 32 ≠ 11 := by
    have h1 : (4 * t.val + 3) % 32 = n % 32 := by omega
    rw [h1]
    intro heq
    exact h32 (by simp [heq])
  have ht32b : (4 * t.val + 3) % 32 ≠ 23 := by
    have h1 : (4 * t.val + 3) % 32 = n % 32 := by omega
    rw [h1]
    intro heq
    exact h32 (by simp [heq])
  have ht256 : (4 * t.val + 3) ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) := by
    rwa [hteq]
  have hres := mod256_compress t ht16 ht32a ht32b ht256
  rw [hteq] at hres
  exact ⟨by omega, hres.2⟩
