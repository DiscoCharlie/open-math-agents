import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (T : ℕ) (p : Fin T → ℝ),
    1 ≤ T → (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 →
    (0 < ∑ ω, p ω) ∧ ∀ x : ℝ, x * (∑ ω, p ω) = x

def H2 : Prop :=
  ∀ a K : ℕ, 1 ≤ a → ∃ t : ℕ, max 1 K ≤ t ∧
    let k := 2 * t
    let n := a * (k * 2 ^ t)
    ∃ (T : ℕ) (g : Fin T → SimpleGraph (Fin (2 * n))) (p : Fin T → ℝ),
      1 ≤ T ∧ (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
        (∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
          (g ω).IsClique (S : Set (Fin (2 * n))) ∨ (g ω)ᶜ.IsClique (S : Set (Fin (2 * n)))), p ω) ≤
          ((n : ℝ) / (2 * Real.exp 1 * (a : ℝ) * (2 : ℝ) ^ t) ^ k)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 a K ha
  obtain ⟨t, ht, T, g, p, hT1, hp0, hpsum, hbound⟩ := h2 a K ha
  rcases h1 T p hT1 hp0 hpsum with ⟨hpos, hmul1⟩
  refine ⟨t, ht, T, g, p, hp0, hpos, fun S hS => ?_⟩
  simpa only [hmul1] using hbound S hS

end OMA.R_Erdos1029_erdos_1029_R2_H1_R1_H2_R1_H2_R1
