import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2

open SimpleGraph Finset
open scoped BigOperators

namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s)
    let n := 0 * (k * 2 ^ (2 * s))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
        ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)

def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
        ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact h1
  · exact h2 a ha

end OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1
