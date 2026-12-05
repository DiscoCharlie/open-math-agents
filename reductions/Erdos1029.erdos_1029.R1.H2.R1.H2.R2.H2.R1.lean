import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ s : ℕ,
    let k := 2 * (2 * s + 1)
    let n := 0 * (k * 2 ^ (2 * s + 1))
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
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (p : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      1 ≤ M ∧ (∀ ω, 0 ≤ p ω) ∧ (∑ ω, p ω) = 1 ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), p ω) < ((m + 1 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, fun s _ => h1 s⟩
  · obtain ⟨N, hN⟩ := h2 a ha
    refine ⟨N, fun s hs => ?_⟩
    obtain ⟨m, M, g, p, B, _, hp0, hpsum, hunif, hcov, hlt⟩ := hN s hs
    refine ⟨m, M, g, p, B, hp0, by linarith, hunif, hcov, ?_⟩
    simpa only [hpsum, mul_one] using hlt

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1
