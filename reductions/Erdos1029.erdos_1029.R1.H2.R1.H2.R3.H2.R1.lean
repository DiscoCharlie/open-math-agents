import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ s : ℕ,
    let k := 2 * (2 * s + 1)
    let n := 0 * (k * 2 ^ (2 * s + 1))
    ∃ (m M K : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ i ∈ I, Γ i ⊆ I) ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) ∧
      (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
          p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M K : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (I : Finset (Fin K)) (E : Fin K → Finset (Fin M))
      (Γ : Fin K → Finset (Fin K)) (p x : Fin K → ℝ),
      1 ≤ M ∧ (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω) = 1 ∧
      (∀ i ∈ I, Γ i ⊆ I) ∧
      (∀ i ∈ I, 0 ≤ x i ∧ x i ≤ (1 : ℝ) / 2) ∧
      (∀ i ∈ I, p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j)) ∧
      (∀ i ∈ I, ∀ S ⊆ I, i ∉ S → Disjoint S (Γ i) →
        (∑ ω ∈ (E i).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω) ≤
          p i * (∑ ω ∈ (Finset.univ : Finset (Fin M)).filter (fun ω => ∀ j ∈ S, ω ∉ E j), w ω)) ∧
      (∀ ω : Fin M, (∀ i ∈ I, ω ∉ E i) →
        {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard ≤ m)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 a
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, fun s _ => h1 s⟩
  · obtain ⟨N, hN⟩ := h2 a ha
    refine ⟨N, fun s hs => ?_⟩
    obtain ⟨m, M, K, g, w, I, E, Γ, p, x, _, hw0, hwsum, hΓ, hx, hp, hcond, havoid⟩ := hN s hs
    exact ⟨m, M, K, g, w, I, E, Γ, p, x, hw0, by linarith, hΓ, hx, hp, hcond, havoid⟩

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3_H2_R1
