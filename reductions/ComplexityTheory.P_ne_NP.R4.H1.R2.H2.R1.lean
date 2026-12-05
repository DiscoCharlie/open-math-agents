import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2

open ComplexityTheory Turing

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, k ≤ 2 ^ j ∧
    ∀ n e a : ℕ, 1 ≤ n → n ^ (2 ^ j) * a < 2 ^ e →
      (a : ℚ) / (2 : ℚ) ^ e < (1 : ℚ) / (n : ℚ) ^ k

def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∀ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) →
    (∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, ∀ n ≥ N,
        1 / (n : ℚ) ^ c ≤
          ((Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n, y, List.ofFn z.2)) ≠ y).card : ℚ) / (2 : ℚ) ^ (n + coins.eval n)) →
    ∃ g : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
        Nonempty (TM2ComputableInPolyTime enc id invert) →
        ∀ j : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
          n ^ (2 ^ j) * (Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := g (List.ofFn z.1)
            g (invert (n, y, List.ofFn z.2)) = y).card < 2 ^ (n + coins.eval n)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H2, OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H2] at h2 ⊢
  intro f c hpoly hweak
  rcases h2 f c hpoly hweak with ⟨g, hgpoly, hstrong⟩
  refine ⟨g, hgpoly, fun invert coins hinv_poly k => ?_⟩
  rcases h1 k with ⟨j, _, himp⟩
  rcases hstrong invert coins hinv_poly j with ⟨N, hN0, hN⟩
  refine ⟨N, hN0, fun n hn => himp n (n + coins.eval n) _ (by omega) (hN n hn)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H2_R1
