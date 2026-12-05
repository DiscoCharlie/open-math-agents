import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2

open ComplexityTheory Turing

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1

def H1 : Prop :=
  ∀ n c e a : ℕ, 1 ≤ n → 2 ^ e ≤ n ^ c * a →
    (1 : ℚ) / (n : ℚ) ^ c ≤ (a : ℚ) / (2 : ℚ) ^ e

def H2 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ (f : List Bool → List Bool) (c : ℕ),
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
        2 ^ (n + coins.eval n) ≤ n ^ c *
          (Finset.univ.filter fun z : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
            let y := f (List.ofFn z.1)
            f (invert (n, y, List.ofFn z.2)) ≠ y).card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1 := by
  intro h1 h2
  dsimp only [H2, OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2.H1] at h2 ⊢
  rcases h2 with ⟨f, c, hpoly, hinv⟩
  refine ⟨f, c, hpoly, fun invert coins hinv_poly => ?_⟩
  rcases hinv invert coins hinv_poly with ⟨N, hN1, hN⟩
  refine ⟨N, fun n hn => h1 n c (n + coins.eval n) _ (le_trans hN1 hn) (hN n hn)⟩

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1
