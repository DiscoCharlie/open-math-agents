import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ p : Polynomial ℕ, 2 ≤ p.natDegree → ∀ n : ℕ, n ^ 2 ≤ p.eval n) ∧
  (∀ a b q d : ℕ, 0 < q →
    6 * |(a : ℤ) * (2 : ℤ) ^ d - (b : ℤ) * (q : ℤ)| < (q : ℤ) * (2 : ℤ) ^ d →
    |(a : ℚ) / (q : ℚ) - (b : ℚ) / (2 : ℚ) ^ d| < (1 : ℚ) / 6)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    2 ≤ p.natDegree →
    (∀ n : ℕ, n ^ 2 ≤ p.eval n) →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        6 * |((((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℤ) *
            (2 : ℤ) ^ (p.eval x.length) -
          ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℤ) *
            ((q.eval x.length : ℕ) : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 : ℤ) ^ (p.eval x.length)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨hdeg, hclear⟩
  intro p R hp hR
  rcases h2 p R hp (hdeg p hp) hR with ⟨q, G, hG, hall⟩
  refine ⟨q, G, hG, fun x => ?_⟩
  rcases hall x with ⟨hqpos, hlen, hint⟩
  exact ⟨hqpos, hlen, hclear _ _ (q.eval x.length) (p.eval x.length) hqpos hint⟩

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1_H2_R1
