import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1_H1_R1

open Finset

def H1 : Prop :=
  let P := ℚ × ℚ
  let det (p q r : P) := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
  let poly (S : Finset P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    0 ≤ det a b c * det a b d * det a c d * det b c d
  ∀ S : Finset P, S.card = 64 →
    (∀ W ⊆ S, W.card = 33 → ∃ V ⊆ W, V.card = 7 ∧ poly V) →
    ∀ B : Fin 4 → Finset P,
      (∀ i, B i ⊆ S ∧ ¬ ∃ W ⊆ B i, W.card = 7 ∧ poly W) →
      (∀ x ∈ S, 2 ≤ (univ.filter fun i => x ∈ B i).card) →
      (∀ i, (B i).card = 32) ∧ ∀ x ∈ S, (univ.filter fun i => x ∈ B i).card = 2

def H2 : Prop :=
  let P := ℚ × ℚ
  let det (p q r : P) := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
  let poly (S : Finset P) := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    0 ≤ det a b c * det a b d * det a c d * det b c d
  ∀ S : Finset P, S.card = 64 →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det a b c ≠ 0) →
    (∀ W ⊆ S, W.card = 33 → ∃ V ⊆ W, V.card = 7 ∧ poly V) →
    (¬ ∃ W ⊆ S, W.card = 8 ∧ poly W) →
    ∃ B : Fin 4 → Finset P,
      (∀ i, B i ⊆ S ∧ (B i).card = 32 ∧ ¬ ∃ W ⊆ B i, W.card = 7 ∧ poly W) ∧
      ∀ x ∈ S, (univ.filter fun i => x ∈ B i).card = 2

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1.H1 := by
  intro _ h2 S hSc hgp h33 hno8
  obtain ⟨B, hB, hcov⟩ := h2 S hSc hgp h33 hno8
  exact ⟨B, fun i => ⟨(hB i).1, (hB i).2.2⟩, fun x hx => le_of_eq (hcov x hx).symm⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H3_R3_H3_R1_H1_R1
