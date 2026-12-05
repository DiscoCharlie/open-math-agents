import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H3_R1

open scoped Classical

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    L.card + 2 * (L.filter fun b => b.card = 3).card = 40 ∧
      (L.filter fun b => b.card = 3).card ≤ 13

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    L.card + 2 * (L.filter fun b => b.card = 3).card = 40 →
    (L.filter fun b => b.card = 3).card ≤ 13 →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 L hge2 hinter hcov hS hcard h3 hle4 h4
  rcases h1 L hge2 hle4 h4 hinter hcov with ⟨heq, hle13⟩
  exact h2 L hge2 hinter hcov heq hle13 hS hcard h3 hle4 h4

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H3_R1
