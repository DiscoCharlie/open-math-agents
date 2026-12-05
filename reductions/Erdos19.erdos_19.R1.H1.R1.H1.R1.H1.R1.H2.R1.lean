import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 3) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    L.card + 2 * (L.filter fun b => b.card = 3).card = 45 ∧
      (L.filter fun b => b.card = 3).card ≤ 15

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    L.card + 2 * (L.filter fun b => b.card = 3).card = 45 →
    (L.filter fun b => b.card = 3).card ≤ 15 →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 L hge2 hinter hcov hS hcard h3 hle3
  rcases h1 L hge2 hle3 hinter hcov with ⟨heq, hle15⟩
  exact h2 L hge2 hinter hcov heq hle15 hS hcard h3 hle3

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H2_R1
