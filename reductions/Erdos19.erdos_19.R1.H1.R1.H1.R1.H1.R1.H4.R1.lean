import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H4_R1

open scoped Classical

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (((∀ b ∈ L, b.card ≤ 4) ∧ 2 ≤ (L.filter fun b => b.card = 4).card) ∨
      ∃ b ∈ L, 5 ≤ b.card) →
    (∑ a ∈ L, a.card * (a.card - 1)) = 90 ∧ L.card ≤ 33

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card → L.card ≤ 33 → (∑ a ∈ L, a.card * (a.card - 1)) = 90 →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 6) →
    (((∀ b ∈ L, b.card ≤ 4) ∧ 2 ≤ (L.filter fun b => b.card = 4).card) ∨
      ∃ b ∈ L, 5 ≤ b.card) →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 L hsize hlin hcov hcore hgt hL3 hle6 hcase
  rcases h1 L hsize hlin hcov hL3 hcase with ⟨hsum, hle33⟩
  exact h2 L hsize hlin hcov hcore hgt hle33 hsum hL3 hle6 hcase

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H4_R1
