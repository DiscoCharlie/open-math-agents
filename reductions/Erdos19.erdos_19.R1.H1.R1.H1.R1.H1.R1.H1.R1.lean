import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∑ a ∈ L, a.card * (a.card - 1) = n * (n - 1)

def H2 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (n = 8 ∨ n = 9) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ∑ a ∈ L, a.card * (a.card - 1) = n * (n - 1) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    n < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card + 4 ≤ n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n L hn hge2 hinter hcov hS hcard h3 hmax
  exact h2 n L hn hge2 hinter hcov (h1 n L hinter hcov) hS hcard h3 hmax

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H1_R1_H1_R1
