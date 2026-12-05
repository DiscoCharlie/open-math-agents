import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1

open SimpleGraph
open scoped commutatorElement

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A),
    Subgroup.closure ({a, b} : Set A) = ⊤ → a ≠ 1 → b ≠ 1 →
    Odd (Nat.card A) → ¬ Group.IsNilpotent A →
    a * b ≠ b * a ∧ Odd (orderOf a) ∧ 3 ≤ orderOf a ∧ Odd (orderOf b) ∧ 3 ≤ orderOf b

def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b : A),
    Subgroup.closure ({a,b} : Set A) = ⊤ → a ≠ 1 → b ≠ 1 → a ≠ b → Odd (Nat.card A) →
    a * b ≠ b * a → Odd (orderOf a) → 3 ≤ orderOf a → Odd (orderOf b) → 3 ≤ orderOf b →
    (∀ N : Subgroup A, N.Normal → IsMulCommutative N → N.index ≠ 11) →
    (∃ x y : commutator A, x * y ≠ y * x) →
    (∀ N : Subgroup A, N.Normal → N ≠ ⊤ →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → a ∉ N ∧ b ∉ N ∧ a⁻¹*b ∉ N) →
    (∀ N : Subgroup A, N.Normal →
      (∀ u ∈ N, ∀ v ∈ N, ∀ w ∈ N, Commute ⁅u,v⁆ w) → N.index ≠ 3) →
    ¬ Group.IsNilpotent A →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ (SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)))

theorem main : H1 → H2 →
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2
  intro A _ _ a b hgen ha hb hab hodd h11 hcomm hN1 hN3 hnil
  rcases h1 A a b hgen ha hb hodd hnil with ⟨hnc, hoa, h3a, hob, h3b⟩
  exact h2 A a b hgen ha hb hab hodd hnc hoa h3a hob h3b h11 hcomm hN1 hN3 hnil

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
