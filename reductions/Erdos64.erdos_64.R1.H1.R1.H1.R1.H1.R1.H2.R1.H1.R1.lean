import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Function MulAction SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A],
    ¬ IsPGroup 2 (_root_.commutator A) →
    (∃ x y : A, x * y ≠ y * x) ∧ ¬ IsPGroup 2 (⊤ : Subgroup A) ∧ 3 ≤ Fintype.card A

def H2 : Prop :=
  ∀ (A : Type) [Group A] [Fintype A] (a b c : A),
    (∃ x y : A, x * y ≠ y * x) → ¬ IsPGroup 2 (⊤ : Subgroup A) → 3 ≤ Fintype.card A →
    (∀ N : Subgroup A, N.Normal → IsPGroup 2 N → N = ⊥) →
    ¬ IsPGroup 2 (_root_.commutator A) →
    (∀ w ∈ ({b * a, c * b, a * c} : Set A), ∀ j : ℕ, w ^ (2 ^ j) ≠ 1) →
    ¬ (∃ (B : Type) (_ : AddCommGroup B) (f : B ↪ A) (s t u : Bool) (i j l : B),
      ∀ x, a * f x = f ((if s then -x else x) + i) ∧ b * f x = f ((if t then -x else x) + j) ∧
        c * f x = f ((if u then -x else x) + l)) →
    ¬ (∃ (B S : Type) (_ : AddCommGroup B) (_ : Group S) (_ : DistribMulAction S B)
      (f : B ↪ A) (P Q R : S) (i j l : B), (∀ g : S, g ≠ 1 → Bijective (fun x : B => x - g • x)) ∧
      ∀ x, a * f x = f (P • x + i) ∧ b * f x = f (Q • x + j) ∧ c * f x = f (R • x + l)) →
    let K := SimpleGraph.fromRel (fun u v : Fin 4 × A =>
      (u.1 = 0 ∧ v.1 ≠ 0 ∧ v.2 = u.2) ∨ (u.1 = 1 ∧ v.1 = 2 ∧ v.2 = a * u.2) ∨
      (u.1 = 2 ∧ v.1 = 3 ∧ v.2 = b * u.2) ∨ (u.1 = 3 ∧ v.1 = 1 ∧ v.2 = c * u.2))
    K.Connected → ¬ K.IsBipartite → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 A _ _ a b c hnorm hcomm hord haff hsemi
  rcases h1 A hcomm with ⟨hnc, hntop, h3⟩
  exact h2 A a b c hnc hntop h3 hnorm hcomm hord haff hsemi

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
