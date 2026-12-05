import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1

open Filter

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∑ A ∈ K, A.card * (A.card - 1) = n * (n - 1)) ∧
    2 * K.card ≤ n * (n - 1)

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    (∑ A ∈ K, A.card * (A.card - 1) = n * (n - 1)) →
    2 * K.card ≤ n * (n - 1) →
    let S := K.filter (fun A => 3 ≤ A.card)
    ∀ c : S → Fin n,
      (∀ A B : S, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2
  filter_upwards [h2] with n hn
  intro K hK huniq
  rcases h1 n K (fun A hA => (hK A hA).1) huniq with ⟨hsum, hcard⟩
  exact hn K hK huniq hsum hcard

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R2_H1_R1_H2_R1
