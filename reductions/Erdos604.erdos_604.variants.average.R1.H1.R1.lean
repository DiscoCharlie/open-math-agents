import OMAReductions.R_Erdos604_erdos_604_variants_average_R1

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1

def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K → (0 : ℝ) < (K : ℝ)

def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, 2 ≤ n → ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    (Real.log n).sqrt < (M : ℝ) + 1 → M ^ 2 ≤ n →
    (n : ℝ) ≤ (K : ℝ) * (Real.log n).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨K, hK, hev⟩
  refine ⟨(K : ℝ), h1 K hK, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
  exact hn hn2

end OMA.R_Erdos604_erdos_604_variants_average_R1_H1_R1
