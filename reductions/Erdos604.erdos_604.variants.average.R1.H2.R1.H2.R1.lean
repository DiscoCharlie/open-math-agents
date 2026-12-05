import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1

namespace OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  ∀ (n M : ℕ), 3 ≤ n → n < M ^ 2 → (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 →
    1 < Real.log (n : ℝ) ∧ 2 ≤ M ∧ M < n

def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², A.card = n →
    let M := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
    n < M ^ 2 → (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 →
    1 < Real.log (n : ℝ) → 2 ≤ M → M < n →
    (n : ℝ) ^ 2 ≤ (K : ℝ) * Real.log (n : ℝ) * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h2 with ⟨K, N, hK, hN3, hmain⟩
  refine ⟨K, N, hK, by omega, fun n hn A hA hlt hlog => ?_⟩
  rcases h1 n _ (by omega) hlt hlog with ⟨hlog1, hM2, hMn⟩
  exact hmain n hn A hA hlt hlog hlog1 hM2 hMn

end OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1_H2_R1
