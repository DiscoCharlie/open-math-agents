import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H2_R1

open Finset Filter EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

def H1 : Prop :=
  (∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (¬ (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2 * q)) →
    4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      if n % 2 = 1 then 2 * n ^ 2 * (n - 1) else 2 * n ^ 3 - 3 * n ^ 2) →
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (¬ (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2 * q)) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
        else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4)

def H2 : Prop :=
  ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ², P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (¬ (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P ∧ P.card ≤ 2 * q)) →
    4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      if n % 2 = 1 then 2 * n ^ 2 * (n - 1) else 2 * n ^ 3 - 3 * n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H2_R1
