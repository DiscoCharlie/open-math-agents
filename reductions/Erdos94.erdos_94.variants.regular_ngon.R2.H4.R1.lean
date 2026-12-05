import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1

open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  (∀ (m : ℕ) (P : Finset ℝ²), 2 ≤ m → P.card = 2 * m → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤ 4 * m ^ 3 - 3 * m ^ 2) →
  ∀ P : Finset ℝ², Even P.card → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
      (P.card : ℝ) ^ 3 / 2 - 3 * (P.card : ℝ) ^ 2 / 4

def H2 : Prop :=
  ∀ (m : ℕ) (P : Finset ℝ²), 2 ≤ m → P.card = 2 * m → ConvexIndep (P : Set ℝ²) →
    ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤ 4 * m ^ 3 - 3 * m ^ 2

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2.H4 := fun h1 h2 => h1 h2

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1
