import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1

open Finset Filter EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

def H1 : Prop :=
  ∀ (n q : ℕ) (P : Finset ℝ²) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ),
    P.card = n → 1048576 ≤ q → 0 < c → (∀ x y, dist (f x) (f y) = c * dist x y) →
    (Erdos94.regularNGon q).image f ⊆ P → P.card ≤ 2 * q →
    (1048576 ≤ n ∧ q ≤ n ∧ n ≤ 2 * q) ∧
    (4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      (if n % 2 = 1 then 2 * n ^ 2 * (n - 1) else 2 * n ^ 3 - 3 * n ^ 2) →
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 ≤
        (if n % 2 = 1 then (n : ℝ) ^ 2 * ((n : ℝ) - 1) / 2
          else (n : ℝ) ^ 3 / 2 - 3 * (n : ℝ) ^ 2 / 4))

def H2 : Prop :=
  ∀ (n : ℕ) (P : Finset ℝ²), 1048576 ≤ n → P.card = n → ConvexIndep (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    (∃ (q : ℕ) (f : ℝ² →ᵃ[ℝ] ℝ²) (c : ℝ), 1048576 ≤ q ∧ q ≤ n ∧ n ≤ 2 * q ∧
      0 < c ∧ (∀ x y, dist (f x) (f y) = c * dist x y) ∧
      (Erdos94.regularNGon q).image f ⊆ P) →
    4 * ∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 ≤
      if n % 2 = 1 then 2 * n ^ 2 * (n - 1) else 2 * n ^ 3 - 3 * n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1.H1 := by
  intro h1 h2 n P hP hconv hheavy hcore
  rcases hcore with ⟨q, f, c, hq, hc, hsim, hsub, hle2q⟩
  rcases h1 n q P f c hP hq hc hsim hsub hle2q with ⟨⟨hn, hqn, hn2q⟩, hcast⟩
  exact hcast (h2 n P hn hP hconv hheavy ⟨q, f, c, hq, hqn, hn2q, hc, hsim, hsub⟩)

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1
