import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H2_R1

open Finset Filter EuclideanGeometry
open scoped Classical BigOperators EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨N, hN4, hN⟩
  refine eventually_atTop.mpr ⟨N, fun n hn P hP hconv hheavy hnocore => ?_⟩
  have hnat := hN n hn P hP hconv hheavy hnocore
  have hsum_cast : ((∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 : ℕ) : ℝ) =
      ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 := by
    push_cast
    rfl
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte] at hnat ⊢
    have hnatR : (4 : ℝ) * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) ≤
        ((2 * n ^ 2 * (n - 1) : ℕ) : ℝ) := by
      rw [← hsum_cast]
      exact_mod_cast hnat
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hrhs : ((2 * n ^ 2 * (n - 1) : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
      push_cast [hsub]
      ring
    linarith
  · simp only [hodd, ↓reduceIte] at hnat ⊢
    have hnatR : (4 : ℝ) * (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) ≤
        ((2 * n ^ 3 - 3 * n ^ 2 : ℕ) : ℝ) := by
      rw [← hsum_cast]
      exact_mod_cast hnat
    have hle : 3 * n ^ 2 ≤ 2 * n ^ 3 := by nlinarith
    have hrhs : ((2 * n ^ 3 - 3 * n ^ 2 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    linarith
