import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R2_H4_R1.H1 := by
  intro hmain P heven hconv
  rcases heven with ⟨m, hm⟩
  have hcard : P.card = 2 * m := by omega
  rcases m with _ | _ | m
  · have hP0 : P = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hP0
    simp [distanceSet]
  · have hP2 : P.card = 2 := by omega
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP2
    have hoff : ({a, b} : Finset ℝ²).offDiag = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl | rfl, rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hne rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inr rfl, hab⟩
        · exact ⟨Or.inr rfl, Or.inl rfl, hab.symm⟩
    have hds : distanceSet ({a, b} : Finset ℝ²) = {dist a b} := by
      unfold distanceSet
      rw [hoff]
      simp [dist_comm]
    have hdm : distanceMultiplicity ({a, b} : Finset ℝ²) (dist a b) = 1 := by
      unfold distanceMultiplicity
      rw [hoff]
      have hfilt : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)).filter
          (fun pair => dist pair.1 pair.2 = dist a b) = {(a, b), (b, a)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro (rfl | rfl)
        · rfl
        · exact dist_comm b a
      rw [hfilt, Finset.card_pair]
      intro h
      exact hab (congrArg Prod.fst h)
    rw [hds, Finset.sum_singleton, hdm, hP2]
    norm_num
  · have hm2 : 2 ≤ m + 2 := by omega
    have hnat := hmain (m + 2) P hm2 hcard hconv
    have hsum_cast : ((∑ u ∈ distanceSet P, (distanceMultiplicity P u) ^ 2 : ℕ) : ℝ) =
        ∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2 := by
      push_cast
      rfl
    have hle : 3 * (m + 2) ^ 2 ≤ 4 * (m + 2) ^ 3 := by nlinarith
    have hnatR : (∑ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ^ 2) ≤
        ((4 * (m + 2) ^ 3 - 3 * (m + 2) ^ 2 : ℕ) : ℝ) := by
      rw [← hsum_cast]
      exact_mod_cast hnat
    rw [Nat.cast_sub hle] at hnatR
    have hrhs : (P.card : ℝ) ^ 3 / 2 - 3 * (P.card : ℝ) ^ 2 / 4 =
        ((4 * (m + 2) ^ 3 : ℕ) : ℝ) - ((3 * (m + 2) ^ 2 : ℕ) : ℝ) := by
      rw [hcard]
      push_cast
      ring
    linarith
