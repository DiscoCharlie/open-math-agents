import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Proof of `Erdos30.erdos_30.variants.O_one.R1.H1.R1.H2.R1.H1`

Proves `12 ≤ m`, `c < m`, and `¬ IsPrimePow m` for non-squarefree `m` in a prime-power desert
of width `max c 2`, and shifts 0-indexed Sidon packings in `Finset.range` by `+ 1`.
-/

private lemma isSidon_image_add_one {A : Finset ℕ} (hS : IsSidon (A : Set ℕ)) :
    IsSidon ((A.image (· + 1) : Finset ℕ) : Set ℕ) := by
  intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha₁ hb₁ ha₂ hb₂
  rcases ha₁ with ⟨a₁', ha₁', rfl⟩
  rcases hb₁ with ⟨b₁', hb₁', rfl⟩
  rcases ha₂ with ⟨a₂', ha₂', rfl⟩
  rcases hb₂ with ⟨b₂', hb₂', rfl⟩
  have hsum' : a₁' + a₂' = b₁' + b₂' := by omega
  rcases hS a₁' ha₁' b₁' hb₁' a₂' ha₂' b₂' hb₂' hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma squarefree_six : Squarefree (6 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p * p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have : p = 2 := by nlinarith
  subst this; norm_num at hdvd

private lemma squarefree_ten : Squarefree (10 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hle : p * p ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p ≤ 3 := by nlinarith
  have : p = 2 ∨ p = 3 := by omega
  rcases this with rfl | rfl <;> norm_num at hdvd

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨max c 2, c, fun m hnsf hdesert => ?_⟩
  have hm_npp : ¬ IsPrimePow m := hdesert m le_rfl (Nat.le_add_right _ _)
  have hm12 : 12 ≤ m := by
    by_contra hlt
    have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
        m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hdesert 2 (by omega) (by omega) Nat.prime_two.isPrimePow
    · exact hnsf squarefree_one
    · exact hm_npp Nat.prime_two.isPrimePow
    · exact hm_npp Nat.prime_three.isPrimePow
    · exact hm_npp (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num))
    · exact hm_npp Nat.prime_five.isPrimePow
    · exact hnsf squarefree_six
    · exact hm_npp (by norm_num : Nat.Prime 7).isPrimePow
    · exact hm_npp (by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]; exact Nat.prime_two.isPrimePow.pow (by norm_num))
    · exact hm_npp (by rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact Nat.prime_three.isPrimePow.pow (by norm_num))
    · exact hnsf squarefree_ten
    · exact hm_npp (by norm_num : Nat.Prime 11).isPrimePow
  have hcm : c < m := by
    by_contra hle
    push Not at hle
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    exact hdesert p hp_gt.le (by omega) hp_prime.isPrimePow
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := hc m hm12 hcm hnsf hm_npp hdesert
  refine ⟨A.image (· + 1), ?_, isSidon_image_add_one hA_sid, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ha' : a < m ^ 2 + c * m := Finset.mem_range.mp (hA_sub ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective A Nat.succ_injective, hA_card]
