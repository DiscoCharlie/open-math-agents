import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Proof of `Erdos30.erdos_30.variants.O_one.R1.H1.R1.H1.R1.H1`

Proves `6 ≤ m`, `c < m`, and `¬ m.Prime` for squarefree `m` in a prime-power desert of width
`max c 1`, and shifts 0-indexed Sidon packings in `Finset.range` by `+ 1`.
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

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨max c 1, c, fun m hsf hdesert => ?_⟩
  have hm_ne0 : m ≠ 0 := hsf.ne_zero
  have hm_nprime : ¬ m.Prime := fun hp =>
    hdesert m le_rfl (Nat.le_add_right _ _) hp.isPrimePow
  have hm_ne1 : m ≠ 1 := by
    intro h1
    subst h1
    exact hdesert 2 (by omega) (by omega) Nat.prime_two.isPrimePow
  have hm_ne4 : m ≠ 4 := by
    intro h4
    subst h4
    have hu : IsUnit (2 : ℕ) := hsf 2 (by norm_num)
    norm_num at hu
  have hm6 : 6 ≤ m := by
    by_contra hlt
    have : m = 2 ∨ m = 3 ∨ m = 5 := by omega
    rcases this with rfl | rfl | rfl
    · exact hm_nprime Nat.prime_two
    · exact hm_nprime Nat.prime_three
    · exact hm_nprime Nat.prime_five
  have hcm : c < m := by
    by_contra hle
    push Not at hle
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    exact hdesert p hp_gt.le (by omega) hp_prime.isPrimePow
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := hc m hm6 hcm hsf hm_nprime hdesert
  refine ⟨A.image (· + 1), ?_, isSidon_image_add_one hA_sid, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ha' : a < m ^ 2 + c * m := Finset.mem_range.mp (hA_sub ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective A Nat.succ_injective, hA_card]
