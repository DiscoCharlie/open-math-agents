import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R4_H1_R1
import Mathlib.NumberTheory.Bertrand

/-!
# Proof of `Erdos30.erdos_30.variants.O_one.R4.H1.R1.H1`

Uses Bertrand's postulate to rule out prime-power deserts for `1 ≤ k ≤ c`, and shifts
0-indexed Sidon packings in `Finset.range N` by `+ 1` into `Finset.Icc 1 N`.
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

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R4_H1_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨6 * c, c, fun k hk hdesert => ?_⟩
  have hck : c < k := by
    by_contra hle
    push_neg at hle
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * k) (by omega)
    exact hdesert p hp_gt.le (by omega) hp_prime.isPrimePow
  obtain ⟨A, hA_sub, hA_sid, hA_card⟩ := hc k hck hdesert
  refine ⟨A.image (· + 1), ?_, isSidon_image_add_one hA_sid, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    have ha' : a < (6 * k) ^ 2 + c * (6 * k) := Finset.mem_range.mp (hA_sub ha)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injective A Nat.succ_injective, hA_card]
