import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1

open Finset Filter ComplexityTheory

namespace OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (f : ℕ × ℕ → ℕ) (N B h j : ℕ),
    let count := fun (v : Bool) =>
      ((range B).filter fun x => f (N, x) / 2 ^ h = 2 * j + Bool.toNat v).card
    count false + count true =
      ((range B).filter fun x => f (N, x) / 2 ^ (h + 1) = j).card ∧
    count false + count true ≤ B

def H2 : Prop :=
  ∀ f : ℕ × ℕ → ℕ, IsPolyTime f → ∀ p : Polynomial ℕ,
    ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧ ∀ᶠ n : ℕ in atTop,
      let A := p.eval n + 1
      let B := 2 ^ (A ^ 3 - A)
      let k := 2 * A ^ 2 + 1
      ∀ h < A ^ 3, ∀ j : ℕ,
        let q := b (2 ^ n, h, j)
        let count := fun (v : Bool) =>
          ((range B).filter fun x => f (2 ^ n, x) / 2 ^ h = 2 * j + Bool.toNat v).card
        1 ≤ ((range B).filter fun x => f (2 ^ n, x) / 2 ^ (h + 1) = j).card →
        count false + count true = ((range B).filter fun x => f (2 ^ n, x) / 2 ^ (h + 1) = j).card →
        (count q) ^ k ≤ 4 * (count (!q)) ^ k

theorem main : H1 → H2 →
    OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2
  intro f hf p
  rcases h2 f hf p with ⟨b, hb, hev⟩
  refine ⟨b, hb, ?_⟩
  filter_upwards [hev] with n hn
  dsimp only at hn ⊢
  intro h hh j
  have hsum := (h1 f (2 ^ n) (2 ^ ((p.eval n + 1) ^ 3 - (p.eval n + 1))) h j).1
  dsimp only at hsum
  by_cases h0 : ((range (2 ^ ((p.eval n + 1) ^ 3 - (p.eval n + 1)))).filter
      fun x => f (2 ^ n, x) / 2 ^ (h + 1) = j).card = 0
  · rw [h0] at hsum
    have hf0 : ((range (2 ^ ((p.eval n + 1) ^ 3 - (p.eval n + 1)))).filter
        fun x => f (2 ^ n, x) / 2 ^ h = 2 * j + Bool.toNat false).card = 0 := by omega
    have ht0 : ((range (2 ^ ((p.eval n + 1) ^ 3 - (p.eval n + 1)))).filter
        fun x => f (2 ^ n, x) / 2 ^ h = 2 * j + Bool.toNat true).card = 0 := by omega
    cases hb_val : b (2 ^ n, h, j)
    · rw [hf0, zero_pow (by positivity)]; exact Nat.zero_le _
    · rw [ht0, zero_pow (by positivity)]; exact Nat.zero_le _
  · exact hn h hh j (Nat.one_le_iff_ne_zero.mpr h0) hsum

end OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R1_H1_R2_H1_R1_H1_R1
