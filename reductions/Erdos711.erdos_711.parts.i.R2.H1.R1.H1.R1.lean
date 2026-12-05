import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H1_R1

open Filter

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1

def H1 : Prop :=
  (∀ (m L d : ℕ), 1 ≤ d →
    (L - 1) / d ≤ ((Finset.Ioo m (m + L)).filter (fun a => d ∣ a)).card) ∧
  (∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → n ≤ ⌊(n : ℝ) ^ (1 + ε)⌋₊)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let L := ⌊(n : ℝ) ^ (1 + ε)⌋₊
    1 ≤ n → n ≤ L →
    ∀ m : ℕ, ∀ S : Finset (Fin n),
      S.Nonempty →
      (∀ i ∈ S, (L - 1) / n ≤ ((Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a)).card) →
      (∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ (i.val + 1) → p ≤ Nat.sqrt n) →
      (L - 1) / n < S.card →
      S.card ≤ (S.biUnion (fun i =>
        (Finset.Ioo m (m + L)).filter (fun a => (i.val + 1) ∣ a))).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1.H1 := by
  intro h1 h2 ε hε
  rcases h1 with ⟨hfib, hLge⟩
  filter_upwards [h2 ε hε, Filter.eventually_ge_atTop 1] with n hn hn1
  dsimp only at hn ⊢
  intro m S hsmooth hcard
  have hne : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hcard)
  have hfibS : ∀ i ∈ S, (⌊(n : ℝ) ^ (1 + ε)⌋₊ - 1) / n ≤
      ((Finset.Ioo m (m + ⌊(n : ℝ) ^ (1 + ε)⌋₊)).filter (fun a => (i.val + 1) ∣ a)).card := by
    intro i _
    have h1 := hfib m ⌊(n : ℝ) ^ (1 + ε)⌋₊ (i.val + 1) (by omega)
    have h2 : (⌊(n : ℝ) ^ (1 + ε)⌋₊ - 1) / n ≤ (⌊(n : ℝ) ^ (1 + ε)⌋₊ - 1) / (i.val + 1) :=
      Nat.div_le_div_left (Nat.succ_le_of_lt i.isLt) (Nat.succ_pos i.val)
    exact le_trans h2 h1
  exact hn hn1 (hLge ε hε n hn1) m S hne hfibS hsmooth hcard

end OMA.R_Erdos711_erdos_711_parts_i_R2_H1_R1_H1_R1
