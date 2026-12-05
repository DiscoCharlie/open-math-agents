import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (n p : ℕ) (V : Finset ℕ), p.Prime → Nat.sqrt n < p →
    (∀ d ∈ V, 1 ≤ d ∧ d ≤ n) →
    (∀ d ∈ V, p ∣ d → 1 ≤ d / p ∧ d / p ≤ Nat.sqrt n) ∧
    (V.filter (fun d => p ∣ d)).card ≤ Nat.sqrt n

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let b := q/2
    let c := q/4
    ∀ r : ℕ, n^2 < r → r < (Icc 1 n).lcm id →
      let I := Icc (r+1) (r+n*q)
      let N := fun W : Finset ℕ => I.filter fun y => ∃ d ∈ W, d ∣ y
      ∀ V : Finset ℕ,
        (∀ d ∈ V, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
        (∃ y ∈ I, q < (V.filter (· ∣ y)).card) →
        (∀ C ⊆ I, C.card ≤ ⌊(n:ℝ)^(δ/4)⌋₊ → ∃ d ∈ V, ∀ x ∈ C, ¬ d ∣ x) →
        b*(4*b+1) < V.card →
        (N V).card + 1 = V.card →
        (∀ W ⊂ V, W.card ≤ (N W).card) →
        (∀ d ∈ V, N (V.erase d) = N V) →
        (∃ p : ℕ, p.Prime ∧ Nat.sqrt n < p ∧
          c*(4*c+1) < (V.filter (fun d => p ∣ d)).card ∧
          (V.filter (fun d => p ∣ d)).card ≤ Nat.sqrt n ∧
          ∀ d ∈ V, p ∣ d → 1 ≤ d / p ∧ d / p ≤ Nat.sqrt n) → False

theorem main : H1 → H2 →
    OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  intro δ hδ0 hδ1
  filter_upwards [h2 δ hδ0 hδ1] with n hn
  dsimp only at hn ⊢
  intro r hr1 hr2 V hV hy hC hVb hNV hHall hcrit hp_ex
  rcases hp_ex with ⟨p, hp, hpsq, hpc⟩
  rcases h1 n p V hp hpsq (fun d hd => ⟨(hV d hd).1, (hV d hd).2.1⟩) with ⟨hquot, hcard⟩
  exact hn r hr1 hr2 V hV hy hC hVb hNV hHall hcrit ⟨p, hp, hpsq, hpc, hcard, hquot⟩

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
