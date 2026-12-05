import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n q c : ℕ) (V : Finset ℕ) (f : ℕ → ℕ),
    (∀ d ∈ V, 1 ≤ d ∧ d ≤ n) →
    (∀ d ∈ V, (f d).Prime ∧ Nat.sqrt n < f d ∧ f d ∣ d) →
    (∀ p ∈ V.image f, (V.filter (fun d => f d = p)).card ≤ c * (4 * c + 1)) →
    2 * (V.card + 1) ≤ q * (V.image f).card * ((V.image f).card - 1) →
    (∀ d ∈ V, 1 ≤ d / f d ∧ d / f d ≤ Nat.sqrt n) ∧
    V.card ≤ (V.image f).card * (c * (4 * c + 1)) ∧
    2 ≤ (V.image f).card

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
        ∀ f : ℕ → ℕ,
          (∀ d ∈ V, (f d).Prime ∧ Nat.sqrt n < f d ∧ f d ∣ d) →
          (∀ d ∈ V, 1 ≤ d / f d ∧ d / f d ≤ Nat.sqrt n) →
          (∀ p ∈ V.image f, (V.filter (fun d => f d = p)).card ≤ c*(4*c+1)) →
          V.card ≤ (V.image f).card * (c * (4 * c + 1)) →
          2 ≤ (V.image f).card →
          2*(V.card+1) ≤ q*(V.image f).card*((V.image f).card-1) → False

theorem main : H1 → H2 →
    OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  intro δ hδ0 hδ1
  filter_upwards [h2 δ hδ0 hδ1] with n hn
  dsimp only at hn ⊢
  intro r hr1 hr2 V hV hy hC hVb hNV hHall hcrit f hf hfib hpair
  rcases h1 n ⌊(n : ℝ) ^ δ⌋₊ (⌊(n : ℝ) ^ δ⌋₊ / 4) V f
    (fun d hd => ⟨(hV d hd).1, (hV d hd).2.1⟩) hf hfib hpair with ⟨hquot, hpig, h2im⟩
  exact hn r hr1 hr2 V hV hy hC hVb hNV hHall hcrit f hf hquot hfib hpig h2im hpair

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
