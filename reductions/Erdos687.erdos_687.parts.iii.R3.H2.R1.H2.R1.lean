import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3_H2_R1

open Filter

namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (ε : ℝ) (x b : ℕ), 0 < ε → 2 ≤ x →
    let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
    y ^ 19 < b ^ 10 → 2 ≤ y ∧ 2 ≤ b ∧ 2 ≤ primorial x

def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
    let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
    let P := primorial x
    2 ≤ y → 2 ≤ P →
    ∀ b : ℕ, 2 ≤ b → y ^ 19 < b ^ 10 → 2 * b + y < P →
      ∃ lam : ℕ → ℝ, lam 1 = 1 ∧
        (∀ n ∈ P.divisors, 1 < n → ∑ d ∈ n.divisors, lam d ≤ 0) ∧
        0 < (y : ℝ) * (∑ d ∈ P.divisors, lam d / (d : ℝ)) +
          ∑ d ∈ P.divisors, lam d *
            ((((Finset.Icc 1 y).filter (fun m => d ∣ b + m)).card : ℝ) - (y : ℝ) / (d : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1.H2 := by
  intro h1 h2 ε hε
  filter_upwards [h2 ε hε, Filter.eventually_ge_atTop 2] with x hx hx2
  dsimp only at hx ⊢
  intro b hlt hP
  rcases h1 ε x b hε hx2 hlt with ⟨hy2, hb2, hP2⟩
  exact hx hy2 hP2 b hb2 hlt hP

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R1_H2_R1
