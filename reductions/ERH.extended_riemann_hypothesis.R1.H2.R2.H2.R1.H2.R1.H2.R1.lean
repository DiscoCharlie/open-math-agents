import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1

open Complex NumberField

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K], 1 ≤ Module.finrank ℚ K) ∧
  (∀ L : ℕ, ∃ r : ℕ, L ≤ 2 ^ r)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 1 ≤ Module.finrank ℚ K →
    let T := fun w : ℂ => (2 + w) / (1 - w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1 - w) ^ d * ((T w - 1) * dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∀ m q : ℕ, 3 ≤ q → 2 ≤ m → q + 1 < m * (q - 2) → ∀ r : ℕ, ∃ n : ℕ, 2 ^ r ≤ n ∧
      let l := (n + 1) ^ 2 + 2
      let D := l * (n + 1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖ * (i : ℝ)
      ∀ j ∈ Finset.Icc (-(D : ℤ)) D, ∀ k ∈ Finset.Icc (0 : ℤ) D,
        let v : ℂ := ⟨(j : ℝ) / D, (k : ℝ) / D⟩
        (q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) + ((D : ℤ) - j) ^ 2 + k ^ 2 < 0 →
          ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) < ‖v‖ →
          ‖v‖ ≤ (m : ℝ) / (m + 1) →
          1 / ((n : ℝ) + 1) + 2 * B / (D : ℝ) < ‖∑ i ∈ Finset.range l, a i * v ^ i‖

theorem main : H1 → H2 →
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K _ _
  rcases h1 with ⟨hdeg, hdyad⟩
  dsimp only
  intro m q hq hm hmq L
  rcases hdyad L with ⟨r, hr⟩
  have hspec := h2 K (hdeg K)
  dsimp only at hspec
  rcases hspec m q hq hm hmq r with ⟨n, hn, hbody⟩
  exact ⟨n, le_trans hr hn, hbody⟩

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1
