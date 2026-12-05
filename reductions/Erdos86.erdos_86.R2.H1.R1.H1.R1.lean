import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1

namespace OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1

open Filter SimpleGraph Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (ε : ℝ) (n e : ℕ), 0 < ε → 2 ≤ n →
    (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (e : ℝ) →
    1 ≤ e ∧ 1 < 2 * (e : ℝ) / (2 : ℝ) ^ n

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 13 / 100 → ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →
      let dbar : ℝ := 2 * (H.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n
      let V : ℝ := ∑ v : Fin n → Bool, ((H.degree v : ℝ) - dbar) ^ 2
      1 ≤ H.edgeSet.ncard → 1 < dbar →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (H.edgeSet.ncard : ℝ) < (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) →
      V < (ε / 2) * (n : ℝ) ^ 2 * (2 : ℝ) ^ n →
      cycleGraph 4 ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R2_H1_R1.H1 := by
  intro h1 h2 ε hε hεup
  filter_upwards [h2 ε hε hεup] with n ⟨hn2, hn⟩ H hH
  dsimp only
  intro hlo hhi hV
  rcases h1 ε n H.edgeSet.ncard hε hn2 hlo with ⟨he1, hd1⟩
  exact hn H hH he1 hd1 hlo hhi hV

end OMA.R_Erdos86_erdos_86_R2_H1_R1_H1_R1
