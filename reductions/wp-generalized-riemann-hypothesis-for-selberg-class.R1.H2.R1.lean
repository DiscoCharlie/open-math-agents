import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class

namespace OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℂ, s.im = 0 ∨ 0 < s.im ∨ s.im < 0

def H2 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → F (σ : ℂ) ≠ 0

def H3 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 < s.im → F s ≠ 0

def H4 : Prop :=
  ∀ (a : ℕ → ℂ) (F : ℂ → ℂ), InSelbergClass a F →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → s.im < 0 → F s ≠ 0

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H2 := by
  intro h1 h2 h3 h4
  intro a F hS s hs1 hs2
  rcases h1 s with him0 | himp | himn
  · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him0])
    rw [hs_eq]
    exact h2 a F hS s.re hs1 hs2
  · exact h3 a F hS s hs1 hs2 himp
  · exact h4 a F hS s hs1 hs2 himn

end OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1_H2_R1
