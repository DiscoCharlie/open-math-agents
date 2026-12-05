import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ s : ℂ, riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (riemannZeta s)

def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1.H2 := by
  intro h1 h2 s hre1 hre2
  by_cases him : 0 ≤ s.im
  · exact h2 s hre1 hre2 him
  · have hconj : riemannZeta (starRingEnd ℂ s) ≠ 0 := by
      apply h2 (starRingEnd ℂ s)
      · simpa using hre1
      · simpa using hre2
      · simp only [Complex.conj_im]
        linarith
    intro hz
    apply hconj
    rw [h1 s, hz, map_zero]

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H1_R1_H2_R1
