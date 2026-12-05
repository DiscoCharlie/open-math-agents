import OMAReductions.R_Erdos78_erdos_78_R1

open Filter Real ComplexityTheory Erdos78

namespace OMA.R_Erdos78_erdos_78_R1_H1_R1

def H1 : Prop :=
  ∀ D k : ℕ, ⌈((D : ℝ) * (k : ℝ))⌉₊ = D * k

def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ k : ℕ in atTop,
      Nonempty (explicitGraph adj (2 ^ k) ≃g (explicitGraph adj (2 ^ k))ᶜ) ∧
      (explicitGraph adj (2 ^ k)).CliqueFree (D * k)

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨D, hD, adj, hpoly, hev⟩
  refine ⟨(D : ℝ), by exact_mod_cast (by omega : 0 < D), adj, hpoly, ?_⟩
  filter_upwards [hev] with k hk
  rw [h1 D k]
  exact hk

end OMA.R_Erdos78_erdos_78_R1_H1_R1
