import OMAReductions.R_Erdos78_erdos_78_R3

open Filter Real ComplexityTheory Erdos78 Module

namespace OMA.R_Erdos78_erdos_78_R3_H1_R1

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → (0 : ℝ) < (C : ℝ)

def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∃ f : List Bool × ℕ → List Bool, IsPolyTime f ∧
    ∀ᶠ N : ℕ in atTop, 2 ≤ N → ∃ m : ℕ, (∀ x < N, (f (List.replicate N true, x)).length = m) ∧
      ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
        ((Set.ncard {x : ℕ | x < N ∧ (fun i : Fin m =>
          if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0) ∈ U} : ℕ) : ℝ) <
          (C : ℝ) * log N

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R3.H1 := by
  intro h1 h2
  rcases h2 with ⟨C, hC, f, hpoly, hev⟩
  refine ⟨(C : ℝ), h1 C hC, f, hpoly, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with N hN hN2
  exact hN hN2

end OMA.R_Erdos78_erdos_78_R3_H1_R1
