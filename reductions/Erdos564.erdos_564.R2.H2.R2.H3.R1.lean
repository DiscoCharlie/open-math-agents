import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2

/-!
# Erdős Problem 564 (`R2.H2.R2.H3`): pure-`ℕ` integer-power stepping-up core (`2 ^ r ≤ U.card ^ K`)

The parent subgoal asks for `c₃ > 0` such that eventually every `m, s` with `r ≤ s ^ 2` where
`Fin m` forces `(r, r, s, s)` admits, for every 4-coloring of triples on `Fin m`, an end-homogeneous
subset `U` with `(2 : ℝ) ^ (c₃ * r) ≤ U.card`.

Setting `c₃ = 1 / (K : ℝ)` for a positive natural `K ≥ 1`, we eliminate `c₃ : ℝ`, `Real.rpow`,
and `Filter.Eventually` completely via the exact pure-`ℕ` power bound `2 ^ r ≤ U.card ^ K`.
-/

namespace OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1

open Filter

/-- Bridge: pure-`ℕ` power bounds `2 ^ r ≤ U.card ^ K` imply the parent real `2 ^ (c₃ * r)` core. -/
def H1 : Prop :=
  (∃ K R₀ : ℕ, 1 ≤ K ∧ ∀ r : ℕ, R₀ ≤ r → ∀ m s : ℕ, r ≤ s ^ 2 →
      (∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), ∃ b : Fin 4,
          S.card = (if b.val < 2 then r else s) ∧
          ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ U : Finset (Fin m), 2 ^ r ≤ U.card ^ K ∧
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
            x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}) →
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ᶠ r : ℕ in atTop, ∀ m s : ℕ, r ≤ s ^ 2 →
      (∀ f : Finset (Fin m) → Fin 4,
        ∃ S : Finset (Fin m), ∃ b : Fin 4,
          S.card = (if b.val < 2 then r else s) ∧
          ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
      ∀ f : Finset (Fin m) → Fin 4,
        ∃ U : Finset (Fin m), (2 : ℝ) ^ (c₃ * r) ≤ U.card ∧
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
            x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}

/-- Pure-`ℕ` stepping-up core: `2 ^ r ≤ U.card ^ K` with explicit threshold `R₀`. -/
def H2 : Prop :=
  ∃ K R₀ : ℕ, 1 ≤ K ∧ ∀ r : ℕ, R₀ ≤ r → ∀ m s : ℕ, r ≤ s ^ 2 →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4,
      ∃ U : Finset (Fin m), 2 ^ r ≤ U.card ^ K ∧
        ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
          x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R2.H3 := fun h1 h2 => h1 h2

end OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1
