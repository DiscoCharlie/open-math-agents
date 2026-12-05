import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

/-!
# Weak BSD over `ℚ` (`R3.H4.R3.H4`): root-number parity split (`Even` vs. `Odd` analytic rank)

The parent subgoal asks that for every modular elliptic curve `E / ℚ` matching a weight-2 cusp form
`f ∈ S₂(Γ₀(N))` with analytic rank `n ≥ 2`, the Mordell–Weil rank satisfies `n ≤ rank E(ℚ)`.

We split the analytic rank `n ≥ 2` by parity — corresponding to global root number `+1` (even
analytic rank `2 * (k + 1)`) versus `-1` (odd analytic rank `2 * (k + 1) + 1`) — and discharge
`0 < N` and `E.Δ ≠ 0` unconditionally:
- `H1`: parity decomposition and basic elliptic/level positivity;
- `H2`: even analytic rank core `n = 2 * (k + 1)` (`w(E) = +1`);
- `H3`: odd analytic rank core `n = 2 * (k + 1) + 1` (`w(E) = -1`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1

/-- Parity decomposition for `n ≥ 2` together with non-vanishing discriminant `E.Δ ≠ 0`
and positive level `0 < N`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (n : ℕ), 2 ≤ n →
    E.Δ ≠ 0 ∧ 0 < N ∧ ((∃ k : ℕ, n = 2 * (k + 1)) ∨ (∃ k : ℕ, n = 2 * (k + 1) + 1))

/-- Even analytic rank core (`n = 2 * (k + 1)`, root number `+1`) for `n ≤ rank E(ℚ)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    E.Δ ≠ 0 → 0 < N →
    (∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = (E.LFunction m : ℂ)) →
    ∀ k : ℕ,
      (∀ j : ℕ, j < 2 * (k + 1) → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv (2 * (k + 1)) (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      2 * (k + 1) ≤ Module.finrank ℤ E.Point

/-- Odd analytic rank core (`n = 2 * (k + 1) + 1`, root number `-1`) for `n ≤ rank E(ℚ)`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    E.Δ ≠ 0 → 0 < N →
    (∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = (E.LFunction m : ℂ)) →
    ∀ k : ℕ,
      (∀ j : ℕ, j < 2 * (k + 1) + 1 →
        iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv (2 * (k + 1) + 1) (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      2 * (k + 1) + 1 ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H4 := by
  intro hpar heven hodd E _ N _ f hq n hn hvan hne
  obtain ⟨hΔ, hN, hcase⟩ := hpar E N n hn
  rcases hcase with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact heven E N f hΔ hN hq k hvan hne
  · exact hodd E N f hΔ hN hq k hvan hne

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1
