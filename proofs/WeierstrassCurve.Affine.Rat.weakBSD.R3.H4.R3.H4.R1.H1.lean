import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H4.R1.H1`

Discharges `E.Δ ≠ 0`, `0 < N`, and the exact even/odd parity partition of `n ≥ 2`.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H4_R1.H1 := by
  intro E _ N _ n hn
  refine ⟨E.isUnit_Δ.ne_zero, Nat.pos_of_ne_zero (NeZero.ne N), ?_⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Or.inl ⟨m - 1, by omega⟩
  · exact Or.inr ⟨m - 1, by omega⟩
