import OMAReductions.R_ComplexityTheory_P_ne_NP_R5

/-!
# `P ≠ NP` (`R5.H3`): pure-`ℕ` integer time-bound core (`T ^ 100 ≤ C ^ 100 * (N + 2) ^ 101`)

The parent subgoal states that `MCSP[2^√n]` is not decidable in real-exponent time
`(T : ℝ) ≤ (C : ℝ) * ((tt.length + 2 : ℕ) : ℝ) ^ (1.01 : ℝ)` by any deterministic 1-way input,
1 two-way work-tape machine.

Since `(1.01 : ℝ) = 101 / 100`, raising both sides of `(T : ℝ) ≤ C * (N : ℝ) ^ (101 / 100)` to
the 100th power yields the exact pure-`ℕ` inequality `T ^ 100 ≤ C ^ 100 * N ^ 101`, completely
eliminating `ℝ` and `Real.rpow` from the `DTIME₁[N^1.01]` lower-bound core.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1

/-- Exact 100th-power elimination of the real exponent `1.01`:
`(T : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1.01 : ℝ)` implies `T ^ 100 ≤ C ^ 100 * N ^ 101`. -/
def H1 : Prop :=
  ∀ (T C N : ℕ), (T : ℝ) ≤ (C : ℝ) * (N : ℝ) ^ (1.01 : ℝ) → T ^ 100 ≤ C ^ 100 * N ^ 101

/-- Pure-`ℕ` `DTIME₁[N^(101/100)]` lower-bound core for `MCSP[2^√n]`. -/
def H2 : Prop :=
  let isMCSP : List Bool → Prop := fun tt =>
    ∃ n : ℕ, tt.length = 2 ^ n ∧ ∃ (g : List (ℕ × ℕ)) (o : ℕ),
      g.length ≤ 2 ^ Nat.sqrt n ∧ ∀ j < 2 ^ n,
        tt.getD j false = (g.foldl (fun w p => w ++ [!(w.getD p.1 false && w.getD p.2 false)])
          (false :: true :: List.ofFn fun k : Fin n => Nat.testBit j k.val)).getD o false
  ¬ ∃ (Q A C : ℕ) (hQ : 0 < Q) (hA : 0 < A)
      (δ : Fin Q → Option Bool → Fin A → Sum Bool (Fin Q × Bool × Fin A × Fin 3)),
      ∀ tt : List Bool,
        let f : Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) →
            Sum Bool (Fin Q × ℕ × (ℤ → Fin A) × ℤ) := fun
          | Sum.inl b => Sum.inl b
          | Sum.inr (st, i, t, h) => match δ st tt[i]? (t h) with
            | Sum.inl b => Sum.inl b
            | Sum.inr (st', a, s, d) =>
              Sum.inr (st', if a then i + 1 else i, Function.update t h s, h + (d.val : ℤ) - 1)
        ∃ (T : ℕ) (b : Bool),
          T ^ 100 ≤ C ^ 100 * (tt.length + 2) ^ 101 ∧
          f^[T] (Sum.inr (⟨0, hQ⟩, 0, fun _ => ⟨0, hA⟩, 0)) = Sum.inl b ∧
          (b = true ↔ isMCSP tt)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R5.H3 := by
  intro hpow hcore hrun
  apply hcore
  rcases hrun with ⟨Q, A, C, hQ, hA, δ, hspec⟩
  refine ⟨Q, A, C, hQ, hA, δ, fun tt => ?_⟩
  rcases hspec tt with ⟨T, b, hT, hhalt, hcorr⟩
  exact ⟨T, b, hpow T C (tt.length + 2) hT, hhalt, hcorr⟩

end OMA.R_ComplexityTheory_P_ne_NP_R5_H3_R1
