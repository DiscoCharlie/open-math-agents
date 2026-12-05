import OMAReductions.R_ComplexityTheory_P_ne_NP_R3

/-!
# `P ≠ NP` (`R3.H3`): non-degenerate positive YES-promise threshold core

The parent subgoal asks for `q₁ ≥ 2` such that for every `q ≥ q₁` and `m₁ ≥ 1`, there exists
`m ≥ m₁` where no `2 ^ (11 * n / 10)`-size circuit separates `small n (2 ^ m / (10 * n))` from
`¬ small n (2 ^ m)` (`n = q * m`).

Since `m ^ 2 < 2 ^ m` for all `m ≥ 5`, whenever `m ≥ 10 * q + 5` we automatically have
`10 * (q * m) ≤ m ^ 2 < 2 ^ m`, so the YES-promise gate budget satisfies
`1 ≤ 2 ^ m / (10 * (q * m))` (and in fact `q * m < 2 ^ m`). We therefore restrict the witness
search to `m ≥ max m₁ (10 * q + 5)` with certified positive YES-promise gate budget.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1

/-- Positive YES-promise gate-budget guarantee: for `m ≥ 10 * q + 5`, `10 * (q * m) < 2 ^ m`. -/
def H1 : Prop :=
  ∀ q m : ℕ, 10 * q + 5 ≤ m → 10 * (q * m) < 2 ^ m

/-- Infinitely-often circuit lower-bound core restricted to non-degenerate sizes `m ≥ 10 * q + 5`
where the YES-promise gate budget `2 ^ m / (10 * n)` is strictly positive (`≥ 1`). -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  let solver := fun (q m : ℕ) =>
    let n := q*m
    ∃ c : Circuit, valid (2^n) c ∧ c.1.length^10 ≤ 2^(11*n) ∧
      ∀ table : List Bool, table.length = 2^n →
        (small n (2^m / (10*n)) table → run c table = true) ∧
        (¬ small n (2^m) table → run c table = false)
  ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q ≥ q₁,
    ∀ m₁ ≥ 1, ∃ m ≥ max m₁ (10 * q + 5), 1 ≤ 2 ^ m / (10 * (q * m)) ∧ ¬ solver q m

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3.H3 := by
  intro hpos hcore
  rcases hcore with ⟨q₁, hq₁, h⟩
  refine ⟨q₁, hq₁, fun q hq m₁ hm₁ => ?_⟩
  obtain ⟨m, hm, _, hnsolv⟩ := h q hq m₁ hm₁
  exact ⟨m, le_trans (le_max_left _ _) hm, hnsolv⟩

end OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1
