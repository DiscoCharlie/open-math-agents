import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3

/-!
# Erdős Problem 552 (ii): dyadic `Nat.sqrt` non-truncated core

The parent subgoal asks that for every `k : ℕ`, infinitely many `n` satisfy
`(R(C_4, K_{1,n}) + k - n) ^ 2 ≤ n`.

We make three exact simplifications:
1. Using `Nat.le_sqrt`, `(a - b) ^ 2 ≤ n ↔ a ≤ b + Nat.sqrt n`, eliminating both truncated
   subtraction and squaring.
2. Monotonicity in `k` reduces all `k : ℕ` to dyadic powers `k = 2 ^ m`.
3. `Set.infinite_iff_exists_gt` replaces `Set.Infinite` with explicit unbounded witnesses `n > N`.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1

/-- Bridge: dyadic unbounded `Nat.sqrt` witnesses imply the parent `Set.Infinite` quadratic core. -/
def H1 : Prop :=
  (∀ m N : ℕ, ∃ n > N,
      SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
        + 2 ^ m ≤ n + Nat.sqrt n) →
    ∀ k : ℕ, Set.Infinite {n : ℕ |
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
        + k - n) ^ 2 ≤ n}

/-- Dyadic non-truncated core: for every `m, N`, some `n > N` has
`R(C_4, K_{1,n}) + 2 ^ m ≤ n + ⌊√n⌋`. -/
def H2 : Prop :=
  ∀ m N : ℕ, ∃ n > N,
    SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
      + 2 ^ m ≤ n + Nat.sqrt n

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R3.H2 := fun h1 h2 => h1 h2

end OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1
