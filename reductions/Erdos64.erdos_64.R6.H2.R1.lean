import OMAReductions.R_Erdos64_erdos_64_R6

/-!
# Erdős Problem 64 (`R6.H2`): `C₄`-free 2-neighborhood expansion & `|V| ≥ 9` lower bound

For any `C₄`-free noncubic graph `G` satisfying `R6.H2`:
1. Every neighbor `w` of a high-degree vertex `v` (`3 < G.degree v`) has `G.degree w = 3`,
   so the high-degree vertices form an independent set.
2. Each `u ∈ N(v)` can have at most one neighbor inside `N(v)` (two such neighbors would form
   a `C₄` with `v` and `u`), hence has at least one neighbor `f(u)` outside `{v} ∪ N(v)`.
3. Distinct `u₁, u₂ ∈ N(v)` must have distinct external neighbors `f(u₁) ≠ f(u₂)` (otherwise
   `v, u₁, f(u₁), u₂` form a `C₄`).
Therefore `{v}`, `N(v)`, and `f(N(v))` are pairwise disjoint, proving
`2 * G.degree v + 1 ≤ Fintype.card V` for every high-degree vertex `v`, and in particular
`9 ≤ Fintype.card V`.
-/

namespace OMA.R_Erdos64_erdos_64_R6_H2_R1

open SimpleGraph

/-- `C₄`-free 2-neighborhood expansion around high-degree vertices gives `2 * deg v + 1 ≤ |V|`,
`9 ≤ |V|`, and degree-3 neighbors of every high-degree vertex. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    9 ≤ Fintype.card V ∧
      (∀ v : V, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) ∧
      (∀ v w : V, 3 < G.degree v → G.Adj v w → G.degree w = 3)

/-- Noncubic `R6.H2` core with certified `9 ≤ |V|`, `2 * G.degree v + 1 ≤ |V|` for all high-degree
vertices, and high-degree independence. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    9 ≤ Fintype.card V →
    (∀ v : V, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    (∀ v w : V, 3 < G.degree v → G.Adj v w → G.degree w = 3) →
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    G.Connected → ¬ G.IsBipartite →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) →
    (∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1),
      T.Nonempty → T ≠ Set.univ →
      (∀ a : T, ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R6.H2 := by
  intro h1 h2 V G _ _ hmin hv_ex hadj3 hdeg3 hconn hnbip hC4 hpath hind hsubdiv
  obtain ⟨h9, hbound, hind_high⟩ := h1 V G hv_ex hadj3 hC4
  exact h2 V G h9 hbound hind_high hmin hv_ex hadj3 hdeg3 hconn hnbip hC4 hpath hind hsubdiv

end OMA.R_Erdos64_erdos_64_R6_H2_R1
