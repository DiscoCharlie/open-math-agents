import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R1

/-!
# Erdős Problem 147 (Janzer's conjecture, `R1.H3`): dyadic `ε = 1 / 2 ^ m`, even order & integer `C`

The parent subgoal asks that for every odd `r ≥ 5` and real `0 < ε ≤ 2 / (r * (r + 1))`, there exist
an `r`-regular graph `H` on `Fin q` (`0 < q`) and `C ≥ 0` such that every bipartite graph `G` with
minimum degree `> C * |V| ^ (1 - 2 / r + ε)` contains `H`.

We make three exact simplifications:
1. **Dyadic exponent margin**: monotonicity of `|V| ^ (1 - 2 / r + ε)` in `ε` (`1 ≤ |V|` by
   `[Nonempty V]`) reduces arbitrary `0 < ε ≤ 2 / (r * (r + 1))` to dyadic `1 / (2 : ℝ) ^ (m + 1)`.
2. **Integer threshold constant**: replaces real `C ≥ 0` by a natural number `M : ℕ`.
3. **Even order (`Even q`) and `r + 1 ≤ q`**: since `r` is odd and `H` is `r`-regular, handshaking
   forces `Even q`, while irreflexivity forces `r < q`.
-/

namespace OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1

open SimpleGraph
open scoped Classical

/-- Bridge: dyadic-margin integer-constant embeddings with even-order witnesses imply `R1.H3`. -/
def H1 : Prop :=
  (∀ (r m : ℕ), 5 ≤ r → Odd r →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (M : ℕ),
        Even q ∧ r + 1 ≤ q ∧ H.IsRegularOfDegree r ∧
        ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsBipartite →
          (∀ v, (M : ℝ) * (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + 1 / (2 : ℝ) ^ (m + 1)) <
            G.degree v) → H ⊑ G) →
    ∀ (r : ℕ), 5 ≤ r → Odd r → ∀ ε : ℝ, 0 < ε →
      ε ≤ 2 / ((r : ℝ) * ((r : ℝ) + 1)) →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (C : ℝ), 0 < q ∧ H.IsRegularOfDegree r ∧ 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsBipartite →
          (∀ v, C * (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + ε) < G.degree v) → H ⊑ G

/-- Dyadic-margin integer-constant odd-regular embedding core. -/
def H2 : Prop :=
  ∀ (r m : ℕ), 5 ≤ r → Odd r →
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (M : ℕ),
      Even q ∧ r + 1 ≤ q ∧ H.IsRegularOfDegree r ∧
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsBipartite →
        (∀ v, (M : ℝ) * (Fintype.card V : ℝ) ^ (1 - 2 / (r : ℝ) + 1 / (2 : ℝ) ^ (m + 1)) <
          G.degree v) → H ⊑ G

theorem main : H1 → H2 → OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R1_H3_R1
