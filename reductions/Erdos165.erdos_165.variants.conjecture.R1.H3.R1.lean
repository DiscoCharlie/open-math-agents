import OMAReductions.R_Erdos165_erdos_165_variants_conjecture_R1

open Filter SimpleGraph
open scoped Asymptotics Topology

namespace OMA.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    Maximal (fun H : SimpleGraph (Fin n) ↦ H.CliqueFree 3) G →
    G.CliqueFree 3 ∧
    ∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj v w

def H2 : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (1 + δ) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < n →
      Maximal (fun H : SimpleGraph (Fin n) ↦ H.CliqueFree 3) G →
      G.CliqueFree 3 →
      (∀ u v : Fin n, u ≠ v → ¬ G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ G.Adj v w) →
      (∀ v, (G.neighborSet v).ncard < k) →
      (∀ (m : ℕ) (e : Fin m ↪ Fin n),
        (1 + δ / 2) * ((k : ℝ) ^ 2 / (2 * Real.log k)) < m →
        m * k < 4 * (G.comap e).edgeSet.ncard) →
      ¬G.IndepSetFree k

theorem main : H1 → H2 → OMA.R_Erdos165_erdos_165_variants_conjecture_R1.H3 := by
  intro h1 h2
  intro δ hδ
  filter_upwards [h2 δ hδ] with k hk
  intro n G hn hmax hdeg hden
  rcases h1 n G hmax with ⟨htf, hdiam⟩
  exact hk n G hn hmax htf hdiam hdeg hden

end OMA.R_Erdos165_erdos_165_variants_conjecture_R1_H3_R1
