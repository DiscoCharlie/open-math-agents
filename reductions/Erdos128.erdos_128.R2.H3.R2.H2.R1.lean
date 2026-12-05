import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2
open scoped Classical

namespace OMA.R_Erdos128_erdos_128_R2_H3_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    let d := fun v => (G.neighborSet v).ncard
    (¬ ∃ k : ℕ, ∀ v, d v = k) →
    (∑ v, d v = 2 * m) ∧ (4 * m ^ 2 < n * ∑ v, d v ^ 2)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    let d := fun v => (G.neighborSet v).ncard
    12 ≤ n → 9351*n^2 < 100000*m → 500000*m < 99999*n^2 →
    (∑ v, d v = 2 * m) → (4 * m ^ 2 < n * ∑ v, d v ^ 2) →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3*d v ≤ n) → (¬ ∃ k : ℕ, ∀ v, d v = k) →
    (2315950*(∑ v, d v^2) + 191929*n^3 < 2918750*n*m) →
    (∀ v : V, 2061450*(∑ w ∈ (G.neighborSet v).toFinset, d w) + 191929*n^2 + 254500*d v^2
      < 2061450*m + 428650*n*d v) →
    (∀ S : Set V, 2*S.ncard+1 ≥ n → 50*(G.induce S).edgeSet.ncard > n^2) → ¬ G.CliqueFree 3

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H3_R2.H2 := by
  intro h1 h2
  intro V _ G
  dsimp only
  intro hn hm1 hm2 hind hC4 hC5 h2K2 hdeg hirr hsq hloc hsub
  rcases h1 V G hirr with ⟨hshake, hvar⟩
  exact h2 V G hn hm1 hm2 hshake hvar hind hC4 hC5 h2K2 hdeg hirr hsq hloc hsub

end OMA.R_Erdos128_erdos_128_R2_H3_R2_H2_R1
