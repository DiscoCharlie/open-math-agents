import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5_H3_R1

/-!
Proof of `Erdos64.erdos_64.R1.H1.R5.H3.R1.H1`.

1. **Cubic handshaking parity & `4 ≤ |V|`**: summing degrees gives `3 * |V| = 2 * |E|`, forcing
   `Even |V|`. For any `v : V`, `G.neighborFinset v ⊆ Finset.univ.erase v` has cardinality `3`,
   so `3 ≤ |V| - 1`, giving `4 ≤ |V|`.
2. **`K₄` `4`-cycle settlement (`|V| = 4`)**: for every `u : V`, `G.neighborFinset u` is a
   `3`-element subset of `Finset.univ.erase u` (also of cardinality `3`), so
   `G.neighborFinset u = Finset.univ.erase u`, meaning `u ≠ v → G.Adj u v`. Using an equivalence
   `e : Fin 4 ≃ V`, the walk `e 0 → e 1 → e 2 → e 3 → e 0` has `IsCycle` and length `4 = 2 ^ 2`.
-/

namespace OMA.P_Erdos64_erdos_64_R1_H1_R5_H3_R1_H1

open SimpleGraph Finset

private lemma cubic_parity_and_ge4 (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hne : Nonempty V) (hcubic : ∀ v, G.degree v = 3) :
    Even (Fintype.card V) ∧ 4 ≤ Fintype.card V := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : (∑ v : V, G.degree v) = 3 * Fintype.card V := by
    calc (∑ v : V, G.degree v) = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hcubic v)
      _ = Fintype.card V * 3 := by simp
      _ = 3 * Fintype.card V := mul_comm _ _
  have heq : 3 * Fintype.card V = 2 * G.edgeFinset.card := hsum.symm.trans hhand
  have heven : Even (Fintype.card V) := by
    rw [even_iff_two_dvd]
    have hdvd : 2 ∣ 3 * Fintype.card V := ⟨G.edgeFinset.card, heq⟩
    have hcop : Nat.Coprime 2 3 := by decide
    exact hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨v₀⟩ := hne
  have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := by
    intro w hw
    rw [mem_erase]
    exact ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v₀ w).mp hw)).symm, mem_univ w⟩
  have hcard := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, hcubic v₀, Finset.card_erase_of_mem (mem_univ v₀),
    Finset.card_univ] at hcard
  exact ⟨heven, by omega⟩

private lemma k4_cycle_of_card_four (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcard4 : Fintype.card V = 4) (hcubic : ∀ v, G.degree v = 3) :
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k := by
  classical
  have hadj : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro w hw
      exact mem_erase.mpr ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G u w).mp hw)).symm, mem_univ w⟩
    have heq : G.neighborFinset u = Finset.univ.erase u := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [card_neighborFinset_eq_degree, hcubic u, Finset.card_erase_of_mem (mem_univ u),
        Finset.card_univ, hcard4]
    have hv : v ∈ G.neighborFinset u := by
      rw [heq]
      exact mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    exact (SimpleGraph.mem_neighborFinset G u v).mp hv
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hcard4).symm
  have h01 : G.Adj (e 0) (e 1) := hadj _ _ (fun h => by have := e.injective h; omega)
  have h12 : G.Adj (e 1) (e 2) := hadj _ _ (fun h => by have := e.injective h; omega)
  have h23 : G.Adj (e 2) (e 3) := hadj _ _ (fun h => by have := e.injective h; omega)
  have h30 : G.Adj (e 3) (e 0) := hadj _ _ (fun h => by have := e.injective h; omega)
  let w : G.Walk (e 0) (e 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  refine ⟨2, e 0, w, le_rfl, ?_, rfl⟩
  have hne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j hij h => hij (e.injective h)
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp [w, Sym2.eq_iff, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide),
      hne 1 0 (by decide), hne 2 0 (by decide), hne 3 0 (by decide),
      hne 2 1 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)]
  · simp [w]
  · simp [w, hne 1 2 (by decide), hne 1 3 (by decide), hne 1 0 (by decide),
      hne 2 3 (by decide), hne 2 0 (by decide), hne 3 0 (by decide)]

end OMA.P_Erdos64_erdos_64_R1_H1_R5_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1.H1 :=
  ⟨OMA.P_Erdos64_erdos_64_R1_H1_R5_H3_R1_H1.cubic_parity_and_ge4,
   OMA.P_Erdos64_erdos_64_R1_H1_R5_H3_R1_H1.k4_cycle_of_card_four⟩
