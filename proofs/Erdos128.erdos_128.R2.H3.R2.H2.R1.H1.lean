import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R2_H2_R1.H1 := by
  intro V _ G
  dsimp only
  intro hirr
  have hd_eq : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v => by
    rw [Set.ncard_eq_toFinset_card']
    convert G.card_neighborFinset_eq_degree (v := v) using 2
    ext w; simp [SimpleGraph.mem_neighborFinset]
  have hm_eq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  have hshake : ∑ v : V, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
    simp_rw [hd_eq, hm_eq]
    exact G.sum_degrees_eq_twice_card_edges
  refine ⟨hshake, ?_⟩
  have hex_diff : ∃ u v : V, (G.neighborSet u).ncard ≠ (G.neighborSet v).ncard := by
    by_contra hall
    push_neg at hall
    by_cases hne : Nonempty V
    · rcases hne with ⟨u₀⟩
      exact hirr ⟨(G.neighborSet u₀).ncard, fun v => (hall u₀ v).symm⟩
    · exact hirr ⟨0, fun v => (hne ⟨v⟩).elim⟩
  rcases hex_diff with ⟨u₀, v₀, hne_uv⟩
  set d : V → ℤ := fun v => ((G.neighborSet v).ncard : ℤ)
  have hterm_pos : 0 < (d u₀ - d v₀) ^ 2 := by
    have hsub : d u₀ - d v₀ ≠ 0 := by
      dsimp only [d]; omega
    exact sq_pos_of_ne_zero hsub
  have hinner_pos : 0 < ∑ v : V, (d u₀ - d v) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun v => (d u₀ - d v) ^ 2)
        (fun v _ => sq_nonneg _) (Finset.mem_univ v₀))
  have hdouble_pos : 0 < ∑ u : V, ∑ v : V, (d u - d v) ^ 2 :=
    lt_of_lt_of_le hinner_pos
      (Finset.single_le_sum (f := fun u => ∑ v : V, (d u - d v) ^ 2)
        (fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _) (Finset.mem_univ u₀))
  have hlag : ∑ u : V, ∑ v : V, (d u - d v) ^ 2 =
      2 * (Fintype.card V : ℤ) * (∑ v : V, d v ^ 2) - 2 * (∑ v : V, d v) ^ 2 := by
    have h1 : ∀ u : V, ∑ v : V, (d u - d v) ^ 2 =
        (Fintype.card V : ℤ) * d u ^ 2 - 2 * d u * (∑ v : V, d v) + ∑ v : V, d v ^ 2 := by
      intro u
      calc ∑ v : V, (d u - d v) ^ 2
          = ∑ v : V, (d u ^ 2 - 2 * d u * d v + d v ^ 2) :=
              Finset.sum_congr rfl fun v _ => by ring
        _ = (∑ _v : V, d u ^ 2) - (∑ v : V, 2 * d u * d v) + ∑ v : V, d v ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (Fintype.card V : ℤ) * d u ^ 2 - 2 * d u * (∑ v : V, d v) + ∑ v : V, d v ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : ∑ u : V, 2 * d u * (∑ v : V, d v) = 2 * (∑ v : V, d v) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  have hstrict_z : (∑ v : V, d v) ^ 2 < (Fintype.card V : ℤ) * ∑ v : V, d v ^ 2 := by
    linarith
  have hshake_z : ∑ v : V, d v = 2 * (G.edgeSet.ncard : ℤ) := by
    dsimp only [d]; exact_mod_cast hshake
  rw [hshake_z] at hstrict_z
  have hstrict_z' : (4 * (G.edgeSet.ncard : ℤ) ^ 2) <
      (Fintype.card V : ℤ) * ∑ v : V, ((G.neighborSet v).ncard : ℤ) ^ 2 := by
    dsimp only [d] at hstrict_z; linarith
  exact_mod_cast hstrict_z'
