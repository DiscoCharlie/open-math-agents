import OMAReductions.R_Erdos64_erdos_64_R6_H2_R1

/-!
# Proof of `Erdos64.erdos_64.R6.H2.R1.H1`

Proves `2 * G.degree v + 1 ≤ Fintype.card V` for every high-degree vertex `v` in a `C₄`-free
graph whose edges each have a degree-3 endpoint, deducing `9 ≤ Fintype.card V`.
-/

private lemma two_mul_deg_add_one_le_card {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hadj3 : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hC4 : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (v : V) (hv : 3 < G.degree v) :
    2 * G.degree v + 1 ≤ Fintype.card V := by
  classical
  let N : Finset V := G.neighborFinset v
  have hN_card : N.card = G.degree v := G.card_neighborFinset_eq_degree (v := v)
  have hv_not_N : v ∉ N := by
    rw [SimpleGraph.mem_neighborFinset]
    exact G.loopless.irrefl v
  have hex_ext : ∀ u ∈ N, ∃ w : V, G.Adj u w ∧ w ≠ v ∧ w ∉ N := by
    intro u hu
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hdeg_u : G.degree u = 3 := by
      rcases hadj3 huv with h | h
      · omega
      · exact h
    let Nu : Finset V := G.neighborFinset u
    have hNu_card : Nu.card = 3 := by
      rw [G.card_neighborFinset_eq_degree (v := u), hdeg_u]
    have hsub_le : (Nu ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw1 hw2
      exact hC4 v u w1 w2 huv.ne hw1.2 hw1.1 hw2.2 hw2.1
    have hbad_le : (insert v (Nu ∩ N)).card ≤ 2 :=
      (Finset.card_insert_le v (Nu ∩ N)).trans (by omega)
    have hdiff_pos : 0 < (Nu \ insert v (Nu ∩ N)).card := by
      have hsub : Nu.card - (insert v (Nu ∩ N)).card ≤ (Nu \ insert v (Nu ∩ N)).card :=
        Finset.le_card_sdiff _ _
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter] at hw
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw.1
    refine ⟨w, huw, fun h => hw.2 (Or.inl h), fun h => hw.2 (Or.inr ⟨hw.1, h⟩)⟩
  let f : V → V := fun u => if h : u ∈ N then (hex_ext u h).choose else v
  have hf_spec : ∀ u (h : u ∈ N), G.Adj u (f u) ∧ f u ≠ v ∧ f u ∉ N := by
    intro u h
    simpa [f, h] using (hex_ext u h).choose_spec
  have hf_inj : Set.InjOn f (N : Set V) := by
    intro u1 hu1 u2 hu2 heq
    have h1 := hf_spec u1 hu1
    have h2 := hf_spec u2 hu2
    by_contra hne
    have hvu1 : G.Adj v u1 := (SimpleGraph.mem_neighborFinset G v u1).mp hu1
    have hvu2 : G.Adj v u2 := (SimpleGraph.mem_neighborFinset G v u2).mp hu2
    have hfv : f u1 = v :=
      hC4 u1 u2 (f u1) v hne h1.1 (heq ▸ h2.1) hvu1.symm hvu2.symm
    exact h1.2.1 hfv
  let E : Finset V := N.image f
  have hE_card : E.card = G.degree v := by
    rw [Finset.card_image_of_injOn hf_inj, hN_card]
  have hdisj_NE : Disjoint N E := by
    rw [Finset.disjoint_right]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    exact (hf_spec u hu).2.2
  have hv_not_E : v ∉ E := by
    intro hvE
    rcases Finset.mem_image.mp hvE with ⟨u, hu, heq⟩
    exact (hf_spec u hu).2.1 heq
  have hv_not_union : v ∉ N ∪ E := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hv_not_N h
    · exact hv_not_E h
  have htot : (insert v (N ∪ E)).card = 2 * G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_union, Finset.card_union_of_disjoint hdisj_NE,
      hN_card, hE_card]
    omega
  rw [← htot]
  exact Finset.card_le_univ _

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R6_H2_R1.H1 := by
  intro V G _ _ hv_ex hadj3 hC4
  have hbound : ∀ v : V, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V :=
    fun v hv => two_mul_deg_add_one_le_card G hadj3 hC4 v hv
  have h9 : 9 ≤ Fintype.card V := by
    rcases hv_ex with ⟨v, hv⟩
    have := hbound v hv
    omega
  have hind_high : ∀ v w : V, 3 < G.degree v → G.Adj v w → G.degree w = 3 := by
    intro v w hv hvw
    rcases hadj3 hvw with h | h
    · omega
    · exact h
  exact ⟨h9, hbound, hind_high⟩
