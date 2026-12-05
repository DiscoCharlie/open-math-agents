import OMAReductions.R_Erdos713_erdos_713_parts_i_R2_H2_R1_H2_R1

open SimpleGraph Finset

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma walk_color_parity {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    (Even p.length → col u = col v) ∧ (Odd p.length → col u ≠ col v) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hne : col a ≠ col b := col.valid hab
    have hflip : ∀ x y : Fin 2, x ≠ y → (x = col c ↔ y ≠ col c) := by
      intro x y hxy
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      rcases fin2_eq_zero_or_one (col c) with hc | hc <;> simp_all
    constructor
    · intro hev
      have hodd : Odd p.length := by
        simpa [SimpleGraph.Walk.length_cons, Nat.even_add_one] using hev
      exact (hflip (col a) (col b) hne).mpr (ih.2 hodd)
    · intro hodd
      have hev : Even p.length := by
        simpa [SimpleGraph.Walk.length_cons, Nat.odd_add_one] using hodd
      exact (hflip (col a) (col b) hne).mp.mt (not_not.mpr (ih.1 hev)) |> fun h => by
        rcases fin2_eq_zero_or_one (col a) with ha | ha <;>
        rcases fin2_eq_zero_or_one (col b) with hb | hb <;>
        rcases fin2_eq_zero_or_one (col c) with hc | hc <;> simp_all

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R2_H2_R1_H2_R1.H1 := by
  classical
  intro q G hbip hiso hconn hacyc
  rw [SimpleGraph.IsAcyclic] at hacyc
  push_neg at hacyc
  rcases hacyc with ⟨u, p, hp⟩
  have hcol : Nonempty (G.Coloring (Fin 2)) := hbip
  rcases hcol with ⟨col⟩
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have heven : Even p.length := by
    by_contra hnot
    have hodd : Odd p.length := Nat.not_even_iff_odd.mp hnot
    exact (walk_color_parity col p).2 hodd rfl
  have hlen4 : 4 ≤ p.length := by
    rcases heven with ⟨k, hk⟩; omega
  let C1 : Finset (Fin q) := Finset.univ.filter (fun w => G.Reachable u w)
  have hC1_ge : 4 ≤ C1.card := by
    have hsub : p.support.tail.toFinset ⊆ C1 := by
      intro w hw
      simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem : w ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hw)
      exact ⟨p.takeUntil w hmem⟩
    have hnodup : p.support.tail.Nodup := hp.support_nodup
    have hcard_tail : p.support.tail.toFinset.card = p.length := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_tail, SimpleGraph.Walk.length_support]
      omega
    calc 4 ≤ p.length := hlen4
      _ = p.support.tail.toFinset.card := hcard_tail.symm
      _ ≤ C1.card := Finset.card_le_card hsub
  have hex_out : ∃ v : Fin q, ¬ G.Reachable u v := by
    by_contra hall
    push_neg at hall
    apply hconn
    exact { preconnected := fun x y => (hall x).symm.trans (hall y), nonempty := ⟨u⟩ }
  rcases hex_out with ⟨v, hv⟩
  have hv_adj : ∃ w : Fin q, G.Adj v w := by
    by_contra hno
    push_neg at hno
    exact hiso v hno
  rcases hv_adj with ⟨w, hvw⟩
  have hne : v ≠ w := G.ne_of_adj hvw
  have hw_not : ¬ G.Reachable u w := fun h => hv (h.trans (SimpleGraph.Adj.reachable hvw.symm))
  have hdisj : Disjoint C1 ({v, w} : Finset (Fin q)) := by
    rw [Finset.disjoint_right]
    intro x hx hC
    simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv hC
    · exact hw_not hC
  have hpair : ({v, w} : Finset (Fin q)).card = 2 := Finset.card_pair hne
  have hunion : (C1 ∪ ({v, w} : Finset (Fin q))).card ≤ q := by
    calc (C1 ∪ ({v, w} : Finset (Fin q))).card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_univ _
      _ = q := Fintype.card_fin q
  rw [Finset.card_union_of_disjoint hdisj, hpair] at hunion
  omega
