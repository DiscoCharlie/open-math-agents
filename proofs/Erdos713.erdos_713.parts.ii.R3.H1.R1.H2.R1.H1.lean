import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma walk_color_par {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (p : G.Walk u v) :
    (Even p.length → col u = col v) ∧ (Odd p.length → col u ≠ col v) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hne : col a ≠ col b := col.valid hab
    constructor
    · intro hev
      have hodd : Odd p.length := by
        simpa [SimpleGraph.Walk.length_cons, Nat.even_add_one] using hev
      have hbc := ih.2 hodd
      rcases fin2_cases (col a) with ha | ha <;>
      rcases fin2_cases (col b) with hb | hb <;>
      rcases fin2_cases (col c) with hc | hc <;> simp_all
    · intro hodd
      have hev : Even p.length := by
        simpa [SimpleGraph.Walk.length_cons, Nat.odd_add_one] using hodd
      have hbc := ih.1 hev
      rcases fin2_cases (col a) with ha | ha <;>
      rcases fin2_cases (col b) with hb | hb <;>
      rcases fin2_cases (col c) with hc | hc <;> simp_all

private lemma four_cycle_gives_K22 {V : Type*} {F : SimpleGraph V}
    {v0 v1 v2 v3 : V}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (e01 : F.Adj v0 v1) (e12 : F.Adj v1 v2) (e23 : F.Adj v2 v3) (e30 : F.Adj v3 v0) :
    completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F := by
  let f : Fin 2 ⊕ Fin 2 → V
    | Sum.inl 0 => v0
    | Sum.inl 1 => v2
    | Sum.inr 0 => v1
    | Sum.inr 1 => v3
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [f] at hxy ⊢ <;>
    first | exact (h01 hxy).elim | exact (h02 hxy).elim | exact (h03 hxy).elim
          | exact (h12 hxy).elim | exact (h13 hxy).elim | exact (h23 hxy).elim
          | exact (h01 hxy.symm).elim | exact (h02 hxy.symm).elim | exact (h03 hxy.symm).elim
          | exact (h12 hxy.symm).elim | exact (h13 hxy.symm).elim | exact (h23 hxy.symm).elim
  have hmap : ∀ {x y}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj x y → F.Adj (f x) (f y) := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · simp [completeBipartiteGraph] at hxy
    · fin_cases i <;> fin_cases j <;> simp [f]
      · exact e01
      · exact e30.symm
      · exact e12.symm
      · exact e23
    · fin_cases i <;> fin_cases j <;> simp [f]
      · exact e01.symm
      · exact e12
      · exact e30
      · exact e23.symm
    · simp [completeBipartiteGraph] at hxy
  exact ⟨⟨⟨f, hmap⟩, hinj⟩⟩

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1.H1 := by
  intro r F hbip hC4 hacyc hiso hnot
  by_cases hconn : F.Connected
  · right
    refine ⟨hconn, ?_⟩
    have hdeg : ¬ ∀ v : Fin r, ¬ ∃ a b c : Fin r,
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c :=
      fun h => hnot ⟨hconn, h⟩
    push_neg at hdeg
    rcases hdeg with ⟨v, a, b, c, hab, hac, hbc, hva, hvb, hvc⟩
    refine ⟨v, ?_⟩
    rw [← F.card_neighborFinset_eq_degree (v := v)]
    have hsub : ({a, b, c} : Finset (Fin r)) ⊆ F.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Finset (Fin r)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    calc 3 = ({a, b, c} : Finset (Fin r)).card := h3.symm
      _ ≤ (F.neighborFinset v).card := Finset.card_le_card hsub
  · left
    refine ⟨hconn, ?_⟩
    rw [SimpleGraph.IsAcyclic] at hacyc
    push_neg at hacyc
    rcases hacyc with ⟨u, p, hp⟩
    have hcol : Nonempty (F.Coloring (Fin 2)) := hbip
    rcases hcol with ⟨col⟩
    have hlen3 : 3 ≤ p.length := hp.three_le_length
    have heven : Even p.length := by
      by_contra hodd_not
      exact (walk_color_par col p).2 (Nat.not_even_iff_odd.mp hodd_not) rfl
    have hne4 : p.length ≠ 4 := by
      intro hlen4
      cases p with
      | nil => simp at hlen4
      | cons e01 p1 =>
        cases p1 with
        | nil => simp at hlen4
        | cons e12 p2 =>
          cases p2 with
          | nil => simp at hlen4
          | cons e23 p3 =>
            cases p3 with
            | nil => simp at hlen4
            | cons e30 p4 =>
              cases p4 with
              | nil =>
                have hnd := hp.support_nodup
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil,
                  or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
                rcases hnd with ⟨⟨h12, h13, h10⟩, ⟨h23, h20⟩, h30⟩
                exact hC4 (four_cycle_gives_K22 (Ne.symm h10) (Ne.symm h20) (Ne.symm h30)
                  h12 h13 h23 e01 e12 e23 e30)
              | cons _ _ => simp at hlen4
    have hlen6 : 6 ≤ p.length := by
      rcases heven with ⟨k, hk⟩; omega
    let C1 : Finset (Fin r) := Finset.univ.filter (fun w => F.Reachable u w)
    have hC1_ge : 6 ≤ C1.card := by
      have hsub : p.support.tail.toFinset ⊆ C1 := by
        intro w hw
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem : w ∈ p.support := List.mem_of_mem_tail (List.mem_toFinset.mp hw)
        exact ⟨p.takeUntil w hmem⟩
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hcard_tail : p.support.tail.toFinset.card = p.length := by
        rw [List.toFinset_card_of_nodup hnodup, List.length_tail, SimpleGraph.Walk.length_support]
        omega
      calc 6 ≤ p.length := hlen6
        _ = p.support.tail.toFinset.card := hcard_tail.symm
        _ ≤ C1.card := Finset.card_le_card hsub
    have hex_out : ∃ v : Fin r, ¬ F.Reachable u v := by
      by_contra hall; push_neg at hall
      exact hconn { preconnected := fun x y => (hall x).symm.trans (hall y), nonempty := ⟨u⟩ }
    rcases hex_out with ⟨v, hv⟩
    have hv_adj : ∃ w : Fin r, F.Adj v w := by
      by_contra hno; push_neg at hno; exact hiso v hno
    rcases hv_adj with ⟨w, hvw⟩
    have hw_not : ¬ F.Reachable u w := fun h => hv (h.trans (SimpleGraph.Adj.reachable hvw.symm))
    have hdisj : Disjoint C1 ({v, w} : Finset (Fin r)) := by
      rw [Finset.disjoint_right]
      intro x hx hC
      simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv hC
      · exact hw_not hC
    have hunion : (C1 ∪ ({v, w} : Finset (Fin r))).card ≤ r := by
      calc (C1 ∪ ({v, w} : Finset (Fin r))).card ≤ (Finset.univ : Finset (Fin r)).card :=
            Finset.card_le_univ _
        _ = r := Fintype.card_fin r
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (F.ne_of_adj hvw)] at hunion
    omega
