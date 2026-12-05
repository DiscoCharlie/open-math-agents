import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph
open scoped Classical

private lemma walk_color_parity {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (c u = c v ↔ Even p.length) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b d h q ih =>
    have hne : c a ≠ c b := c.valid h
    have hflip : c a = c d ↔ c b ≠ c d := by
      have ha := (c a).isLt
      have hb := (c b).isLt
      have hd := (c d).isLt
      constructor
      · intro heq hbd; exact hne (heq.trans hbd.symm)
      · intro hbd
        apply Fin.ext
        have h1 : (c a).val ≠ (c b).val := fun hv => hne (Fin.ext hv)
        have h2 : (c b).val ≠ (c d).val := fun hv => hbd (Fin.ext hv)
        omega
    rw [hflip, SimpleGraph.Walk.length_cons, Nat.even_add_one]
    exact not_iff_not.mpr ih

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro q G hconn hbip hdeg hc4 hc6
  have hedge : q ≤ G.edgeFinset.card := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum : 2 * q ≤ ∑ v : Fin q, G.degree v := by
      calc 2 * q = ∑ _v : Fin q, 2 := by simp [mul_comm]
        _ ≤ ∑ v : Fin q, G.degree v := Finset.sum_le_sum fun v _ => hdeg v
    omega
  have hnotac : ¬ G.IsAcyclic := by
    intro hac
    have htree : G.IsTree := ⟨hconn, hac⟩
    have hcard := htree.card_edgeFinset
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨c⟩ := hbip
  unfold SimpleGraph.IsAcyclic at hnotac
  push Not at hnotac
  obtain ⟨u, p, hp⟩ := hnotac
  have heven : Even p.length := (walk_color_parity c p).mp rfl
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hinj := hp.getVert_injOn'
  have hne4 : p.length ≠ 4 := by
    intro hlen4
    let f : Fin 2 ⊕ Fin 2 → Fin q := fun s =>
      match s with
      | Sum.inl 0 => p.getVert 0
      | Sum.inl 1 => p.getVert 2
      | Sum.inr 0 => p.getVert 1
      | Sum.inr 1 => p.getVert 3
    have hf_inj : Function.Injective f := by
      intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y
      all_goals first | rfl | (
        dsimp [f] at hxy
        have h := hinj (by simp [hlen4]) (by simp [hlen4]) hxy
        omega)
    have hf_adj : ∀ {x y}, (completeBipartiteGraph (Fin 2) (Fin 2)).Adj x y → G.Adj (f x) (f y) := by
      have ha01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have ha12 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have ha23 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      have ha30 : G.Adj (p.getVert 3) (p.getVert 0) := by
        have h := p.adj_getVert_succ (i := 3) (by omega)
        have h4 : p.getVert 4 = p.getVert 0 := by
          rw [← hlen4, p.getVert_length, p.getVert_zero]
        simpa [h4] using h
      intro x y hxy
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y
      all_goals first
        | (simp [completeBipartiteGraph_adj] at hxy; done)
        | (dsimp [f]; first | exact ha01 | exact ha01.symm | exact ha12 | exact ha12.symm | exact ha23 | exact ha23.symm | exact ha30 | exact ha30.symm)
    exact hc4 ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩
  have hne6 : p.length ≠ 6 := by
    intro hlen6
    let f : Fin 6 → Fin q := fun i => p.getVert i.val
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hx : x.val ∈ {i | i ≤ p.length - 1} := by simp [hlen6]; omega
      have hy : y.val ∈ {i | i ≤ p.length - 1} := by simp [hlen6]; omega
      exact Fin.ext (hinj hx hy hxy)
    have hf_adj : ∀ {x y : Fin 6}, (cycleGraph 6).Adj x y → G.Adj (f x) (f y) := by
      have ha0 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have ha1 : G.Adj (p.getVert 1) (p.getVert 2) := p.adj_getVert_succ (by omega)
      have ha2 : G.Adj (p.getVert 2) (p.getVert 3) := p.adj_getVert_succ (by omega)
      have ha3 : G.Adj (p.getVert 3) (p.getVert 4) := p.adj_getVert_succ (by omega)
      have ha4 : G.Adj (p.getVert 4) (p.getVert 5) := p.adj_getVert_succ (by omega)
      have ha5 : G.Adj (p.getVert 5) (p.getVert 0) := by
        have h := p.adj_getVert_succ (i := 5) (by omega)
        have h6 : p.getVert 6 = p.getVert 0 := by
          rw [← hlen6, p.getVert_length, p.getVert_zero]
        simpa [h6] using h
      intro x y hxy
      fin_cases x <;> fin_cases y
      all_goals first
        | (exfalso; revert hxy; decide)
        | (dsimp [f]; first
            | exact ha0 | exact ha0.symm | exact ha1 | exact ha1.symm
            | exact ha2 | exact ha2.symm | exact ha3 | exact ha3.symm
            | exact ha4 | exact ha4.symm | exact ha5 | exact ha5.symm)
    exact hc6 ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩
  have h8 : 8 ≤ p.length := by
    rcases heven with ⟨k, hk⟩
    omega
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by simp [SimpleGraph.Walk.length_support]
  have hcard : p.support.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hle : p.support.tail.toFinset.card ≤ Fintype.card (Fin q) := Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  exact ⟨by omega, hedge⟩
