import OMAReductions.R_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1

/-!
Proof of `Erdos713.erdos_713.parts.i.R3.H3.R1.H2.R1.H1`.

1. **Minimum-Degree Core Pruning (`exists_minDegree_core`)**: if `H : SimpleGraph (Fin n)` has
   more than `q * n` edges, iteratively deleting any vertex of induced degree `< q` preserves the
   strict invariant `2 * q * S.card < ∑ v ∈ S, ((H.neighborFinset v) ∩ S).card`, producing a
   nonempty subset `S ⊆ Finset.univ` in which every vertex has at least `q` neighbors inside `S`.
2. **Greedy Tree Embedding (`tree_embed_core`)**: by induction on `|V| ≤ m`, any finite tree `T`
   embeds into any nonempty `m`-core `S` of `H` (for `|V| ≥ 2`, choose a leaf `ℓ` of `T` via
   `IsTree.exists_vert_degree_one`, embed the tree `T \ {ℓ}` by induction, and map `ℓ` to an
   unused neighbor of `ℓ`'s parent inside `S`, which exists because `m > |V| - 1`).
3. **Non-Acyclicity & `4 ≤ q`**: superlinear `extremalNumber n G / n → ∞` rules out `G.IsAcyclic`
   (since trees have `ex(n, G) / n ≤ q`), yielding a cycle `w` in `G`. Because `G` is bipartite,
   `w.length` is even and `≥ 3`, hence `4 ≤ w.length ≤ q`.
-/

namespace OMA.P_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1_H1

open Filter SimpleGraph Finset
open scoped Classical

private lemma sum_induced_deg_erase {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {u : Fin n} (hu : u ∈ S) :
    (∑ v ∈ S.erase u, ((H.neighborFinset v) ∩ (S.erase u)).card) +
      2 * ((H.neighborFinset u) ∩ S).card =
    ∑ v ∈ S, ((H.neighborFinset v) ∩ S).card := by
  have hsplit : ∑ v ∈ S, ((H.neighborFinset v) ∩ S).card =
      (∑ v ∈ S.erase u, ((H.neighborFinset v) ∩ S).card) + ((H.neighborFinset u) ∩ S).card := by
    rw [Finset.sum_erase_add _ _ hu]
  have hterm : ∀ v ∈ S.erase u,
      ((H.neighborFinset v) ∩ S).card =
        ((H.neighborFinset v) ∩ (S.erase u)).card + if H.Adj u v then 1 else 0 := by
    intro v hv
    by_cases huv : H.Adj u v
    · have hmem : u ∈ (H.neighborFinset v) ∩ S :=
        mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset H v u).mpr huv.symm, hu⟩
      have heq : ((H.neighborFinset v) ∩ S).erase u = (H.neighborFinset v) ∩ (S.erase u) := by
        ext x; simp only [mem_erase, mem_inter]; tauto
      rw [if_pos huv, ← heq, Finset.card_erase_add_one hmem]
    · have hnot : u ∉ (H.neighborFinset v) ∩ S := by
        intro h
        exact huv ((SimpleGraph.mem_neighborFinset H v u).mp (mem_inter.mp h).1).symm
      have heq : (H.neighborFinset v) ∩ S = (H.neighborFinset v) ∩ (S.erase u) := by
        ext x
        simp only [mem_inter, mem_erase]
        constructor
        · rintro ⟨hx1, hx2⟩
          refine ⟨hx1, fun hxu => hnot (mem_inter.mpr ⟨hxu ▸ hx1, hu⟩), hx2⟩
        · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
      rw [if_neg huv, add_zero, heq]
  have hsum_adj : (∑ v ∈ S.erase u, if H.Adj u v then 1 else 0) = ((H.neighborFinset u) ∩ S).card := by
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_erase, mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, hvS⟩, huv⟩; exact ⟨huv, hvS⟩
    · rintro ⟨huv, hvS⟩; exact ⟨⟨(H.ne_of_adj huv).symm, hvS⟩, huv⟩
  have hdiff : ∑ v ∈ S.erase u, ((H.neighborFinset v) ∩ S).card =
      (∑ v ∈ S.erase u, ((H.neighborFinset v) ∩ (S.erase u)).card) +
        ((H.neighborFinset u) ∩ S).card := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hsum_adj]
  omega

private lemma exists_minDegree_core_aux {n : ℕ} (H : SimpleGraph (Fin n)) (m : ℕ) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k →
      2 * m * S.card < ∑ v ∈ S, ((H.neighborFinset v) ∩ S).card →
      ∃ T : Finset (Fin n), T.Nonempty ∧ ∀ v ∈ T, m + 1 ≤ ((H.neighborFinset v) ∩ T).card := by
  intro k
  induction k with
  | zero =>
    intro S hcard hstrict
    rw [hcard, mul_zero] at hstrict
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    rw [hS, Finset.sum_empty] at hstrict
    omega
  | succ k ih =>
    intro S hcard hstrict
    by_cases hall : ∀ v ∈ S, m + 1 ≤ ((H.neighborFinset v) ∩ S).card
    · exact ⟨S, Finset.card_pos.mp (by omega), hall⟩
    · push Not at hall
      obtain ⟨u, huS, hult⟩ := hall
      have hdrop := sum_induced_deg_erase H S huS
      have hcard' : (S.erase u).card = k := by rw [Finset.card_erase_of_mem huS, hcard]; rfl
      have hstrict' : 2 * m * (S.erase u).card <
          ∑ v ∈ S.erase u, ((H.neighborFinset v) ∩ (S.erase u)).card := by
        have h1 : 2 * ((H.neighborFinset u) ∩ S).card ≤ 2 * m := by omega
        have h2 : 2 * m * (k + 1) = 2 * m * k + 2 * m := by ring
        rw [hcard']
        rw [hcard, h2] at hstrict
        omega
      exact ih (S.erase u) hcard' hstrict'

private lemma exists_minDegree_core {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℕ)
    (he : q * n < H.edgeFinset.card) :
    ∃ T : Finset (Fin n), T.Nonempty ∧ ∀ v ∈ T, q + 1 ≤ ((H.neighborFinset v) ∩ T).card := by
  refine exists_minDegree_core_aux H q n Finset.univ (by simp) ?_
  have hsum : ∑ v ∈ (Finset.univ : Finset (Fin n)), ((H.neighborFinset v) ∩ Finset.univ).card =
      2 * H.edgeFinset.card := by
    simp only [Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    exact H.sum_degrees_eq_twice_card_edges
  rw [hsum, Finset.card_univ, Fintype.card_fin]
  have : 2 * q * n = 2 * (q * n) := by ring
  omega

private lemma exists_leaf_of_isTree {V : Type} [Fintype V] {T : SimpleGraph V}
    (htree : T.IsTree) (h2 : 2 ≤ Fintype.card V) :
    ∃ v : V, T.degree v = 1 := by
  have hsum : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := by
    have := htree.card_edgeFinset
    omega
  have hpos_deg : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hwv⟩ : ∃ w : V, w ≠ v := by
      by_contra hall
      push Not at hall
      have hle1 : Fintype.card V ≤ 1 := by
        have hsub : (Finset.univ : Finset V) ⊆ {v} := fun x _ => mem_singleton.mpr (hall x)
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
    obtain ⟨p⟩ := htree.isConnected v w
    cases p with
    | nil => exact absurd rfl hwv.symm
    | @cons _ u _ hvu _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr hvu⟩
  by_contra hno1
  push Not at hno1
  have hge2 : ∀ v : V, 2 ≤ T.degree v := fun v => by
    have h1 := hpos_deg v
    have hne := hno1 v
    omega
  have hlb : 2 * Fintype.card V ≤ ∑ v : V, T.degree v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum fun v _ => hge2 v
  omega

private lemma walk_first_edge {V : Type} {T : SimpleGraph V} {a b : V}
    (w : T.Walk a b) (hab : a ≠ b) : ∃ x : V, T.Adj a x ∧ x ∈ w.support.tail := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h w' => exact ⟨_, h, Walk.start_mem_support w'⟩

private lemma tree_embed_core {n : ℕ} (H : SimpleGraph (Fin n)) (m : ℕ)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSdeg : ∀ x ∈ S, m ≤ ((H.neighborFinset x) ∩ S).card) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∀ (V : Type) [Fintype V] (T : SimpleGraph V),
        Fintype.card V = k → T.IsTree →
        ∃ f : T.Copy H, ∀ v : V, f v ∈ S := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklem V _ T hcard htree
    cases k with
    | zero =>
      obtain ⟨x₀, hx₀⟩ := hSne
      haveI hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let f0 : T.Copy H :=
        { toHom := ⟨fun _ => x₀, fun {a b} hab => absurd (Subsingleton.elim a b) (T.ne_of_adj hab)⟩
          injective' := fun a b _ => Subsingleton.elim a b }
      exact ⟨f0, fun _ => hx₀⟩
    | succ k' =>
      obtain ⟨ℓ, hℓdeg⟩ := exists_leaf_of_isTree htree (by omega)
      have hℓcard : (T.neighborFinset ℓ).card = 1 := by
        rwa [card_neighborFinset_eq_degree]
      obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hℓcard
      have hℓu : T.Adj ℓ u := (SimpleGraph.mem_neighborFinset T ℓ u).mp (by rw [hu_eq]; exact mem_singleton_self u)
      have hℓ_uniq : ∀ w : V, T.Adj ℓ w → w = u := by
        intro w hw
        have : w ∈ T.neighborFinset ℓ := (SimpleGraph.mem_neighborFinset T ℓ w).mpr hw
        rw [hu_eq, mem_singleton] at this
        exact this
      have hu_ne : u ≠ ℓ := (T.ne_of_adj hℓu).symm
      let V' := {v : V // v ≠ ℓ}
      let T' : SimpleGraph V' := T.induce {v : V | v ≠ ℓ}
      have hcard' : Fintype.card V' = k' + 1 := by
        have h1 : Fintype.card {v : V // ¬ v = ℓ} = Fintype.card V - Fintype.card {v : V // v = ℓ} :=
          Fintype.card_subtype_compl (fun v : V => v = ℓ)
        have h2 : Fintype.card {v : V // v = ℓ} = 1 := Fintype.card_unique
        change Fintype.card {v : V // ¬ v = ℓ} = k' + 1
        omega
      haveI : Nonempty V' := ⟨⟨u, hu_ne⟩⟩
      have htree' : T'.IsTree := by
        refine ⟨⟨fun a b => ?_⟩, ?_⟩
        · obtain ⟨p⟩ := htree.connected a.1 b.1
          let q := p.toPath
          have hno_ℓ : ℓ ∉ q.1.support := by
            intro hmem
            have hne_a : ℓ ≠ a.1 := a.2.symm
            have hne_b : ℓ ≠ b.1 := b.2.symm
            have h2nbr : ∃ x y : V, x ≠ y ∧ T.Adj ℓ x ∧ T.Adj ℓ y := by
              let p1 := q.1.takeUntil ℓ hmem
              let p2 := q.1.dropUntil ℓ hmem
              obtain ⟨x, hℓx, hx_tail⟩ := walk_first_edge p1.reverse hne_a
              obtain ⟨y, hℓy, hy_tail⟩ := walk_first_edge p2 hne_b
              refine ⟨x, y, ?_, hℓx, hℓy⟩
              intro hxy
              have hsplit : q.1 = p1.append p2 := (Walk.take_spec q.1 hmem).symm
              have hsup : q.1.support = p1.support ++ p2.support.tail := by
                rw [hsplit, Walk.support_append]
              have hnodup : q.1.support.Nodup := q.2.support_nodup
              rw [hsup] at hnodup
              have hx_in_p1 : x ∈ p1.support := by
                have hx_rev : x ∈ p1.reverse.support := List.mem_of_mem_tail hx_tail
                simpa [Walk.support_reverse] using hx_rev
              have hdisj := List.nodup_append.mp hnodup
              exact hdisj.2.2 x hx_in_p1 y hy_tail hxy
            obtain ⟨x, y, hxy, hx, hy⟩ := h2nbr
            exact hxy ((hℓ_uniq x hx).trans (hℓ_uniq y hy).symm)
          have hlift : ∀ {c d : V} (w : T.Walk c d), (∀ z ∈ w.support, z ≠ ℓ) →
              (hc : c ≠ ℓ) → (hd : d ≠ ℓ) → T'.Reachable ⟨c, hc⟩ ⟨d, hd⟩ := by
            intro c d w
            induction w with
            | nil => intro _ _ _; exact Reachable.refl _
            | @cons c₁ c₂ d h12 w' ihw =>
              intro hsup hc₁ hd
              have hc₂ : c₂ ≠ ℓ := hsup c₂ (List.mem_cons_of_mem _ (Walk.start_mem_support w'))
              have hadj' : T'.Adj ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ := h12
              exact (Adj.reachable hadj').trans
                (ihw (fun z hz => hsup z (List.mem_cons_of_mem _ hz)) hc₂ hd)
          exact hlift q.1 (fun z hz hzeq => hno_ℓ (hzeq ▸ hz)) a.2 b.2
        · intro a p hp
          let hhom : T' →g T := ⟨Subtype.val, fun h => h⟩
          exact htree.isAcyclic (p.map hhom) (hp.map (fun _ _ h => Subtype.ext h))
      obtain ⟨f', hf'S⟩ := ih (by omega) (by omega) V' T' hcard' htree'
      let img : Finset (Fin n) := Finset.univ.image (fun v : V' => f' v)
      have himg_card : img.card ≤ k' + 1 :=
        (Finset.card_image_le).trans (by rw [Finset.card_univ, hcard'])
      have hnbr_card : m ≤ ((H.neighborFinset (f' ⟨u, hu_ne⟩)) ∩ S).card :=
        hSdeg (f' ⟨u, hu_ne⟩) (hf'S ⟨u, hu_ne⟩)
      have hdiff_pos : 0 < (((H.neighborFinset (f' ⟨u, hu_ne⟩)) ∩ S) \ img).card := by
        have h1 := Finset.card_sdiff_add_card_inter ((H.neighborFinset (f' ⟨u, hu_ne⟩)) ∩ S) img
        have h2 : (((H.neighborFinset (f' ⟨u, hu_ne⟩)) ∩ S) ∩ img).card ≤ img.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hy_in, hy_not_img⟩ := mem_sdiff.mp hy_mem
      obtain ⟨hy_adj, hy_S⟩ := mem_inter.mp hy_in
      have hy_adj' : H.Adj (f' ⟨u, hu_ne⟩) y := (SimpleGraph.mem_neighborFinset H (f' ⟨u, hu_ne⟩) y).mp hy_adj
      have hy_ne_img : ∀ v : V', f' v ≠ y := fun v hv =>
        hy_not_img (mem_image.mpr ⟨v, mem_univ v, hv⟩)
      let g : V → Fin n := fun v => if hv : v = ℓ then y else f' ⟨v, hv⟩
      have hg_rel : ∀ {a b : V}, T.Adj a b → H.Adj (g a) (g b) := by
        intro a b hab
        by_cases ha : a = ℓ
        · subst ha
          have hb : b = u := hℓ_uniq b hab
          subst hb
          simp only [g, dif_pos rfl, dif_neg hu_ne]
          exact hy_adj'.symm
        · by_cases hb : b = ℓ
          · subst hb
            have ha' : a = u := hℓ_uniq a hab.symm
            subst ha'
            simp only [g, dif_neg hu_ne, dif_pos rfl]
            exact hy_adj'
          · simp only [g, dif_neg ha, dif_neg hb]
            exact f'.toHom.map_rel hab
      have hg_inj : Function.Injective g := by
        intro a b hab
        by_cases ha : a = ℓ
        · by_cases hb : b = ℓ
          · exact ha.trans hb.symm
          · simp only [g, dif_pos ha, dif_neg hb] at hab
            exact absurd hab.symm (hy_ne_img ⟨b, hb⟩)
        · by_cases hb : b = ℓ
          · simp only [g, dif_neg ha, dif_pos hb] at hab
            exact absurd hab (hy_ne_img ⟨a, ha⟩)
          · simp only [g, dif_neg ha, dif_neg hb] at hab
            exact congrArg Subtype.val (f'.injective hab)
      let f : T.Copy H := { toHom := ⟨g, hg_rel⟩, injective' := hg_inj }
      refine ⟨f, fun v => ?_⟩
      change g v ∈ S
      by_cases hv : v = ℓ
      · simp only [g, dif_pos hv]; exact hy_S
      · simp only [g, dif_neg hv]; exact hf'S ⟨v, hv⟩

private lemma tree_extremalNumber_le (q : ℕ) (G : SimpleGraph (Fin q))
    (hconn : G.Connected) (hacyc : G.IsAcyclic) (n : ℕ) :
    extremalNumber n G ≤ q * n := by
  unfold SimpleGraph.extremalNumber
  refine Finset.sup_le fun H hH => ?_
  have hfree : ¬ G ⊑ H := (Finset.mem_filter.mp hH).2
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hSne, hSdeg⟩ := exists_minDegree_core H q hgt
  have hq1 : 1 ≤ q := by
    have : 0 < Fintype.card (Fin q) := Fintype.card_pos_iff.mpr hconn.nonempty
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨f, _⟩ := tree_embed_core H (q + 1) S hSne hSdeg q hq1 (by omega) (Fin q) G
    (Fintype.card_fin q) ⟨hconn, hacyc⟩
  exact hfree ⟨f⟩

private lemma nonacyclic_and_four_le (q : ℕ) (G : SimpleGraph (Fin q))
    (hbip : G.IsBipartite) (hconn : G.Connected)
    (hsup : Tendsto (fun n : ℕ => (extremalNumber n G : ℝ) / n) atTop atTop) :
    ¬ G.IsAcyclic ∧ 4 ≤ q := by
  have hna : ¬ G.IsAcyclic := by
    intro hacyc
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsup.eventually_gt_atTop (q : ℝ))
    have hgt := hN (max N 1) (le_max_left N 1)
    have hpos : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < max N 1 by omega)
    have hle : (extremalNumber (max N 1) G : ℝ) ≤ (q : ℝ) * ((max N 1 : ℕ) : ℝ) := by
      exact_mod_cast tree_extremalNumber_le q G hconn hacyc (max N 1)
    have hdiv : (extremalNumber (max N 1) G : ℝ) / ((max N 1 : ℕ) : ℝ) ≤ (q : ℝ) :=
      (div_le_iff₀ hpos).mpr hle
    linarith
  refine ⟨hna, ?_⟩
  unfold SimpleGraph.IsAcyclic at hna
  push Not at hna
  obtain ⟨v, w, hw⟩ := hna
  have hlen3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨c⟩ := hbip
  have heven : Even w.length := by
    have hcol : ∀ {a b : Fin q} (p : G.Walk a b),
        (c b).val % 2 = ((c a).val + p.length) % 2 := by
      intro a b p
      induction p with
      | nil => simp
      | @cons a₁ a₂ b h12 p' ih =>
        have hvalid : c a₁ ≠ c a₂ := c.valid h12
        have h1 : (c a₁).val < 2 := (c a₁).isLt
        have h2 : (c a₂).val < 2 := (c a₂).isLt
        have hne : (c a₁).val ≠ (c a₂).val := fun h => hvalid (Fin.ext h)
        simp only [Walk.length_cons]
        omega
    have hself := hcol w
    rw [even_iff_two_dvd]
    omega
  obtain ⟨k, hk⟩ := heven
  have hlen4 : 4 ≤ w.length := by omega
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hle_q : w.support.tail.length ≤ Fintype.card (Fin q) := by
    have h1 : w.support.tail.toFinset.card = w.support.tail.length :=
      List.toFinset_card_of_nodup hnodup
    rw [← h1]
    exact Finset.card_le_univ _
  rw [htail_len, Fintype.card_fin] at hle_q
  omega

end OMA.P_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1.H1 :=
  ⟨OMA.P_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1_H1.tree_extremalNumber_le,
   OMA.P_Erdos713_erdos_713_parts_i_R3_H3_R1_H2_R1_H1.nonacyclic_and_four_le⟩
