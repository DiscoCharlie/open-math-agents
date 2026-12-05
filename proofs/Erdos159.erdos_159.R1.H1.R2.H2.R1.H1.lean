import OMAReductions.R_Erdos159_erdos_159_R1_H1_R2_H2_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R2_H2_R1.H1 := by
  intro n m G S hn hKn hdeg htf
  have hind_lt : ∀ I : Finset (Fin m), G.IsIndepSet (I : Set (Fin m)) → I.card < n := by
    intro I hI
    by_contra hge
    push_neg at hge
    rcases Finset.exists_subset_card_eq hge with ⟨J, hJI, hJcard⟩
    let e : Fin n ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJcard)).symm
    let f : Fin n → Fin m := fun i => (e i).val
    have hinj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
    have hmap : ∀ {a b : Fin n}, (completeGraph (Fin n)).Adj a b → Gᶜ.Adj (f a) (f b) := by
      intro a b hab
      have hne : f a ≠ f b := fun h => hab (hinj h)
      refine ⟨hne, ?_⟩
      exact hI (hJI (e a).2) (hJI (e b).2) hne
    exact hKn ⟨⟨⟨f, hmap⟩, hinj⟩⟩
  have hnbr : ∀ x ∈ S, (S.filter (G.Adj x)).card < n := by
    intro x hx
    apply hind_lt
    intro y hy z hz hyz hGyz
    simp only [Finset.mem_coe, Finset.mem_filter] at hy hz
    have hxy : x ≠ y := G.ne_of_adj hy.2
    have hxz : x ≠ z := G.ne_of_adj hz.2
    apply htf {x, y, z}
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> first | exact hx | exact hy.1 | exact hz.1
    · refine ⟨?_, Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hy.2
      · exact hz.2
      · exact hy.2.symm
      · exact (hab rfl).elim
      · exact hGyz
      · exact hz.2.symm
      · exact hGyz.symm
      · exact (hab rfl).elim
  have hScard : S.card ≤ 16 * n ^ 2 := by
    by_cases hne : S.Nonempty
    · rcases hne with ⟨x, hx⟩
      have h1 := hdeg x hx
      have h2 := hnbr x hx
      have h3 : (S.filter (G.Adj x)).card + 1 ≤ n := h2
      calc S.card ≤ 16 * n * ((S.filter (G.Adj x)).card + 1) := h1
        _ ≤ 16 * n * n := Nat.mul_le_mul_left _ h3
        _ = 16 * n ^ 2 := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  refine ⟨hind_lt, hnbr, hScard, ?_⟩
  rintro ⟨x, hx⟩
  have h1 : ({x} : Finset (Fin m)).card < n :=
    hind_lt {x} (by simp [SimpleGraph.IsIndepSet])
  simp only [Finset.card_singleton] at h1
  omega
