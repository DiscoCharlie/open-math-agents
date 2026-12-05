import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1.H1 := by
  intro U G c R P hPinf hfin
  have hcov : ∀ p ∈ P, ∃ x ∈ R, ∃ y ∈ R, G.Adj x y ∧ c x y = p := by
    intro p hp
    have hnot := hfin {p} (by simpa using hp)
    by_contra hno
    push_neg at hno
    apply hnot
    refine ⟨fun _ => p, fun _ _ => Finset.mem_singleton_self p, ?_⟩
    intro x hx y hy hxy ⟨h1, _⟩
    exact hno x hx y hy hxy h1.symm
  refine ⟨?_, hcov⟩
  intro hRfin
  have hprod : (R ×ˢ R).Finite := hRfin.prod hRfin
  have himg : ((fun q : U × U => c q.1 q.2) '' (R ×ˢ R)).Finite := hprod.image _
  have hsub : P ⊆ (fun q : U × U => c q.1 q.2) '' (R ×ˢ R) := by
    intro p hp
    rcases hcov p hp with ⟨x, hx, y, hy, _, hcp⟩
    exact ⟨(x, y), ⟨hx, hy⟩, hcp⟩
  exact hPinf (himg.subset hsub)
