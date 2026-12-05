import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos159_erdos_159_R1_H2_R1_H2_R1.H1 := by
  intro n m G S hn hne hdeg
  rcases hne with ⟨x, hx⟩
  constructor
  · have := x.isLt; omega
  · rcases hdeg x hx with ⟨hS, hxd⟩
    have h1 : (S.filter (G.Adj x)).card + 1 ≤ 2 * n := by omega
    have h2 : 16 * n * ((S.filter (G.Adj x)).card + 1) ≤ 16 * n * (2 * n) :=
      Nat.mul_le_mul_left (16 * n) h1
    nlinarith
