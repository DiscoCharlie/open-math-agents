import OMAReductions.R_Erdos552_erdos_552_parts_ii_R1

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ n ≤ p ^ 2 ∧
    (∀ r : ℕ, r.Prime → n ≤ r ^ 2 → p ≤ r) ∧
    Nat.sqrt n ≤ p ∧ p ≤ 2 * (Nat.sqrt n + 1)

def H2 : Prop :=
  let f := fun n : ℕ => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))
  ∀ K B : ℕ, ∃ n : ℕ, B < n ∧
    ∀ p : ℕ, p.Prime → n ≤ p ^ 2 →
      (∀ r : ℕ, r.Prime → n ≤ r ^ 2 → p ≤ r) →
      Nat.sqrt n ≤ p → p ≤ 2 * (Nat.sqrt n + 1) →
      ((Ico n (p ^ 2)).filter (fun i => f (i + 1) = f i)).card + p + K + 1 ≤
        ((Ico n (p ^ 2)).filter (fun i => f (i + 1) = f i + 2)).card + Nat.sqrt n

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_Erdos552_erdos_552_parts_ii_R1.H3, H2] at h2 ⊢
  intro K B
  rcases h2 K B with ⟨n, hnB, hnp⟩
  rcases h1 n with ⟨p, hp, hnp2, hmin, hlb, hub⟩
  exact ⟨n, p, hnB, hp, hnp2, hmin, hnp p hp hnp2 hmin hlb hub⟩

end OMA.R_Erdos552_erdos_552_parts_ii_R1_H3_R1
