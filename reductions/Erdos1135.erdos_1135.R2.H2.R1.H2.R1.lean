import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1

open Finset Function

def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8192 < n → n % 4 = 3 → n % 3 ≠ 0 →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k →
    8195 ≤ n ∧ (n % 12 = 7 ∨ n % 12 = 11) ∧ 317 ≤ k ∧ s + m ≤ k

def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ (n k : ℕ), 8195 ≤ n → (n % 12 = 7 ∨ n % 12 = 11) → 317 ≤ k →
    (∀ i : ℕ, n ≤ T^[i] n) → Set.InjOn (fun i => T^[i] n) (Set.Iio k) →
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    let m := ((range k).filter fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1).card
    200 ≤ s → 3 ^ s < 2 ^ k → s + m ≤ k →
    (n - 2) * (2 ^ k) ^ 6 ≤ (n - 2 + 2 * s) * (3 ^ s) ^ 6 →
    2 ≤ m → m ≤ 91 → T^[k] n ≠ n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H2_R1.H2 := by
  intro h1 h2 n k hn h4 h3 _ hmin hinj
  dsimp only
  intro hs hlt hbound hm2 hm91
  rcases h1 n k hn h4 h3 hs hlt with ⟨hn', h12, hk317, hsm⟩
  exact h2 n k hn' h12 hk317 hmin hinj hs hlt hsm hbound hm2 hm91

end OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1
