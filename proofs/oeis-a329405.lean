import OMAStatements.S_oeis_a329405
import Mathlib

namespace OMA.P_a329405
open OMA.S_oeis_a329405 Finset

def S (l : List ℕ) (n : ℕ) : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ∉ l ∧ ∀ x ∈ l.drop (n - 2), ¬ (x + k).Prime}

lemma S_bnd (l : List ℕ) (n : ℕ) (hl : l.length = n) : ∃ k ∈ S l n, k ≤ 6 * n + 11 := by
  have h2 : ∃ x y : ℕ, ∀ z ∈ l.drop (n - 2), z = x ∨ z = y := by
    have hlen : (l.drop (n - 2)).length ≤ 2 := by rw [List.length_drop]; omega
    rcases h : l.drop (n - 2) with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩
    · exact ⟨0, 0, by simp⟩
    · exact ⟨u, u, by simp⟩
    · exact ⟨u, v, by simp⟩
    · rw [h] at hlen; simp at hlen
  obtain ⟨x, y, hxy⟩ := h2
  set c := (3 * x + 8 * y) % 6
  have ⟨j, hj, hnot⟩ : ∃ j ≤ l.length, c + 6 * (j + 1) ∉ l := by
    by_contra hc; push Not at hc
    have hsub : (range (l.length + 1)).image (fun j => c + 6 * (j + 1)) ⊆ l.toFinset := fun k hk => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk; exact List.mem_toFinset.2 (hc j (by have := mem_range.1 hj; omega))
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ (fun _ _ h => by omega), card_range] at h1
    have := List.toFinset_card_le (l := l); omega
  refine ⟨c + 6 * (j + 1), ⟨by omega, hnot, fun z hz hp => ?_⟩, by omega⟩
  rcases hxy z hz with rfl | rfl
  · rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h | h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega

lemma pre_s (n : ℕ) : pre (n + 1) = pre n ++ [sInf (S (pre n) n)] := rfl
lemma len_pre : ∀ n, (pre n).length = n | 0 => rfl | n + 1 => by rw [pre_s, List.length_append, len_pre n, List.length_singleton]
lemma a_succ (n : ℕ) : a (n + 1) = sInf (S (pre n) n) := by show (pre (n + 1)).getLastD 0 = _; rw [pre_s]; simp
lemma a_mem (n : ℕ) : a (n + 1) ∈ S (pre n) n := by
  obtain ⟨k, hk, _⟩ := S_bnd (pre n) n (len_pre n); rw [a_succ]; exact Nat.sInf_mem ⟨k, hk⟩

lemma a_le (i : ℕ) : a i ≤ 6 * i + 5 := by
  rcases i with _ | n; · change 0 ≤ _; omega
  · obtain ⟨k, hk, hb⟩ := S_bnd (pre n) n (len_pre n); have : a (n + 1) ≤ k := by rw [a_succ]; exact Nat.sInf_le hk
    omega

lemma mem_pre (n k : ℕ) : k ∈ pre n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = k := by
  have hmap (m : ℕ) : pre m = (List.range m).map fun i => a (i + 1) := by
    induction m with | zero => rfl | succ m ih => rw [pre_s, List.range_succ, List.map_append, ← ih]; simp [a_succ]
  rw [hmap, List.mem_map]
  exact ⟨fun ⟨i, hi, he⟩ => ⟨i + 1, by omega, by have := List.mem_range.1 hi; omega, he⟩,
    fun ⟨j, hj1, hj2, he⟩ => ⟨j - 1, List.mem_range.2 (by omega), by rwa [Nat.sub_add_cancel hj1]⟩⟩

lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩; exact (a_mem k).1

lemma a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  have hne (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) : a u ≠ a v := fun e => by
    obtain ⟨t, rfl⟩ : ∃ t, v = t + 1 := ⟨v - 1, by omega⟩
    exact (a_mem t).2.1 ((mem_pre t _).2 ⟨u, hu, by omega, e⟩)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd h (hne i j hi hlt)
  · rfl
  · exact absurd h.symm (hne j i hj hgt)

lemma surj (m : ℕ) (hm : 1 ≤ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hc; have hmiss : ∀ n, 1 ≤ n → a n ≠ m := fun n hn h => hc ⟨n, hn, h⟩
  have hdrop (n : ℕ) : (pre (n + 2)).drop (n + 2 - 2) = [a (n + 1), a (n + 2)] := by
    have hda (l₁ l₂ : List ℕ) : (l₁ ++ l₂).drop l₁.length = l₂ := by induction l₁ with | nil => rfl | cons _ _ ih => exact ih
    have h := hda (pre n) [a (n + 1), a (n + 2)]; rw [len_pre] at h
    rw [show pre (n + 2) = pre n ++ [a (n + 1), a (n + 2)] by
      show pre (n + 1 + 1) = _; rw [pre_s (n + 1), ← a_succ (n + 1), pre_s n, ← a_succ n]; simp, Nat.add_sub_cancel]; exact h
  have block (n : ℕ) (h1 : ¬ (a (n + 1) + m).Prime) (h2 : ¬ (a (n + 2) + m).Prime) : a (n + 3) < m := by
    have hmS : m ∈ S (pre (n + 2)) (n + 2) := ⟨hm, fun h => by obtain ⟨j, hj1, _, hj3⟩ := (mem_pre _ _).1 h; exact hmiss j hj1 hj3,
      fun x hx => by rw [hdrop] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption⟩
    have : a (n + 3) ≤ m := by rw [a_succ]; exact Nat.sInf_le hmS
    have := hmiss (n + 3) (by omega); omega
  let P (x : ℕ) : Finset ℕ := (range (x + 1)).filter Nat.Prime
  let idx (t : ℕ) : ℕ := if (a (2 * t + 1) + m).Prime then 2 * t + 1 else 2 * t + 2
  have key (N : ℕ) : N ≤ m + (P (12 * N + 5 + m)).card := by
    have h1 := card_filter_add_card_filter_not (s := range N) (fun t => (a (idx t) + m).Prime)
    rw [card_range] at h1
    have hG : ((range N).filter fun t => (a (idx t) + m).Prime).card ≤ (P (12 * N + 5 + m)).card :=
      card_le_card_of_injOn (fun t => a (idx t) + m)
        (fun t ht => by
          obtain ⟨ht1, ht2⟩ := mem_filter.1 ht; rw [mem_range] at ht1
          have := a_le (idx t); have : idx t ≤ 2 * t + 2 := by dsimp [idx]; split_ifs <;> omega
          dsimp only; exact mem_filter.2 ⟨mem_range.2 (by omega), ht2⟩)
        (fun s _ t _ hst => by
          dsimp only at hst
          have : 2 * s + 1 ≤ idx s ∧ idx s ≤ 2 * s + 2 := by dsimp [idx]; split_ifs <;> omega
          have : 2 * t + 1 ≤ idx t ∧ idx t ≤ 2 * t + 2 := by dsimp [idx]; split_ifs <;> omega
          have := a_inj (idx s) (idx t) (by omega) (by omega) (by omega); omega)
    have hH : ((range N).filter fun t => ¬ (a (idx t) + m).Prime).card ≤ (range m).card :=
      card_le_card_of_injOn (fun t => a (2 * t + 3))
        (fun t ht => by
          have h := (mem_filter.1 ht).2; dsimp [idx] at h
          have hnp : ¬ (a (2 * t + 1) + m).Prime ∧ ¬ (a (2 * t + 2) + m).Prime := by
            by_cases h1 : (a (2 * t + 1) + m).Prime; · rw [if_pos h1] at h; exact absurd h1 h
            · rw [if_neg h1] at h; exact ⟨h1, h⟩
          exact mem_range.2 (block (2 * t) hnp.1 hnp.2))
        (fun s _ t _ hst => by have := a_inj (2 * s + 3) (2 * t + 3) (by omega) (by omega) hst; omega)
    rw [card_range] at hH; omega
  have hpc (x : ℕ) : 13 * (P x).card ≤ x + 13 * (4 ^ 13 + 1) := by
    set T := 4 ^ 13
    have h1 := card_filter_add_card_filter_not (s := P x) (fun p => p ≤ T)
    have hsm : ((P x).filter fun p => p ≤ T).card ≤ T + 1 := by
      simpa using card_le_card (show (P x).filter (fun p => p ≤ T) ⊆ range (T + 1) from fun p hp => mem_range.2 (by have := (mem_filter.1 hp).2; omega))
    have hlg : 13 * ((P x).filter fun p => ¬ p ≤ T).card ≤ x := by
      set s := (P x).filter fun p => ¬ p ≤ T
      have hpow : 4 ^ (13 * s.card) ≤ 4 ^ x := by
        rw [pow_mul]
        calc (4 ^ 13) ^ s.card ≤ ∏ p ∈ s, p := pow_card_le_prod s (fun p => p) T fun p hp => by have := (mem_filter.1 hp).2; omega
          _ ≤ ∏ p ∈ P x, p := prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ => (mem_filter.1 hp).2.one_lt.le
          _ ≤ 4 ^ x := primorial_le_four_pow x
      by_contra hc; have h5 : 4 ^ (x + 1) ≤ 4 ^ (13 * s.card) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 0 < 4 ^ x := pow_pos (by norm_num) x; rw [pow_succ] at h5; omega
    omega
  have := key (14 * m + 6 + 13 * (4 ^ 13 + 1)); have := hpc (12 * (14 * m + 6 + 13 * (4 ^ 13 + 1)) + 5 + m); omega

end OMA.P_a329405

theorem OMA.solution : type_of% @OMA.S_oeis_a329405.main := ⟨OMA.P_a329405.a_pos, OMA.P_a329405.a_inj, OMA.P_a329405.surj⟩
