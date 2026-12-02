import OMAStatements.S_oeis_a287104
import Mathlib

namespace OMA.P_oeis_a287104
open OMA.S_oeis_a287104

def sg (l : List ℕ) : List ℕ := l.flatMap sub
def itl : ℕ → List ℕ → List ℕ | 0, l => l | k + 1, l => sg (itl k l)
def P (k : ℕ) : List ℕ := itl k [1]

lemma itl_append (k : ℕ) (l1 l2 : List ℕ) : itl k (l1 ++ l2) = itl k l1 ++ itl k l2 := by
  induction k with | zero => rfl | succ k ih => simp [itl, ih, sg]

lemma itl_succ' (k : ℕ) (l : List ℕ) : itl (k + 1) l = itl k (sg l) := by
  induction k with | zero => rfl | succ k ih => show sg (itl (k + 1) l) = sg (itl k (sg l)); rw [ih]

lemma itl_len (k : ℕ) (l : List ℕ) : l.length ≤ (itl k l).length := by
  have hsg (l : List ℕ) : l.length ≤ (sg l).length := by
    induction l with
    | nil => simp [sg]
    | cons c l ih =>
      have : 1 ≤ (sub c).length := by rcases c with _ | _ | c <;> simp [sub]
      simp [sg] at ih ⊢; omega
  induction k with | zero => exact le_refl _ | succ k ih => exact ih.trans (hsg _)

lemma P_succ (k : ℕ) : P (k + 1) = P k ++ itl k [2] := by
  show itl (k + 1) [1] = _; rw [itl_succ']; exact itl_append k [1] [2]

lemma P_len (k : ℕ) : k + 1 ≤ (P k).length := by
  induction k with
  | zero => simp [P, itl]
  | succ k ih => rw [P_succ, List.length_append]; have := itl_len k [2]; simp at this; omega

lemma a_eq (j d : ℕ) : a (j + 1) = (P (j + d)).getD j 0 := by
  have hpre (k d : ℕ) : P k <+: P (k + d) := by
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (by show P (k + d) <+: P (k + d + 1); rw [P_succ]; exact List.prefix_append _ _)
  have hP (j d : ℕ) : (P (j + d)).getD j 0 = (P j).getD j 0 := by
    obtain ⟨t, ht⟩ := hpre j d; rw [← ht]; exact List.getD_append _ _ _ _ (P_len j)
  have hiter (k : ℕ) : iter k = itl k [0] := by
    induction k with | zero => rfl | succ k ih => simp [iter, itl, ih, sg]
  rw [hP, a]
  have hs : iter (j + 1) = P j ++ iter j := by rw [hiter, hiter, itl_succ']; exact itl_append j [1] [0]
  rw [hs]; exact List.getD_append _ _ _ _ (P_len j)

def F : List (List ℕ) :=
  [[], [1], [2, 1], [0, 2, 1], [1, 0, 2, 1], [0, 1, 0, 2, 1], [1, 0, 1, 0, 2, 1],
   [2, 1, 0, 1, 0, 2], [1, 2, 1, 0, 1, 0], [0, 1, 2, 1, 0, 1], [1, 0, 1, 2, 1, 0],
   [2, 1, 0, 1, 2, 1], [0, 2, 1, 0, 1, 2], [1, 0, 2, 1, 0, 1], [2, 1, 0, 2, 1, 0],
   [1, 2, 1, 0, 2, 1], [0, 1, 2, 1, 0, 2], [0, 1, 0, 2, 1, 0], [0, 2, 1, 0, 1, 0]]

def step (s : List ℕ) (c : ℕ) : Option (List ℕ) :=
  if c < 3 ∧ (c :: s).take 6 ∈ F then some ((c :: s).take 6) else none

def run : List ℕ → List ℕ → Option (List ℕ)
  | s, [] => some s
  | s, c :: l => (step s c).bind fun t => run t l

def phi (s : List ℕ) : List ℕ := ((sg s.reverse).reverse).take 6

lemma run_append (l1 l2 s : List ℕ) : run s (l1 ++ l2) = (run s l1).bind fun t => run t l2 := by
  induction l1 generalizing s with
  | nil => simp [run]
  | cons c l ih => simp only [List.cons_append, run]; cases step s c <;> simp [ih]

lemma step_spec {s t : List ℕ} {c : ℕ} (h : step s c = some t) :
    c < 3 ∧ t ∈ F ∧ t = (c :: s).take 6 := by
  unfold step at h; split_ifs at h with hc; cases h; exact ⟨hc.1, hc.2, rfl⟩

lemma sim_table : ∀ s ∈ F, ∀ c ∈ [0, 1, 2], ∀ t ∈ F,
    step s c = some t → run (phi s) (sub c) = some (phi t) := by decide +kernel

lemma run_P (k : ℕ) : ∃ t, t ∈ F ∧ run [] (P k) = some t := by
  have sim : ∀ l s t : List ℕ, s ∈ F → run s l = some t → run (phi s) (sg l) = some (phi t) ∧ t ∈ F := by
    intro l; induction l with
    | nil => intro s t hs h; cases h; exact ⟨by simp [sg, run], hs⟩
    | cons c l ih =>
      intro s t hs h; simp only [run] at h
      cases h1 : step s c with
      | none => simp [h1] at h
      | some s1 =>
        rw [h1] at h; simp only [Option.bind_some] at h
        obtain ⟨hc, hs1, -⟩ := step_spec h1
        have h2 := sim_table s hs c (by interval_cases c <;> simp) s1 hs1 h1
        obtain ⟨h3, h4⟩ := ih s1 t hs1 h
        exact ⟨by rw [show sg (c :: l) = sub c ++ sg l by simp [sg], run_append, h2]; simpa using h3, h4⟩
  induction k with
  | zero => exact ⟨[1], by decide +kernel, by decide +kernel⟩
  | succ k ih =>
    obtain ⟨t, ht, h⟩ := ih
    obtain ⟨h1, -⟩ := sim (P k) [] t (by decide +kernel) h
    rw [show phi [] = [] by decide +kernel] at h1
    exact ⟨phi t, (by decide +kernel : ∀ t ∈ F, phi t ∈ F) t ht, h1⟩

lemma window (i : ℕ) : [a (i + 6), a (i + 5), a (i + 4), a (i + 3), a (i + 2), a (i + 1)] ∈ F := by
  obtain ⟨t, -, ht⟩ := run_P (i + 5)
  have hlen := P_len (i + 5)
  have hl : P (i + 5) = (P (i + 5)).take i ++ [a (i + 1), a (i + 2), a (i + 3), a (i + 4), a (i + 5), a (i + 6)] ++
      (P (i + 5)).drop (i + 6) := by
    rw [a_eq i 5, a_eq (i + 1) 4, a_eq (i + 2) 3, a_eq (i + 3) 2, a_eq (i + 4) 1, a_eq (i + 5) 0]
    apply List.ext_getElem?; intro n
    rcases lt_or_ge n i with hn | hn
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]; simp [hn]
    · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
        show ((P (i + 5)).take i).length = i by simp; omega]
      obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
      simp only [Nat.add_sub_cancel_left]
      rcases m with _ | _ | _ | _ | _ | _ | m
      all_goals simp [List.getD_eq_getElem?_getD]
      all_goals first | (rw [List.getElem?_eq_getElem (by omega)]; simp) | (congr 1; omega)
  rw [hl, List.append_assoc, run_append] at ht
  obtain ⟨s1, -, h1⟩ := Option.bind_eq_some_iff.mp ht
  rw [run_append] at h1
  obtain ⟨s2, h2, -⟩ := Option.bind_eq_some_iff.mp h1
  simp only [run, Option.bind_eq_some_iff] at h2
  obtain ⟨t1, h1, t2, h2, t3, h3, t4, h4, t5, h5, t6, h6, -⟩ := h2
  obtain ⟨-, -, e1⟩ := step_spec h1; obtain ⟨-, -, e2⟩ := step_spec h2
  obtain ⟨-, -, e3⟩ := step_spec h3; obtain ⟨-, -, e4⟩ := step_spec h4
  obtain ⟨-, -, e5⟩ := step_spec h5; obtain ⟨-, m6, e6⟩ := step_spec h6
  subst e1 e2 e3 e4 e5; simpa [e6] using m6

lemma facts : ∀ t ∈ F, t.length = 6 →
    (t.getD 5 9 = 0 → t.getD 4 9 ≠ 0 ∧ (t.getD 3 9 = 0 ∨ t.getD 2 9 = 0 ∨ t.getD 1 9 = 0)) ∧
    (t.getD 5 9 = 1 → t.getD 4 9 ≠ 1 ∧ (t.getD 3 9 = 1 ∨ t.getD 2 9 = 1)) ∧
    (t.getD 5 9 = 2 → t.getD 4 9 ≠ 2 ∧ t.getD 3 9 ≠ 2 ∧
      (t.getD 2 9 = 2 ∨ t.getD 1 9 = 2 ∨ t.getD 0 9 = 2)) := by decide +kernel

lemma gap (p : ℕ → Prop) (lo hi : ℕ) (h0 : ∃ m, p m)
    (hlo : ∀ m j, p m → 0 < j → j < lo → ¬ p (m + j))
    (hhi : ∀ m, p m → ∃ j, 0 < j ∧ j ≤ hi ∧ p (m + j)) (k : ℕ) :
    lo ≤ Nat.nth p (k + 1) - Nat.nth p k ∧ Nat.nth p (k + 1) - Nat.nth p k ≤ hi := by
  classical
  have inf : {m | p m}.Infinite := Set.infinite_of_forall_exists_gt fun N => by
    induction N with
    | zero => obtain ⟨m, hm⟩ := h0; obtain ⟨j, hj, -, hp⟩ := hhi m hm; exact ⟨m + j, hp, by omega⟩
    | succ N ih => obtain ⟨b, hb, hlt⟩ := ih; obtain ⟨j, hj, -, hp⟩ := hhi b hb; exact ⟨b + j, hp, by omega⟩
  have hm : p (Nat.nth p k) := Nat.nth_mem_of_infinite inf k
  have hm' : p (Nat.nth p (k + 1)) := Nat.nth_mem_of_infinite inf (k + 1)
  have hlt : Nat.nth p k < Nat.nth p (k + 1) := Nat.nth_strictMono inf (Nat.lt_succ_self k)
  obtain ⟨j, hj0, hjhi, hpj⟩ := hhi _ hm
  have hle : Nat.nth p (k + 1) ≤ Nat.nth p k + j := by
    by_contra hcon; have hc := Nat.nth_count hpj
    have h1 : Nat.nth p (Nat.count p (Nat.nth p k + j)) < Nat.nth p (k + 1) := by rw [hc]; omega
    have h2 : Nat.count p (Nat.nth p k + j) < k + 1 := (Nat.nth_strictMono inf).lt_iff_lt.mp h1
    have h3 : Nat.nth p (Nat.count p (Nat.nth p k + j)) ≤ Nat.nth p k :=
      (Nat.nth_strictMono inf).monotone (by omega)
    rw [hc] at h3; omega
  refine ⟨?_, by omega⟩
  by_contra hcon
  exact hlo (Nat.nth p k) (Nat.nth p (k + 1) - Nat.nth p k) hm (by omega) (by omega)
    (by rwa [Nat.add_sub_of_le (le_of_lt hlt)])

end OMA.P_oeis_a287104

open OMA.S_oeis_a287104 OMA.P_oeis_a287104 in
theorem OMA.solution : type_of% @OMA.S_oeis_a287104.main := fun n hn => by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have fa (i : ℕ) : (a (i + 1) = 0 → a (i + 2) ≠ 0 ∧ (a (i + 3) = 0 ∨ a (i + 4) = 0 ∨ a (i + 5) = 0)) ∧
      (a (i + 1) = 1 → a (i + 2) ≠ 1 ∧ (a (i + 3) = 1 ∨ a (i + 4) = 1)) ∧
      (a (i + 1) = 2 → a (i + 2) ≠ 2 ∧ a (i + 3) ≠ 2 ∧ (a (i + 4) = 2 ∨ a (i + 5) = 2 ∨ a (i + 6) = 2)) := by
    simpa using facts _ (window i) (by simp)
  have h0 := gap (fun m => 0 < m ∧ a m = 0) 2 4 ⟨3, by norm_num, by decide +kernel⟩
    (fun m j ⟨hm, h⟩ hj0 hj2 ⟨_, h'⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      obtain rfl : j = 1 := by omega
      exact ((fa i).1 h).1 h')
    (fun m ⟨hm, h⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rcases ((fa i).1 h).2 with h' | h' | h'
      · exact ⟨2, by omega, by omega, by omega, h'⟩
      · exact ⟨3, by omega, by omega, by omega, h'⟩
      · exact ⟨4, by omega, by omega, by omega, h'⟩) k
  have h1 := gap (fun m => 0 < m ∧ a m = 1) 2 3 ⟨1, by norm_num, by decide +kernel⟩
    (fun m j ⟨hm, h⟩ hj0 hj2 ⟨_, h'⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      obtain rfl : j = 1 := by omega
      exact ((fa i).2.1 h).1 h')
    (fun m ⟨hm, h⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rcases ((fa i).2.1 h).2 with h' | h'
      · exact ⟨2, by omega, by omega, by omega, h'⟩
      · exact ⟨3, by omega, by omega, by omega, h'⟩) k
  have h2 := gap (fun m => 0 < m ∧ a m = 2) 3 5 ⟨2, by norm_num, by decide +kernel⟩
    (fun m j ⟨hm, h⟩ hj0 hj2 ⟨_, h'⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · exact ((fa i).2.2 h).1 h'
      · exact ((fa i).2.2 h).2.1 h')
    (fun m ⟨hm, h⟩ => by
      obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rcases ((fa i).2.2 h).2.2 with h' | h' | h'
      · exact ⟨3, by omega, by omega, by omega, h'⟩
      · exact ⟨4, by omega, by omega, by omega, h'⟩
      · exact ⟨5, by omega, by omega, by omega, h'⟩) k
  simp only [u, v, w, Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_, ?_⟩ <;> omega
