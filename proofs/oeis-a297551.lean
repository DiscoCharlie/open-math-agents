import OMAStatements.S_oeis_a297551

namespace OMA.P_a297551
open Finset OMA.S_oeis_a297551

abbrev State (D : ℕ) := Option (Option Digit × Fin (D + 1))
def cost (a : Option Digit) (d : Digit) := 3 - jump a d

def step (D : ℕ) : State D → Digit → State D
  | none, _ => none
  | some (a, r), d => if cost a d ≤ r.1 then some (next a d, ⟨r.1 - cost a d, by omega⟩) else none

def finalS (D : ℕ) : State D → Bool | none => false | some (a, r) => a.isSome && r.1 == 0
def accepts {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) : List Digit → Bool | [] => ok q | d :: w => accepts δ ok (δ q d) w
def tot (f : Option Digit → Digit → ℕ) (a : Option Digit) : List Digit → ℕ | [] => 0 | d :: w => f a d + tot f (next a d) w
def last (a : Option Digit) : List Digit → Option Digit | [] => a | d :: w => last (next a d) w

def vals {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) : ℕ → List ℕ
  | 0 => if ok q then [0] else []
  | t + 1 => (List.finRange 4).flatMap fun d => (vals δ ok (δ q d) t).map fun v => d.1 * 4 ^ t + v

lemma fixed_len (t : ℕ) (w : List Digit) (hw : w ∈ words t) : w.length = t := by
  induction t generalizing w with
  | zero => simpa [words] using congrArg List.length (by simpa [words] using hw : w = [])
  | succ t ih => obtain ⟨d, v, hv, rfl⟩ := (by simpa [words, List.mem_flatMap] using hw); simp [ih v hv]

lemma vals_eq {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (q : Q) (t : ℕ) :
    vals δ ok q t = ((words t).filter (accepts δ ok q)).map value := by
  induction t generalizing q with
  | zero => cases h : ok q <;> simp [vals, words, accepts, h, value]
  | succ t ih =>
    simp only [vals, words, List.filter_flatMap, List.map_flatMap]; congr 1; funext d
    rw [ih, List.map_map, List.filter_map, List.map_map]
    exact List.map_congr_left fun w hw => by simp [value, fixed_len t w (List.mem_filter.1 hw).1]

def bnd (k : ℕ) := 3 * (k + 2)
def st0 (k r : ℕ) : State (bnd k) := some (none, ⟨bnd k - r, by omega⟩)

lemma entry_vals (n k : ℕ) : entry n k = ((vals (step (bnd k)) (finalS (bnd k)) (st0 k (n % 3)) (n / 3 + k + 2))[k]?).getD 0 := by
  have jle (a : Option Digit) (d : Digit) : jump a d ≤ 3 := by
    cases a with | none => simp [jump] | some e => have := d.2; have := e.2; simp [jump, Nat.dist]; omega
  have tboth (a : Option Digit) (w : List Digit) : tot jump a w + tot cost a w = 3 * w.length := by
    induction w generalizing a with | nil => simp [tot] | cons d w ih => have := ih (next a d); have := jle a d; simp only [tot, List.length_cons, cost]; omega
  have hrw (a : Option Digit) (m : ℕ) (w : List Digit) : rowWord a m w = true ↔ (last a w).isSome = true ∧ tot jump a w = m := by
    induction w generalizing a m with
    | nil => simp [rowWord, last, tot, @eq_comm ℕ m 0]
    | cons d w ih =>
      simp only [rowWord, Bool.and_eq_true, decide_eq_true_eq, ih, last, tot]
      exact ⟨fun ⟨_, hl, he⟩ => ⟨hl, by omega⟩, fun ⟨hl, he⟩ => ⟨by omega, hl, by omega⟩⟩
  have hdead (w : List Digit) : accepts (step (bnd k)) (finalS (bnd k)) none w = false := by
    induction w with | nil => rfl | cons _ _ ih => exact ih
  have hacc (a : Option Digit) (r : Fin (bnd k + 1)) (w : List Digit) :
      accepts (step (bnd k)) (finalS (bnd k)) (some (a, r)) w = true ↔ (last a w).isSome = true ∧ tot cost a w = r.1 := by
    induction w generalizing a r with
    | nil => simp [accepts, finalS, last, tot, @eq_comm ℕ r.1 0]
    | cons d w ih =>
      simp only [accepts, step, last, tot]
      split_ifs with h
      · rw [ih]; dsimp only; exact and_congr_right fun _ => by omega
      · rw [hdead]; simp; omega
  rw [vals_eq]
  have filt : (words (n / 3 + k + 2)).filter (rowWord none n) =
      (words (n / 3 + k + 2)).filter (accepts (step (bnd k)) (finalS (bnd k)) (st0 k (n % 3))) :=
    List.filter_congr fun w hw => Bool.eq_iff_iff.2 (by
      rw [hrw, st0, hacc]; have := tboth none w; have := fixed_len _ _ hw; simp only [bnd]; exact and_congr_right fun _ => by omega)
  simp only [entry, filt, List.getElem?_map]
  cases ((words (n / 3 + k + 2)).filter (accepts (step (bnd k)) (finalS (bnd k)) (st0 k (n % 3))))[k]? <;> rfl

abbrev Counts (Q : Type) (K : ℕ) := Q → Fin (K + 1)
abbrev Coord (Q : Type) (K : ℕ) := Option (Q × Fin K)
abbrev Idx (Q : Type) (K : ℕ) := Option (Counts Q K) × Coord Q K

section Automaton
variable {Q : Type} (δ : Q → Digit → Q) (ok : Q → Bool) (K : ℕ)

def cnt (t : ℕ) : Counts Q K := fun q => ⟨min K (vals δ ok q t).length, by omega⟩
def slots (c : Counts Q K) (q : Q) : List (Digit × Fin K) :=
  (List.finRange 4).flatMap fun d => (List.finRange (c (δ q d)).1).map fun i => (d, ⟨i.1, by have := (c (δ q d)).2; omega⟩)
def upd (c : Counts Q K) : Counts Q K := fun q => ⟨min K (slots δ K c q).length, by omega⟩
def ranked (q : Q) (t : ℕ) (i : Fin K) : ℕ := ((vals δ ok q t)[i.1]?).getD 0
def evalItem (q : Q) (t : ℕ) (x : Digit × Fin K) : ℕ := x.1.1 * 4 ^ t + ranked δ ok K (δ q x.1) t x.2

lemma same_front (q : Q) (t : ℕ) : ((slots δ K (cnt δ ok K t) q).map (evalItem δ ok K q t)).take K = (vals δ ok q (t + 1)).take K := by
  have ft {A B : Type} (f : A → List B) (xs : List A) {m : ℕ} (hm : m ≤ K) :
      (xs.flatMap fun a => (f a).take K).take m = (xs.flatMap f).take m := by
    induction xs generalizing m with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.take_append, List.take_take, List.length_take, min_eq_left hm]
      rw [show m - min K (f a).length = m - (f a).length by omega, ih (by omega)]
  have mf (l : List ℕ) : (List.finRange (min K l.length)).map (fun i => l[i.1]?.getD 0) = l.take K :=
    List.ext_getElem (by simp) fun i _ hi' => by
      have hi1 : i < l.length := by rw [List.length_take] at hi'; omega
      simp [List.getElem?_eq_getElem hi1]
  let f (d : Digit) := (vals δ ok (δ q d) t).map fun v => d.1 * 4 ^ t + v
  calc _ = ((List.finRange 4).flatMap fun d => (f d).take K).take K := by
        unfold slots; rw [List.map_flatMap]; congr 2; funext d; simp only [cnt]
        rw [List.map_map]; dsimp [f]; rw [← List.map_take, ← mf (vals δ ok (δ q d) t), List.map_map]; rfl
    _ = _ := ft f _ le_rfl

variable [Fintype Q] [DecidableEq Q]

def raw (t : ℕ) : Coord Q K → ℤ | none => 4 ^ t | some (q, i) => ranked δ ok K q t i
def compat (a : Option (Counts Q K)) (b : Counts Q K) : Bool := match a with | none => true | some c => decide (c = b)
def record (t : ℕ) (s : Idx Q K) : ℤ := if compat K s.1 (cnt δ ok K t) then raw δ ok K t s.2 else 0

noncomputable def block (c : Counts Q K) : Coord Q K → ((Idx Q K → ℤ) →ₗ[ℤ] ℤ)
  | none => (4 : ℤ) • LinearMap.proj (some c, none)
  | some (q, i) => match (slots δ K c q)[i.1]? with
    | none => 0
    | some (a, j) => (a.1 : ℤ) • LinearMap.proj (some c, none) + LinearMap.proj (some c, some (δ q a, j))

noncomputable def trans : (Idx Q K → ℤ) →ₗ[ℤ] (Idx Q K → ℤ) :=
  LinearMap.pi fun s => ∑ c : Counts Q K, if compat K s.1 (upd δ K c) then block δ K c s.2 else 0

lemma step_rec (t : ℕ) : record δ ok K (t + 1) = trans δ K (record δ ok K t) := by
  classical
  have hcs : cnt δ ok K (t + 1) = upd δ K (cnt δ ok K t) := funext fun q => Fin.ext (by
    simpa [cnt, upd] using (congrArg List.length (same_front δ ok K q t)).symm)
  have hact (v : Coord Q K) : block δ K (cnt δ ok K t) v (record δ ok K t) = raw δ ok K (t + 1) v := by
    rcases v with _ | ⟨q, i⟩
    · simp [block, record, compat, raw, pow_succ']
    · have hr : ranked δ ok K q (t + 1) i = (((slots δ K (cnt δ ok K t) q)[i.1]?).map (evalItem δ ok K q t)).getD 0 := by
        have h := congrArg (fun l : List ℕ => l[i.1]?) (same_front δ ok K q t)
        simp only [List.getElem?_take_of_lt i.2, List.getElem?_map] at h; exact congrArg (fun o : Option ℕ => o.getD 0) h.symm
      cases h : (slots δ K (cnt δ ok K t) q)[i.1]? with
      | none => simp [h] at hr; simp [block, h, raw, hr]
      | some z => rcases z with ⟨a, j⟩; simp [h, evalItem] at hr; simp [block, h, raw, record, compat, hr]
  funext s; rw [trans, LinearMap.pi_apply, LinearMap.sum_apply, sum_eq_single (cnt δ ok K t)]
  · simp only [record, hcs]; cases compat K s.1 (upd δ K (cnt δ ok K t)) <;> simp [hact]
  · intro b _ hb
    have hin : block δ K b s.2 (record δ ok K t) = 0 := by
      rcases s.2 with _ | ⟨q, i⟩
      · simp [block, record, compat, hb]
      · cases h : (slots δ K b q)[i.1]? with
        | none => simp [block, h]
        | some z => rcases z with ⟨a, j⟩; simp [block, h, record, compat, hb]
    split_ifs <;> simp [hin]
  · simp

end Automaton

theorem result : OMA.S_oeis_a297551.Statement := fun k => by
  classical
  let D := bnd k; let K := k + 1; let δ := step D; let ok := finalS D; let i : Fin K := ⟨k, by dsimp [K]; omega⟩
  let T := trans δ K; let v := record δ ok K
  have hd : 0 < T.charpoly.natDegree := by rw [LinearMap.charpoly_natDegree, Module.finrank_fintype_fun_eq_card]; exact Fintype.card_pos
  set d := T.charpoly.natDegree; let c (j : ℕ) := -T.charpoly.coeff j
  have hc (n : ℕ) (s : Idx (State D) K) : v (n + d) s = ∑ j ∈ range d, c j * v (n + j) s := by
    have hp (j : ℕ) : (T ^ j) (v n) = v (n + j) := by
      induction j with | zero => simp | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, Nat.add_succ]; exact (step_rec δ ok K (n + j)).symm
    have h := T.aeval_self_charpoly; rw [Polynomial.aeval_eq_sum_range, sum_range_succ] at h
    have hh := congrArg (fun A : Module.End ℤ (Idx (State D) K → ℤ) => A (v n) s) h
    simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, hp, T.charpoly_monic.coeff_natDegree, one_mul] at hh
    simp only [c, neg_mul, sum_neg_distrib]; linarith
  have hrec (n : ℕ) : (entry (n + 3 * d) k : ℤ) = ∑ j ∈ range d, c j * entry (n + 3 * j) k := by
    let s : Idx (State D) K := (none, some (st0 k (n % 3), i))
    have he (j : ℕ) : v (n / 3 + k + 2 + j) s = (entry (n + 3 * j) k : ℤ) := by
      rw [entry_vals]; simp only [v, s, record, compat, if_true, raw, ranked, i, δ, ok, D,
        show (n + 3 * j) % 3 = n % 3 by omega, show (n + 3 * j) / 3 + k + 2 = n / 3 + k + 2 + j by omega]
    simpa only [he] using hc (n / 3 + k + 2) s
  have stride (g : ℕ → ℤ) (m : ℕ) : (∑ j ∈ range (3 * m), if j % 3 = 0 then g (j / 3) else 0) = ∑ j ∈ range m, g j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih]
      simp [sum_range_succ, show (3 * m + 1) % 3 = 1 by omega, show (3 * m + 1 + 1) % 3 = 2 by omega]
  refine ⟨3 * d, by omega, fun j => if j % 3 = 0 then c (j / 3) else 0, 0, fun n _ => ?_⟩
  rw [hrec]; symm; convert! stride (fun j => c j * (entry (n + 3 * j) k : ℤ)) d using 1
  exact sum_congr rfl fun j _ => by split_ifs with h <;> simp [h, show j % 3 = 0 → 3 * (j / 3) = j by omega]

end OMA.P_a297551

theorem OMA.solution : type_of% @OMA.S_oeis_a297551.main := OMA.P_a297551.result
