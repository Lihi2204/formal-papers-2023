module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14892.Prelims
public import Papers.arxiv_2305_14892.SubpatternBases

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-!
# Distinct-Part Integer Partition Generator (Algorithm 1)

Formalizes Section VIII of *Segmented GRAND: Complexity Reduction through Sub-Pattern Combination*
(`arXiv:2305.14892v2`, `main_final_arxiv.tex`): the non-recursive fixed-cardinality distinct-part
integer partition generator (Algorithm 1), its termination, strict lexicographical ordering,
soundness and completeness against `distinctPartitionsBounded`, the level-1 composition example
for `w_L = 7`, and verification of the 15 tuples for `(w, t) = (18, 4)` (Fig. 10).

## Formalization notes
- In Algorithm 1, the stopping checks write `p[t] <= p[t-1]` and `p[t] <= p_max` using 1-based
  indexing inside a 0-based tuple `p[0..t-1]`; the repaired guards are `p[t-1] ≤ p[t-2]` and
  `p[t-1] ≤ pMax`.
- In Algorithm 1, the re-initialized range literally ends at `p[t-1-i] + i + 1` (producing
  `i + 1` elements and a `(t + 1)`-tuple), whereas Figs. 10 and 13 use `p[t-1-i] + i` (length `i`).

## Source correspondence
- Section VIII (`main_final_arxiv.tex`): Algorithm 1 and Figs. 10–13.
-/

public section

namespace Papers.arxiv_2305_14892

/-- Predicate characterizing bounded `t`-part distinct positive integer partitions of `w` with
all parts at most `pMax`. -/
def IsValidPartTuple (w t pMax : ℕ) (p : List ℕ) : Prop :=
  p.length = t ∧ p.Pairwise (· < ·) ∧ (∀ x ∈ p, 1 ≤ x ∧ x ≤ pMax) ∧ p.sum = w

/-- Predicate characterizing unbounded `t`-part distinct positive integer partitions of `w`. -/
def IsValidUnboundedTuple (w t : ℕ) (p : List ℕ) : Prop :=
  p.length = t ∧ p.Pairwise (· < ·) ∧ (∀ x ∈ p, 1 ≤ x) ∧ p.sum = w

/-- Definitional characterization of `IsValidUnboundedTuple`. -/
theorem isValidUnboundedTuple_iff (w t : ℕ) (p : List ℕ) :
    IsValidUnboundedTuple w t p ↔
      p.length = t ∧ p.Pairwise (· < ·) ∧ (∀ x ∈ p, 1 ≤ x) ∧ p.sum = w := by
  rw [IsValidUnboundedTuple]

/-- Equivalence between `IsValidPartTuple` and `IsValidUnboundedTuple` plus `x ≤ pMax`. -/
theorem isValidPartTuple_iff (w t pMax : ℕ) (p : List ℕ) :
    IsValidPartTuple w t pMax p ↔ IsValidUnboundedTuple w t p ∧ ∀ x ∈ p, x ≤ pMax := by
  simp only [IsValidPartTuple, IsValidUnboundedTuple]; aesop

/-- Initial `t`-tuple `[1, 2, ..., t - 1, w - (t - 1) * t / 2]` (`\label{alg:dist_parts}`,
`main.tex:1058-1059`, `fig:k_parts_distinct_initial`). -/
def initPartTuple (w t : ℕ) : List ℕ :=
  List.range' 1 (t - 1) ++ [w - (t - 1) * t / 2]

/-- Definitional equation for `initPartTuple`. -/
theorem initPartTuple_def (w t : ℕ) :
    initPartTuple w t = List.range' 1 (t - 1) ++ [w - (t - 1) * t / 2] := by
  rw [initPartTuple]

/-- Upper threshold `p*` at loop index `i` (`\label{alg:dist_parts}`, `main.tex:1070,1072`). -/
def pStar (w t : ℕ) (p : List ℕ) (i : ℕ) : ℤ :=
  if i = 1 then (p.getD (t - 1) 0 : ℤ) - 1
  else (w : ℤ) - (↑i * (p.getD (t - 1 - i) 0 : ℤ) + ↑(i * (i + 1) / 2)) -
    ((p.take (t - 1 - i)).sum : ℤ)

/-- Definitional equation for `pStar`. -/
theorem pStar_def (w t : ℕ) (p : List ℕ) (i : ℕ) :
    pStar w t p i = if i = 1 then (p.getD (t - 1) 0 : ℤ) - 1
      else (w : ℤ) - (↑i * (p.getD (t - 1 - i) 0 : ℤ) + ↑(i * (i + 1) / 2)) -
        ((p.take (t - 1 - i)).sum : ℤ) := by
  rw [pStar]

/-- Candidate single-step update at loop index `i ∈ [1, t - 1]` (`\label{alg:dist_parts}`,
`main.tex:1074-1076`, repaired to re-initialize `i` entries `[p[t-1-i]+1, ..., p[t-1-i]+i]`). -/
def stepAt (w t : ℕ) (p : List ℕ) (i : ℕ) : Option (List ℕ) :=
  if 1 ≤ i ∧ i < t ∧ ((p.getD (t - 1 - i) 0 + i : ℕ) : ℤ) < pStar w t p i then
    let pref := p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) i
    some (pref ++ [w - pref.sum])
  else none

/-- Definitional equation for `stepAt`. -/
theorem stepAt_def (w t : ℕ) (p : List ℕ) (i : ℕ) :
    stepAt w t p i =
      if 1 ≤ i ∧ i < t ∧ ((p.getD (t - 1 - i) 0 + i : ℕ) : ℤ) < pStar w t p i then
        let pref := p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) i
        some (pref ++ [w - pref.sum])
      else none := by
  rw [stepAt]

/-- Next tuple produced by the inner loop (`\label{alg:dist_parts}`, `main.tex:1068-1086`): the
first `i ∈ [1, t - 1]` for which `stepAt w t p i` succeeds. -/
def nextPartTuple (w t : ℕ) (p : List ℕ) : Option (List ℕ) :=
  (List.range' 1 (t - 1)).findSome? (stepAt w t p)

/-- Definitional equation for `nextPartTuple`. -/
theorem nextPartTuple_def (w t : ℕ) (p : List ℕ) :
    nextPartTuple w t p = (List.range' 1 (t - 1)).findSome? (stepAt w t p) := by
  rw [nextPartTuple]

private def collectDistParts (w t pMax : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, p => if p.getD (t - 1) 0 ≤ pMax then [p] else []
  | fuel + 1, p =>
    let head := if p.getD (t - 1) 0 ≤ pMax then [p] else []
    match nextPartTuple w t p with
    | none => head
    | some q => head ++ collectDistParts w t pMax fuel q

/-- Non-recursive generator for all `t`-part distinct integer partitions of `w` with parts
`≤ pMax` (`alg:dist_parts`, `main.tex:1057-1091`, with repaired guard `p[t-1] ≤ p[t-2]` and
repaired re-initialization length). -/
def algDistParts (w t pMax : ℕ) : List (List ℕ) :=
  let p := initPartTuple w t
  if t < 2 ∨ p.getD (t - 1) 0 ≤ p.getD (t - 2) 0 then []
  else collectDistParts w t pMax ((w + 1) ^ t) p

private theorem sum_range'_succ (a : ℕ) :
    ∀ n : ℕ, (List.range' (a + 1) n).sum = n * a + n * (n + 1) / 2
  | 0 => by simp
  | n + 1 => by
    rw [List.range'_succ, List.sum_cons, sum_range'_succ (a + 1) n]
    have hdiv : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hdiv, Nat.add_mul_div_left _ _ (by decide)]; ring

private theorem sum_range'_one (n : ℕ) : (List.range' 1 n).sum = n * (n + 1) / 2 := by
  simpa using sum_range'_succ 0 n

private theorem pairwise_lt_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  rw [List.length_range'] at hi hj; rw [List.getElem_range', List.getElem_range']; omega

private theorem getD_eq_getElem {p : List ℕ} {k : ℕ} (hk : k < p.length) : p.getD k 0 = p[k] := by
  simp [List.getD, hk]

private theorem getElem_eq_of_take_eq {p q : List ℕ} {k j : ℕ} (ht : q.take k = p.take k)
    (hj : j < k) (hp : k ≤ p.length) (hq : k ≤ q.length) :
    q[j]'(by omega) = p[j]'(by omega) := by
  have h := congrArg (fun l : List ℕ ↦ l.getD j 0) ht
  rw [getD_eq_getElem (by simp [hq]; omega), getD_eq_getElem (by simp [hp]; omega),
    List.getElem_take, List.getElem_take] at h; exact h

private theorem pairwise_lt_add {p : List ℕ} (hp : p.Pairwise (· < ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < p.length) : p[a] + (b - a) ≤ p[b] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hb1 : a + d < p.length := by omega
    have := (List.pairwise_iff_getElem.mp hp) (a + d) (a + d + 1) hb1 hb (by omega)
    have := ih (by omega) hb1
    have heq : p[a + (d + 1)] = p[a + d + 1] := rfl
    omega

private theorem elem_ge_index_add_one {p : List ℕ} (hp : p.Pairwise (· < ·))
    (hpos : ∀ x ∈ p, 1 ≤ x) {j : ℕ} (hj : j < p.length) : j + 1 ≤ p[j] := by
  have := hpos _ (List.getElem_mem (by omega : 0 < p.length))
  have := pairwise_lt_add hp (Nat.zero_le j) hj; omega

private theorem pairwise_take_lt_getElem {p : List ℕ} (hp : p.Pairwise (· < ·)) {k : ℕ}
    (hk : k < p.length) {x : ℕ} (hx : x ∈ p.take k) : x < p[k] := by
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  simp only [List.length_take] at hj; rw [List.getElem_take]
  exact (List.pairwise_iff_getElem.mp hp) j k (by omega) hk (by omega)

private theorem sum_le_sum_of_getElem_le {l₁ l₂ : List ℕ} (hlen : l₁.length = l₂.length)
    (hle : ∀ j (hj : j < l₁.length), l₁[j] ≤ l₂[j]'(by omega)) : l₁.sum ≤ l₂.sum := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a t₁ ih => cases l₂ with
    | nil => simp at hlen
    | cons b t₂ =>
      have ha := hle 0 (by simp)
      have ht := ih (by simpa using hlen) fun j hj ↦ hle (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_zero] at ha; simp only [List.sum_cons]; omega

private theorem valid_sum_ge_tri {w t : ℕ} {r : List ℕ}
    (hr : IsValidUnboundedTuple w t r) : t * (t + 1) / 2 ≤ w := by
  rw [← sum_range'_one t, ← hr.2.2.2]
  refine sum_le_sum_of_getElem_le (by simp [List.length_range', hr.1]) fun j hj ↦ ?_
  rw [List.length_range'] at hj; rw [List.getElem_range']
  have := elem_ge_index_add_one hr.2.1 hr.2.2.1 (by rw [hr.1]; exact hj); omega

private theorem take_eq_of_forall {p q : List ℕ} {k : ℕ} (hp : k ≤ p.length) (hq : k ≤ q.length)
    (heq : ∀ j (hj : j < k), p[j]'(by omega) = q[j]'(by omega)) : p.take k = q.take k := by
  refine List.ext_getElem (by simp [hp, hq]) fun j hj1 _ ↦ ?_
  simp only [List.length_take, Nat.min_eq_left hp] at hj1
  simp only [List.getElem_take]; exact heq j hj1

private theorem sum_eq_take_add_last {p : List ℕ} {t : ℕ} (ht : 1 ≤ t) (hp : p.length = t) :
    p.sum = (p.take (t - 1)).sum + p[t - 1]'(by omega) := by
  have h := List.sum_take_add_sum_drop p (t - 1)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
    List.sum_cons, List.sum_nil, add_zero] at h; exact h.symm

private theorem sum_take_two_end {p : List ℕ} {t : ℕ} (ht : 2 ≤ t) (hlen : p.length = t) :
    p.sum = (p.take (t - 2)).sum + p[t - 2] + p[t - 1] := by
  have h := List.sum_take_add_sum_drop p (t - 2)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_of_length_le (by omega), List.sum_cons, List.sum_cons, List.sum_nil] at h
  simp only [add_zero, show t - 2 + 1 = t - 1 by omega] at h; omega

private theorem lex_of_first_diff {p q : List ℕ} (hlen : p.length = q.length) {k : ℕ}
    (hk : k < p.length) (heq : ∀ j (hj : j < k), p[j]'(by omega) = q[j]'(by omega))
    (hlt : p[k] < q[k]'(by omega)) : List.Lex (· < ·) p q := by
  induction k generalizing p q with
  | zero => cases p with | nil => simp at hk | cons _ _ =>
    cases q with | nil => simp at hlen | cons _ _ => exact List.Lex.rel hlt
  | succ k ih => cases p with | nil => simp at hk | cons a p' =>
    cases q with | nil => simp at hlen | cons b q' =>
    have hab : a = b := heq 0 (Nat.zero_lt_succ k); subst hab
    exact List.Lex.cons (ih (by simpa using hlen) (by simpa using hk)
      (fun j hj ↦ heq (j + 1) (Nat.succ_lt_succ hj)) hlt)

private theorem exists_first_diff_of_lex {p q : List ℕ} (hlen : p.length = q.length)
    (hlex : List.Lex (· < ·) p q) :
    ∃ (k : ℕ) (_ : k < p.length),
      (∀ j (hj : j < k), p[j]'(by omega) = q[j]'(by omega)) ∧ p[k] < q[k]'(by omega) := by
  induction hlex with
  | nil => simp at hlen
  | rel hlt => exact ⟨0, by simp, fun _ hj ↦ by omega, hlt⟩
  | cons _ ih =>
    obtain ⟨k, hk, heq, hlt⟩ := ih (by simpa using hlen)
    refine ⟨k + 1, by simpa using Nat.succ_lt_succ hk, fun j hj ↦ ?_, hlt⟩
    cases j with | zero => rfl | succ j' => exact heq j' (Nat.lt_of_succ_lt_succ hj)

private theorem eq_or_lex_of_le_prefix {p q : List ℕ} {t : ℕ} (ht : 1 ≤ t) (hp : p.length = t)
    (hq : q.length = t) (hsum : p.sum = q.sum)
    (hle : ∀ j (hj : j < t - 1), p[j]'(by omega) ≤ q[j]'(by omega)) :
    q = p ∨ List.Lex (· < ·) p q := by
  rcases lt_trichotomy q p with hqp | rfl | hpq
  · exfalso; obtain ⟨k, hk, heq, hlt⟩ := exists_first_diff_of_lex (by omega) hqp
    have hkt : k = t - 1 := by by_contra hne; have := hle k (by omega); omega
    subst hkt; have htake := take_eq_of_forall (by omega : t - 1 ≤ q.length) (by omega) heq
    have hs1 := sum_eq_take_add_last ht hp; have hs2 := sum_eq_take_add_last ht hq
    rw [htake] at hs2; omega
  · exact Or.inl rfl
  · exact Or.inr hpq

private def tupleRank (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => a * (w + 1) ^ rest.length + tupleRank w rest

private theorem tupleRank_lt_pow {w : ℕ} :
    ∀ {p : List ℕ}, (∀ x ∈ p, x ≤ w) → tupleRank w p < (w + 1) ^ p.length
  | [], _ => by simp [tupleRank]
  | a :: rest, hp => by
    have ha := hp a (by simp)
    have hrest := tupleRank_lt_pow fun x hx ↦ hp x (List.mem_cons_of_mem a hx)
    have hm : a * (w + 1) ^ rest.length ≤ w * (w + 1) ^ rest.length := Nat.mul_le_mul_right _ ha
    have hp' : (w + 1) ^ (rest.length + 1) =
        w * (w + 1) ^ rest.length + (w + 1) ^ rest.length := by rw [pow_succ']; ring
    simp only [tupleRank, List.length_cons]; rw [hp']; omega

private theorem tupleRank_lt_of_lex {w : ℕ} {p q : List ℕ} (hlen : p.length = q.length)
    (hp : ∀ x ∈ p, x ≤ w) (hq : ∀ x ∈ q, x ≤ w) (hlex : List.Lex (· < ·) p q) :
    tupleRank w p < tupleRank w q := by
  induction hlex with
  | nil => simp at hlen
  | @rel a p' b q' hlt =>
    have hlen' : p'.length = q'.length := by simpa using hlen
    have hp' := tupleRank_lt_pow fun x hx ↦ hp x (List.mem_cons_of_mem a hx)
    have hpow : (a + 1) * (w + 1) ^ p'.length ≤ b * (w + 1) ^ q'.length := by
      rw [hlen']; exact Nat.mul_le_mul_right _ hlt
    have hadd : (a + 1) * (w + 1) ^ p'.length =
        a * (w + 1) ^ p'.length + (w + 1) ^ p'.length := by ring
    simp only [tupleRank]; omega
  | @cons a p' q' _ ih =>
    have hlen' : p'.length = q'.length := by simpa using hlen
    have hih := ih hlen' (fun x hx ↦ hp x (List.mem_cons_of_mem a hx))
      (fun x hx ↦ hq x (List.mem_cons_of_mem a hx))
    simp only [tupleRank, hlen']; omega

private theorem pStar_eq_sub_sum {w t : ℕ} (ht : 2 ≤ t) {p : List ℕ}
    (hlen : p.length = t) (hsum : p.sum = w) {i : ℕ} (hi1 : 1 ≤ i) (hit : i < t) :
    pStar w t p i = (w : ℤ) -
      ((p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) i).sum : ℤ) := by
  rw [pStar]; split_ifs with hi
  · subst hi; have hs := sum_take_two_end ht hlen
    rw [show t - 1 - 1 = t - 2 by rfl, List.sum_append, List.range'_one, List.sum_singleton,
      getD_eq_getElem (by omega), getD_eq_getElem (by omega)]
    omega
  · rw [List.sum_append, sum_range'_succ]; push_cast; ring

private theorem stepAt_spec {w t : ℕ} (ht : 2 ≤ t) {p q : List ℕ} {i : ℕ}
    (hp : IsValidUnboundedTuple w t p) (hq : stepAt w t p i = some q) :
    1 ≤ i ∧ i < t ∧ IsValidUnboundedTuple w t q ∧ q.take (t - 1 - i) = p.take (t - 1 - i) ∧
      (∀ d, d < i → q.getD (t - 1 - i + d) 0 = p.getD (t - 1 - i) 0 + 1 + d) ∧
      List.Lex (· < ·) p q := by
  rcases hp with ⟨hlen, hpw, hpos, hsum⟩; rw [stepAt] at hq; split_ifs at hq with hcond
  rcases hcond with ⟨hi1, hit, hlt_star⟩
  set k := t - 1 - i; have hk_lt : k < p.length := by omega
  have hget : p.getD k 0 = p[k] := getD_eq_getElem hk_lt
  set rng := List.range' (p[k] + 1) i; set pref := p.take k ++ rng
  have hpref_len : pref.length = t - 1 := by
    simp only [pref, rng, List.length_append, List.length_take, hlen, List.length_range']; omega
  have hpf : p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) i = pref := by
    change p.take k ++ List.range' (p.getD k 0 + 1) i = p.take k ++ List.range' (p[k] + 1) i
    rw [hget]
  rw [hpf] at hq; have hq_eq : q = pref ++ [w - pref.sum] := (Option.some.inj hq).symm
  have hq_len : q.length = t := by
    rw [hq_eq, List.length_append, hpref_len, List.length_singleton]; omega
  have hpStar := pStar_eq_sub_sum ht hlen hsum hi1 hit; rw [hpf] at hpStar
  rw [hpStar] at hlt_star
  change ((p.getD k 0 + i : ℕ) : ℤ) < (w : ℤ) - (pref.sum : ℤ) at hlt_star
  rw [hget] at hlt_star; have hpref_sum_lt : pref.sum + (p[k] + i) < w := by omega
  have hq_sum : q.sum = w := by rw [hq_eq, List.sum_append, List.sum_singleton]; omega
  have hq_pos : ∀ x ∈ q, 1 ≤ x := by
    intro x hx
    simp only [hq_eq, pref, rng, List.mem_append, List.mem_singleton, List.mem_range'] at hx
    rcases hx with (hx_t | ⟨d, _, rfl⟩) | rfl
    · exact hpos x (List.mem_of_mem_take hx_t)
    · omega
    · have := hpos _ (List.getElem_mem hk_lt); change 1 ≤ w - pref.sum; omega
  have hq_pw : q.Pairwise (· < ·) := by
    have hpref_pw : pref.Pairwise (· < ·) := by
      refine List.pairwise_append.mpr ⟨hpw.sublist (List.take_sublist k p),
        pairwise_lt_range' (p[k] + 1) i, fun x hx y hy ↦ ?_⟩
      have := pairwise_take_lt_getElem hpw hk_lt hx
      rcases List.mem_range'.mp hy with ⟨d, _, rfl⟩; omega
    rw [hq_eq]; refine List.pairwise_append.mpr ⟨hpref_pw, List.pairwise_singleton _ _, ?_⟩
    intro y hy z hz; rw [List.mem_singleton] at hz; subst hz
    rcases List.mem_append.mp hy with hy_t | hy_r
    · have := pairwise_take_lt_getElem hpw hk_lt hy_t; omega
    · rcases List.mem_range'.mp hy_r with ⟨d, hd, rfl⟩; omega
  have htake_eq : q.take k = p.take k := by
    rw [hq_eq, List.take_append_of_le_length (by simp [hpref_len]; omega),
      List.take_append_of_le_length (by simp [hlen]; omega), List.take_take, Nat.min_self]
  have hget_rng : ∀ d, d < i → q.getD (k + d) 0 = p.getD k 0 + 1 + d := by
    intro d hd; have hk_take : (p.take k).length = k := by simp [hlen]; omega
    rw [hget, getD_eq_getElem (by omega)]
    simp only [hq_eq, List.getElem_append_left (by omega : k + d < pref.length), pref,
      List.getElem_append_right (by omega : (p.take k).length ≤ k + d), hk_take,
      show k + d - k = d by omega, rng, List.getElem_range', one_mul]
  have hlex : List.Lex (· < ·) p q := by
    refine @lex_of_first_diff p q (by rw [hlen, hq_len]) k hk_lt (fun j hj ↦ ?_) ?_
    · exact (getElem_eq_of_take_eq htake_eq hj (by omega) (by omega)).symm
    · have h0 := hget_rng 0 hi1; rw [Nat.add_zero, getD_eq_getElem (by omega), hget] at h0; omega
  exact ⟨hi1, hit, ⟨hq_len, hq_pw, hq_pos, hq_sum⟩, htake_eq, hget_rng, hlex⟩

private theorem stepAt_of_lex_valid {w t : ℕ} (ht : 2 ≤ t) {p r : List ℕ}
    (hp : IsValidUnboundedTuple w t p) (hr : IsValidUnboundedTuple w t r)
    (hlex : List.Lex (· < ·) p r) :
    ∃ k < t - 1, (∀ j, j < k → p.getD j 0 = r.getD j 0) ∧
      p.getD k 0 < r.getD k 0 ∧ (stepAt w t p (t - 1 - k)).isSome := by
  rcases hp with ⟨hplen, _, _, hpsum⟩; rcases hr with ⟨hrlen, hrpw, _, hrsum⟩
  obtain ⟨k, hk_lt, heq, hlt⟩ := exists_first_diff_of_lex (by rw [hplen, hrlen]) hlex
  have hk_lt_sub : k < t - 1 := by
    by_contra hge; have hkt : k = t - 1 := by omega
    subst hkt; have htake := take_eq_of_forall (by omega : t - 1 ≤ p.length) (by omega) heq
    have hs1 := sum_eq_take_add_last (by omega : 1 ≤ t) hplen
    have hs2 := sum_eq_take_add_last (by omega : 1 ≤ t) hrlen; rw [htake] at hs1; omega
  set i := t - 1 - k
  have ⟨hi1, hit, hik⟩ : 1 ≤ i ∧ i < t ∧ t - 1 - i = k := ⟨by omega, by omega, by omega⟩
  have htake_eq := take_eq_of_forall (by omega : k ≤ p.length) (by omega) heq
  have hdrop_len : (r.drop k).length = i + 1 := by simp [hrlen]; omega
  have hr_split :
      r.sum = (r.take k).sum + ((r.drop k).take i).sum + r[k + i]'(by omega) := by
    have hdrop : (r.drop k).drop i = [r[k + i]'(by omega)] :=
      List.ext_getElem (by simp [hrlen]; omega) fun j _ hj ↦ by
        simp only [List.length_singleton] at hj
        obtain rfl : j = 0 := by omega
        simp
    have h1 := List.sum_take_add_sum_drop r k
    have h2 := List.sum_take_add_sum_drop (r.drop k) i
    rw [hdrop, List.sum_singleton] at h2; omega
  have hrng_le : (List.range' (p[k] + 1) i).sum ≤ ((r.drop k).take i).sum := by
    refine sum_le_sum_of_getElem_le (by simp [List.length_range', hdrop_len]) fun d hd ↦ ?_
    rw [List.length_range'] at hd; rw [List.getElem_range', one_mul, List.getElem_take,
      List.getElem_drop]
    have := pairwise_lt_add hrpw (by omega : k ≤ k + d) (by omega); omega
  have hlast_gt : p[k] + i < r[k + i]'(by omega) := by
    have := pairwise_lt_add hrpw (by omega : k ≤ k + i) (by omega); omega
  have hget : p.getD k 0 = p[k] := getD_eq_getElem hk_lt
  have hpStar := pStar_eq_sub_sum ht hplen hpsum hi1 hit
  have hlt_star : ((p.getD (t - 1 - i) 0 + i : ℕ) : ℤ) < pStar w t p i := by
    rw [hpStar, hik, hget, List.sum_append, htake_eq]; omega
  refine ⟨k, hk_lt_sub, fun j hj ↦ ?_, ?_, ?_⟩
  · rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)]; exact heq j hj
  · rw [getD_eq_getElem hk_lt, getD_eq_getElem (by omega)]; exact hlt
  · rw [stepAt]; split_ifs with hc; · rfl
    · exact absurd ⟨hi1, hit, hlt_star⟩ hc

/-- Soundness and immediate lexicographical successor theorem for `nextPartTuple`
(`main.tex:1068-1086`). -/
theorem nextPartTuple_sound {w t : ℕ} (ht : 2 ≤ t) {p q : List ℕ}
    (hp : IsValidUnboundedTuple w t p) (hq : nextPartTuple w t p = some q) :
    IsValidUnboundedTuple w t q ∧ List.Lex (· < ·) p q ∧
      ∀ r, IsValidUnboundedTuple w t r → List.Lex (· < ·) p r →
        r = q ∨ List.Lex (· < ·) q r := by
  rw [nextPartTuple, List.findSome?_eq_some_iff] at hq
  rcases hq with ⟨l₁, i₁, l₂, hrange, hstep, hnone⟩
  obtain ⟨hi1, hit, hq_val, hq_take, hq_rng, hlex_pq⟩ := stepAt_spec ht hp hstep
  refine ⟨hq_val, hlex_pq, fun r hr hlex_pr ↦ ?_⟩
  obtain ⟨k, hk_lt, heq_pr, hlt_pr, hsome⟩ := stepAt_of_lex_valid ht hp hr hlex_pr
  have hplen := hp.1; have hqlen := hq_val.1; have hrlen := hr.1
  set i₀ := t - 1 - k; set k₁ := t - 1 - i₁
  have hi₁_le_i₀ : i₁ ≤ i₀ := by
    by_contra hi_lt
    have hi₀_in_l₁ : i₀ ∈ l₁ := by
      have hm : i₀ ∈ List.range' 1 (t - 1) := List.mem_range'.mpr ⟨i₀ - 1, by omega, by omega⟩
      rw [hrange, List.mem_append] at hm; rcases hm with h1 | h2
      · exact h1
      · exfalso; have hpw_r := pairwise_lt_range' 1 (t - 1); rw [hrange] at hpw_r
        rcases List.mem_cons.mp h2 with rfl | hm2
        · omega
        · have := List.rel_of_pairwise_cons (List.pairwise_append.mp hpw_r).2.1 hm2; omega
    simp [hnone i₀ hi₀_in_l₁] at hsome
  by_cases hkk₁ : k < k₁
  · right; refine @lex_of_first_diff q r (by rw [hqlen, hrlen]) k (by omega) (fun j hj ↦ ?_) ?_
    · have h1 := getElem_eq_of_take_eq hq_take (by omega : j < k₁) (by omega) (by omega)
      have h2 := heq_pr j hj; rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)] at h2
      exact h1.trans h2
    · have h1 := getElem_eq_of_take_eq hq_take hkk₁ (by omega) (by omega)
      rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)] at hlt_pr; omega
  · have hkeq : k = k₁ := by omega
    subst hkeq
    refine eq_or_lex_of_le_prefix (by omega) hqlen hrlen (by rw [hq_val.2.2.2, hr.2.2.2]) ?_
    intro j hj; by_cases hjk : j < k₁
    · have h1 := getElem_eq_of_take_eq hq_take hjk (by omega) (by omega)
      have h2 := heq_pr j hjk; rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)] at h2
      omega
    · have hq_j := hq_rng (j - k₁) (by omega)
      rw [show t - 1 - i₁ + (j - k₁) = j by omega, getD_eq_getElem (by omega),
        getD_eq_getElem (by omega)] at hq_j
      rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)] at hlt_pr
      have := pairwise_lt_add hr.2.1 (by omega : k₁ ≤ j) (by omega); omega

/-- `nextPartTuple` returns `none` iff `p` is the lexicographically largest valid unbounded
`t`-part partition of `w`. -/
theorem nextPartTuple_none_iff_max {w t : ℕ} (ht : 2 ≤ t) {p : List ℕ}
    (hp : IsValidUnboundedTuple w t p) :
    nextPartTuple w t p = none ↔
      ∀ r, IsValidUnboundedTuple w t r → r = p ∨ List.Lex (· < ·) r p := by
  constructor
  · intro hnone r hr; rcases lt_trichotomy r p with hlt | rfl | hgt
    · exact Or.inr hlt
    · exact Or.inl rfl
    · exfalso; obtain ⟨k, _, _, _, hsome⟩ := stepAt_of_lex_valid ht hp hr hgt
      rw [nextPartTuple, List.findSome?_eq_none_iff] at hnone
      have hm : t - 1 - k ∈ List.range' 1 (t - 1) :=
        List.mem_range'.mpr ⟨t - 1 - k - 1, by omega, by omega⟩
      simp [hnone _ hm] at hsome
  · intro hmax; cases hnext : nextPartTuple w t p with
    | none => rfl
    | some q =>
      exfalso; obtain ⟨hq_val, hlex_pq, _⟩ := nextPartTuple_sound ht hp hnext
      rcases hmax q hq_val with rfl | hlex_qp
      · exact lt_irrefl q hlex_pq
      · exact lt_irrefl p (lt_trans (α := List ℕ) hlex_pq hlex_qp)

/-- For `2 ≤ t`, `initPartTuple w t` passes the repaired guard `!(p[t-1] ≤ p[t-2])` iff
`t * (t + 1) / 2 ≤ w`, iff it is a valid unbounded `t`-tuple, and it is the lexicographical
minimum among all valid unbounded `t`-tuples. -/
theorem initPartTuple_is_min {w t : ℕ} (ht : 2 ≤ t) :
    (¬ ((initPartTuple w t).getD (t - 1) 0 ≤ (initPartTuple w t).getD (t - 2) 0) ↔
      t * (t + 1) / 2 ≤ w) ∧
    (IsValidUnboundedTuple w t (initPartTuple w t) ↔ t * (t + 1) / 2 ≤ w) ∧
    (∀ r, IsValidUnboundedTuple w t r →
      r = initPartTuple w t ∨ List.Lex (· < ·) (initPartTuple w t) r) := by
  set p₀ := initPartTuple w t
  have hlen : p₀.length = t := by
    simp only [p₀, initPartTuple, List.length_append, List.length_range', List.length_singleton]
    omega
  have hp_last : p₀[t - 1]'(by omega) = w - (t - 1) * t / 2 := by
    simp [p₀, initPartTuple]
  have hp_prev : p₀[t - 2]'(by omega) = t - 1 := by
    simp only [p₀, initPartTuple]
    rw [List.getElem_append_left (by simp [List.length_range']; omega), List.getElem_range']; omega
  have htri : t * (t + 1) / 2 = (t - 1) * t / 2 + t := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 2 + u - 1 = 1 + u by omega,
      show (2 + u) * (2 + u + 1) = (1 + u) * (2 + u) + 2 * (2 + u) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
  have hguard : ¬ (p₀.getD (t - 1) 0 ≤ p₀.getD (t - 2) 0) ↔ t * (t + 1) / 2 ≤ w := by
    rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega), hp_last, hp_prev]; omega
  have hval : IsValidUnboundedTuple w t p₀ ↔ t * (t + 1) / 2 ≤ w := by
    constructor
    · intro ⟨_, hpw, _, _⟩
      have := (List.pairwise_iff_getElem.mp hpw) (t - 2) (t - 1) (by omega) (by omega) (by omega)
      rw [hp_prev, hp_last] at this; omega
    · intro hw; refine ⟨hlen, ?_, ?_, ?_⟩
      · refine List.pairwise_append.mpr ⟨pairwise_lt_range' 1 (t - 1),
          List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        rcases List.mem_range'.mp hx with ⟨j, hj, rfl⟩; omega
      · intro x hx
        simp only [p₀, initPartTuple, List.mem_append, List.mem_range', List.mem_singleton] at hx
        rcases hx with ⟨j, _, rfl⟩ | rfl <;> omega
      · simp only [p₀, initPartTuple, List.sum_append, sum_range'_one, List.sum_singleton,
          show t - 1 + 1 = t by omega]; omega
  refine ⟨hguard, hval, fun r hr ↦ ?_⟩
  have hp₀_val := hval.mpr (valid_sum_ge_tri hr)
  refine eq_or_lex_of_le_prefix (by omega) hlen hr.1 (by rw [hp₀_val.2.2.2, hr.2.2.2]) ?_
  intro j hj
  have hj_eq : p₀[j]'(by omega) = j + 1 := by
    simp only [p₀, initPartTuple]
    rw [List.getElem_append_left (by simp [List.length_range']; omega), List.getElem_range']; omega
  rw [hj_eq]; exact elem_ge_index_add_one hr.2.1 hr.2.2.1 (by rw [hr.1]; omega)

private theorem collectDistParts_spec {w t pMax : ℕ} (ht : 2 ≤ t) :
    ∀ (fuel : ℕ) (p : List ℕ),
      IsValidUnboundedTuple w t p → (w + 1) ^ t - tupleRank w p ≤ fuel →
      (collectDistParts w t pMax fuel p).Pairwise (List.Lex (· < ·)) ∧
      (∀ r, r ∈ collectDistParts w t pMax fuel p ↔
        IsValidPartTuple w t pMax r ∧ (r = p ∨ List.Lex (· < ·) p r))
  | 0, p, hp, hfuel => by
    exfalso
    have hrk : tupleRank w p < (w + 1) ^ t := by
      rw [← hp.1]; exact tupleRank_lt_pow fun x hx ↦ hp.2.2.2 ▸ List.le_sum_of_mem hx
    omega
  | fuel + 1, p, hp, hfuel => by
    have hhead_pw :
        (if p.getD (t - 1) 0 ≤ pMax then [p] else []).Pairwise (List.Lex (· < ·)) := by
      split_ifs <;> simp
    have hp_part_iff : p.getD (t - 1) 0 ≤ pMax ↔ IsValidPartTuple w t pMax p := by
      rw [getD_eq_getElem (by rw [hp.1]; omega), isValidPartTuple_iff]
      constructor
      · intro hlast; refine ⟨hp, fun x hx ↦ ?_⟩
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        by_cases hjl : j = t - 1
        · subst hjl; exact hlast
        · have := (List.pairwise_iff_getElem.mp hp.2.1) j (t - 1) hj (by rw [hp.1]; omega)
            (by rw [hp.1] at hj; omega); omega
      · intro ⟨_, hle⟩; exact hle _ (List.getElem_mem (by rw [hp.1]; omega))
    rw [collectDistParts]; cases hnext : nextPartTuple w t p with
    | none =>
      refine ⟨hhead_pw, fun r ↦ ?_⟩
      have hmax := (nextPartTuple_none_iff_max ht hp).mp hnext
      constructor
      · intro hr; split_ifs at hr with hle
        · rw [List.mem_singleton] at hr; subst hr; exact ⟨hp_part_iff.mp hle, Or.inl rfl⟩
        · simp at hr
      · intro ⟨hr_part, hr_ord⟩
        have hr_unb := ((isValidPartTuple_iff w t pMax r).mp hr_part).1
        have hreq : r = p := by
          rcases hr_ord with rfl | hlt
          · rfl
          · exfalso; rcases hmax r hr_unb with rfl | hgt
            · exact lt_irrefl r hlt
            · exact lt_irrefl p (lt_trans (α := List ℕ) hlt hgt)
        subst hreq; split_ifs with hle
        · simp
        · exact absurd (hp_part_iff.mpr hr_part) hle
    | some q =>
      obtain ⟨hq_val, hlex_pq, hsucc⟩ := nextPartTuple_sound ht hp hnext
      have hrank_lt : tupleRank w p < tupleRank w q :=
        tupleRank_lt_of_lex (by rw [hp.1, hq_val.1])
          (fun x hx ↦ hp.2.2.2 ▸ List.le_sum_of_mem hx)
          (fun x hx ↦ hq_val.2.2.2 ▸ List.le_sum_of_mem hx) hlex_pq
      have hq_lt_pow : tupleRank w q < (w + 1) ^ t := by
        rw [← hq_val.1]; exact tupleRank_lt_pow fun x hx ↦ hq_val.2.2.2 ▸ List.le_sum_of_mem hx
      obtain ⟨ih_pw, ih_mem⟩ := collectDistParts_spec ht fuel q hq_val (by omega)
      refine ⟨?_, fun r ↦ ?_⟩
      · refine List.pairwise_append.mpr ⟨hhead_pw, ih_pw, fun a ha b hb ↦ ?_⟩
        have hap : a = p := by split_ifs at ha <;> simp_all
        subst hap; rcases ((ih_mem b).mp hb).2 with rfl | hqb
        · exact hlex_pq
        · exact lt_trans (α := List ℕ) hlex_pq hqb
      · rw [List.mem_append, ih_mem r]; constructor
        · rintro (hr_h | ⟨hr_part, hq_ord⟩)
          · split_ifs at hr_h with hle
            · rw [List.mem_singleton] at hr_h; subst hr_h; exact ⟨hp_part_iff.mp hle, Or.inl rfl⟩
            · simp at hr_h
          · refine ⟨hr_part, Or.inr ?_⟩
            rcases hq_ord with rfl | hqr
            · exact hlex_pq
            · exact lt_trans (α := List ℕ) hlex_pq hqr
        · intro ⟨hr_part, hr_ord⟩; rcases hr_ord with rfl | hpr
          · left; split_ifs with hle
            · simp
            · exact absurd (hp_part_iff.mpr hr_part) hle
          · right; exact ⟨hr_part, hsucc r ((isValidPartTuple_iff w t pMax r).mp hr_part).1 hpr⟩

/-- `algDistParts w t pMax` is strictly increasing in lexicographical order. -/
theorem algDistParts_sorted_lex (w t pMax : ℕ) :
    (algDistParts w t pMax).Pairwise (List.Lex (· < ·)) := by
  rw [algDistParts]; split_ifs with hg
  · simp
  · push Not at hg; have ht : 2 ≤ t := hg.1
    have hp₀ :=
      (initPartTuple_is_min ht).2.1.mpr ((initPartTuple_is_min ht).1.mp (not_le.mpr hg.2))
    exact (collectDistParts_spec ht ((w + 1) ^ t) (initPartTuple w t) hp₀ (Nat.sub_le _ _)).1

/-- `algDistParts w t pMax` contains no duplicate tuples. -/
theorem algDistParts_nodup (w t pMax : ℕ) : (algDistParts w t pMax).Nodup :=
  (algDistParts_sorted_lex w t pMax).imp fun {a b} hab h ↦ by subst h; exact lt_irrefl a hab

/-- Membership in `algDistParts w t pMax` for `2 ≤ t` characterizes
`IsValidPartTuple w t pMax`. -/
theorem mem_algDistParts_iff {w t pMax : ℕ} (ht : 2 ≤ t) {p : List ℕ} :
    p ∈ algDistParts w t pMax ↔ IsValidPartTuple w t pMax p := by
  rw [algDistParts]; split_ifs with hg
  · simp only [List.not_mem_nil, false_iff]; intro hp
    have hpass := (initPartTuple_is_min ht).1.mpr
      (valid_sum_ge_tri ((isValidPartTuple_iff w t pMax p).mp hp).1)
    rcases hg with hlt | hle <;> [omega; exact hpass hle]
  · push Not at hg
    have hp₀ :=
      (initPartTuple_is_min ht).2.1.mpr ((initPartTuple_is_min ht).1.mp (not_le.mpr hg.2))
    rw [(collectDistParts_spec ht ((w + 1) ^ t) (initPartTuple w t) hp₀ (Nat.sub_le _ _)).2 p]
    exact ⟨fun ⟨h, _⟩ ↦ h,
      fun h ↦ ⟨h, (initPartTuple_is_min ht).2.2 p ((isValidPartTuple_iff w t pMax p).mp h).1⟩⟩

/-- Bijection between tuples generated by `algDistParts w t pMax` and cardinality-`t`
distinct-part partitions in `distinctPartitionsBounded w pMax`. -/
def algDistParts_equiv_distinctPartitionsBounded (w t pMax : ℕ) (ht : 2 ≤ t) :
    {p : List ℕ // p ∈ algDistParts w t pMax} ≃
      {I : Finset ℕ // I ∈ distinctPartitionsBounded w pMax ∧ I.card = t} where
  toFun p :=
    have hp := (mem_algDistParts_iff ht).mp p.2
    ⟨p.1.toFinset, by
      rw [mem_distinctPartitionsBounded]; refine ⟨⟨fun x hx ↦ ?_, ?_⟩, ?_⟩
      · rw [List.mem_toFinset] at hx; obtain ⟨hx1, hxM⟩ := hp.2.2.1 x hx
        exact Finset.mem_Icc.mpr ⟨hx1, le_min (hp.2.2.2 ▸ List.le_sum_of_mem hx) hxM⟩
      · simpa [List.map_id, hp.2.2.2] using List.sum_toFinset id hp.2.1.nodup
      · rw [List.toFinset_card_of_nodup hp.2.1.nodup, hp.1]⟩
  invFun I :=
    ⟨I.1.sort (· ≤ ·), by
      rw [mem_algDistParts_iff ht]; obtain ⟨hI_mem, hI_card⟩ := I.2
      rw [mem_distinctPartitionsBounded] at hI_mem
      have hsort_nd := I.1.sort_nodup (· ≤ ·); have hsort_le := I.1.pairwise_sort (· ≤ ·)
      refine ⟨by rw [Finset.length_sort, hI_card], ?_, ?_, ?_⟩
      · rw [List.pairwise_iff_getElem]; intro i j hi hj hij
        exact lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hsort_le) i j hi hj hij)
          ((List.pairwise_iff_getElem.mp hsort_nd) i j hi hj hij)
      · intro x hx; rw [Finset.mem_sort] at hx
        have := Finset.mem_Icc.mp (hI_mem.1 hx)
        exact ⟨this.1, le_trans this.2 (min_le_right _ _)⟩
      · have hs := List.sum_toFinset id hsort_nd; rw [List.map_id, Finset.sort_toFinset] at hs
        simpa [← hs] using hI_mem.2⟩
  left_inv p := by
    apply Subtype.ext; have hp := (mem_algDistParts_iff ht).mp p.2
    have hnd1 := p.1.toFinset.sort_nodup (· ≤ ·); have hnd2 := hp.2.1.nodup
    have hperm : (p.1.toFinset.sort (· ≤ ·)).Perm p.1 := by
      rw [List.perm_iff_count]; intro a; by_cases ha : a ∈ p.1
      · rw [List.count_eq_one_of_mem hnd1 (by simpa [Finset.mem_sort] using ha),
          List.count_eq_one_of_mem hnd2 ha]
      · rw [List.count_eq_zero_of_not_mem (by simpa [Finset.mem_sort] using ha),
          List.count_eq_zero_of_not_mem ha]
    exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hab hba)
      (p.1.toFinset.pairwise_sort (· ≤ ·)) (hp.2.1.imp le_of_lt)
  right_inv I := by apply Subtype.ext; exact Finset.sort_toFinset I.1 (· ≤ ·)

/-- Exact cardinality equality between `algDistParts w t pMax` and the `t`-element subsets in
`distinctPartitionsBounded w pMax`. -/
theorem algDistParts_length_eq_card (w t pMax : ℕ) (ht : 2 ≤ t) :
    (algDistParts w t pMax).length =
      ((distinctPartitionsBounded w pMax).filter fun I ↦ I.card = t).card := by
  classical
  let e1 : {p : List ℕ // p ∈ algDistParts w t pMax} ≃
      {p : List ℕ // p ∈ (algDistParts w t pMax).toFinset} :=
    Equiv.subtypeEquivRight fun _ ↦ (List.mem_toFinset).symm
  let e2 : {I : Finset ℕ // I ∈ distinctPartitionsBounded w pMax ∧ I.card = t} ≃
      {I : Finset ℕ // I ∈ (distinctPartitionsBounded w pMax).filter fun I ↦ I.card = t} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter]
  have hcard := Fintype.card_congr
    (e1.symm.trans ((algDistParts_equiv_distinctPartitionsBounded w t pMax ht).trans e2))
  rw [Fintype.card_coe, Fintype.card_coe,
    List.toFinset_card_of_nodup (algDistParts_nodup w t pMax)] at hcard
  exact hcard

/-- Literal (unrepaired) re-initialization step from `main.tex:1075`, whose endpoint
`p[t - 1 - i] + i + 1` generates `i + 1` elements instead of `i`. -/
def literalReinitStep (w t : ℕ) (p : List ℕ) (i : ℕ) : List ℕ :=
  let pref := p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) (i + 1)
  pref ++ [w - pref.sum]

/-- Definitional equation for `literalReinitStep`. -/
theorem literalReinitStep_def (w t : ℕ) (p : List ℕ) (i : ℕ) :
    literalReinitStep w t p i =
      let pref := p.take (t - 1 - i) ++ List.range' (p.getD (t - 1 - i) 0 + 1) (i + 1)
      pref ++ [w - pref.sum] := by
  rw [literalReinitStep]

/-- At `t = 4, w = 18, p = [1, 2, 7, 8], i = 2`, the literal endpoint `p[t-1-i] + i + 1` in
`main.tex:1075` produces a 5-tuple instead of a 4-tuple, whereas repaired `stepAt` yields
`[1, 3, 4, 10]` (step 6 of `fig:ex_k_parts_distinct`), and index `t` at `main.tex:1060` exceeds
0-based bounds for any `t`-tuple. -/
theorem alg1_literal_reinit_wrong_length :
    (literalReinitStep 18 4 [1, 2, 7, 8] 2).length = 5 ∧
      (literalReinitStep 18 4 [1, 2, 7, 8] 2).length ≠ 4 ∧
      stepAt 18 4 [1, 2, 7, 8] 2 = some [1, 3, 4, 10] ∧
      ([1, 3, 4, 10] : List ℕ).length = 4 ∧
      ∀ (p : List ℕ) (t : ℕ), p.length = t → p[t]? = none := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro p t ht; exact List.getElem?_eq_none (le_of_eq ht)

/-- Exact 15 tuples generated by `algDistParts 18 4 18`, matching `fig:ex_k_parts_distinct`. -/
theorem ex18_four_parts :
    algDistParts 18 4 18 =
      [ [1, 2, 3, 12], [1, 2, 4, 11], [1, 2, 5, 10], [1, 2, 6, 9], [1, 2, 7, 8],
        [1, 3, 4, 10], [1, 3, 5, 9], [1, 3, 6, 8], [1, 4, 5, 8], [1, 4, 6, 7],
        [2, 3, 4, 9], [2, 3, 5, 8], [2, 3, 6, 7], [2, 4, 5, 7], [3, 4, 5, 6] ] := by
  decide

/-- Predicate characterizing level-1 sub-weight compositions `c` of total weight `w` satisfying
coordinatewise lower bounds `mins` (`main.tex:1034`). -/
def IsValidLevel1Comp (mins : List ℕ) (w : ℕ) (c : List ℕ) : Prop :=
  c.length = mins.length ∧ List.Forall₂ (· ≤ ·) mins c ∧ c.sum = w

/-- Definitional characterization of `IsValidLevel1Comp`. -/
theorem isValidLevel1Comp_iff (mins : List ℕ) (w : ℕ) (c : List ℕ) :
    IsValidLevel1Comp mins w c ↔
      c.length = mins.length ∧ List.Forall₂ (· ≤ ·) mins c ∧ c.sum = w := by
  rw [IsValidLevel1Comp]

/-- Lexicographical generator of level-1 sub-weight compositions meeting minimum bounds `mins`
and summing to `w` (`main.tex:1034`). -/
def level1Compositions : List ℕ → ℕ → List (List ℕ)
  | [], w => if w = 0 then [[]] else []
  | m :: rest, w =>
    (List.range' m (w + 1 - m)).flatMap fun v ↦
      (level1Compositions rest (w - v)).map (v :: ·)

/-- Membership in `level1Compositions mins w` characterizes `IsValidLevel1Comp mins w`. -/
theorem mem_level1Compositions_iff :
    ∀ (mins : List ℕ) (w : ℕ) (c : List ℕ),
      c ∈ level1Compositions mins w ↔ IsValidLevel1Comp mins w c
  | [], w, c => by
    simp only [level1Compositions, IsValidLevel1Comp, List.length_nil]
    constructor
    · intro hc; split_ifs at hc with hw
      · subst hw; rw [List.mem_singleton] at hc; subst hc; simp
      · simp at hc
    · intro ⟨hlen, _, hsum⟩
      rw [List.length_eq_zero_iff] at hlen; subst hlen; simp at hsum; simp [hsum.symm]
  | m :: rest, w, c => by
    rw [level1Compositions]
    simp only [IsValidLevel1Comp, List.mem_flatMap, List.mem_map, List.mem_range']
    constructor
    · rintro ⟨v, ⟨d, hd, rfl⟩, tail, htail, rfl⟩
      obtain ⟨hlen, hfa, hsum⟩ :=
        (mem_level1Compositions_iff rest (w - (m + 1 * d)) tail).mp htail
      refine ⟨by simpa using hlen, List.Forall₂.cons (by omega) hfa, ?_⟩
      simp only [List.sum_cons]; omega
    · intro ⟨hlen, hfa, hsum⟩
      rcases c with _ | ⟨v, tail⟩
      · simp at hlen
      · simp only [List.forall₂_cons] at hfa; simp only [List.sum_cons] at hsum
        refine ⟨v, ⟨v - m, by omega, by omega⟩, tail, ?_, rfl⟩
        exact (mem_level1Compositions_iff rest (w - v) tail).mpr
          ⟨by simpa using hlen, hfa.2, by omega⟩

/-- Verification of the six level-1 sub-weight tuples for `s = ![1, 1, 0]`, base `[1, 1, 1]`,
and `w_L = 7` (`main.tex:1034`). -/
theorem exLevel1Compositions_w7 :
    let s : Fin 3 → ZMod 2 := ![1, 1, 0]
    let mins : List ℕ := List.ofFn fun j ↦ minSubweight (s j)
    let expected := [[1, 1, 5], [1, 2, 4], [1, 3, 3], [2, 1, 4], [2, 2, 3], [3, 1, 3]]
    mins = [1, 1, 3] ∧ level1Compositions mins 7 = expected ∧
      ∀ c : List ℕ, IsValidLevel1Comp mins 7 c ↔ c ∈ expected := by
  have hmins : (List.ofFn fun j : Fin 3 ↦ minSubweight ((![1, 1, 0] : Fin 3 → ZMod 2) j)) =
      [1, 1, 3] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change [minSubweight 1, minSubweight 1, minSubweight 0] = [1, 1, 3]
    simp
  have heq : level1Compositions [1, 1, 3] 7 =
      [[1, 1, 5], [1, 2, 4], [1, 3, 3], [2, 1, 4], [2, 2, 3], [3, 1, 3]] := by decide
  refine ⟨hmins, ?_, fun c ↦ ?_⟩
  · rw [hmins]; exact heq
  · rw [hmins, ← mem_level1Compositions_iff, heq]

end Papers.arxiv_2305_14892

end
