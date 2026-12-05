module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideo Bannai, Mitsuru Funakoshi, Kazuhiro
   Kurita, Yuto Nakashima, Kazuhisa Seto, Takeaki Uno, "Optimal LZ-End Parsing is Hard",
   arXiv:2302.02586, https://arxiv.org/abs/2302.02586. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2302_02586.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# MAX-SAT Formulation of Optimal LZ-End Parsing (Clauses and `O(n²)` Size Bounds)

This module defines the Partial MAX-SAT CNF instance from Section 4 (`sec:maxsat`) of
`arXiv:2302.02586` using `Cslib.Logic.PL.CNF` and Sinz's (2005) linear-size sequential counter
encoding for the cardinality constraints (Equation `maxsateq:singletonorref`), proves the exact
equivalence between the CNF hard clauses and the semantic Equations (1)–(6), and proves the
`O(n²)` clause, literal, and variable bounds.

## Main definitions

* `Papers.arxiv_2302_02586.MaxSATVar`: variables `p_i`, `c_i`, `r_{i → j}`, and Sinz
  auxiliary variables `s_{i, k}` (0-indexed positions `0 ≤ i < n`).
* `Papers.arxiv_2302_02586.prevMatches`: the previous matching positions `M_i`.
* `Papers.arxiv_2302_02586.SatisfiesMaxSATConstraints`: semantic Equations (1)–(6).
* `Papers.arxiv_2302_02586.maxSATHardClauses`, `Papers.arxiv_2302_02586.maxSATSoftClauses`:
  explicit CNF hard and soft clauses of the Partial MAX-SAT formulation.
* `Papers.arxiv_2302_02586.satSoftCount`: number of soft clauses satisfied by an assignment.

## Main results

* `Papers.arxiv_2302_02586.satisfiesMaxSATConstraints_of_eval_hardClauses` and
  `Papers.arxiv_2302_02586.exists_eval_hardClauses_of_satisfies`: equivalence between
  `maxSATHardClauses` and Equations (1)–(6).
* `Papers.arxiv_2302_02586.length_maxSATHardClauses_le`,
  `Papers.arxiv_2302_02586.cnfSize_maxSAT_le`,
  `Papers.arxiv_2302_02586.length_vars_maxSAT_le`: explicit `O(n²)` instance size bounds.
-/

public section

namespace Papers.arxiv_2302_02586

open Cslib.Logic.PL

/-- Variables of the Partial MAX-SAT encoding for a string of length `n` (0-indexed). -/
inductive MaxSATVar where
  /-- `p_i`: position `i` is the start of an LZ-End phrase. -/
  | phraseStart (i : ℕ) : MaxSATVar
  /-- `c_i`: position `i` is the leftmost occurrence of `w[i]`. -/
  | leftmost (i : ℕ) : MaxSATVar
  /-- `r_{i → j}`: position `i` references previous matching position `j < i`. -/
  | ref (i j : ℕ) : MaxSATVar
  /-- Auxiliary sequential-counter variable `s_{i, k}` for Sinz's at-most-one encoding on `M_i`. -/
  | seqAux (i k : ℕ) : MaxSATVar
  deriving DecidableEq, Repr

section SoftClauses

variable {α : Type*}

/-- Soft clauses of the Partial MAX-SAT formulation: `[¬p_i]` for `0 ≤ i < w.length`. -/
def maxSATSoftClauses (w : List α) : CNF MaxSATVar :=
  (List.range w.length).map fun i => [(.phraseStart i, false)]

/-- Number of soft clauses satisfied by truth assignment `σ`. -/
def satSoftCount (w : List α) (σ : MaxSATVar → Bool) : ℕ :=
  (maxSATSoftClauses w).countP (Clause.eval σ)

/-- The soft clause list has exact length `w.length`. -/
theorem length_maxSATSoftClauses (w : List α) :
    (maxSATSoftClauses w).length = w.length := by
  simp [maxSATSoftClauses]

/-- `satSoftCount w σ` counts positions `i < w.length` with `σ (.phraseStart i) = false`. -/
theorem satSoftCount_eq_countP_false (w : List α) (σ : MaxSATVar → Bool) :
    satSoftCount w σ = (List.range w.length).countP fun i => !(σ (.phraseStart i)) := by
  unfold satSoftCount maxSATSoftClauses
  rw [List.countP_map]
  refine List.countP_congr fun i _ => ?_
  simp only [Function.comp_apply, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ (.phraseStart i) <;> rfl

/-- `satSoftCount w σ + count(p_i = true) = w.length`. -/
theorem satSoftCount_add_phraseStarts (w : List α) (σ : MaxSATVar → Bool) :
    satSoftCount w σ + (List.range w.length).countP (fun i => σ (.phraseStart i)) = w.length := by
  rw [satSoftCount_eq_countP_false]
  have hgen : ∀ l : List ℕ, (l.countP fun i => !(σ (.phraseStart i))) +
      l.countP (fun i => σ (.phraseStart i)) = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      cases h : σ (.phraseStart a) <;> simp [h] <;> omega
  simpa using hgen (List.range w.length)

end SoftClauses

section Formulation

variable {α : Type*} [DecidableEq α]

/-- The list `M_i = {j | 0 ≤ j < i, w[j] = w[i]}` of earlier positions matching `w[i]`. -/
def prevMatches (w : List α) (i : ℕ) : List ℕ :=
  (List.range i).filter fun j =>
    if hj : j < w.length then
      if hi : i < w.length then decide (w[j] = w[i]) else false
    else false

/-- Membership characterization for `prevMatches`. -/
theorem mem_prevMatches_iff {w : List α} {i j : ℕ} (hi : i < w.length) :
    j ∈ prevMatches w i ↔ ∃ hj : j < i, w[j]'(Nat.lt_trans hj hi) = w[i] := by
  simp only [prevMatches, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hj, hcond⟩
    have hjw : j < w.length := Nat.lt_trans hj hi
    split_ifs at hcond
    exact ⟨hj, of_decide_eq_true hcond⟩
  · rintro ⟨hj, hEq⟩
    have hjw : j < w.length := Nat.lt_trans hj hi
    refine ⟨hj, ?_⟩
    split_ifs
    exact decide_eq_true hEq

theorem nodup_prevMatches (w : List α) (i : ℕ) : (prevMatches w i).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem length_prevMatches_le (w : List α) (i : ℕ) : (prevMatches w i).length ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

/-- `prevMatches w i` is empty iff `i` is a leftmost occurrence (for `i < w.length`). -/
theorem prevMatches_eq_nil_iff {w : List α} {i : ℕ} (hi : i < w.length) :
    prevMatches w i = [] ↔ IsLeftmostOcc w i := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h
    refine ⟨hi, fun j hj hEq => h j ((mem_prevMatches_iff hi).mpr ⟨hj, hEq⟩)⟩
  · rintro ⟨_, h⟩ j hj
    obtain ⟨hj_lt, hEq⟩ := (mem_prevMatches_iff hi).mp hj
    exact h j hj_lt hEq

/-- Direct semantic constraints (Equations (1)–(6) of `arXiv:2302.02586` Section 4) for an
assignment `σ : MaxSATVar → Bool` on string `w`. -/
structure SatisfiesMaxSATConstraints (w : List α) (σ : MaxSATVar → Bool) : Prop where
  /-- Equations (1)–(2): `c_i = 1` iff `i` is the leftmost occurrence of `w[i]`. -/
  leftmost_val : ∀ i < w.length, σ (.leftmost i) = isLeftmostOccBool w i
  /-- Equation (1): every leftmost occurrence starts a phrase (`c_i = 1 → p_i = 1`). -/
  leftmost_start : ∀ i < w.length, IsLeftmostOcc w i → σ (.phraseStart i) = true
  /-- Equation (3) (`maxsateq:singletonorref`): `c_i + ∑_{j ∈ M_i} r_{i→j} = 1`. -/
  singleton_or_ref : ∀ i < w.length,
    (σ (.leftmost i)).toNat + ((prevMatches w i).map fun j => (σ (.ref i j)).toNat).sum = 1
  /-- Equation (4) (`maxsateq:refadjacent1`): if `j = 0` or `w[j-1] ≠ w[i-1]`,
  then `r_{i→j} → p_i`. -/
  ref_adjacent_1 : ∀ i < w.length, 0 < i → ∀ j ∈ prevMatches w i,
    (j = 0 ∨ ∃ (hj : j - 1 < w.length) (hi' : i - 1 < w.length), w[j - 1] ≠ w[i - 1]) →
    σ (.ref i j) = true → σ (.phraseStart i) = true
  /-- Equation (5) (`maxsateq:refadjacent2`): if `j > 0` and `w[j-1] = w[i-1]`,
  then `r_{i→j} ∧ ¬p_i → r_{i-1→j-1}`. -/
  ref_adjacent_2 : ∀ i < w.length, 0 < i → ∀ j ∈ prevMatches w i, 0 < j →
    ∀ (hj1 : j - 1 < w.length) (hi1 : i - 1 < w.length),
    w[j - 1]'hj1 = w[i - 1]'hi1 →
    σ (.ref i j) = true → σ (.phraseStart i) = false → σ (.ref (i - 1) (j - 1)) = true
  /-- Equation (6) (`maxsateq:copyfrom_phraseend`): the reference of a phrase end points to
  a previous phrase end (`p_{j+1} = 1`). -/
  copy_from_phrase_end : ∀ i < w.length, ∀ j ∈ prevMatches w i,
    (i + 1 < w.length → σ (.ref i j) = true → σ (.phraseStart (i + 1)) = true →
      σ (.phraseStart (j + 1)) = true) ∧
    (i + 1 = w.length → σ (.ref i j) = true → σ (.phraseStart (j + 1)) = true)

/-! ### Sinz (2005) Linear-Size Sequential Counter Encoding for At-Most-One -/

/-- Sinz sequential-counter CNF encoding enforcing that at most one of
`{MaxSATVar.ref i j | j ∈ js}` is `true`. -/
def sinzAMO (i : ℕ) (js : List ℕ) : CNF MaxSATVar :=
  if js.length ≤ 1 then []
  else
    let c0 : Clause MaxSATVar := [(.ref i (js.getD 0 0), false), (.seqAux i 0, true)]
    let mid : CNF MaxSATVar :=
      (List.range (js.length - 2)).flatMap fun t =>
        [ [(.ref i (js.getD (t + 1) 0), false), (.seqAux i (t + 1), true)],
          [(.seqAux i t, false), (.seqAux i (t + 1), true)],
          [(.ref i (js.getD (t + 1) 0), false), (.seqAux i t, false)] ]
    let clast : Clause MaxSATVar :=
      [(.ref i (js.getD (js.length - 1) 0), false), (.seqAux i (js.length - 2), false)]
    c0 :: (mid ++ [clast])

private theorem length_sinzAMO_le (i : ℕ) (js : List ℕ) :
    (sinzAMO i js).length ≤ 3 * js.length := by
  unfold sinzAMO
  split_ifs with h
  · simp
  · have hgen : ∀ n : ℕ, ((List.range n).flatMap fun t =>
        ([ [(.ref i (js.getD (t + 1) 0), false), (.seqAux i (t + 1), true)],
           [(.seqAux i t, false), (.seqAux i (t + 1), true)],
           [(.ref i (js.getD (t + 1) 0), false), (.seqAux i t, false)] ] : CNF MaxSATVar)).length =
        3 * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.length_cons, List.length_nil] at ih ⊢
        omega
    simp only [List.length_cons, List.length_append, List.length_nil]
    rw [hgen (js.length - 2)]
    omega

private theorem clause_length_sinzAMO {i : ℕ} {js : List ℕ} {c : Clause MaxSATVar}
    (hc : c ∈ sinzAMO i js) : c.length = 2 := by
  unfold sinzAMO at hc
  split_ifs at hc with h
  · simp at hc
  · simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | ⟨t, _, hc1 | hc2 | hc3⟩ | rfl
    · rfl
    · rw [hc1]; rfl
    · rw [hc2]; rfl
    · rw [hc3]; rfl
    · rfl

/-- Soundness of Sinz's sequential counter: if `sinzAMO i js` evaluates to `true`, then at most
one element of `js` has `σ (.ref i j) = true`. -/
private theorem sum_toNat_le_one_of_sinzAMO {i : ℕ} {js : List ℕ} {σ : MaxSATVar → Bool}
    (heval : (sinzAMO i js).eval σ = true) :
    (js.map fun j => (σ (.ref i j)).toNat).sum ≤ 1 := by
  by_cases hlen : js.length ≤ 1
  · cases js with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        exact Bool.toNat_le _
      | cons b _ => simp at hlen
  · rw [sinzAMO, ite_eq_right_iff.mpr (fun h => absurd h hlen)] at heval
    simp only [CNF.eval_cons, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_range, CNF.eval_nil, and_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval_mk, Bool.or_eq_true, beq_iff_eq] at heval
    obtain ⟨hc0, hmid, hclast⟩ := heval
    have hseq : ∀ (k : ℕ), k < js.length - 1 →
        (∃ u ≤ k, σ (.ref i (js.getD u 0)) = true) → σ (.seqAux i k) = true := by
      intro k
      induction k with
      | zero =>
        rintro _ ⟨u, hu, hru⟩
        have hu0 : u = 0 := Nat.eq_zero_of_le_zero hu
        subst hu0
        rcases hc0 with hfalse | htrue
        · rw [hru] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
        · exact htrue
      | succ k ih =>
        rintro hk ⟨u, hu, hru⟩
        have hstep := hmid k (by omega)
        by_cases huk : u ≤ k
        · have hs_prev : σ (.seqAux i k) = true := ih (by omega) ⟨u, huk, hru⟩
          rcases hstep.2.1 with hfalse | htrue
          · rw [hs_prev] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
          · exact htrue
        · have hu_eq : u = k + 1 := by omega
          subst hu_eq
          rcases hstep.1 with hfalse | htrue
          · rw [hru] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
          · exact htrue
    have hpair : ∀ u v, u < v → v < js.length →
        σ (.ref i (js.getD u 0)) = true → σ (.ref i (js.getD v 0)) = true → False := by
      intro u v huv hv hru hrv
      have hs : σ (.seqAux i (v - 1)) = true := hseq (v - 1) (by omega) ⟨u, by omega, hru⟩
      by_cases hv_last : v = js.length - 1
      · subst hv_last
        have hsub2 : js.length - 1 - 1 = js.length - 2 := by omega
        rw [hsub2] at hs
        rcases hclast with hfalse | hfalse
        · rw [hrv] at hfalse; exact Bool.false_ne_true hfalse.symm
        · rw [hs] at hfalse; exact Bool.false_ne_true hfalse.symm
      · have hstep_v := hmid (v - 1) (by omega)
        have hsub : v - 1 + 1 = v := by omega
        rcases hstep_v.2.2 with hfalse | hfalse
        · rw [hsub, hrv] at hfalse; exact Bool.false_ne_true hfalse.symm
        · rw [hs] at hfalse; exact Bool.false_ne_true hfalse.symm
    have hsum_eq : (js.map fun j => (σ (.ref i j)).toNat).sum =
        ((List.range js.length).map fun u => (σ (.ref i (js.getD u 0))).toNat).sum := by
      congr 1
      apply List.ext_getElem (by simp)
      intro u hu _
      simp only [List.length_map] at hu
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hu]
    rw [hsum_eq]
    have haux : ∀ n ≤ js.length,
        (∀ u v, u < v → v < n →
          σ (.ref i (js.getD u 0)) = true → σ (.ref i (js.getD v 0)) = true → False) →
        ((List.range n).map fun u => (σ (.ref i (js.getD u 0))).toNat).sum ≤ 1 := by
      intro n
      induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro hn hpw
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        cases hlast : σ (.ref i (js.getD n 0)) with
        | false =>
          simpa using ih (by omega) (fun u v huv hv => hpw u v huv (by omega))
        | true =>
          have hall_zero : ∀ u < n, (σ (.ref i (js.getD u 0))).toNat = 0 := by
            intro u hu
            cases hu_val : σ (.ref i (js.getD u 0)) with
            | false => rfl
            | true => exact False.elim (hpw u n hu (Nat.lt_succ_self n) hu_val hlast)
          have hsum0 : ((List.range n).map fun u => (σ (.ref i (js.getD u 0))).toNat).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            exact hall_zero u (List.mem_range.mp hu)
          rw [hsum0]
          simp
    exact haux js.length (le_refl _) hpair

/-- Completeness of Sinz's sequential counter: when at most one `j ∈ js` has
`σ (.ref i j) = true`, setting `seqAux i k := (js.take (k + 1)).any (fun j => σ (.ref i j))`
satisfies `sinzAMO i js`. -/
private theorem eval_sinzAMO_of_sum_le_one {i : ℕ} {js : List ℕ} {σ : MaxSATVar → Bool}
    (hsum : (js.map fun j => (σ (.ref i j)).toNat).sum ≤ 1)
    (haux : ∀ k, σ (.seqAux i k) = (js.take (k + 1)).any (fun j => σ (.ref i j))) :
    (sinzAMO i js).eval σ = true := by
  unfold sinzAMO
  split_ifs with hlen
  · rfl
  · have hpair : ∀ u v, u < v → v < js.length →
        σ (.ref i (js.getD u 0)) = true → σ (.ref i (js.getD v 0)) = true → False := by
      intro u v huv hv hru hrv
      have hsplit1 : js = js.take v ++ js.drop v := (List.take_append_drop v js).symm
      have hdrop_v : js.drop v = js[v] :: js.drop (v + 1) := List.drop_eq_getElem_cons hv
      have hu_mem : js[u]'(Nat.lt_trans huv hv) ∈ js.take v := by
        rw [List.mem_iff_getElem]
        exact ⟨u, by simp; omega, by simp⟩
      have hsum_take : 1 ≤ ((js.take v).map fun j => (σ (.ref i j)).toNat).sum := by
        have hmem_map : (σ (.ref i (js[u]'(Nat.lt_trans huv hv)))).toNat ∈
            (js.take v).map (fun j => (σ (.ref i j)).toNat) := List.mem_map_of_mem hu_mem
        have hle := List.le_sum_of_mem hmem_map
        rw [List.getD_eq_getElem _ _ (Nat.lt_trans huv hv)] at hru
        rw [hru] at hle
        exact hle
      have hsum_all : (js.map fun j => (σ (.ref i j)).toNat).sum =
          ((js.take v).map fun j => (σ (.ref i j)).toNat).sum +
            (σ (.ref i js[v])).toNat +
            ((js.drop (v + 1)).map fun j => (σ (.ref i j)).toNat).sum := by
        conv_lhs => rw [hsplit1, hdrop_v]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.add_assoc]
      rw [List.getD_eq_getElem _ _ hv] at hrv
      rw [hsum_all, hrv] at hsum
      simp only [Bool.toNat_true] at hsum
      omega
    simp only [CNF.eval_cons, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      List.mem_range, CNF.eval_nil, and_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval_mk, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_, ?_, ?_⟩
    · cases hr0 : σ (.ref i (js.getD 0 0)) with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [haux 0, List.any_eq_true]
        refine ⟨js[0]'(by omega), ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          exact ⟨0, by simp; omega, by simp⟩
        · rwa [List.getD_eq_getElem _ _ (by omega)] at hr0
    · intro t ht
      refine ⟨?_, ?_, ?_⟩
      · cases hr : σ (.ref i (js.getD (t + 1) 0)) with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [haux (t + 1), List.any_eq_true]
          refine ⟨js[t + 1]'(by omega), ?_, ?_⟩
          · rw [List.mem_iff_getElem]
            exact ⟨t + 1, by simp; omega, by simp⟩
          · rwa [List.getD_eq_getElem _ _ (by omega)] at hr
      · cases hs : σ (.seqAux i t) with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [haux t, List.any_eq_true] at hs
          obtain ⟨x, hx_mem, hrx⟩ := hs
          rw [haux (t + 1), List.any_eq_true]
          exact ⟨x, (take_isPrefix_take_of_le js (Nat.le_succ (t + 1))).subset hx_mem, hrx⟩
      · cases hr : σ (.ref i (js.getD (t + 1) 0)) with
        | false => exact Or.inl rfl
        | true =>
          right
          rw [haux t]
          cases hval : (js.take (t + 1)).any (fun j => σ (.ref i j)) with
          | false => rfl
          | true =>
            exfalso
            rw [List.any_eq_true] at hval
            obtain ⟨x, hx_mem, hrx⟩ := hval
            rw [List.mem_iff_getElem] at hx_mem
            obtain ⟨u, hu_len, hu_eq⟩ := hx_mem
            have hu_lt : u < t + 1 := by simp at hu_len; omega
            have hu_js : u < js.length := by omega
            have hget : (js.take (t + 1))[u] = js[u]'hu_js := List.getElem_take
            have hru : σ (.ref i (js.getD u 0)) = true := by
              rw [List.getD_eq_getElem _ _ hu_js, ← hget, hu_eq]
              exact hrx
            exact hpair u (t + 1) hu_lt (by omega) hru hr
    · cases hr : σ (.ref i (js.getD (js.length - 1) 0)) with
      | false => exact Or.inl rfl
      | true =>
        right
        rw [haux (js.length - 2)]
        cases hval : (js.take (js.length - 2 + 1)).any (fun j => σ (.ref i j)) with
        | false => rfl
        | true =>
          exfalso
          rw [List.any_eq_true] at hval
          obtain ⟨x, hx_mem, hrx⟩ := hval
          rw [List.mem_iff_getElem] at hx_mem
          obtain ⟨u, hu_len, hu_eq⟩ := hx_mem
          have hu_lt : u < js.length - 1 := by simp at hu_len; omega
          have hu_js : u < js.length := by omega
          have hget : (js.take (js.length - 2 + 1))[u] = js[u]'hu_js := List.getElem_take
          have hru : σ (.ref i (js.getD u 0)) = true := by
            rw [List.getD_eq_getElem _ _ hu_js, ← hget, hu_eq]
            exact hrx
          exact hpair u (js.length - 1) hu_lt (by omega) hru hr

/-! ### Explicit Partial MAX-SAT Hard Clauses -/

/-- Hard clauses for Equations (1)–(2): fixing `c_i` and `c_i = 1 → p_i = 1`. -/
def hardLeftmostClauses (w : List α) : CNF MaxSATVar :=
  (List.range w.length).flatMap fun i =>
    if isLeftmostOccBool w i then
      [[(.leftmost i, true)], [(.phraseStart i, true)]]
    else
      [[(.leftmost i, false)]]

/-- Hard clauses for Equation (3): for non-leftmost `i`, `∑_{j ∈ M_i} r_{i→j} = 1` via one
at-least-one clause and Sinz's linear-size at-most-one sequential counter. -/
def hardSingletonOrRefClauses (w : List α) : CNF MaxSATVar :=
  (List.range w.length).flatMap fun i =>
    if isLeftmostOccBool w i then []
    else ((prevMatches w i).map fun j => (.ref i j, true)) :: sinzAMO i (prevMatches w i)

/-- Hard clauses for Equations (4)–(5): reference consistency across adjacent positions. -/
def hardRefAdjacentClauses (w : List α) : CNF MaxSATVar :=
  (List.range w.length).flatMap fun i =>
    if hi : 0 < i ∧ i < w.length then
      (prevMatches w i).map fun j =>
        if hj : 0 < j ∧ j < w.length then
          if w[j - 1]'(by omega) = w[i - 1]'(by omega) then
            [(.ref i j, false), (.phraseStart i, true), (.ref (i - 1) (j - 1), true)]
          else
            [(.ref i j, false), (.phraseStart i, true)]
        else
          [(.ref i j, false), (.phraseStart i, true)]
    else []

/-- Hard clauses for Equation (6): phrase ends reference previous phrase ends. -/
def hardCopyPhraseEndClauses (w : List α) : CNF MaxSATVar :=
  (List.range w.length).flatMap fun i =>
    (prevMatches w i).map fun j =>
      if i + 1 < w.length then
        [(.ref i j, false), (.phraseStart (i + 1), false), (.phraseStart (j + 1), true)]
      else
        [(.ref i j, false), (.phraseStart (j + 1), true)]

/-- All hard clauses of the Partial MAX-SAT formulation (`arXiv:2302.02586` Section 4). -/
def maxSATHardClauses (w : List α) : CNF MaxSATVar :=
  hardLeftmostClauses w ++ hardSingletonOrRefClauses w ++
    hardRefAdjacentClauses w ++ hardCopyPhraseEndClauses w

/-! ### Equivalence Between Hard-Clause Satisfaction and Semantic Constraints -/

/-- Any truth assignment satisfying `maxSATHardClauses w` satisfies Equations (1)–(6). -/
theorem satisfiesMaxSATConstraints_of_eval_hardClauses {w : List α} {σ : MaxSATVar → Bool}
    (h : (maxSATHardClauses w).eval σ = true) :
    SatisfiesMaxSATConstraints w σ := by
  simp only [maxSATHardClauses, CNF.eval_append, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hLeft, hSing⟩, hAdj⟩, hCopy⟩ := h
  have hLeft' : ∀ i < w.length,
      σ (.leftmost i) = isLeftmostOccBool w i ∧
        (IsLeftmostOcc w i → σ (.phraseStart i) = true) := by
    intro i hi
    rw [hardLeftmostClauses, CNF.eval_flatMap_eq_true_iff] at hLeft
    have hi_eval := hLeft i (List.mem_range.mpr hi)
    cases hlm : isLeftmostOccBool w i with
    | true =>
      rw [hlm] at hi_eval
      simp only [ite_true, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq] at hi_eval
      exact ⟨hi_eval.1, fun _ => hi_eval.2⟩
    | false =>
      rw [hlm] at hi_eval
      simp only [Bool.false_eq_true, ite_false, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, beq_iff_eq] at hi_eval
      refine ⟨hi_eval, fun hocc => ?_⟩
      have := isLeftmostOccBool_eq_true_iff.mpr hocc
      rw [hlm] at this
      exact absurd this Bool.false_ne_true
  refine ⟨fun i hi => (hLeft' i hi).1, fun i hi => (hLeft' i hi).2, ?_, ?_, ?_, ?_⟩
  · -- Equation (3)
    intro i hi
    rw [hardSingletonOrRefClauses, CNF.eval_flatMap_eq_true_iff] at hSing
    have hi_eval := hSing i (List.mem_range.mpr hi)
    rw [(hLeft' i hi).1]
    cases hlm : isLeftmostOccBool w i with
    | true =>
      have hnil : prevMatches w i = [] :=
        (prevMatches_eq_nil_iff hi).mpr (isLeftmostOccBool_eq_true_iff.mp hlm)
      simp [hnil]
    | false =>
      rw [hlm] at hi_eval
      simp only [Bool.false_eq_true, ite_false, CNF.eval_cons, Bool.and_eq_true] at hi_eval
      have hamo : ((prevMatches w i).map fun j => (σ (.ref i j)).toNat).sum ≤ 1 :=
        sum_toNat_le_one_of_sinzAMO hi_eval.2
      have halo : 1 ≤ ((prevMatches w i).map fun j => (σ (.ref i j)).toNat).sum := by
        rw [Clause.eval_eq_true_iff] at hi_eval
        obtain ⟨l, hl_mem, hl_val⟩ := hi_eval.1
        rw [List.mem_map] at hl_mem
        obtain ⟨j, hj_mem, rfl⟩ := hl_mem
        have hmem_sum : (σ (.ref i j)).toNat ∈
            (prevMatches w i).map (fun j => (σ (.ref i j)).toNat) := List.mem_map_of_mem hj_mem
        have hle := List.le_sum_of_mem hmem_sum
        rw [hl_val] at hle
        exact hle
      simp only [Bool.toNat_false, Nat.zero_add]
      omega
  · -- Equation (4)
    intro i hi hi_pos j hj_mem hcond hrij
    rw [hardRefAdjacentClauses, CNF.eval_flatMap_eq_true_iff] at hAdj
    have hi_eval := hAdj i (List.mem_range.mpr hi)
    split_ifs at hi_eval with hip
    · rw [CNF.eval_map_eq_true_iff] at hi_eval
      have hj_eval := hi_eval j hj_mem
      have hj_lt : j < i := ((mem_prevMatches_iff hi).mp hj_mem).1
      have hj_w : j < w.length := Nat.lt_trans hj_lt hi
      split_ifs at hj_eval with hjp heq
      · exfalso
        rcases hcond with rfl | ⟨_, _, hne⟩
        · omega
        · exact hne heq
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hj_eval
        rcases hj_eval with hfalse | htrue
        · rw [hrij] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
        · exact htrue
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hj_eval
        rcases hj_eval with hfalse | htrue
        · rw [hrij] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
        · exact htrue
    · exact absurd ⟨hi_pos, hi⟩ hip
  · -- Equation (5)
    intro i hi hi_pos j hj_mem hj_pos _ _ hprev_eq hrij hpi
    rw [hardRefAdjacentClauses, CNF.eval_flatMap_eq_true_iff] at hAdj
    have hi_eval := hAdj i (List.mem_range.mpr hi)
    split_ifs at hi_eval with hip
    · rw [CNF.eval_map_eq_true_iff] at hi_eval
      have hj_eval := hi_eval j hj_mem
      have hj_lt : j < i := ((mem_prevMatches_iff hi).mp hj_mem).1
      have hj_w : j < w.length := Nat.lt_trans hj_lt hi
      split_ifs at hj_eval with hjp
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hj_eval
        rcases hj_eval with hfalse | htrue | href
        · rw [hrij] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
        · rw [hpi] at htrue; exact absurd htrue Bool.false_ne_true
        · exact href
      · exact absurd ⟨hj_pos, hj_w⟩ hjp
    · exact absurd ⟨hi_pos, hi⟩ hip
  · -- Equation (6)
    intro i hi j hj_mem
    rw [hardCopyPhraseEndClauses, CNF.eval_flatMap_eq_true_iff] at hCopy
    have hi_eval := hCopy i (List.mem_range.mpr hi)
    rw [CNF.eval_map_eq_true_iff] at hi_eval
    have hj_eval := hi_eval j hj_mem
    constructor
    · intro hi1 hrij hpi1
      split_ifs at hj_eval
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq] at hj_eval
      rcases hj_eval with hfalse | hfalse | htrue
      · rw [hrij] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
      · rw [hpi1] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
      · exact htrue
    · intro hi1 hrij
      split_ifs at hj_eval with hlt
      · omega
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq] at hj_eval
        rcases hj_eval with hfalse | htrue
        · rw [hrij] at hfalse; exact absurd hfalse Bool.false_ne_true.symm
        · exact htrue

/-- Completing any semantic solution of Equations (1)–(6) with the Sinz auxiliary variable values
yields a truth assignment satisfying `maxSATHardClauses w` with identical `phraseStart` values. -/
theorem exists_eval_hardClauses_of_satisfies {w : List α} {σ : MaxSATVar → Bool}
    (h : SatisfiesMaxSATConstraints w σ) :
    ∃ σ' : MaxSATVar → Bool,
      (maxSATHardClauses w).eval σ' = true ∧
      ∀ i, σ' (.phraseStart i) = σ (.phraseStart i) := by
  let σ' : MaxSATVar → Bool := fun v =>
    match v with
    | .seqAux i k => ((prevMatches w i).take (k + 1)).any fun j => σ (.ref i j)
    | _ => σ v
  refine ⟨σ', ?_, fun _ => rfl⟩
  simp only [maxSATHardClauses, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hardLeftmostClauses, CNF.eval_flatMap_eq_true_iff]
    intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    cases hlm : isLeftmostOccBool w i with
    | true =>
      have h1 : σ (.leftmost i) = true := (h.leftmost_val i hi_lt).trans hlm
      have h2 : σ (.phraseStart i) = true :=
        h.leftmost_start i hi_lt (isLeftmostOccBool_eq_true_iff.mp hlm)
      simp [σ', h1, h2]
    | false =>
      have h1 : σ (.leftmost i) = false := (h.leftmost_val i hi_lt).trans hlm
      simp [σ', h1]
  · rw [hardSingletonOrRefClauses, CNF.eval_flatMap_eq_true_iff]
    intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    cases hlm : isLeftmostOccBool w i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, CNF.eval_cons, Bool.and_eq_true]
      have hsum_eq : ((prevMatches w i).map fun j => (σ (.ref i j)).toNat).sum = 1 := by
        have h3 := h.singleton_or_ref i hi_lt
        rw [h.leftmost_val i hi_lt, hlm] at h3
        simpa using h3
      constructor
      · rw [Clause.eval_eq_true_iff]
        have hex : ∃ j ∈ prevMatches w i, σ (.ref i j) = true := by
          by_contra hall
          push Not at hall
          have hzero : ((prevMatches w i).map fun j => (σ (.ref i j)).toNat).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            cases hval : σ (.ref i j) with
            | false => rfl
            | true => exact absurd hval (hall j hj)
          omega
        obtain ⟨j, hj, hval⟩ := hex
        exact ⟨(.ref i j, true), List.mem_map_of_mem hj, hval⟩
      · exact eval_sinzAMO_of_sum_le_one (by simpa [σ'] using hsum_eq.le) (fun _ => rfl)
  · rw [hardRefAdjacentClauses, CNF.eval_flatMap_eq_true_iff]
    intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    split_ifs with hip
    · rw [CNF.eval_map_eq_true_iff]
      intro j hj_mem
      split_ifs with hjp heq
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq, σ']
        cases hrij : σ (.ref i j) with
        | false => exact Or.inl rfl
        | true =>
          cases hpi : σ (.phraseStart i) with
          | true => exact Or.inr (Or.inl rfl)
          | false =>
            exact Or.inr (Or.inr (h.ref_adjacent_2 i hi_lt hip.1 j hj_mem hjp.1
              (by omega) (by omega) heq hrij hpi))
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq, σ']
        cases hrij : σ (.ref i j) with
        | false => exact Or.inl rfl
        | true =>
          exact Or.inr (h.ref_adjacent_1 i hi_lt hip.1 j hj_mem
            (Or.inr ⟨by omega, by omega, heq⟩) hrij)
      · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
          Bool.or_eq_true, beq_iff_eq, σ']
        have hj_lt : j < i := ((mem_prevMatches_iff hi_lt).mp hj_mem).1
        have hj0 : j = 0 := by omega
        cases hrij : σ (.ref i j) with
        | false => exact Or.inl rfl
        | true => exact Or.inr (h.ref_adjacent_1 i hi_lt hip.1 j hj_mem (Or.inl hj0) hrij)
    · rfl
  · rw [hardCopyPhraseEndClauses, CNF.eval_flatMap_eq_true_iff]
    intro i hi
    have hi_lt : i < w.length := List.mem_range.mp hi
    rw [CNF.eval_map_eq_true_iff]
    intro j hj_mem
    split_ifs with hi1
    · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq, σ']
      cases hrij : σ (.ref i j) with
      | false => exact Or.inl rfl
      | true =>
        cases hpi1 : σ (.phraseStart (i + 1)) with
        | false => exact Or.inr (Or.inl rfl)
        | true => exact Or.inr (Or.inr ((h.copy_from_phrase_end i hi_lt j hj_mem).1 hi1 hrij hpi1))
    · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
        Bool.or_eq_true, beq_iff_eq, σ']
      cases hrij : σ (.ref i j) with
      | false => exact Or.inl rfl
      | true =>
        exact Or.inr ((h.copy_from_phrase_end i hi_lt j hj_mem).2 (by omega) hrij)

/-! ### Quadratic `O(n²)` Instance Size Bounds (`main.tex:474-478`) -/

private theorem sum_length_range_bound (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (hf : ∀ i < n, f i ≤ c * n) :
    ((List.range n).map f).sum ≤ c * n ^ 2 := by
  have h1 : ∀ l : List ℕ, (∀ i ∈ l, f i ≤ c * n) → (l.map f).sum ≤ l.length * (c * n) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro h
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
      have ha := h a List.mem_cons_self
      have hrest := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      omega
  have h2 := h1 (List.range n) fun i hi => hf i (List.mem_range.mp hi)
  rw [List.length_range] at h2
  calc ((List.range n).map f).sum ≤ n * (c * n) := h2
    _ = c * n ^ 2 := by ring

private theorem sum_map_length_flatMap (l : List ℕ) (f : ℕ → CNF MaxSATVar) :
    ((l.flatMap f).map List.length).sum =
      (l.map fun x => ((f x).map List.length).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Explicit `O(n²)` upper bound on the number of hard clauses. -/
theorem length_maxSATHardClauses_le (w : List α) :
    (maxSATHardClauses w).length ≤ 5 * w.length ^ 2 + 3 * w.length := by
  set n := w.length
  have h1 : (hardLeftmostClauses w).length ≤ 2 * n := by
    rw [hardLeftmostClauses, List.length_flatMap]
    have haux : ∀ l : List ℕ, (l.map fun i => (if isLeftmostOccBool w i then
        ([[(.leftmost i, true)], [(.phraseStart i, true)]] : CNF MaxSATVar) else
        [[(.leftmost i, false)]]).length).sum ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        split_ifs <;> simp <;> omega
    simpa [n] using haux (List.range n)
  have h2 : (hardSingletonOrRefClauses w).length ≤ 3 * n ^ 2 + n := by
    rw [hardSingletonOrRefClauses, List.length_flatMap]
    have hle : ∀ i < n, (if isLeftmostOccBool w i then ([] : CNF MaxSATVar)
        else ((prevMatches w i).map fun j => (.ref i j, true)) ::
          sinzAMO i (prevMatches w i)).length ≤ 3 * n + 1 := by
      intro i hi
      split_ifs
      · simp
      · simp only [List.length_cons]
        have := length_sinzAMO_le i (prevMatches w i)
        have := length_prevMatches_le w i
        omega
    have haux : ∀ l : List ℕ, (∀ i ∈ l, (if isLeftmostOccBool w i then ([] : CNF MaxSATVar)
        else ((prevMatches w i).map fun j => (.ref i j, true)) ::
          sinzAMO i (prevMatches w i)).length ≤ 3 * n + 1) →
        (l.map fun i => (if isLeftmostOccBool w i then ([] : CNF MaxSATVar)
        else ((prevMatches w i).map fun j => (.ref i j, true)) ::
          sinzAMO i (prevMatches w i)).length).sum ≤ l.length * (3 * n + 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a rest ih =>
        intro h
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_mul]
        have ha := h a List.mem_cons_self
        have hr := ih fun b hb => h b (List.mem_cons_of_mem a hb)
        omega
    have hres := haux (List.range n) fun i hi => hle i (List.mem_range.mp hi)
    rw [List.length_range] at hres
    have hrhs : n * (3 * n + 1) = 3 * n ^ 2 + n := by ring
    change ((List.range n).map fun i => (if isLeftmostOccBool w i then ([] : CNF MaxSATVar)
      else ((prevMatches w i).map fun j => (.ref i j, true)) ::
        sinzAMO i (prevMatches w i)).length).sum ≤ 3 * n ^ 2 + n
    omega
  have h3 : (hardRefAdjacentClauses w).length ≤ 1 * n ^ 2 := by
    rw [hardRefAdjacentClauses, List.length_flatMap]
    apply sum_length_range_bound n _ 1
    intro i hi
    split_ifs
    · simp only [List.length_map, one_mul]
      exact (length_prevMatches_le w i).trans hi.le
    · simp
  have h4 : (hardCopyPhraseEndClauses w).length ≤ 1 * n ^ 2 := by
    rw [hardCopyPhraseEndClauses, List.length_flatMap]
    apply sum_length_range_bound n _ 1
    intro i hi
    simp only [List.length_map, one_mul]
    exact (length_prevMatches_le w i).trans hi.le
  simp only [maxSATHardClauses, List.length_append]
  omega

/-- Explicit `O(n²)` upper bound on the total CNF literal size (and hence variable count) of the
Partial MAX-SAT formulation (`arXiv:2302.02586` Section 4, lines 474–478). -/
theorem cnfSize_maxSAT_le (w : List α) :
    ((maxSATHardClauses w ++ maxSATSoftClauses w).map List.length).sum ≤
      13 * w.length ^ 2 + 3 * w.length := by
  set n := w.length
  have h1 : ((hardLeftmostClauses w).map List.length).sum ≤ 2 * n := by
    rw [hardLeftmostClauses, sum_map_length_flatMap]
    have haux : ∀ l : List ℕ, (l.map fun i => ((if isLeftmostOccBool w i then
        ([[(.leftmost i, true)], [(.phraseStart i, true)]] : CNF MaxSATVar) else
        [[(.leftmost i, false)]]).map List.length).sum).sum ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        split_ifs <;> simp <;> omega
    simpa [n] using haux (List.range n)
  have h2 : ((hardSingletonOrRefClauses w).map List.length).sum ≤ 7 * n ^ 2 := by
    rw [hardSingletonOrRefClauses, sum_map_length_flatMap]
    apply sum_length_range_bound n _ 7
    intro i hi
    split_ifs
    · simp
    · rw [List.map_cons, List.sum_cons, List.length_map]
      have hsinz : ((sinzAMO i (prevMatches w i)).map List.length).sum ≤
          2 * (sinzAMO i (prevMatches w i)).length := by
        have hgen : ∀ (φ : CNF MaxSATVar), (∀ c ∈ φ, c.length = 2) →
            (φ.map List.length).sum ≤ 2 * φ.length := by
          intro φ
          induction φ with
          | nil => intro _; simp
          | cons c rest ih =>
            intro hc
            rw [List.map_cons, List.sum_cons, List.length_cons, hc c List.mem_cons_self]
            have := ih fun c' hc' => hc c' (List.mem_cons_of_mem c hc')
            omega
        exact hgen _ fun c hc => clause_length_sinzAMO hc
      have hlen1 := length_sinzAMO_le i (prevMatches w i)
      have hlen2 := length_prevMatches_le w i
      omega
  have h3 : ((hardRefAdjacentClauses w).map List.length).sum ≤ 3 * n ^ 2 := by
    rw [hardRefAdjacentClauses, sum_map_length_flatMap]
    apply sum_length_range_bound n _ 3
    intro i hi
    split_ifs
    · have hgen : ∀ (js : List ℕ) (g : ℕ → Clause MaxSATVar),
          (∀ j ∈ js, (g j).length ≤ 3) → ((js.map g).map List.length).sum ≤ 3 * js.length := by
        intro js g hg
        induction js with
        | nil => simp
        | cons a rest ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
          have := hg a List.mem_cons_self
          have := ih fun b hb => hg b (List.mem_cons_of_mem a hb)
          omega
      have hle := hgen (prevMatches w i)
        (fun j => if hj : 0 < j ∧ j < w.length then
            if w[j - 1]'(by omega) = w[i - 1]'(by omega) then
              [(.ref i j, false), (.phraseStart i, true), (.ref (i - 1) (j - 1), true)]
            else
              [(.ref i j, false), (.phraseStart i, true)]
          else
            [(.ref i j, false), (.phraseStart i, true)])
        fun j _ => by split_ifs <;> simp
      have hlen := length_prevMatches_le w i
      omega
    · simp
  have h4 : ((hardCopyPhraseEndClauses w).map List.length).sum ≤ 3 * n ^ 2 := by
    rw [hardCopyPhraseEndClauses, sum_map_length_flatMap]
    apply sum_length_range_bound n _ 3
    intro i hi
    have hgen : ∀ (js : List ℕ) (g : ℕ → Clause MaxSATVar),
        (∀ j ∈ js, (g j).length ≤ 3) → ((js.map g).map List.length).sum ≤ 3 * js.length := by
      intro js g hg
      induction js with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
        have := hg a List.mem_cons_self
        have := ih fun b hb => hg b (List.mem_cons_of_mem a hb)
        omega
    have hle := hgen (prevMatches w i)
      (fun j => if i + 1 < w.length then
          [(.ref i j, false), (.phraseStart (i + 1), false), (.phraseStart (j + 1), true)]
        else
          [(.ref i j, false), (.phraseStart (j + 1), true)])
      fun j _ => by split_ifs <;> simp
    have hlen := length_prevMatches_le w i
    omega
  have h5 : ((maxSATSoftClauses w).map List.length).sum = n := by
    unfold maxSATSoftClauses
    have hgen : ∀ l : List ℕ, ((l.map fun i => ([(.phraseStart i, false)] : Clause MaxSATVar)).map
        List.length).sum = l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, ih]
        simp only [List.length_cons, List.length_nil]
        omega
    simpa [n] using hgen (List.range n)
  simp only [maxSATHardClauses, List.map_append, List.sum_append]
  omega

/-- The variable list length (and hence number of distinct variables) is `O(n²)`. -/
theorem length_vars_maxSAT_le (w : List α) :
    (maxSATHardClauses w ++ maxSATSoftClauses w).vars.length ≤
      13 * w.length ^ 2 + 3 * w.length := by
  rw [CNF.length_vars]
  exact cnfSize_maxSAT_le w

end Formulation

end Papers.arxiv_2302_02586
