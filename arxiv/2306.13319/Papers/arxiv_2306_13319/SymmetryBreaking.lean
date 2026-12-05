module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Li, Curtis Bright, Vijay Ganesh, "A
   SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem",
   arXiv:2306.13319 (v1), https://arxiv.org/abs/2306.13319, DOI:
   https://doi.org/10.24963/ijcai.2024/210. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13319.Encoding

import Mathlib.Data.Finset.Card

/-!
# Static Symmetry-Breaking Clauses and Full KS SAT Formula

Formalizes Section 4.5 (`arxiv-new.tex:431-443`) of `arXiv:2306.13319v1`, encoding Knuth's
lexicographic CNF construction and the Codish–Miller–Prosser–Stuckey (2018) static row
symmetry-breaking constraints on `BooleanFunction.Literal (totalKSVars n)`, together with the
full and relaxed order-`n` Kochen–Specker SAT formulas `ksSATFormula` and `ksSATFormulaRelaxed`.

## Main declarations

- `knuthLexClauses`, `knuthLexClauses_def`, `knuthLexClauses_length`,
  `satisfiesCNF_knuthLexClauses_sound`, `satisfiesCNF_knuthLexClauses_of_lex`, `updateAux`,
  `satisfiesCNF_knuthLexClauses_iff`
- `codishStaticClausesForPair`, `codishStaticClauses`, `codishStaticClauses_def`,
  `codishStaticClauses_length`, `satisfiesCNF_codishStaticClauses_sound`, `overrideLexAux`,
  `satisfiesCNF_codishStaticClauses_iff_exists_aux`,
  `satisfiesCNF_codishStaticClauses_assignmentOfGraph_iff`
- `ksSATFormula`, `ksSATFormula_def`, `ksSATFormula_length`, `ksSATFormulaRelaxed`,
  `ksSATFormulaRelaxed_def`, `satisfiesCNF_ksSATFormulaRelaxed_of_ksSATFormula`,
  `ksSATFormula_sound`, `ksSATFormula_complete`, `ksSATFormula_complete_iso`,
  `isCNFSatisfiable_ksSATFormula_iff`, `ksSATFormulaRelaxed_sound`,
  `ksSATFormulaRelaxed_complete`, `ksSATFormulaRelaxed_complete_iso`,
  `not_exists_isKSCandidateBase_of_not_isCNFSatisfiable_ksSATFormulaRelaxed`

## Source correspondence

- `arxiv-new.tex:431-443`: `knuthLexClauses`, `knuthLexClauses_length`,
  `satisfiesCNF_knuthLexClauses_iff`, `codishStaticClauses`, `codishStaticClauses_length`,
  `satisfiesCNF_codishStaticClauses_sound`, `ksSATFormula`, `ksSATFormulaRelaxed`,
  `ksSATFormula_sound`, `ksSATFormula_complete`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13319

open SimpleGraph BooleanFunction PropositionalLogic

private lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ a ∈ L, (f a).length = c) :
    (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    rw [hc a List.mem_cons_self, ih (fun x hx ↦ hc x (List.mem_cons_of_mem a hx))]
    omega

/-! ### 1. Knuth Lexicographic CNF Clauses -/

section KnuthLex

/-- Knuth's `3 * m - 2` CNF clauses encoding `x ≤_lex y` for literal vectors
`x y : Fin m → Literal N` (`1 ≤ m`) using auxiliary variables `a : Fin (m - 1) → Fin N`,
omitting `¬a_0` at `k = 0`. -/
def knuthLexClauses {N : ℕ} (m : ℕ) (x y : Fin m → Literal N)
    (a : Fin (m - 1) → Fin N) : List (Finset (Literal N)) :=
  if hm : 1 ≤ m then
    ((List.finRange (m - 1)).flatMap fun k ↦
      let xk : Literal N := x ⟨k.1, by omega⟩
      let yk : Literal N := y ⟨k.1, by omega⟩
      let ak : Literal N := Literal.mk (a k) true
      if hk0 : k.1 = 0 then
        [{xk.negate, yk}, {xk.negate, ak}, {yk, ak}]
      else
        let prev : Literal N := Literal.mk (a ⟨k.1 - 1, by omega⟩) false
        [{xk.negate, yk, prev}, {xk.negate, ak, prev}, {yk, ak, prev}]) ++
    [if hm2 : 2 ≤ m then
       let xm : Literal N := x ⟨m - 1, by omega⟩
       let ym : Literal N := y ⟨m - 1, by omega⟩
       let prev : Literal N := Literal.mk (a ⟨m - 2, by omega⟩) false
       {xm.negate, ym, prev}
     else
       {(x ⟨0, by omega⟩).negate, y ⟨0, by omega⟩}]
  else []

/-- Definitional expansion of `knuthLexClauses`. -/
theorem knuthLexClauses_def {N : ℕ} (m : ℕ) (x y : Fin m → Literal N)
    (a : Fin (m - 1) → Fin N) :
    knuthLexClauses m x y a =
      if hm : 1 ≤ m then
        ((List.finRange (m - 1)).flatMap fun k ↦
          let xk : Literal N := x ⟨k.1, by omega⟩
          let yk : Literal N := y ⟨k.1, by omega⟩
          let ak : Literal N := Literal.mk (a k) true
          if _hk0 : k.1 = 0 then
            [{xk.negate, yk}, {xk.negate, ak}, {yk, ak}]
          else
            let prev : Literal N := Literal.mk (a ⟨k.1 - 1, by omega⟩) false
            [{xk.negate, yk, prev}, {xk.negate, ak, prev}, {yk, ak, prev}]) ++
        [if hm2 : 2 ≤ m then
           let xm : Literal N := x ⟨m - 1, by omega⟩
           let ym : Literal N := y ⟨m - 1, by omega⟩
           let prev : Literal N := Literal.mk (a ⟨m - 2, by omega⟩) false
           {xm.negate, ym, prev}
         else
           {(x ⟨0, by omega⟩).negate, y ⟨0, by omega⟩}]
      else [] := by
  rfl

/-- For `1 ≤ m`, `knuthLexClauses m x y a` contains exactly `3 * m - 2` clauses. -/
theorem knuthLexClauses_length {N m : ℕ} (hm : 1 ≤ m) (x y : Fin m → Literal N)
    (a : Fin (m - 1) → Fin N) :
    (knuthLexClauses m x y a).length = 3 * m - 2 := by
  rw [knuthLexClauses_def, dite_eq_left hm, List.length_append, List.length_singleton]
  rw [length_flatMap_const _ _ 3 fun k _ ↦ by dsimp only; split_ifs <;> rfl]
  rw [List.length_finRange]
  omega

private lemma list_ofFn_eq_or_lex_iff :
    ∀ {m : ℕ} (vx vy : Fin m → Bool),
      (List.ofFn vx = List.ofFn vy ∨
        List.Lex (fun u v : Bool ↦ u = false ∧ v = true) (List.ofFn vx) (List.ofFn vy)) ↔
        ∀ k : Fin m, (∀ j : Fin m, j < k → vx j = vy j) → ¬ (vx k = true ∧ vy k = false)
  | 0, vx, vy => by simp
  | m + 1, vx, vy => by
    rw [List.ofFn_succ, List.ofFn_succ]
    have ih := list_ofFn_eq_or_lex_iff (vx ∘ Fin.succ) (vy ∘ Fin.succ)
    cases hx0 : vx 0 <;> cases hy0 : vy 0
    · simp only [List.cons.injEq, true_and]
      have hlex : List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
          (false :: List.ofFn fun i ↦ vx i.succ) (false :: List.ofFn fun i ↦ vy i.succ) ↔
          List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
            (List.ofFn fun i ↦ vx i.succ) (List.ofFn fun i ↦ vy i.succ) := by
        constructor
        · intro h; cases h with
          | rel hr => exact absurd hr.2 (by decide)
          | cons hl => exact hl
        · exact List.Lex.cons
      rw [hlex]
      change (List.ofFn (vx ∘ Fin.succ) = List.ofFn (vy ∘ Fin.succ) ∨
        List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
          (List.ofFn (vx ∘ Fin.succ)) (List.ofFn (vy ∘ Fin.succ))) ↔ _
      rw [ih]
      constructor
      · intro h k hk
        induction k using Fin.cases with
        | zero => simp [hx0, hy0]
        | succ k' => exact h k' (fun j hj ↦ hk j.succ (Fin.succ_lt_succ_iff.mpr hj))
      · intro h k' hk'
        refine h k'.succ (fun j hj ↦ ?_)
        induction j using Fin.cases with
        | zero => rw [hx0, hy0]
        | succ j' => exact hk' j' (Fin.succ_lt_succ_iff.mp hj)
    · constructor
      · intro _ k hk
        induction k using Fin.cases with
        | zero => simp [hx0, hy0]
        | succ k' =>
          have h0 := hk 0 (Fin.succ_pos k')
          rw [hx0, hy0] at h0
          exact absurd h0 (by decide)
      · intro _
        exact Or.inr (List.Lex.rel ⟨rfl, rfl⟩)
    · constructor
      · rintro (heq | hlex)
        · simp at heq
        · cases hlex with
          | rel hr => exact absurd hr.1 (by decide)
      · intro h
        exact absurd ⟨hx0, hy0⟩ (h 0 (fun j hj ↦ absurd hj (Fin.not_lt_zero j)))
    · simp only [List.cons.injEq, true_and]
      have hlex : List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
          (true :: List.ofFn fun i ↦ vx i.succ) (true :: List.ofFn fun i ↦ vy i.succ) ↔
          List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
            (List.ofFn fun i ↦ vx i.succ) (List.ofFn fun i ↦ vy i.succ) := by
        constructor
        · intro h; cases h with
          | rel hr => exact absurd hr.1 (by decide)
          | cons hl => exact hl
        · exact List.Lex.cons
      rw [hlex]
      change (List.ofFn (vx ∘ Fin.succ) = List.ofFn (vy ∘ Fin.succ) ∨
        List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
          (List.ofFn (vx ∘ Fin.succ)) (List.ofFn (vy ∘ Fin.succ))) ↔ _
      rw [ih]
      constructor
      · intro h k hk
        induction k using Fin.cases with
        | zero => simp [hx0, hy0]
        | succ k' => exact h k' (fun j hj ↦ hk j.succ (Fin.succ_lt_succ_iff.mpr hj))
      · intro h k' hk'
        refine h k'.succ (fun j hj ↦ ?_)
        induction j using Fin.cases with
        | zero => rw [hx0, hy0]
        | succ j' => exact hk' j' (Fin.succ_lt_succ_iff.mp hj)

private lemma knuthLex_aux_true_of_prefix_eq {N m : ℕ} (hm : 1 ≤ m)
    (x y : Fin m → Literal N) (a : Fin (m - 1) → Fin N) (τ : Fin N → Bool)
    (h : SatisfiesCNF (knuthLexClauses m x y a) τ) :
    ∀ r : ℕ, (hr : r < m - 1) →
      (∀ j : Fin m, j.1 ≤ r → (x j).eval τ = (y j).eval τ) →
      τ (a ⟨r, hr⟩) = true := by
  have hmem := h
  rw [knuthLexClauses_def, dite_eq_left hm, satisfiesCNF_append, satisfiesCNF_flatMap] at hmem
  intro r hr heq
  induction r with
  | zero =>
    have hk := hmem.1 ⟨0, hr⟩ (List.mem_finRange ⟨0, hr⟩)
    simp only [↓reduceDIte, satisfiesCNF_cons, satisfiesCNF_nil, and_true, evalClause_eq_true_iff,
      Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Literal.eval_negate, Literal.eval_mk_true] at hk
    have h0 := heq ⟨0, by omega⟩ (Nat.zero_le 0)
    cases hx : (x ⟨0, by omega⟩).eval τ <;> cases hy : (y ⟨0, by omega⟩).eval τ
    · simpa [hy] using hk.2.2
    · rw [hx, hy] at h0; exact absurd h0 (by decide)
    · rw [hx, hy] at h0; exact absurd h0 (by decide)
    · simpa [hx] using hk.2.1
  | succ r' ih =>
    have ihr : τ (a ⟨r', by omega⟩) = true :=
      ih (by omega) (fun j hj ↦ heq j (Nat.le_trans hj (Nat.le_succ r')))
    have hk := hmem.1 ⟨r' + 1, hr⟩ (List.mem_finRange ⟨r' + 1, hr⟩)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, satisfiesCNF_cons,
      satisfiesCNF_nil, and_true, evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, Literal.eval_negate, Literal.eval_mk_true,
      Literal.eval_mk_false] at hk
    have hstep := heq ⟨r' + 1, by omega⟩ (Nat.le_refl _)
    cases hx : (x ⟨r' + 1, by omega⟩).eval τ <;> cases hy : (y ⟨r' + 1, by omega⟩).eval τ
    · simpa [hy, ihr] using hk.2.2
    · rw [hx, hy] at hstep; exact absurd hstep (by decide)
    · rw [hx, hy] at hstep; exact absurd hstep (by decide)
    · simpa [hx, ihr] using hk.2.1

/-- Soundness of Knuth's lexicographic CNF clauses: every satisfying assignment `τ` enforces
`List.ofFn (fun k ↦ (x k).eval τ) ≤_lex List.ofFn (fun k ↦ (y k).eval τ)`. -/
theorem satisfiesCNF_knuthLexClauses_sound {N m : ℕ} (hm : 1 ≤ m)
    (x y : Fin m → Literal N) (a : Fin (m - 1) → Fin N) {τ : Fin N → Bool}
    (h : SatisfiesCNF (knuthLexClauses m x y a) τ) :
    List.ofFn (fun k ↦ (x k).eval τ) = List.ofFn (fun k ↦ (y k).eval τ) ∨
      List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
        (List.ofFn (fun k ↦ (x k).eval τ)) (List.ofFn (fun k ↦ (y k).eval τ)) := by
  rw [list_ofFn_eq_or_lex_iff]
  intro k hpre
  rintro ⟨hxk, hyk⟩
  have hmem := h
  rw [knuthLexClauses_def, dite_eq_left hm, satisfiesCNF_append, satisfiesCNF_flatMap] at hmem
  by_cases hk_last : k.1 < m - 1
  · have hstep := hmem.1 ⟨k.1, hk_last⟩ (List.mem_finRange ⟨k.1, hk_last⟩)
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte, satisfiesCNF_cons, satisfiesCNF_nil, and_true,
        evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Literal.eval_negate] at hstep
      have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hkx : (x ⟨0, by omega⟩).eval τ = true := hk_eq ▸ hxk
      have hky : (y ⟨0, by omega⟩).eval τ = false := hk_eq ▸ hyk
      simp [hkx, hky] at hstep
    · simp only [hk0, ↓reduceDIte, satisfiesCNF_cons, satisfiesCNF_nil, and_true,
        evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Literal.eval_negate, Literal.eval_mk_false] at hstep
      have haux : τ (a ⟨k.1 - 1, by omega⟩) = true :=
        knuthLex_aux_true_of_prefix_eq hm x y a τ h (k.1 - 1) (by omega)
          (fun j hj ↦ hpre j (Nat.lt_of_le_of_lt hj (by omega)))
      have hkx : (x ⟨k.1, by omega⟩).eval τ = true := hxk
      have hky : (y ⟨k.1, by omega⟩).eval τ = false := hyk
      simp [hkx, hky, haux] at hstep
  · have hkeq : k.1 = m - 1 := by omega
    have hlast := hmem.2
    simp only [satisfiesCNF_cons, satisfiesCNF_nil, and_true] at hlast
    by_cases hm2 : 2 ≤ m
    · simp only [hm2, ↓reduceDIte, evalClause_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Literal.eval_negate,
        Literal.eval_mk_false] at hlast
      have haux : τ (a ⟨m - 2, by omega⟩) = true :=
        knuthLex_aux_true_of_prefix_eq hm x y a τ h (m - 2) (by omega)
          (fun j hj ↦ hpre j (by change j.1 < k.1; omega))
      have hk_eq : k = ⟨m - 1, by omega⟩ := Fin.ext hkeq
      have hkx : (x ⟨m - 1, by omega⟩).eval τ = true := hk_eq ▸ hxk
      have hky : (y ⟨m - 1, by omega⟩).eval τ = false := hk_eq ▸ hyk
      simp [hkx, hky, haux] at hlast
    · simp only [hm2, ↓reduceDIte, evalClause_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Literal.eval_negate] at hlast
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hkx : (x ⟨0, by omega⟩).eval τ = true := hk0 ▸ hxk
      have hky : (y ⟨0, by omega⟩).eval τ = false := hk0 ▸ hyk
      simp [hkx, hky] at hlast

/-- Direct completeness criterion for `knuthLexClauses`: if `x ≤_lex y` under `τ` and each
auxiliary variable `a r` records whether `x` and `y` agree up to index `r`, then `τ` satisfies
`knuthLexClauses m x y a`. -/
theorem satisfiesCNF_knuthLexClauses_of_lex {N m : ℕ} (hm : 1 ≤ m)
    (x y : Fin m → Literal N) (a : Fin (m - 1) → Fin N) (τ : Fin N → Bool)
    (hlex : List.ofFn (fun k ↦ (x k).eval τ) = List.ofFn (fun k ↦ (y k).eval τ) ∨
      List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
        (List.ofFn (fun k ↦ (x k).eval τ)) (List.ofFn (fun k ↦ (y k).eval τ)))
    (ha : ∀ r : Fin (m - 1),
      τ (a r) = decide (∀ j : Fin m, j.1 ≤ r.1 → (x j).eval τ = (y j).eval τ)) :
    SatisfiesCNF (knuthLexClauses m x y a) τ := by
  have hpre := (list_ofFn_eq_or_lex_iff (fun k ↦ (x k).eval τ) (fun k ↦ (y k).eval τ)).mp hlex
  rw [knuthLexClauses_def, dite_eq_left hm, satisfiesCNF_append, satisfiesCNF_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceDIte, satisfiesCNF_cons, satisfiesCNF_nil, and_true,
        evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Literal.eval_negate, Literal.eval_mk_true]
      have hstep := hpre ⟨0, by omega⟩ (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1))
      have ha0 := ha k
      rw [hk0] at ha0
      cases hx : (x ⟨0, by omega⟩).eval τ <;> cases hy : (y ⟨0, by omega⟩).eval τ
      · have htrue : τ (a k) = true := by
          rw [ha0, decide_eq_true_iff]
          intro j hj
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hj)
          rw [hj0, hx, hy]
        simp [htrue]
      · simp
      · exact absurd ⟨hx, hy⟩ hstep
      · have htrue : τ (a k) = true := by
          rw [ha0, decide_eq_true_iff]
          intro j hj
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hj)
          rw [hj0, hx, hy]
        simp [htrue]
    · simp only [hk0, ↓reduceDIte, satisfiesCNF_cons, satisfiesCNF_nil, and_true,
        evalClause_eq_true_iff, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
        exists_eq_left, Literal.eval_negate, Literal.eval_mk_true, Literal.eval_mk_false]
      by_cases hagree : ∀ j : Fin m, j.1 ≤ k.1 - 1 → (x j).eval τ = (y j).eval τ
      · have hstep :=
          hpre ⟨k.1, by omega⟩ (fun j hj ↦ hagree j (by change j.1 < k.1 at hj; omega))
        have hak := ha k
        cases hx : (x ⟨k.1, by omega⟩).eval τ <;> cases hy : (y ⟨k.1, by omega⟩).eval τ
        · have htrue : τ (a k) = true := by
            rw [hak, decide_eq_true_iff]
            intro j hj
            rcases Nat.lt_or_eq_of_le hj with hjlt | hjeq
            · exact hagree j (by omega)
            · have hjk : j = ⟨k.1, by omega⟩ := Fin.ext hjeq
              rw [hjk, hx, hy]
          simp [htrue]
        · simp
        · exact absurd ⟨hx, hy⟩ hstep
        · have htrue : τ (a k) = true := by
            rw [hak, decide_eq_true_iff]
            intro j hj
            rcases Nat.lt_or_eq_of_le hj with hjlt | hjeq
            · exact hagree j (by omega)
            · have hjk : j = ⟨k.1, by omega⟩ := Fin.ext hjeq
              rw [hjk, hx, hy]
          simp [htrue]
      · have hprev : τ (a ⟨k.1 - 1, by omega⟩) = false := by
          rw [ha ⟨k.1 - 1, by omega⟩, decide_eq_false_iff_not]
          exact hagree
        simp [hprev]
  · simp only [satisfiesCNF_cons, satisfiesCNF_nil, and_true]
    by_cases hm2 : 2 ≤ m
    · simp only [hm2, ↓reduceDIte, evalClause_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Literal.eval_negate,
        Literal.eval_mk_false]
      by_cases hagree : ∀ j : Fin m, j.1 ≤ m - 2 → (x j).eval τ = (y j).eval τ
      · have hstep :=
          hpre ⟨m - 1, by omega⟩ (fun j hj ↦ hagree j (by change j.1 < m - 1 at hj; omega))
        cases hx : (x ⟨m - 1, by omega⟩).eval τ <;> cases hy : (y ⟨m - 1, by omega⟩).eval τ
        · simp
        · simp
        · exact absurd ⟨hx, hy⟩ hstep
        · simp
      · have hprev : τ (a ⟨m - 2, by omega⟩) = false := by
          rw [ha ⟨m - 2, by omega⟩, decide_eq_false_iff_not]
          exact hagree
        simp [hprev]
    · simp only [hm2, ↓reduceDIte, evalClause_eq_true_iff, Finset.mem_insert,
        Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, Literal.eval_negate]
      have hstep := hpre ⟨0, by omega⟩ (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1))
      cases hx : (x ⟨0, by omega⟩).eval τ <;> cases hy : (y ⟨0, by omega⟩).eval τ
      · simp
      · simp
      · exact absurd ⟨hx, hy⟩ hstep
      · simp

/-- Updates an assignment `τ : Fin N → Bool` on the auxiliary variable image `a : Fin (m - 1) →
Fin N` using `auxVals : Fin (m - 1) → Bool`. -/
noncomputable def updateAux {N m : ℕ} (τ : Fin N → Bool) (a : Fin (m - 1) → Fin N)
    (auxVals : Fin (m - 1) → Bool) : Fin N → Bool := by
  classical
  exact fun idx ↦ if h : ∃ r, a r = idx then auxVals h.choose else τ idx

/-- Equisatisfiability of `knuthLexClauses m x y a` (`1 ≤ m`) when `a` is injective and disjoint
from the variables of `x` and `y`. -/
theorem satisfiesCNF_knuthLexClauses_iff {N m : ℕ} (hm : 1 ≤ m)
    (x y : Fin m → Literal N) (a : Fin (m - 1) → Fin N)
    (ha_inj : Function.Injective a)
    (ha_x : ∀ r k, a r ≠ (x k).var) (ha_y : ∀ r k, a r ≠ (y k).var)
    (τ : Fin N → Bool) :
    (∃ auxVals : Fin (m - 1) → Bool,
      SatisfiesCNF (knuthLexClauses m x y a) (updateAux τ a auxVals)) ↔
      (List.ofFn (fun k ↦ (x k).eval τ) = List.ofFn (fun k ↦ (y k).eval τ) ∨
        List.Lex (fun u v : Bool ↦ u = false ∧ v = true)
          (List.ofFn (fun k ↦ (x k).eval τ)) (List.ofFn (fun k ↦ (y k).eval τ))) := by
  classical
  have hx_eq : ∀ auxVals (k : Fin m), (x k).eval (updateAux τ a auxVals) = (x k).eval τ := by
    intro auxVals k
    simp only [Literal.eval_def, updateAux]
    have hnot : ¬ ∃ r, a r = (x k).var := fun ⟨r, hr⟩ ↦ ha_x r k hr
    simp [hnot]
  have hy_eq : ∀ auxVals (k : Fin m), (y k).eval (updateAux τ a auxVals) = (y k).eval τ := by
    intro auxVals k
    simp only [Literal.eval_def, updateAux]
    have hnot : ¬ ∃ r, a r = (y k).var := fun ⟨r, hr⟩ ↦ ha_y r k hr
    simp [hnot]
  constructor
  · rintro ⟨auxVals, hsat⟩
    have hlex := satisfiesCNF_knuthLexClauses_sound hm x y a hsat
    simpa only [hx_eq auxVals, hy_eq auxVals] using hlex
  · intro hlex
    let auxVals : Fin (m - 1) → Bool := fun r ↦
      decide (∀ j : Fin m, j.1 ≤ r.1 → (x j).eval τ = (y j).eval τ)
    refine ⟨auxVals, satisfiesCNF_knuthLexClauses_of_lex hm x y a (updateAux τ a auxVals) ?_ ?_⟩
    · simpa only [hx_eq auxVals, hy_eq auxVals] using hlex
    · intro r
      have hex : ∃ s, a s = a r := ⟨r, rfl⟩
      have hchoose : hex.choose = r := ha_inj hex.choose_spec
      simp only [updateAux, hex, ↓reduceDIte, hchoose, hx_eq auxVals, hy_eq auxVals, auxVals]

end KnuthLex

/-! ### 2. Codish Static Symmetry Breaking and Full KS Formula -/

section CodishAndFullFormula

private def rowCols (n : ℕ) (i j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun k ↦ decide (k ≠ i ∧ k ≠ j)

private lemma rowCols_comm {n : ℕ} (i j : Fin n) :
    rowCols n j i = rowCols n i j := by
  refine List.filter_congr fun k _ ↦ ?_
  simp [and_comm]

private lemma rowCols_length {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (rowCols n i j).length = n - 2 := by
  have hnd : (rowCols n i j).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : (rowCols n i j).toFinset = Finset.univ \ ({i, j} : Finset (Fin n)) := by
    ext k
    simp [rowCols]
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hij]

private def rowColAt {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : Fin (n - 2)) : Fin n :=
  (rowCols n i j)[r.1]'(by rw [rowCols_length hij]; exact r.2)

private lemma rowColAt_ne_left {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : Fin (n - 2)) :
    i ≠ rowColAt i j hij r := by
  have hmem : rowColAt i j hij r ∈ rowCols n i j := List.getElem_mem _
  simp only [rowCols, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem.1.symm

private lemma rowColAt_ne_right {n : ℕ} (i j : Fin n) (hij : i ≠ j) (r : Fin (n - 2)) :
    j ≠ rowColAt i j hij r := by
  have hmem : rowColAt i j hij r ∈ rowCols n i j := List.getElem_mem _
  simp only [rowCols, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem.2.symm

private lemma list_ofFn_eval_rowColAt_left {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (τ : Fin (totalKSVars n) → Bool) :
    List.ofFn (fun r : Fin (n - 2) ↦ (edgeLit (rowColAt_ne_left i j hij r) true).eval τ) =
      (graphOfAssignment τ).rowWithout i j := by
  classical
  rw [rowWithout_def (graphOfAssignment τ) i j]
  change _ = (rowCols n i j).map fun k ↦ decide ((graphOfAssignment τ).Adj i k)
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_ofFn, List.length_map, rowCols_length hij]
  · simp only [List.getElem_ofFn, edgeLit_eval, beq_true, List.getElem_map]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (graphOfAssignment_adj τ (rowColAt_ne_left i j hij ⟨k, by
      rw [List.length_ofFn] at hk₁; exact hk₁⟩)).symm

private lemma list_ofFn_eval_rowColAt_right {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (τ : Fin (totalKSVars n) → Bool) :
    List.ofFn (fun r : Fin (n - 2) ↦ (edgeLit (rowColAt_ne_right i j hij r) true).eval τ) =
      (graphOfAssignment τ).rowWithout j i := by
  classical
  rw [rowWithout_def (graphOfAssignment τ) j i]
  change _ = (rowCols n j i).map fun k ↦ decide ((graphOfAssignment τ).Adj j k)
  rw [rowCols_comm]
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · rw [List.length_ofFn, List.length_map, rowCols_length hij]
  · simp only [List.getElem_ofFn, edgeLit_eval, beq_true, List.getElem_map]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (graphOfAssignment_adj τ (rowColAt_ne_right i j hij ⟨k, by
      rw [List.length_ofFn] at hk₁; exact hk₁⟩)).symm

/-- Knuth's `3 * (n - 2) - 2` static symmetry-breaking clauses for a single pair `i < j`. -/
noncomputable def codishStaticClausesForPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    List (Finset (Literal (totalKSVars n))) :=
  knuthLexClauses (n - 2)
    (fun r ↦ edgeLit (rowColAt_ne_left i j hij r) true)
    (fun r ↦ edgeLit (rowColAt_ne_right i j hij r) true)
    (fun r ↦ lexAuxVar hij (r.cast (Nat.sub_sub n 2 1)))

/-- The `n.choose 2 * (3 * (n - 2) - 2)` Codish–Miller–Prosser–Stuckey static symmetry-breaking
clauses encoding `G.rowWithout i j ≤_lex G.rowWithout j i` for all `i < j`. -/
noncomputable def codishStaticClauses (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  (upperTriangularPairs n).attach.flatMap fun p ↦
    codishStaticClausesForPair p.1.1 p.1.2 (mem_upperTriangularPairs_iff.mp p.2).ne

/-- Definitional expansion of `codishStaticClauses`. -/
theorem codishStaticClauses_def (n : ℕ) :
    codishStaticClauses n =
      (upperTriangularPairs n).attach.flatMap fun p ↦
        codishStaticClausesForPair p.1.1 p.1.2 (mem_upperTriangularPairs_iff.mp p.2).ne := by
  rfl

/-- For `3 ≤ n`, `codishStaticClauses n` has exact length `n.choose 2 * (3 * (n - 2) - 2)`. -/
theorem codishStaticClauses_length {n : ℕ} (hn : 3 ≤ n) :
    (codishStaticClauses n).length = n.choose 2 * (3 * (n - 2) - 2) := by
  rw [codishStaticClauses_def]
  rw [length_flatMap_const _ _ (3 * (n - 2) - 2) fun p _ ↦ by
    dsimp only [codishStaticClausesForPair]
    exact knuthLexClauses_length (by omega : 1 ≤ n - 2) _ _ _]
  rw [List.length_attach, upperTriangularPairs_length]

/-- Soundness of Codish static symmetry breaking: for `3 ≤ n`, every satisfying assignment
produces a graph satisfying `SimpleGraph.IsCodishSymBroken`. -/
theorem satisfiesCNF_codishStaticClauses_sound {n : ℕ} (hn : 3 ≤ n)
    {τ : Fin (totalKSVars n) → Bool} (h : SatisfiesCNF (codishStaticClauses n) τ) :
    (graphOfAssignment τ).IsCodishSymBroken := by
  rw [codishStaticClauses_def, satisfiesCNF_flatMap] at h
  rw [SimpleGraph.isCodishSymBroken_iff]
  intro i j hij_lt
  have hmem : (i, j) ∈ upperTriangularPairs n := mem_upperTriangularPairs_iff.mpr hij_lt
  have hpair := satisfiesCNF_knuthLexClauses_sound (by omega : 1 ≤ n - 2) _ _ _
    (h ⟨(i, j), hmem⟩ (List.mem_attach _ _))
  rwa [list_ofFn_eval_rowColAt_left, list_ofFn_eval_rowColAt_right] at hpair

/-- Override only the `LexAuxPair` variables of `τ : Fin (totalKSVars n) → Bool` with `aux`. -/
noncomputable def overrideLexAux {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    (aux : LexAuxPair n → Bool) : Fin (totalKSVars n) → Bool :=
  fun idx ↦ match (ksVarEquiv n).symm idx with
    | .inr a => aux a
    | _ => τ idx

private lemma overrideLexAux_edgeVar {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    (aux : LexAuxPair n → Bool) {i j : Fin n} (hij : i ≠ j) :
    overrideLexAux τ aux (edgeVar hij) = τ (edgeVar hij) := by
  rw [overrideLexAux, ksVarEquiv_symm_edgeVar]

private lemma overrideLexAux_lexAuxVar {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    (aux : LexAuxPair n → Bool) {i j : Fin n} (hij : i ≠ j) (r : Fin (n - 3)) :
    overrideLexAux τ aux (lexAuxVar hij r) = aux (mkEdgePair hij, r) := by
  rw [overrideLexAux, ksVarEquiv_symm_lexAuxVar]

private lemma graphOfAssignment_overrideLexAux {n : ℕ} (τ : Fin (totalKSVars n) → Bool)
    (aux : LexAuxPair n → Bool) :
    graphOfAssignment (overrideLexAux τ aux) = graphOfAssignment τ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [graphOfAssignment_adj _ huv, overrideLexAux_edgeVar]

private noncomputable def codishAuxWitness {n : ℕ} (G : SimpleGraph (Fin n)) :
    LexAuxPair n → Bool := by
  classical
  exact fun ⟨p, r⟩ ↦
    let hp := Finset.mem_powersetCard.mp p.2
    let e := p.1.orderEmbOfFin hp.2
    have he : e 0 ≠ e 1 := e.injective.ne (by decide)
    decide (∀ k : Fin (n - 2), k.1 ≤ r.1 →
      (G.Adj (e 0) (rowColAt (e 0) (e 1) he k) ↔
        G.Adj (e 1) (rowColAt (e 0) (e 1) he k)))

private lemma orderEmbOfFin_pair_of_lt {n : ℕ} {s : Finset (Fin n)} {i j : Fin n}
    (hs : s = {i, j}) (hij_lt : i < j) (hcard : s.card = 2) :
    s.orderEmbOfFin hcard 0 = i ∧ s.orderEmbOfFin hcard 1 = j := by
  let f : Fin 2 → Fin n := ![i, j]
  have hmem : ∀ a : Fin 2, f a ∈ s := fun a ↦ by
    rw [hs]
    fin_cases a <;> simp [f]
  have hmono : StrictMono f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have heq := (Finset.orderEmbOfFin_unique hcard hmem hmono).symm
  exact ⟨congrFun heq 0, congrFun heq 1⟩

private lemma satisfiesCNF_codishStaticClauses_of_auxWitness {n : ℕ} (hn : 3 ≤ n)
    (τ : Fin (totalKSVars n) → Bool)
    (hsym : (graphOfAssignment τ).IsCodishSymBroken) :
    SatisfiesCNF (codishStaticClauses n)
      (overrideLexAux τ (codishAuxWitness (graphOfAssignment τ))) := by
  classical
  let G := graphOfAssignment τ
  let τ' := overrideLexAux τ (codishAuxWitness G)
  have hG' : graphOfAssignment τ' = G := graphOfAssignment_overrideLexAux τ _
  rw [codishStaticClauses_def, satisfiesCNF_flatMap]
  intro ⟨⟨i, j⟩, hij_mem⟩ _
  have hij_lt : i < j := mem_upperTriangularPairs_iff.mp hij_mem
  have hij : i ≠ j := hij_lt.ne
  refine satisfiesCNF_knuthLexClauses_of_lex (by omega : 1 ≤ n - 2) _ _ _ τ' ?_ ?_
  · rw [list_ofFn_eval_rowColAt_left, list_ofFn_eval_rowColAt_right, hG']
    exact (SimpleGraph.isCodishSymBroken_iff.mp hsym) i j hij_lt
  · intro r
    dsimp only [τ']
    rw [overrideLexAux_lexAuxVar, codishAuxWitness]
    set hp := Finset.mem_powersetCard.mp (mkEdgePair hij).2
    set e := (mkEdgePair hij).1.orderEmbOfFin hp.2
    have h01 := orderEmbOfFin_pair_of_lt (mkEdgePair_coe hij) hij_lt hp.2
    change _ = decide (∀ k : Fin (n - 2), k.1 ≤ r.1 →
      (edgeLit (rowColAt_ne_left i j hij k) true).eval τ' =
        (edgeLit (rowColAt_ne_right i j hij k) true).eval τ')
    rw [decide_eq_decide]
    refine forall₂_congr fun k _ ↦ ?_
    simp only [edgeLit_eval, beq_true, Bool.eq_iff_iff,
      ← graphOfAssignment_adj τ' (rowColAt_ne_left i j hij k),
      ← graphOfAssignment_adj τ' (rowColAt_ne_right i j hij k), hG']
    have he0 : e 0 = i := h01.1
    have he1 : e 1 = j := h01.2
    have hrow : rowColAt (e 0) (e 1) (e.injective.ne (by decide)) k = rowColAt i j hij k := by
      simp [rowColAt, he0, he1]
    rw [hrow, he0, he1]

/-- Equisatisfiability of `codishStaticClauses n` (`3 ≤ n`) over arbitrary base assignments `τ`
extended on `LexAuxPair n`. -/
theorem satisfiesCNF_codishStaticClauses_iff_exists_aux {n : ℕ} (hn : 3 ≤ n)
    (τ : Fin (totalKSVars n) → Bool) :
    (∃ aux : LexAuxPair n → Bool, SatisfiesCNF (codishStaticClauses n) (overrideLexAux τ aux)) ↔
      (graphOfAssignment τ).IsCodishSymBroken := by
  constructor
  · rintro ⟨aux, hsat⟩
    rw [← graphOfAssignment_overrideLexAux τ aux]
    exact satisfiesCNF_codishStaticClauses_sound hn hsat
  · intro hsym
    exact ⟨codishAuxWitness (graphOfAssignment τ),
      satisfiesCNF_codishStaticClauses_of_auxWitness hn τ hsym⟩

/-- Equisatisfiability of `codishStaticClauses n` (`3 ≤ n`) on `assignmentOfGraph G aux`. -/
theorem satisfiesCNF_codishStaticClauses_assignmentOfGraph_iff {n : ℕ} (hn : 3 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (∃ aux : LexAuxPair n → Bool, SatisfiesCNF (codishStaticClauses n) (assignmentOfGraph G aux)) ↔
      G.IsCodishSymBroken := by
  constructor
  · rintro ⟨aux, hsat⟩
    rw [← graphOfAssignment_assignmentOfGraph G aux]
    exact satisfiesCNF_codishStaticClauses_sound hn hsat
  · intro hsym
    refine ⟨codishAuxWitness G, ?_⟩
    have haux := satisfiesCNF_codishStaticClauses_of_auxWitness hn (assignmentOfGraph G)
      (by rwa [graphOfAssignment_assignmentOfGraph])
    rw [graphOfAssignment_assignmentOfGraph] at haux
    have heq : overrideLexAux (assignmentOfGraph G) (codishAuxWitness G) =
        assignmentOfGraph G (codishAuxWitness G) := by
      ext idx
      rw [overrideLexAux]
      rcases h : (ksVarEquiv n).symm idx with x | a
      · exact (assignmentOfGraph_apply_inl G _ _ h).symm
      · exact (assignmentOfGraph_apply_inr G (codishAuxWitness G) h).symm
    rwa [heq] at haux

/-- The full SAT encoding `F_n` of the order-`n` minimal KS problem (Section 4), combining
triangle Tseitin definitions, squarefreeness, minimum degree `3`, triangle containment, full
non-`010`-colorability, and Codish static symmetry breaking. -/
noncomputable def ksSATFormula (n : ℕ) : List (Finset (Literal (totalKSVars n))) :=
  triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
    triangleContainmentClauses n ++ nonColorableClauses n ++ codishStaticClauses n

/-- Definitional expansion of `ksSATFormula`. -/
theorem ksSATFormula_def (n : ℕ) :
    ksSATFormula n =
      triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
        triangleContainmentClauses n ++ nonColorableClauses n ++ codishStaticClauses n := by
  rfl

/-- Exact clause count of `ksSATFormula n` for `3 ≤ n`. -/
theorem ksSATFormula_length {n : ℕ} (hn : 3 ≤ n) :
    (ksSATFormula n).length =
      4 * n.choose 3 + 3 * n.choose 4 + n * (n - 1).choose 2 + n + 2 ^ n +
        n.choose 2 * (3 * (n - 2) - 2) := by
  simp only [ksSATFormula_def, List.length_append, triangleDefClauses_length,
    squarefreeClauses_length, minDegThreeClauses_length hn, triangleContainmentClauses_length,
    nonColorableClauses_length, codishStaticClauses_length hn]

/-- The relaxed SAT encoding `F_n^{< bound}` dropping non-`010`-colorability clauses with
`|V₁| ≥ bound` (e.g. `bound = halfNonColorBound n = (n + 1) / 2` as in Section 4.4). -/
noncomputable def ksSATFormulaRelaxed (n bound : ℕ) :
    List (Finset (Literal (totalKSVars n))) :=
  triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
    triangleContainmentClauses n ++ boundedNonColorableClauses n bound ++ codishStaticClauses n

/-- Definitional expansion of `ksSATFormulaRelaxed`. -/
theorem ksSATFormulaRelaxed_def (n bound : ℕ) :
    ksSATFormulaRelaxed n bound =
      triangleDefClauses n ++ squarefreeClauses n ++ minDegThreeClauses n ++
        triangleContainmentClauses n ++ boundedNonColorableClauses n bound ++
        codishStaticClauses n := by
  rfl

/-- Every assignment satisfying `ksSATFormula n` also satisfies `ksSATFormulaRelaxed n bound`. -/
theorem satisfiesCNF_ksSATFormulaRelaxed_of_ksSATFormula {n bound : ℕ}
    {τ : Fin (totalKSVars n) → Bool} (h : SatisfiesCNF (ksSATFormula n) τ) :
    SatisfiesCNF (ksSATFormulaRelaxed n bound) τ := by
  simp only [ksSATFormula_def, ksSATFormulaRelaxed_def, satisfiesCNF_append] at h ⊢
  refine ⟨⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, ?_⟩, h.2⟩
  intro C hC
  exact h.1.2 C (mem_nonColorableClauses_of_mem_bounded hC)

/-- **Soundness of `ksSATFormula`**: for `3 ≤ n`, every satisfying assignment of `ksSATFormula n`
decodes via `graphOfAssignment` to a graph satisfying `IsKSCandidateBase` and `IsCodishSymBroken`.
-/
theorem ksSATFormula_sound {n : ℕ} (hn : 3 ≤ n) {τ : Fin (totalKSVars n) → Bool}
    (h : SatisfiesCNF (ksSATFormula n) τ) :
    IsKSCandidateBase (graphOfAssignment τ) ∧ (graphOfAssignment τ).IsCodishSymBroken := by
  simp only [ksSATFormula_def, satisfiesCNF_append] at h
  rcases h with ⟨⟨⟨⟨⟨htri, hsq⟩, hdeg⟩, htc⟩, hnc⟩, hcod⟩
  refine ⟨isKSCandidateBase_iff.mpr ⟨(satisfiesCNF_squarefreeClauses_iff τ).mp hsq,
    (satisfiesCNF_minDegThreeClauses_iff hn τ).mp hdeg,
    (satisfiesCNF_triangleContainmentClauses_iff htri).mp htc,
    (satisfiesCNF_nonColorableClauses_iff htri).mp hnc⟩,
    satisfiesCNF_codishStaticClauses_sound hn hcod⟩

/-- **Completeness of `ksSATFormula`**: for `3 ≤ n`, every KS candidate graph satisfying
`IsCodishSymBroken` extends to a satisfying assignment `assignmentOfGraph G aux` of
`ksSATFormula n`. -/
theorem ksSATFormula_complete {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hbase : IsKSCandidateBase G) (hsym : G.IsCodishSymBroken) :
    ∃ aux : LexAuxPair n → Bool, SatisfiesCNF (ksSATFormula n) (assignmentOfGraph G aux) := by
  rw [isKSCandidateBase_iff] at hbase
  obtain ⟨aux, hcod⟩ := (satisfiesCNF_codishStaticClauses_assignmentOfGraph_iff hn G).mpr hsym
  refine ⟨aux, ?_⟩
  simp only [ksSATFormula_def, satisfiesCNF_append]
  exact ⟨⟨⟨⟨⟨satisfiesCNF_triangleDefClauses_assignmentOfGraph G aux,
    satisfiesCNF_squarefreeClauses_assignmentOfGraph hbase.1 aux⟩,
    satisfiesCNF_minDegThreeClauses_assignmentOfGraph hn hbase.2.1 aux⟩,
    satisfiesCNF_triangleContainmentClauses_assignmentOfGraph hbase.2.2.1 aux⟩,
    satisfiesCNF_nonColorableClauses_assignmentOfGraph hbase.2.2.2 aux⟩, hcod⟩

/-- **Isomorph-modulo completeness of `ksSATFormula`**: every KS candidate graph on `Fin n`
(`3 ≤ n`) is isomorphic to a graph whose canonical encoding satisfies `ksSATFormula n`. -/
theorem ksSATFormula_complete_iso {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hbase : IsKSCandidateBase G) :
    ∃ H : SimpleGraph (Fin n), Nonempty (G ≃g H) ∧
      ∃ aux : LexAuxPair n → Bool, SatisfiesCNF (ksSATFormula n) (assignmentOfGraph H aux) := by
  obtain ⟨H, ⟨e⟩, hsym⟩ := exists_iso_isCodishSymBroken G
  exact ⟨H, ⟨e⟩, ksSATFormula_complete hn ((Iso.isKSCandidateBase_iff e).mp hbase) hsym⟩

/-- Exact satisfiability equivalence for `ksSATFormula n` (`3 ≤ n`). -/
theorem isCNFSatisfiable_ksSATFormula_iff {n : ℕ} (hn : 3 ≤ n) :
    IsCNFSatisfiable (ksSATFormula n) ↔ ∃ G : SimpleGraph (Fin n), IsKSCandidateBase G := by
  rw [isCNFSatisfiable_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨graphOfAssignment τ, (ksSATFormula_sound hn hτ).1⟩
  · rintro ⟨G, hbase⟩
    obtain ⟨H, _, aux, hsat⟩ := ksSATFormula_complete_iso hn hbase
    exact ⟨assignmentOfGraph H aux, hsat⟩

/-- **Soundness of `ksSATFormulaRelaxed`**: for `3 ≤ n`, every satisfying assignment yields a
squarefree, minimum-degree-`3`, triangle-covered, Codish-symmetry-broken graph satisfying the
bounded non-`010`-colorability clauses. -/
theorem ksSATFormulaRelaxed_sound {n bound : ℕ} (hn : 3 ≤ n)
    {τ : Fin (totalKSVars n) → Bool} (h : SatisfiesCNF (ksSATFormulaRelaxed n bound) τ) :
    IsSquarefree (graphOfAssignment τ) ∧
      (∀ [DecidableRel (graphOfAssignment τ).Adj] (v : Fin n),
        3 ≤ (graphOfAssignment τ).degree v) ∧
      (∀ v : Fin n, ∃ a b : Fin n,
        (graphOfAssignment τ).Adj v a ∧ (graphOfAssignment τ).Adj v b ∧
          (graphOfAssignment τ).Adj a b) ∧
      (graphOfAssignment τ).IsCodishSymBroken ∧
      SatisfiesCNF (boundedNonColorableClauses n bound) τ := by
  simp only [ksSATFormulaRelaxed_def, satisfiesCNF_append] at h
  rcases h with ⟨⟨⟨⟨⟨htri, hsq⟩, hdeg⟩, htc⟩, hnc⟩, hcod⟩
  exact ⟨(satisfiesCNF_squarefreeClauses_iff τ).mp hsq,
    (satisfiesCNF_minDegThreeClauses_iff hn τ).mp hdeg,
    (satisfiesCNF_triangleContainmentClauses_iff htri).mp htc,
    satisfiesCNF_codishStaticClauses_sound hn hcod, hnc⟩

/-- **Completeness of `ksSATFormulaRelaxed` (with symmetry breaking)**: every KS candidate graph
satisfying `IsCodishSymBroken` (`3 ≤ n`) yields a satisfying assignment of
`ksSATFormulaRelaxed n bound`. -/
theorem ksSATFormulaRelaxed_complete {n bound : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hbase : IsKSCandidateBase G) (hsym : G.IsCodishSymBroken) :
    ∃ aux : LexAuxPair n → Bool,
      SatisfiesCNF (ksSATFormulaRelaxed n bound) (assignmentOfGraph G aux) := by
  obtain ⟨aux, hsat⟩ := ksSATFormula_complete hn hbase hsym
  exact ⟨aux, satisfiesCNF_ksSATFormulaRelaxed_of_ksSATFormula hsat⟩

/-- **Completeness of `ksSATFormulaRelaxed` (without assuming `IsCodishSymBroken` upfront)**: for
`3 ≤ n`, every KS candidate graph `G` has an isomorphic Codish-symmetry-broken copy `H` whose
`assignmentOfGraph H aux` satisfies `ksSATFormulaRelaxed n bound`. -/
theorem ksSATFormulaRelaxed_complete_iso {n bound : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    (hbase : IsKSCandidateBase G) :
    ∃ H : SimpleGraph (Fin n), Nonempty (G ≃g H) ∧
      ∃ aux : LexAuxPair n → Bool,
        SatisfiesCNF (ksSATFormulaRelaxed n bound) (assignmentOfGraph H aux) := by
  obtain ⟨H, ⟨e⟩, aux, hsat⟩ := ksSATFormula_complete_iso hn hbase
  exact ⟨H, ⟨e⟩, aux, satisfiesCNF_ksSATFormulaRelaxed_of_ksSATFormula hsat⟩

/-- Unsatisfiability of `ksSATFormulaRelaxed n bound` (`3 ≤ n`) rules out all KS candidate
graphs on `Fin n`. -/
theorem not_exists_isKSCandidateBase_of_not_isCNFSatisfiable_ksSATFormulaRelaxed
    {n bound : ℕ} (hn : 3 ≤ n) (hunsat : ¬ IsCNFSatisfiable (ksSATFormulaRelaxed n bound)) :
    ¬ ∃ G : SimpleGraph (Fin n), IsKSCandidateBase G := by
  rintro ⟨G, hbase⟩
  obtain ⟨H, _, aux, hsat⟩ := ksSATFormulaRelaxed_complete_iso (bound := bound) hn hbase
  exact hunsat ⟨assignmentOfGraph H aux, hsat⟩

end CodishAndFullFormula

end Papers.arxiv_2306_13319
