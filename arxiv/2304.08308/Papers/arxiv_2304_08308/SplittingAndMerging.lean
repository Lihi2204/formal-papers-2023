module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Heisinger, Irfansha Shaik,
   Martina Seidl, Jaco van de Pol, "Search-Space Pruning with Int-Splits for Faster QBF
   Solving", arXiv:2304.08308, https://arxiv.org/abs/2304.08308. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08308.DivideAndConquer

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith

/-!
# Offline Splitting, Unit-Clause Rewriting, and Tree Merging (`arXiv:2304.08308`, Section 5)

This module formalizes Section 5 (*Reference Implementation*) of Heisinger, Shaik, Seidl, and
van de Pol (`arXiv:2304.08308`), covering disjunctive multi-constraint int-splits, implicit
bit-width `⌈log₂ s⌉`, unit-clause assumptions with universal-to-existential quantifier rewriting,
offline splitting, and bottom-up `(result, time)` tree merging.

## Main definitions

* `Papers.arxiv_2304_08308.MultiConstraint`: Semicolon-separated disjunctive constraint lists
  and their reduction to `IntSplitConstraint.eqSet` (`main.tex:619-621`).
* `Papers.arxiv_2304_08308.assumptionClauses`: Unit-clause assumptions appended to split
  sub-problems (`main.tex:595-600, 638-640`).
* `Papers.arxiv_2304_08308.offlineSplitAssignments`, `offlineSplitLayers`, `offlineSplit`:
  Full offline splitting pipeline sorting same-quantifier blocks by decreasing efficiency `η`,
  truncating to depth `d`, generating accounted bit-vector copies with unit-clause assumptions,
  and rewriting expanded quantifiers to unconstrained existential quantifiers (`main.tex:592-602,
  628-643`).
* `Papers.arxiv_2304_08308.mergeLayer`, `mergeTree`: Bottom-up tree reduction of `(result, time)`
  tuples taking `(max, min)` at `∃` layers and `(min, max)` at `∀` layers (`main.tex:644-673`).

## Main results

* `Papers.arxiv_2304_08308.implicit_bitwidth_clog`: Implicit bit-width `⌈log₂ s⌉` (`Nat.clog 2 v`)
  is minimal with `v ≤ 2^w` and yields exactly `v` accounted expansions (`main.tex:622-625`).
* `Papers.arxiv_2304_08308.evalPrefix_unitClause_ex_eq_restrict` and
  `evalPrefix_unitClause_all_eq_zero`: Soundness and necessity of rewriting expanded universal
  quantifiers to existential quantifiers when appending unit-clause assumptions
  (`main.tex:595-600`).
* `Papers.arxiv_2304_08308.offlineSplit_length`: Offline splitting produces exactly
  `∏ s_i ≤ 2 ^ d` sub-problems (`main.tex:635-640`).
* `Papers.arxiv_2304_08308.offlineSplit_merge_sound` and
  `offlineSplit_merge_sound_of_correct`: End-to-end soundness of offline splitting followed by
  bottom-up tree merging, recovering `Φ.eval` and (under Assumption 1) `Cslib.Logic.PL.QBF.eval`
  (`main.tex:644-660`).
* `Papers.arxiv_2304_08308.mergeTree_time_mem_leaves`: The merged root runtime equals the
  alternating minimax runtime realized by an actual sub-problem leaf (`main.tex:654-660`).
-/

public section

namespace Papers.arxiv_2304_08308

open Cslib
open Cslib.Logic.PL
open Cslib.BitString

/-! ### Section 5.1: Multi-Constraint Disjunction & Implicit Bit-Width (`main.tex:619-626`) -/

/-- A semicolon-separated list of constraints attached to a single annotated quantifier
(`main.tex:619-621`). An expansion is accounted iff at least one constraint is satisfied. -/
abbrev MultiConstraint := List IntSplitConstraint

namespace MultiConstraint

/-- Disjunctive satisfaction of a multi-constraint list (`main.tex:620-621`). -/
def sat (cs : MultiConstraint) (bs : List Bool) : Bool :=
  cs.any (fun c ↦ c.sat bs)

/-- Reduce a multi-constraint list on bit-width `w` to an equivalent `IntSplitConstraint.eqSet`. -/
def toEqSet (w : ℕ) (cs : MultiConstraint) : IntSplitConstraint :=
  .eqSet ((Finset.univ.image (fun b : BitString w ↦ List.ofFn b)).filter
    (fun bs ↦ cs.sat bs = true))

/-- Disjunctive satisfaction on any length-`w` bit-vector agrees with `toEqSet w cs`. -/
theorem sat_toEqSet_iff (w : ℕ) (cs : MultiConstraint) (b : BitString w) :
    (toEqSet w cs).sat (List.ofFn b) = true ↔ ∃ c ∈ cs, c.sat (List.ofFn b) = true := by
  rw [toEqSet, IntSplitConstraint.sat_eqSet, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨_, hsat⟩
    rw [sat, List.any_eq_true] at hsat
    exact hsat
  · intro h
    refine ⟨⟨b, Finset.mem_univ b, rfl⟩, ?_⟩
    rw [sat, List.any_eq_true]
    exact h

end MultiConstraint

/-- Implicit bit-width `w = ⌈log₂ v⌉` (`main.tex:622-625`): for any `v : ℕ+`, `Nat.clog 2 v` is
the smallest bit-width `w` with `v ≤ 2 ^ w`, and any annotated quantifier of width `w` with
constraint `< v` has exactly `v` accounted expansions. -/
theorem implicit_bitwidth_clog {V : Type*} (Q : Quantifier) (v : ℕ+) (xs : List V)
    (hxs : xs.length = Nat.clog 2 (v : ℕ)) :
    (v : ℕ) ≤ 2 ^ xs.length ∧
    (∀ k < xs.length, 2 ^ k < (v : ℕ)) ∧
    (AnnotatedQuantifier.mk Q xs (.lt v)).aeCount = (v : ℕ) := by
  have hle : (v : ℕ) ≤ 2 ^ Nat.clog 2 (v : ℕ) := Nat.le_pow_clog (by omega) (v : ℕ)
  have hmin : ∀ k < Nat.clog 2 (v : ℕ), 2 ^ k < (v : ℕ) := by
    intro k hk
    by_contra hge
    have hle' : (v : ℕ) ≤ 2 ^ k := by omega
    have hclog : Nat.clog 2 (v : ℕ) ≤ k := (Nat.clog_le_iff_le_pow (by omega)).mpr hle'
    omega
  refine ⟨by rwa [hxs], by simpa [hxs] using hmin, ?_⟩
  rw [AnnotatedQuantifier.aeCount_lt, hxs, Nat.min_eq_left hle]

/-! ### Section 5.2: Unit-Clause Assumptions & Existential Rewrite (`main.tex:595-600`) -/

section UnitClauses

variable {V : Type*}

/-- Unit-clause encoding of a list of literal assumptions: each `(x, t)` becomes the unit clause
`[(x, t)]` (`main.tex:595-597, 639-640`). -/
def assumptionClauses (lits : List (Literal V)) : CNF V :=
  lits.map (fun l ↦ [l])

/-- `assumptionClauses lits` evaluates to `true` under `σ` iff `σ` satisfies every literal in
`lits`. -/
theorem eval_assumptionClauses_eq_true_iff (lits : List (Literal V)) (σ : V → Bool) :
    (assumptionClauses lits).eval σ = true ↔ ∀ l ∈ lits, σ l.1 = l.2 := by
  rw [assumptionClauses, CNF.eval_map_eq_true_iff]
  constructor
  · intro h l hl
    have hc := h l hl
    simpa [Clause.eval_cons, Clause.eval_nil, Literal.eval_eq_true_iff] using hc
  · intro h l hl
    simp [Clause.eval_cons, Clause.eval_nil, Literal.eval_eq_true_iff, h l hl]

variable [DecidableEq V]

/-- Under the standing assumption `s > 0` for every quantifier in `qs`, an identically false CNF
matrix evaluates to `0`. -/
theorem evalPrefix_eq_zero_of_eval_false {qs : List (AnnotatedQuantifier V)}
    (hne : ∀ q ∈ qs, 0 < q.aeCount) {φ : CNF V} (hfalse : ∀ σ : V → Bool, φ.eval σ = false) :
    IntSplitQBF.evalPrefix qs φ = 0 := by
  induction qs generalizing φ with
  | nil =>
      simp [IntSplitQBF.evalPrefix_nil, hfalse]
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      have hne_rest : ∀ r ∈ rest, 0 < r.aeCount :=
        fun r hr ↦ hne r (List.mem_cons_of_mem _ hr)
      have hstep : ∀ b : BitString xs.length,
          IntSplitQBF.evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 0 := by
        intro b
        refine ih hne_rest fun σ ↦ ?_
        rw [CNF.eval_restrictList, hfalse]
      cases quant with
      | ex =>
          simp only [IntSplitQBF.evalPrefix_cons_ex]
          have hsum :
              ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
                IntSplitQBF.evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) = 0 :=
            Finset.sum_eq_zero fun b _ ↦ hstep b
          simp [hsum]
      | all =>
          simp only [IntSplitQBF.evalPrefix_cons_all]
          have hpos : 0 < (AnnotatedQuantifier.mk .all xs c).accountedBitVectors.card := by
            simpa [AnnotatedQuantifier.aeCount_eq_card] using hne _ List.mem_cons_self
          obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
          exact Finset.prod_eq_zero hb (hstep b)

/-- Soundness of existential quantifier rewrite with unit-clause assumptions (`main.tex:595-600`):
replacing a bit-vector substitution `φ_{x⃗ ← b}` by appending unit clauses `assumptionClauses`
and quantifying `x⃗` existentially (`∃(x⃗)_⊤`) preserves `evalPrefix` identically whenever all
remaining quantifiers in `rest` satisfy `s > 0`. -/
theorem evalPrefix_unitClause_ex_eq_restrict {xs : List V} (hnd : xs.Nodup)
    (b : BitString xs.length) {rest : List (AnnotatedQuantifier V)}
    (hne : ∀ r ∈ rest, 0 < r.aeCount) (φ : CNF V) :
    IntSplitQBF.evalPrefix (⟨.ex, xs, .top⟩ :: rest)
        (φ ++ assumptionClauses (xs.zip (List.ofFn b))) =
      IntSplitQBF.evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) := by
  have hfst : ∀ b' : BitString xs.length, ((xs.zip (List.ofFn b')).map Prod.fst).Nodup := by
    intro b'
    rwa [List.map_fst_zip (by simp)]
  have hmatch : ∀ σ : V → Bool,
      ((φ ++ assumptionClauses (xs.zip (List.ofFn b))).restrictList
          (xs.zip (List.ofFn b))).eval σ =
        (φ.restrictList (xs.zip (List.ofFn b))).eval σ := by
    intro σ
    rw [CNF.eval_restrictList, CNF.eval_restrictList, CNF.eval_append]
    have hass : (assumptionClauses (xs.zip (List.ofFn b))).eval
        (CNF.applyAssignList (xs.zip (List.ofFn b)) σ) = true := by
      rw [eval_assumptionClauses_eq_true_iff]
      intro l hl
      exact CNF.applyAssignList_eq_of_nodup (hfst b) σ hl
    simp [hass]
  have hmismatch : ∀ b' : BitString xs.length, b' ≠ b →
      ∀ σ : V → Bool,
        ((φ ++ assumptionClauses (xs.zip (List.ofFn b))).restrictList
            (xs.zip (List.ofFn b'))).eval σ = false := by
    intro b' hne_b σ
    have hex : ∃ i : Fin xs.length, b' i ≠ b i := by
      by_contra hall
      push Not at hall
      exact hne_b (funext hall)
    obtain ⟨i, hi⟩ := hex
    rw [CNF.eval_restrictList, CNF.eval_append]
    have hmem_b : (xs[i.val], b i) ∈ xs.zip (List.ofFn b) := by
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp, by simp⟩
    have hmem_b' : (xs[i.val], b' i) ∈ xs.zip (List.ofFn b') := by
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp, by simp⟩
    have hass_false : (assumptionClauses (xs.zip (List.ofFn b))).eval
        (CNF.applyAssignList (xs.zip (List.ofFn b')) σ) = false := by
      cases hval : (assumptionClauses (xs.zip (List.ofFn b))).eval
          (CNF.applyAssignList (xs.zip (List.ofFn b')) σ)
      · rfl
      · exfalso
        rw [eval_assumptionClauses_eq_true_iff] at hval
        have h1 := hval (xs[i.val], b i) hmem_b
        have h2 := CNF.applyAssignList_eq_of_nodup (hfst b') σ hmem_b'
        exact hi (h2.symm.trans h1)
    simp [hass_false]
  apply IntSplitQBF.evalPrefix_eq_of_iff
  rw [IntSplitQBF.evalPrefix_cons_ex_eq_one_iff]
  constructor
  · rintro ⟨b', _, hval⟩
    by_cases hbb : b' = b
    · subst hbb
      rw [← IntSplitQBF.evalPrefix_congr_matrix hmatch]
      exact hval
    · exfalso
      have h0 := evalPrefix_eq_zero_of_eval_false hne (hmismatch b' hbb)
      omega
  · intro hval
    refine ⟨b, by simp, ?_⟩
    rw [IntSplitQBF.evalPrefix_congr_matrix hmatch]
    exact hval

/-- Necessity of changing universal quantifiers to existential (`main.tex:597-600`): if an
expanded universal bit-vector variable of width `≥ 1` is NOT changed to existential when
appending unit-clause assumptions, the resulting formula evaluates to `0` unconditionally
(whenever `rest` satisfies `s > 0`). -/
theorem evalPrefix_unitClause_all_eq_zero {xs : List V} (hpos : 1 ≤ xs.length) (hnd : xs.Nodup)
    (b : BitString xs.length) {rest : List (AnnotatedQuantifier V)}
    (hne : ∀ r ∈ rest, 0 < r.aeCount) (φ : CNF V) :
    IntSplitQBF.evalPrefix (⟨.all, xs, .top⟩ :: rest)
        (φ ++ assumptionClauses (xs.zip (List.ofFn b))) = 0 := by
  let b' : BitString xs.length := fun i ↦ !(b i)
  have hfst : ((xs.zip (List.ofFn b')).map Prod.fst).Nodup := by
    rwa [List.map_fst_zip (by simp)]
  have hfalse : ∀ σ : V → Bool,
      ((φ ++ assumptionClauses (xs.zip (List.ofFn b))).restrictList
          (xs.zip (List.ofFn b'))).eval σ = false := by
    intro σ
    rw [CNF.eval_restrictList, CNF.eval_append]
    let i0 : Fin xs.length := ⟨0, by omega⟩
    have hmem_b : (xs[0]'(by omega), b i0) ∈ xs.zip (List.ofFn b) := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp [i0]⟩
    have hmem_b' : (xs[0]'(by omega), b' i0) ∈ xs.zip (List.ofFn b') := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp [i0]⟩
    have hass_false : (assumptionClauses (xs.zip (List.ofFn b))).eval
        (CNF.applyAssignList (xs.zip (List.ofFn b')) σ) = false := by
      cases hval : (assumptionClauses (xs.zip (List.ofFn b))).eval
          (CNF.applyAssignList (xs.zip (List.ofFn b')) σ)
      · rfl
      · exfalso
        rw [eval_assumptionClauses_eq_true_iff] at hval
        have h1 := hval _ hmem_b
        have h2 := CNF.applyAssignList_eq_of_nodup hfst σ hmem_b'
        have hneq : b' i0 ≠ b i0 := by simp [b']
        exact hneq (h2.symm.trans h1)
    simp [hass_false]
  rw [IntSplitQBF.evalPrefix_cons_all]
  refine Finset.prod_eq_zero (i := b') (by simp) ?_
  exact evalPrefix_eq_zero_of_eval_false hne hfalse

/-- Multi-layer soundness of existential quantifier rewriting with unit clauses: rewriting an
entire expanded prefix `splitQs` to `∃(x⃗_i)_⊤` and appending unit clauses for a literal
assignment list `lits` (matching `splitQs` in order) preserves `evalPrefix` identically. -/
theorem evalPrefix_unitClause_prefix_eq_restrict :
    ∀ (splitQs rest : List (AnnotatedQuantifier V))
      (lits : List (Literal V)),
      ((splitQs ++ rest).flatMap AnnotatedQuantifier.vars).Nodup →
      (∀ r ∈ rest, 0 < r.aeCount) →
      lits.map Prod.fst = splitQs.flatMap AnnotatedQuantifier.vars →
      ∀ φ : CNF V,
        IntSplitQBF.evalPrefix
            (splitQs.map (fun q ↦ ⟨.ex, q.vars, .top⟩) ++ rest)
            (φ ++ assumptionClauses lits) =
          IntSplitQBF.evalPrefix rest (φ.restrictList lits)
  | [], rest, lits, _, _, hlits, φ => by
      have hnil : lits = [] := by
        have hlen : lits.length = 0 := by
          have := congrArg List.length hlits
          simpa using this
        exact List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [assumptionClauses]
  | q :: qs, rest, lits, hnd, hne, hlits, φ => by
      simp only [List.cons_append, List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨hndq, hndtail, hdisj⟩
      have hlen_lits :
          lits.length = q.vars.length + (qs.flatMap AnnotatedQuantifier.vars).length := by
        have := congrArg List.length hlits
        simpa using this
      let lits₁ := lits.take q.vars.length
      let lits₂ := lits.drop q.vars.length
      have hsplit : lits = lits₁ ++ lits₂ := (List.take_append_drop q.vars.length lits).symm
      have hfst₁ : lits₁.map Prod.fst = q.vars := by
        have h1 : (lits.map Prod.fst).take q.vars.length = q.vars := by
          rw [hlits, List.flatMap_cons, List.take_append_of_le_length le_rfl, List.take_length]
        simpa [lits₁, List.map_take] using h1
      have hfst₂ : lits₂.map Prod.fst = qs.flatMap AnnotatedQuantifier.vars := by
        have h2 : (lits.map Prod.fst).drop q.vars.length = qs.flatMap AnnotatedQuantifier.vars := by
          rw [hlits, List.flatMap_cons, List.drop_append_of_le_length le_rfl, List.drop_length,
            List.nil_append]
        simpa [lits₂, List.map_drop] using h2
      have hlen₁ : lits₁.length = q.vars.length := by
        have := congrArg List.length hfst₁
        simpa using this
      let b : BitString q.vars.length := fun i ↦ (lits₁[i.val]'(by omega)).2
      have hlits₁_eq : lits₁ = q.vars.zip (List.ofFn b) := by
        apply List.ext_getElem
        · simp [hlen₁]
        · intro i h₁ h₂
          have hfst_i : (lits₁[i]).1 = q.vars[i]'(by omega) := by
            have := congrArg (fun l ↦ l[i]?) hfst₁
            simp only [List.getElem?_map, List.getElem?_eq_getElem h₁,
              List.getElem?_eq_getElem (by omega : i < q.vars.length), Option.map_some,
              Option.some.injEq] at this
            exact this
          ext
          · simpa using hfst_i
          · simp [b]
      have hne_tail : ∀ r ∈ qs.map (fun q' ↦ ⟨.ex, q'.vars, .top⟩) ++ rest, 0 < r.aeCount := by
        intro r hr
        rw [List.mem_append] at hr
        rcases hr with hmap | hrest
        · rw [List.mem_map] at hmap
          rcases hmap with ⟨q', _, rfl⟩
          rw [AnnotatedQuantifier.aeCount_top]
          exact Nat.two_pow_pos _
        · exact hne r hrest
      have hass_split :
          ∀ σ : V → Bool,
            (φ ++ assumptionClauses lits).eval σ =
              ((φ ++ assumptionClauses lits₂) ++ assumptionClauses lits₁).eval σ := by
        intro σ
        rw [hsplit]
        simp only [assumptionClauses, List.map_append, CNF.eval_append]
        cases φ.eval σ <;> cases CNF.eval σ (lits₁.map (fun l ↦ [l])) <;>
          cases CNF.eval σ (lits₂.map (fun l ↦ [l])) <;> rfl
      have hres_comm :
          ∀ σ : V → Bool,
            ((φ ++ assumptionClauses lits₂).restrictList lits₁).eval σ =
              (φ.restrictList lits₁ ++ assumptionClauses lits₂).eval σ := by
        intro σ
        rw [CNF.eval_restrictList, CNF.eval_append, CNF.eval_append, CNF.eval_restrictList]
        congr 1
        have hdisj_lits : ∀ v ∈ (assumptionClauses lits₂).vars, v ∉ lits₁.map Prod.fst := by
          intro v hv hmem
          rw [assumptionClauses, CNF.mem_vars] at hv
          rcases hv with ⟨c, hc, pol, hpol⟩
          rw [List.mem_map] at hc
          rcases hc with ⟨l, hl, rfl⟩
          simp only [List.mem_singleton] at hpol
          subst hpol
          have hv2 : v ∈ qs.flatMap AnnotatedQuantifier.vars := by
            rw [← hfst₂, List.mem_map]
            exact ⟨(v, pol), hl, rfl⟩
          have hv1 : v ∈ q.vars := by rwa [← hfst₁]
          exact hdisj v hv1 v (by rw [List.flatMap_append]; exact List.mem_append_left _ hv2) rfl
        refine CNF.eval_congr fun v hv ↦ ?_
        have hnot := hdisj_lits v hv
        clear hdisj_lits hv
        generalize lits₁ = a at hnot ⊢
        induction a with
        | nil => simp
        | cons l ls ih =>
            simp only [List.map_cons, List.mem_cons, not_or] at hnot
            rw [CNF.applyAssignList_cons, Function.update_of_ne hnot.1, ih hnot.2]
      have hres_append :
          ∀ σ : V → Bool,
            ((φ.restrictList lits₁).restrictList lits₂).eval σ =
              (φ.restrictList lits).eval σ := by
        intro σ
        rw [hsplit]
        clear hsplit hfst₁ hfst₂ hlen₁ b hlits₁_eq hne_tail hass_split hres_comm
        induction lits₁ generalizing φ with
        | nil => simp
        | cons l ls ih =>
            simp only [List.cons_append, CNF.restrictList_cons]
            exact ih (φ.restrict l.1 l.2)
      simp only [List.map_cons, List.cons_append]
      rw [IntSplitQBF.evalPrefix_congr_matrix hass_split, hlits₁_eq,
        evalPrefix_unitClause_ex_eq_restrict hndq b hne_tail (φ ++ assumptionClauses lits₂),
        ← hlits₁_eq, IntSplitQBF.evalPrefix_congr_matrix hres_comm,
        evalPrefix_unitClause_prefix_eq_restrict qs rest lits₂ hndtail hne hfst₂
          (φ.restrictList lits₁),
        IntSplitQBF.evalPrefix_congr_matrix hres_append]

end UnitClauses

/-! ### Deterministic Enumeration of Accounted Expansions & Offline Splitting -/

/-- Canonical list of all `2 ^ n` bit-vectors of length `n` (MSB first, lexicographic order). -/
def allBitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitLists n).map (false :: ·) ++ (allBitLists n).map (true :: ·)

/-- `allBitLists n` has length `2 ^ n`. -/
theorem length_allBitLists (n : ℕ) : (allBitLists n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBitLists]
  | succ n ih =>
      simp only [allBitLists, List.length_append, List.length_map, ih, pow_succ]
      omega

/-- Every bit-vector in `allBitLists n` has length `n`, and conversely every length-`n` list of
Booleans belongs to `allBitLists n`. -/
theorem mem_allBitLists_iff : ∀ {n : ℕ} {bs : List Bool}, bs ∈ allBitLists n ↔ bs.length = n
  | 0, [] => by simp [allBitLists]
  | 0, _ :: _ => by simp [allBitLists]
  | n + 1, [] => by simp [allBitLists]
  | n + 1, b :: bs => by
      simp only [allBitLists, List.mem_append, List.mem_map, List.length_cons, Nat.succ_inj]
      cases b
      · constructor
        · rintro (⟨l, hl, hEq⟩ | ⟨l, _, hEq⟩)
          · injection hEq with _ htl
            subst htl
            exact mem_allBitLists_iff.mp hl
          · cases hEq
        · intro hlen
          left
          exact ⟨bs, mem_allBitLists_iff.mpr hlen, rfl⟩
      · constructor
        · rintro (⟨l, _, hEq⟩ | ⟨l, hl, hEq⟩)
          · cases hEq
          · injection hEq with _ htl
            subst htl
            exact mem_allBitLists_iff.mp hl
        · intro hlen
          right
          exact ⟨bs, mem_allBitLists_iff.mpr hlen, rfl⟩

/-- `allBitLists n` has no duplicate bit-vectors. -/
theorem nodup_allBitLists (n : ℕ) : (allBitLists n).Nodup := by
  induction n with
  | zero => simp [allBitLists]
  | succ n ih =>
      simp only [allBitLists, List.nodup_append]
      refine ⟨ih.map (fun _ _ h ↦ by injection h), ih.map (fun _ _ h ↦ by injection h), ?_⟩
      intro a ha b hb hEq
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases hEq

section OfflineSplit

variable {V : Type*}

/-- Deterministic duplicate-free list of all accounted bit-vectors of `q`. -/
def accountedBitLists (q : AnnotatedQuantifier V) : List (List Bool) :=
  (allBitLists q.vars.length).filter q.constraint.sat

/-- Membership characterization of `accountedBitLists q`. -/
theorem mem_accountedBitLists_iff (q : AnnotatedQuantifier V) (bs : List Bool) :
    bs ∈ accountedBitLists q ↔ bs.length = q.vars.length ∧ q.constraint.sat bs = true := by
  simp [accountedBitLists, mem_allBitLists_iff]

/-- `accountedBitLists q` has no duplicates. -/
theorem nodup_accountedBitLists (q : AnnotatedQuantifier V) : (accountedBitLists q).Nodup :=
  (nodup_allBitLists q.vars.length).filter _

/-- `accountedBitLists q` has exact length `q.aeCount`. -/
theorem length_accountedBitLists (q : AnnotatedQuantifier V) :
    (accountedBitLists q).length = q.aeCount := by
  rw [AnnotatedQuantifier.aeCount_eq_card,
    ← List.toFinset_card_of_nodup (nodup_accountedBitLists q)]
  symm
  refine Finset.card_bij (fun b _ ↦ List.ofFn b) ?_ ?_ ?_
  · intro b hb
    rw [AnnotatedQuantifier.mem_accountedBitVectors] at hb
    rw [List.mem_toFinset, mem_accountedBitLists_iff]
    exact ⟨List.length_ofFn, hb⟩
  · intro b₁ _ b₂ _ h
    exact List.ofFn_injective h
  · intro bs hbs
    rw [List.mem_toFinset, mem_accountedBitLists_iff] at hbs
    refine ⟨fun i : Fin q.vars.length ↦ bs[i.val]'(by omega), ?_, ?_⟩
    · rw [AnnotatedQuantifier.mem_accountedBitVectors]
      have hEq : List.ofFn (fun i : Fin q.vars.length ↦ bs[i.val]'(by omega)) = bs := by
        apply List.ext_getElem
        · simp [hbs.1]
        · intro i h₁ h₂
          simp
      rw [hEq]
      exact hbs.2
    · apply List.ext_getElem
      · simp [hbs.1]
      · intro i h₁ h₂
        simp

/-- Lexicographically ordered list of all accounted literal-assignment lists generated by expanding
the annotated prefix `splitQs` (`main.tex:628-643`). -/
def offlineSplitAssignments : List (AnnotatedQuantifier V) → List (List (Literal V))
  | [] => [[]]
  | q :: rest =>
      (accountedBitLists q).flatMap (fun bs ↦
        (offlineSplitAssignments rest).map (fun lits ↦ q.vars.zip bs ++ lits))

@[simp]
theorem offlineSplitAssignments_nil :
    offlineSplitAssignments ([] : List (AnnotatedQuantifier V)) = [[]] := by
  rw [offlineSplitAssignments]

theorem offlineSplitAssignments_cons (q : AnnotatedQuantifier V)
    (rest : List (AnnotatedQuantifier V)) :
    offlineSplitAssignments (q :: rest) =
      (accountedBitLists q).flatMap (fun bs ↦
        (offlineSplitAssignments rest).map (fun lits ↦ q.vars.zip bs ++ lits)) := by
  rw [offlineSplitAssignments]

/-- The number of generated accounted assignments equals `∏ s_i` (`main.tex:529-531, 651-653`). -/
theorem length_offlineSplitAssignments (splitQs : List (AnnotatedQuantifier V)) :
    (offlineSplitAssignments splitQs).length = intSplitSubproblems splitQs := by
  induction splitQs with
  | nil => simp
  | cons q rest ih =>
      rw [offlineSplitAssignments_cons, intSplitSubproblems_cons, List.length_flatMap]
      have hmap :
          (accountedBitLists q).map
              (fun bs ↦ ((offlineSplitAssignments rest).map
                (fun lits ↦ q.vars.zip bs ++ lits)).length) =
            List.replicate (accountedBitLists q).length (intSplitSubproblems rest) := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp [ih]
      rw [hmap, List.sum_replicate, smul_eq_mul, length_accountedBitLists]

/-- Every literal list in `offlineSplitAssignments splitQs` binds the exact variables of `splitQs`
in order. -/
theorem map_fst_mem_offlineSplitAssignments {splitQs : List (AnnotatedQuantifier V)}
    {lits : List (Literal V)} (hlits : lits ∈ offlineSplitAssignments splitQs) :
    lits.map Prod.fst = splitQs.flatMap AnnotatedQuantifier.vars := by
  induction splitQs generalizing lits with
  | nil =>
      simp only [offlineSplitAssignments_nil, List.mem_singleton] at hlits
      subst hlits
      simp
  | cons q rest ih =>
      rw [offlineSplitAssignments_cons, List.mem_flatMap] at hlits
      rcases hlits with ⟨bs, hbs, hmap⟩
      rw [List.mem_map] at hmap
      rcases hmap with ⟨lits', hlits', rfl⟩
      have hlen : bs.length = q.vars.length := (mem_accountedBitLists_iff q bs).mp hbs |>.1
      simp only [List.map_append, List.flatMap_cons]
      rw [List.map_fst_zip (by omega), ih hlits']

/-- Full offline splitting pipeline (Section 5.2, `main.tex:592-602, 628-643`):
(1) sort contiguous same-quantifier blocks by decreasing efficiency `η`,
(2) select the maximal prefix `splitQs = takeByDepth d` fitting within depth `d`,
(3) rewrite `splitQs` to unconstrained existential quantifiers and append unit-clause assumptions
for every accounted assignment tuple. -/
def offlineSplit (Φ : IntSplitQBF V) (d : ℕ) : List (IntSplitQBF V) :=
  let Φs := Φ.sortByEfficiency
  let splitQs := takeByDepth d Φs.qprefix
  let restQs := dropByDepth d Φs.qprefix
  (offlineSplitAssignments splitQs).map fun lits ↦
    ⟨splitQs.map (fun q ↦ ⟨.ex, q.vars, .top⟩) ++ restQs, Φs.matrix ++ assumptionClauses lits⟩

/-- Layer specification `(Q_i, s_i)` of the quantifiers expanded by `offlineSplit Φ d`, used by the
bottom-up result merger (`main.tex:650-656`). -/
def offlineSplitLayers (Φ : IntSplitQBF V) (d : ℕ) : List (Quantifier × ℕ) :=
  (takeByDepth d Φ.sortByEfficiency.qprefix).map (fun q ↦ (q.quant, q.aeCount))

/-- `offlineSplit Φ d` produces exactly `∏ s_i` sub-problems, which is at most `2 ^ d`
(`main.tex:529-531, 637-638`). -/
theorem offlineSplit_length (Φ : IntSplitQBF V) (d : ℕ) :
    (offlineSplit Φ d).length = intSplitSubproblems (takeByDepth d Φ.sortByEfficiency.qprefix) ∧
    (offlineSplit Φ d).length ≤ 2 ^ d := by
  have hlen : (offlineSplit Φ d).length =
      intSplitSubproblems (takeByDepth d Φ.sortByEfficiency.qprefix) := by
    simp [offlineSplit, length_offlineSplitAssignments]
  exact ⟨hlen, hlen ▸ intSplitSubproblems_takeByDepth_le d _⟩

end OfflineSplit

/-! ### Section 5.3: Bottom-Up Result & Runtime Tree Merging (`main.tex:644-674`) -/

section Merging

/-- Partition a list into contiguous chunks of size `s` (for `s > 0`; returns `[]` for `s = 0`). -/
def chunksOf {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => []
  | _ + 1, [] => []
  | s + 1, x :: rest =>
      (x :: rest).take (s + 1) :: chunksOf (s + 1) ((x :: rest).drop (s + 1))
termination_by _ xs => xs.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

@[simp]
theorem chunksOf_nil {α : Type*} (s : ℕ) : chunksOf s ([] : List α) = [] := by
  cases s <;> rw [chunksOf]

theorem chunksOf_zero {α : Type*} (xs : List α) : chunksOf 0 xs = [] := by
  rw [chunksOf]

theorem chunksOf_cons_of_pos {α : Type*} {s : ℕ} (hs : 0 < s) (x : α) (rest : List α) :
    chunksOf s (x :: rest) = (x :: rest).take s :: chunksOf s ((x :: rest).drop s) := by
  cases s with
  | zero => omega
  | succ s' => rw [chunksOf]

/-- Chunking a `flatMap` of fixed-length `s > 0` blocks recovers the blocks exactly. -/
theorem chunksOf_flatMap {α β : Type*} {s : ℕ} (hs : 0 < s) (ys : List α) (f : α → List β)
    (hf : ∀ y ∈ ys, (f y).length = s) :
    chunksOf s (ys.flatMap f) = ys.map f := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      rw [List.flatMap_cons, List.map_cons]
      have hlen : (f y).length = s := hf y List.mem_cons_self
      have hne : f y ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hlen
        omega
      cases hfy : f y with
      | nil => exact absurd hfy hne
      | cons b bs =>
          rw [List.cons_append, chunksOf_cons_of_pos hs]
          have htake : (b :: (bs ++ ys.flatMap f)).take s = b :: bs := by
            have h1 : (f y ++ ys.flatMap f).take s = f y := by
              rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            simpa [hfy] using h1
          have hdrop : (b :: (bs ++ ys.flatMap f)).drop s = ys.flatMap f := by
            have h1 : (f y ++ ys.flatMap f).drop s = ys.flatMap f := by
              rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
                List.nil_append]
            simpa [hfy] using h1
          rw [htake, hdrop, ih (fun y' hy' ↦ hf y' (List.mem_cons_of_mem _ hy'))]

/-- Length of `chunksOf s xs` when `xs.length = k * s` and `s > 0`. -/
theorem length_chunksOf {α : Type*} {s k : ℕ} (hs : 0 < s) (xs : List α)
    (hlen : xs.length = k * s) :
    (chunksOf s xs).length = k := by
  induction k generalizing xs with
  | zero =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil
      simp
  | succ k ih =>
      have hpos : 0 < xs.length := by
        have : 0 < (k + 1) * s := Nat.mul_pos (Nat.succ_pos k) hs
        omega
      cases xs with
      | nil => simp at hpos
      | cons x rest =>
          rw [chunksOf_cons_of_pos hs, List.length_cons]
          have hdrop : ((x :: rest).drop s).length = k * s := by
            simp only [List.length_drop, List.length_cons]
            have : (k + 1) * s = k * s + s := by rw [Nat.add_mul, one_mul]
            simp only [List.length_cons] at hlen
            omega
          rw [ih _ hdrop]

/-- Reduce a nonempty list of `(result, time)` pairs for quantifier `q` (`main.tex:654-656`):
- for `∃`: maximal result code and minimal runtime;
- for `∀`: minimal result code and maximal runtime. -/
def reduceChunk {T : Type*} [LinearOrder T] (q : Quantifier) : List (ℕ × T) → Option (ℕ × T)
  | [] => none
  | hd :: tl =>
      some <| match q with
        | .ex => tl.foldl (fun acc p ↦ (max acc.1 p.1, min acc.2 p.2)) hd
        | .all => tl.foldl (fun acc p ↦ (min acc.1 p.1, max acc.2 p.2)) hd

/-- First-component (result code) characterization of `reduceChunk .ex` on `{0, 1}` values:
the merged result is `1` iff at least one element of the chunk has result `1`. -/
theorem reduceChunk_ex_fst_eq_one_iff {T : Type*} [LinearOrder T]
    {chunk : List (ℕ × T)} (hne : chunk ≠ [])
    (h01 : ∀ p ∈ chunk, p.1 = 0 ∨ p.1 = 1) :
    ∃ res, reduceChunk .ex chunk = some res ∧
      (res.1 = 1 ↔ ∃ p ∈ chunk, p.1 = 1) := by
  cases chunk with
  | nil => exact absurd rfl hne
  | cons hd tl =>
      refine ⟨tl.foldl (fun acc p ↦ (max acc.1 p.1, min acc.2 p.2)) hd, rfl, ?_⟩
      have haux : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
          (acc.1 = 0 ∨ acc.1 = 1) → (∀ p ∈ l, p.1 = 0 ∨ p.1 = 1) →
          ((l.foldl (fun a p ↦ (max a.1 p.1, min a.2 p.2)) acc).1 = 1 ↔
            acc.1 = 1 ∨ ∃ p ∈ l, p.1 = 1) := by
        intro acc l
        induction l generalizing acc with
        | nil =>
            intro _ _
            simp
        | cons p ps ih =>
            intro hacc hl
            have hp := hl p List.mem_cons_self
            have hps : ∀ q ∈ ps, q.1 = 0 ∨ q.1 = 1 := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
            have hmax01 : max acc.1 p.1 = 0 ∨ max acc.1 p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            simp only [List.foldl_cons]
            rw [ih (max acc.1 p.1, min acc.2 p.2) hmax01 hps]
            have hmax1 : max acc.1 p.1 = 1 ↔ acc.1 = 1 ∨ p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            simp only [hmax1, List.mem_cons, exists_eq_or_imp, or_assoc]
      have h1 := haux hd tl (h01 hd List.mem_cons_self)
        (fun p hp ↦ h01 p (List.mem_cons_of_mem _ hp))
      simpa [List.mem_cons, exists_eq_or_imp] using h1

/-- First-component (result code) characterization of `reduceChunk .all` on `{0, 1}` values:
the merged result is `1` iff every element of the chunk has result `1`. -/
theorem reduceChunk_all_fst_eq_one_iff {T : Type*} [LinearOrder T]
    {chunk : List (ℕ × T)} (hne : chunk ≠ [])
    (h01 : ∀ p ∈ chunk, p.1 = 0 ∨ p.1 = 1) :
    ∃ res, reduceChunk .all chunk = some res ∧
      (res.1 = 1 ↔ ∀ p ∈ chunk, p.1 = 1) := by
  cases chunk with
  | nil => exact absurd rfl hne
  | cons hd tl =>
      refine ⟨tl.foldl (fun acc p ↦ (min acc.1 p.1, max acc.2 p.2)) hd, rfl, ?_⟩
      have haux : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
          (acc.1 = 0 ∨ acc.1 = 1) → (∀ p ∈ l, p.1 = 0 ∨ p.1 = 1) →
          ((l.foldl (fun a p ↦ (min a.1 p.1, max a.2 p.2)) acc).1 = 1 ↔
            acc.1 = 1 ∧ ∀ p ∈ l, p.1 = 1) := by
        intro acc l
        induction l generalizing acc with
        | nil =>
            intro _ _
            simp
        | cons p ps ih =>
            intro hacc hl
            have hp := hl p List.mem_cons_self
            have hps : ∀ q ∈ ps, q.1 = 0 ∨ q.1 = 1 := fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
            have hmin01 : min acc.1 p.1 = 0 ∨ min acc.1 p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            simp only [List.foldl_cons]
            rw [ih (min acc.1 p.1, max acc.2 p.2) hmin01 hps]
            have hmin1 : min acc.1 p.1 = 1 ↔ acc.1 = 1 ∧ p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            simp only [hmin1, List.mem_cons, forall_eq_or_imp, and_assoc]
      have h1 := haux hd tl (h01 hd List.mem_cons_self)
        (fun p hp ↦ h01 p (List.mem_cons_of_mem _ hp))
      simpa [List.mem_cons, forall_eq_or_imp] using h1

/-- First component of `reduceChunk` stays in `{0, 1}` whenever all inputs are in `{0, 1}`. -/
theorem reduceChunk_fst_eq_zero_or_one {T : Type*} [LinearOrder T] (q : Quantifier)
    {chunk : List (ℕ × T)} (h01 : ∀ p ∈ chunk, p.1 = 0 ∨ p.1 = 1) {res : ℕ × T}
    (hres : reduceChunk q chunk = some res) :
    res.1 = 0 ∨ res.1 = 1 := by
  cases chunk with
  | nil => simp [reduceChunk] at hres
  | cons hd tl =>
      have haux_ex : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
          (acc.1 = 0 ∨ acc.1 = 1) → (∀ p ∈ l, p.1 = 0 ∨ p.1 = 1) →
          (l.foldl (fun a p ↦ (max a.1 p.1, min a.2 p.2)) acc).1 = 0 ∨
          (l.foldl (fun a p ↦ (max a.1 p.1, min a.2 p.2)) acc).1 = 1 := by
        intro acc l
        induction l generalizing acc with
        | nil => intro hacc _; exact hacc
        | cons p ps ih =>
            intro hacc hl
            have hp := hl p List.mem_cons_self
            have hmax01 : max acc.1 p.1 = 0 ∨ max acc.1 p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            exact ih (max acc.1 p.1, min acc.2 p.2) hmax01
              (fun q' hq' ↦ hl q' (List.mem_cons_of_mem _ hq'))
      have haux_all : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
          (acc.1 = 0 ∨ acc.1 = 1) → (∀ p ∈ l, p.1 = 0 ∨ p.1 = 1) →
          (l.foldl (fun a p ↦ (min a.1 p.1, max a.2 p.2)) acc).1 = 0 ∨
          (l.foldl (fun a p ↦ (min a.1 p.1, max a.2 p.2)) acc).1 = 1 := by
        intro acc l
        induction l generalizing acc with
        | nil => intro hacc _; exact hacc
        | cons p ps ih =>
            intro hacc hl
            have hp := hl p List.mem_cons_self
            have hmin01 : min acc.1 p.1 = 0 ∨ min acc.1 p.1 = 1 := by
              rcases hacc with h | h <;> rcases hp with h' | h' <;> simp [h, h']
            exact ih (min acc.1 p.1, max acc.2 p.2) hmin01
              (fun q' hq' ↦ hl q' (List.mem_cons_of_mem _ hq'))
      cases q with
      | ex =>
          simp only [reduceChunk, Option.some.injEq] at hres
          subst hres
          exact haux_ex hd tl (h01 hd List.mem_cons_self)
            (fun p hp ↦ h01 p (List.mem_cons_of_mem _ hp))
      | all =>
          simp only [reduceChunk, Option.some.injEq] at hres
          subst hres
          exact haux_all hd tl (h01 hd List.mem_cons_self)
            (fun p hp ↦ h01 p (List.mem_cons_of_mem _ hp))

/-- Second-component (runtime) property of `reduceChunk`: the reduced runtime is realized by an
actual element of the chunk, and equals the exact minimum (for `∃`) or maximum (for `∀`) of the
chunk runtimes (`main.tex:654-656`). -/
theorem reduceChunk_snd_spec {T : Type*} [LinearOrder T] (q : Quantifier)
    {chunk : List (ℕ × T)} {res : ℕ × T} (hres : reduceChunk q chunk = some res) :
    (∃ p ∈ chunk, p.2 = res.2) ∧
    (match q with
    | .ex => ∀ p ∈ chunk, res.2 ≤ p.2
    | .all => ∀ p ∈ chunk, p.2 ≤ res.2) := by
  cases chunk with
  | nil => simp [reduceChunk] at hres
  | cons hd tl =>
      cases q with
      | ex =>
          simp only [reduceChunk, Option.some.injEq] at hres
          subst hres
          have haux : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
              (∃ p ∈ acc :: l, p.2 = (l.foldl (fun a p ↦ (max a.1 p.1, min a.2 p.2)) acc).2) ∧
              (∀ p ∈ acc :: l,
                (l.foldl (fun a p ↦ (max a.1 p.1, min a.2 p.2)) acc).2 ≤ p.2) := by
            intro acc l
            induction l generalizing acc with
            | nil =>
                exact ⟨⟨acc, List.mem_cons_self, rfl⟩, fun p hp ↦ by
                  simp only [List.mem_singleton] at hp; subst hp; exact le_rfl⟩
            | cons p ps ih =>
                simp only [List.foldl_cons]
                obtain ⟨⟨w, hwmem, hweq⟩, hle⟩ := ih (max acc.1 p.1, min acc.2 p.2)
                constructor
                · rw [List.mem_cons] at hwmem
                  rcases hwmem with rfl | hps
                  · rcases min_choice acc.2 p.2 with hmin | hmin
                    · exact ⟨acc, List.mem_cons_self, hmin.symm.trans hweq⟩
                    · exact ⟨p, List.mem_cons_of_mem _ List.mem_cons_self, hmin.symm.trans hweq⟩
                  · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hps), hweq⟩
                · intro x hx
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hrest
                  · exact (hle _ List.mem_cons_self).trans (min_le_left _ _)
                  · rw [List.mem_cons] at hrest
                    rcases hrest with rfl | hps
                    · exact (hle _ List.mem_cons_self).trans (min_le_right _ _)
                    · exact hle x (List.mem_cons_of_mem _ hps)
          exact haux hd tl
      | all =>
          simp only [reduceChunk, Option.some.injEq] at hres
          subst hres
          have haux : ∀ (acc : ℕ × T) (l : List (ℕ × T)),
              (∃ p ∈ acc :: l, p.2 = (l.foldl (fun a p ↦ (min a.1 p.1, max a.2 p.2)) acc).2) ∧
              (∀ p ∈ acc :: l,
                p.2 ≤ (l.foldl (fun a p ↦ (min a.1 p.1, max a.2 p.2)) acc).2) := by
            intro acc l
            induction l generalizing acc with
            | nil =>
                exact ⟨⟨acc, List.mem_cons_self, rfl⟩, fun p hp ↦ by
                  simp only [List.mem_singleton] at hp; subst hp; exact le_rfl⟩
            | cons p ps ih =>
                simp only [List.foldl_cons]
                obtain ⟨⟨w, hwmem, hweq⟩, hle⟩ := ih (min acc.1 p.1, max acc.2 p.2)
                constructor
                · rw [List.mem_cons] at hwmem
                  rcases hwmem with rfl | hps
                  · rcases max_choice acc.2 p.2 with hmax | hmax
                    · exact ⟨acc, List.mem_cons_self, hmax.symm.trans hweq⟩
                    · exact ⟨p, List.mem_cons_of_mem _ List.mem_cons_self, hmax.symm.trans hweq⟩
                  · exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hps), hweq⟩
                · intro x hx
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hrest
                  · exact (le_max_left _ _).trans (hle _ List.mem_cons_self)
                  · rw [List.mem_cons] at hrest
                    rcases hrest with rfl | hps
                    · exact (le_max_right _ _).trans (hle _ List.mem_cons_self)
                    · exact hle x (List.mem_cons_of_mem _ hps)
          exact haux hd tl

/-- One bottom-up merging pass reducing `r_k = r_{k-1} · s_k` tuples to `r_{k-1}` tuples for
quantifier layer `(q, s)` (`main.tex:652-656`). -/
def mergeLayer {T : Type*} [LinearOrder T] (q : Quantifier) (s : ℕ) (rows : List (ℕ × T)) :
    List (ℕ × T) :=
  (chunksOf s rows).filterMap (reduceChunk q)

/-- Full bottom-up tree merger reducing `∏ s_i` leaf `(result, time)` tuples along `layers`
(from innermost layer back to the outermost root, `main.tex:650-660`). -/
def mergeTree {T : Type*} [LinearOrder T] (layers : List (Quantifier × ℕ))
    (leaves : List (ℕ × T)) : List (ℕ × T) :=
  layers.foldr (fun layer acc ↦ mergeLayer layer.1 layer.2 acc) leaves

@[simp]
theorem mergeTree_nil {T : Type*} [LinearOrder T] (leaves : List (ℕ × T)) :
    mergeTree [] leaves = leaves := by
  rw [mergeTree, List.foldr_nil]

theorem mergeTree_cons {T : Type*} [LinearOrder T] (q : Quantifier) (s : ℕ)
    (rest : List (Quantifier × ℕ)) (leaves : List (ℕ × T)) :
    mergeTree ((q, s) :: rest) leaves = mergeLayer q s (mergeTree rest leaves) := by
  rw [mergeTree, List.foldr_cons, ← mergeTree]

/-- `mergeLayer q s` commutes over a `flatMap` of fixed-length `s > 0` blocks. -/
theorem mergeLayer_flatMap {α T : Type*} [LinearOrder T] {q : Quantifier} {s : ℕ} (hs : 0 < s)
    (ys : List α) (f : α → List (ℕ × T)) (hf : ∀ y ∈ ys, (f y).length = s) :
    mergeLayer q s (ys.flatMap f) = ys.filterMap (fun y ↦ reduceChunk q (f y)) := by
  rw [mergeLayer, chunksOf_flatMap hs ys f hf, List.filterMap_map]
  rfl

/-- `mergeLayer q s` on a list of length `k * s` (`s > 0`) produces a list of length `k`. -/
theorem length_mergeLayer {T : Type*} [LinearOrder T] {q : Quantifier} {s k : ℕ} (hs : 0 < s)
    (rows : List (ℕ × T)) (hlen : rows.length = k * s) :
    (mergeLayer q s rows).length = k := by
  rw [mergeLayer]
  have hnonempty : ∀ c ∈ chunksOf s rows, (reduceChunk q c).isSome := by
    intro c hc
    have hc_ne : c ≠ [] := by
      clear hlen
      induction rows using WellFounded.induction
        (r := fun a b : List (ℕ × T) ↦ a.length < b.length) (measure List.length).wf with
      | h xs ih =>
          cases xs with
          | nil =>
              rw [chunksOf_nil] at hc
              cases hc
          | cons hd tl =>
              rw [chunksOf_cons_of_pos hs] at hc
              rw [List.mem_cons] at hc
              rcases hc with rfl | hrest
              · cases s with
                | zero => omega
                | succ s' => simp
              · exact ih _ (by simp; omega) hrest
    cases c with
    | nil => exact absurd rfl hc_ne
    | cons _ _ => simp [reduceChunk]
  have hfm : ((chunksOf s rows).filterMap (reduceChunk q)).length = (chunksOf s rows).length := by
    generalize chunksOf s rows = cs at hnonempty ⊢
    induction cs with
    | nil => simp
    | cons c cs ih =>
        have hc := hnonempty c List.mem_cons_self
        rcases Option.isSome_iff_exists.mp hc with ⟨v, hv⟩
        simp [hv, ih (fun c' hc' ↦ hnonempty c' (List.mem_cons_of_mem _ hc'))]
  rw [hfm, length_chunksOf hs rows hlen]

/-- Reducing `∏ s_i` leaf tuples across all expanded layers yields a singleton root list
`[(r_root, t_root)]` (`main.tex:656-658`). -/
theorem length_mergeTree {T : Type*} [LinearOrder T] {layers : List (Quantifier × ℕ)}
    (hpos : ∀ p ∈ layers, 0 < p.2) (leaves : List (ℕ × T))
    (hlen : leaves.length = (layers.map Prod.snd).prod) :
    (mergeTree layers leaves).length = 1 := by
  have haux : ∀ (ls : List (Quantifier × ℕ)) (k : ℕ) (xs : List (ℕ × T)),
      (∀ p ∈ ls, 0 < p.2) → xs.length = k * (ls.map Prod.snd).prod →
      (mergeTree ls xs).length = k := by
    intro ls
    induction ls with
    | nil =>
        intro k xs _ h
        simpa using h
    | cons hd tl ih =>
        intro k xs hp h
        rw [mergeTree_cons]
        have hlen_tl : xs.length = (k * hd.2) * (tl.map Prod.snd).prod := by
          simpa [Nat.mul_assoc] using h
        have htl := ih (k * hd.2) xs (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')) hlen_tl
        exact length_mergeLayer (hp hd List.mem_cons_self) _ htl
  exact haux layers 1 leaves hpos (by simpa using hlen)

/-- Every runtime produced by `mergeTree` is realized by an actual input leaf
(`main.tex:654-660`). -/
theorem mergeTree_time_mem_leaves {T : Type*} [LinearOrder T]
    (layers : List (Quantifier × ℕ)) (leaves : List (ℕ × T)) :
    ∀ res ∈ mergeTree layers leaves, ∃ l ∈ leaves, l.2 = res.2 := by
  induction layers with
  | nil =>
      intro res hres
      exact ⟨res, by simpa using hres, rfl⟩
  | cons hd tl ih =>
      intro res hres
      rw [mergeTree_cons, mergeLayer, List.mem_filterMap] at hres
      rcases hres with ⟨chunk, hchunk, hred⟩
      obtain ⟨p, hpchunk, hpeq⟩ := (reduceChunk_snd_spec hd.1 hred).1
      have hpmem : p ∈ mergeTree tl leaves := by
        have hmem_chunks : ∀ {s : ℕ} {xs : List (ℕ × T)} {c : List (ℕ × T)},
            c ∈ chunksOf s xs → ∀ x ∈ c, x ∈ xs := by
          intro s xs
          induction xs using WellFounded.induction
            (r := fun a b : List (ℕ × T) ↦ a.length < b.length) (measure List.length).wf with
          | h xs ihxs =>
              intro c hc x hx
              by_cases hs : 0 < s
              · cases xs with
                | nil => rw [chunksOf_nil] at hc; cases hc
                | cons a as =>
                    rw [chunksOf_cons_of_pos hs, List.mem_cons] at hc
                    rcases hc with rfl | hrest
                    · exact List.mem_of_mem_take hx
                    · exact List.mem_of_mem_drop (ihxs _ (by simp; omega) hrest x hx)
              · have hs0 : s = 0 := by omega
                subst hs0
                rw [chunksOf_zero] at hc
                cases hc
        exact hmem_chunks hchunk p hpchunk
      obtain ⟨l, hl, hleq⟩ := ih p hpmem
      exact ⟨l, hl, hleq.trans hpeq⟩

private theorem chunksOf_append {α : Type*} {s k : ℕ} (hs : 0 < s) (xs ys : List α)
    (hlen : xs.length = k * s) :
    chunksOf s (xs ++ ys) = chunksOf s xs ++ chunksOf s ys := by
  induction k generalizing xs with
  | zero =>
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil
      simp
  | succ k ih =>
      have hpos : 0 < xs.length := by
        have : 0 < (k + 1) * s := Nat.mul_pos (Nat.succ_pos k) hs
        omega
      cases xs with
      | nil => simp at hpos
      | cons x rest =>
          have hle : s ≤ (x :: rest).length := by
            simp only [List.length_cons] at hlen ⊢
            have : (k + 1) * s = k * s + s := by rw [Nat.add_mul, one_mul]
            omega
          rw [List.cons_append, chunksOf_cons_of_pos hs, chunksOf_cons_of_pos hs, List.cons_append]
          have htake : ((x :: rest) ++ ys).take s = (x :: rest).take s :=
            List.take_append_of_le_length hle
          have hdrop : ((x :: rest) ++ ys).drop s = (x :: rest).drop s ++ ys :=
            List.drop_append_of_le_length hle
          have hdroplen : ((x :: rest).drop s).length = k * s := by
            simp only [List.length_drop, List.length_cons]
            have : (k + 1) * s = k * s + s := by rw [Nat.add_mul, one_mul]
            simp only [List.length_cons] at hlen
            omega
          simp only [List.cons_append] at htake hdrop
          rw [htake, hdrop, ih _ hdroplen]

private theorem mergeLayer_append {T : Type*} [LinearOrder T] {q : Quantifier} {s k : ℕ}
    (hs : 0 < s) (xs ys : List (ℕ × T)) (hlen : xs.length = k * s) :
    mergeLayer q s (xs ++ ys) = mergeLayer q s xs ++ mergeLayer q s ys := by
  rw [mergeLayer, mergeLayer, mergeLayer, chunksOf_append hs xs ys hlen, List.filterMap_append]

private theorem mergeTree_append {T : Type*} [LinearOrder T]
    {layers : List (Quantifier × ℕ)} (hpos : ∀ p ∈ layers, 0 < p.2)
    (k : ℕ) (xs ys : List (ℕ × T)) (hlen : xs.length = k * (layers.map Prod.snd).prod) :
    mergeTree layers (xs ++ ys) = mergeTree layers xs ++ mergeTree layers ys := by
  induction layers generalizing k xs ys with
  | nil => simp
  | cons hd tl ih =>
      rw [mergeTree_cons, mergeTree_cons, mergeTree_cons]
      have hlen_tl : xs.length = (k * hd.2) * (tl.map Prod.snd).prod := by
        simpa [Nat.mul_assoc] using hlen
      have hpos_tl : ∀ p ∈ tl, 0 < p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
      rw [ih hpos_tl (k * hd.2) xs ys hlen_tl]
      have hxs_len : (mergeTree tl xs).length = k * hd.2 := by
        have haux : ∀ (ls : List (Quantifier × ℕ)) (m : ℕ) (zs : List (ℕ × T)),
            (∀ p ∈ ls, 0 < p.2) → zs.length = m * (ls.map Prod.snd).prod →
            (mergeTree ls zs).length = m := by
          intro ls
          induction ls with
          | nil => intro m zs _ h; simpa using h
          | cons a as iha =>
              intro m zs hp h
              rw [mergeTree_cons]
              have hm : zs.length = (m * a.2) * (as.map Prod.snd).prod := by
                simpa [Nat.mul_assoc] using h
              exact length_mergeLayer (hp a List.mem_cons_self) _
                (iha (m * a.2) zs (fun p hp' ↦ hp p (List.mem_cons_of_mem _ hp')) hm)
        exact haux tl (k * hd.2) xs hpos_tl hlen_tl
      exact mergeLayer_append (hpos hd List.mem_cons_self) _ _ hxs_len

private theorem mergeTree_flatMap {α T : Type*} [LinearOrder T]
    {layers : List (Quantifier × ℕ)} (hpos : ∀ p ∈ layers, 0 < p.2)
    (ys : List α) (f : α → List (ℕ × T))
    (hf : ∀ y ∈ ys, (f y).length = (layers.map Prod.snd).prod) :
    mergeTree layers (ys.flatMap f) = ys.flatMap (fun y ↦ mergeTree layers (f y)) := by
  induction ys with
  | nil =>
      clear hf
      simp only [List.flatMap_nil]
      induction layers with
      | nil => simp
      | cons hd tl ih =>
          rw [mergeTree_cons, ih (fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)), mergeLayer,
            chunksOf_nil, List.filterMap_nil]
  | cons y ys ih =>
      simp only [List.flatMap_cons]
      rw [mergeTree_append hpos 1 (f y) (ys.flatMap f) (by simpa using hf y List.mem_cons_self)]
      rw [ih (fun y' hy' ↦ hf y' (List.mem_cons_of_mem _ hy'))]

private theorem mergeLayer_of_length_eq {T : Type*} [LinearOrder T] {q : Quantifier} {s : ℕ}
    (hs : 0 < s) {xs : List (ℕ × T)} (hlen : xs.length = s) :
    mergeLayer q s xs = (reduceChunk q xs).toList := by
  cases xs with
  | nil =>
      simp at hlen
      omega
  | cons hd tl =>
      rw [mergeLayer, chunksOf_cons_of_pos hs]
      have htake : (hd :: tl).take s = hd :: tl := List.take_of_length_le (by omega)
      have hdrop : (hd :: tl).drop s = [] := List.drop_of_length_le (by omega)
      rw [htake, hdrop, chunksOf_nil, List.filterMap_cons, List.filterMap_nil]
      cases reduceChunk q (hd :: tl) <;> simp

private theorem mergeTree_offlineSplitAssignments_spec {V T : Type*} [DecidableEq V]
    [LinearOrder T] (splitQs restQs : List (AnnotatedQuantifier V))
    (hne_split : ∀ q ∈ splitQs, 0 < q.aeCount)
    (φ : CNF V)
    (leafFn : List (Literal V) → ℕ × T)
    (hres : ∀ lits ∈ offlineSplitAssignments splitQs,
      (leafFn lits).1 = IntSplitQBF.evalPrefix restQs (φ.restrictList lits)) :
    ∃ root : ℕ × T,
      mergeTree (splitQs.map (fun q ↦ (q.quant, q.aeCount)))
        ((offlineSplitAssignments splitQs).map leafFn) = [root] ∧
      root.1 = IntSplitQBF.evalPrefix (splitQs ++ restQs) φ := by
  induction splitQs generalizing φ leafFn with
  | nil =>
      simp only [List.map_nil, mergeTree_nil, List.nil_append, offlineSplitAssignments_nil,
        List.map_cons, List.map_nil]
      refine ⟨leafFn [], rfl, ?_⟩
      simpa using hres [] (by simp)
  | cons q qs ih =>
      have hpos_q : 0 < q.aeCount := hne_split q List.mem_cons_self
      have hne_qs : ∀ q' ∈ qs, 0 < q'.aeCount :=
        fun q' hq' ↦ hne_split q' (List.mem_cons_of_mem _ hq')
      have hpos_layers : ∀ p ∈ qs.map (fun q' ↦ (q'.quant, q'.aeCount)), 0 < p.2 := by
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨q', hq', rfl⟩
        exact hne_qs q' hq'
      have hprod_eq :
          ((qs.map (fun q' ↦ (q'.quant, q'.aeCount))).map Prod.snd).prod =
            intSplitSubproblems qs := by
        rw [intSplitSubproblems_eq_prod, List.map_map]
        rfl
      have hmap_eq :
          (offlineSplitAssignments (q :: qs)).map leafFn =
            (accountedBitLists q).flatMap (fun bs ↦
              (offlineSplitAssignments qs).map (fun lits ↦ leafFn (q.vars.zip bs ++ lits))) := by
        rw [offlineSplitAssignments_cons, List.map_flatMap]
        congr 1
        funext bs
        rw [List.map_map]
        rfl
      have hblock_len : ∀ bs ∈ accountedBitLists q,
          ((offlineSplitAssignments qs).map (fun lits ↦ leafFn (q.vars.zip bs ++ lits))).length =
            ((qs.map (fun q' ↦ (q'.quant, q'.aeCount))).map Prod.snd).prod := by
        intro bs _
        rw [List.length_map, length_offlineSplitAssignments, hprod_eq]
      have hchild : ∀ bs ∈ accountedBitLists q,
          ∃ r : ℕ × T,
            mergeTree (qs.map (fun q' ↦ (q'.quant, q'.aeCount)))
              ((offlineSplitAssignments qs).map (fun lits ↦ leafFn (q.vars.zip bs ++ lits))) =
              [r] ∧
            r.1 = IntSplitQBF.evalPrefix (qs ++ restQs) (φ.restrictList (q.vars.zip bs)) := by
        intro bs hbs
        refine ih hne_qs (φ.restrictList (q.vars.zip bs))
          (fun lits ↦ leafFn (q.vars.zip bs ++ lits)) ?_
        intro lits hlits
        have hmem : q.vars.zip bs ++ lits ∈ offlineSplitAssignments (q :: qs) := by
          rw [offlineSplitAssignments_cons, List.mem_flatMap]
          exact ⟨bs, hbs, List.mem_map.mpr ⟨lits, hlits, rfl⟩⟩
        rw [hres _ hmem]
        refine IntSplitQBF.evalPrefix_congr_matrix fun σ ↦ ?_
        clear hres hmem
        generalize q.vars.zip bs = a
        induction a generalizing φ with
        | nil => simp
        | cons l ls iha =>
            simp only [List.cons_append, CNF.restrictList_cons]
            exact iha (φ.restrict l.1 l.2)
      let children := (accountedBitLists q).flatMap (fun bs ↦
        mergeTree (qs.map (fun q' ↦ (q'.quant, q'.aeCount)))
          ((offlineSplitAssignments qs).map (fun lits ↦ leafFn (q.vars.zip bs ++ lits))))
      have htree_step :
          mergeTree ((q :: qs).map (fun q' ↦ (q'.quant, q'.aeCount)))
              ((offlineSplitAssignments (q :: qs)).map leafFn) =
            mergeLayer q.quant q.aeCount children := by
        rw [List.map_cons, mergeTree_cons, hmap_eq,
          mergeTree_flatMap hpos_layers (accountedBitLists q) _ hblock_len]
      have hchildren_len : children.length = q.aeCount := by
        rw [← length_accountedBitLists q]
        dsimp only [children]
        rw [List.length_flatMap]
        have hones :
            (accountedBitLists q).map (fun bs ↦
              (mergeTree (qs.map (fun q' ↦ (q'.quant, q'.aeCount)))
                ((offlineSplitAssignments qs).map
                  (fun lits ↦ leafFn (q.vars.zip bs ++ lits)))).length) =
              List.replicate (accountedBitLists q).length 1 := by
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.getElem_map, List.getElem_replicate]
            obtain ⟨r, hr, _⟩ := hchild _ (List.getElem_mem _)
            rw [hr]
            rfl
        rw [hones, List.sum_replicate, smul_eq_mul, mul_one]
      have hchildren_ne : children ≠ [] := by
        intro hnil
        rw [hnil, List.length_nil] at hchildren_len
        omega
      have hchildren_01 : ∀ p ∈ children, p.1 = 0 ∨ p.1 = 1 := by
        intro p hp
        dsimp only [children] at hp
        rw [List.mem_flatMap] at hp
        rcases hp with ⟨bs, hbs, hpmem⟩
        obtain ⟨r, hr, hrval⟩ := hchild bs hbs
        rw [hr, List.mem_singleton] at hpmem
        subst hpmem
        rw [hrval]
        exact IntSplitQBF.evalPrefix_eq_zero_or_one _ _
      have hmem_children_iff : ∀ p : ℕ × T, p ∈ children ↔
          ∃ bs ∈ accountedBitLists q,
            mergeTree (qs.map (fun q' ↦ (q'.quant, q'.aeCount)))
              ((offlineSplitAssignments qs).map (fun lits ↦ leafFn (q.vars.zip bs ++ lits))) =
              [p] := by
        intro p
        dsimp only [children]
        rw [List.mem_flatMap]
        constructor
        · rintro ⟨bs, hbs, hpmem⟩
          obtain ⟨r, hr, _⟩ := hchild bs hbs
          rw [hr, List.mem_singleton] at hpmem
          subst hpmem
          exact ⟨bs, hbs, hr⟩
        · rintro ⟨bs, hbs, hreq⟩
          exact ⟨bs, hbs, by rw [hreq]; simp⟩
      have hofFn_iff : ∀ (b : BitString q.vars.length),
          List.ofFn b ∈ accountedBitLists q ↔ b ∈ q.accountedBitVectors := by
        intro b
        rw [mem_accountedBitLists_iff, AnnotatedQuantifier.mem_accountedBitVectors]
        simp
      have htoBit : ∀ bs ∈ accountedBitLists q,
          ∃ b ∈ q.accountedBitVectors, List.ofFn b = bs := by
        intro bs hbs
        have hlen_bs := (mem_accountedBitLists_iff q bs).mp hbs
        let b : BitString q.vars.length := fun i ↦ bs[i.val]'(by omega)
        have hlist : List.ofFn b = bs := by
          apply List.ext_getElem
          · simp [hlen_bs.1]
          · intro i h₁ h₂
            simp [b]
        refine ⟨b, ?_, hlist⟩
        rw [AnnotatedQuantifier.mem_accountedBitVectors, hlist]
        exact hlen_bs.2
      rw [htree_step, mergeLayer_of_length_eq hpos_q hchildren_len]
      rcases q with ⟨quant, xs, c⟩
      cases quant with
      | ex =>
          obtain ⟨root, hred, hroot_iff⟩ :=
            reduceChunk_ex_fst_eq_one_iff hchildren_ne hchildren_01
          refine ⟨root, by simp [hred], ?_⟩
          have hroot01 := reduceChunk_fst_eq_zero_or_one .ex hchildren_01 hred
          have heval01 := IntSplitQBF.evalPrefix_eq_zero_or_one
            (⟨.ex, xs, c⟩ :: (qs ++ restQs)) φ
          have hiff : root.1 = 1 ↔
              IntSplitQBF.evalPrefix (⟨.ex, xs, c⟩ :: (qs ++ restQs)) φ = 1 := by
            rw [hroot_iff, IntSplitQBF.evalPrefix_cons_ex_eq_one_iff]
            constructor
            · rintro ⟨p, hp, hp1⟩
              obtain ⟨bs, hbs, hpeq⟩ := (hmem_children_iff p).mp hp
              obtain ⟨r, hr, hrval⟩ := hchild bs hbs
              have hpr : p = r := by
                have := hpeq.symm.trans hr
                injection this
              subst hpr
              obtain ⟨b, hb, hlist⟩ := htoBit bs hbs
              exact ⟨b, hb, by rw [hlist, ← hrval]; exact hp1⟩
            · rintro ⟨b, hb, hval⟩
              have hbs : List.ofFn b ∈ accountedBitLists ⟨.ex, xs, c⟩ := (hofFn_iff b).mpr hb
              obtain ⟨r, hr, hrval⟩ := hchild (List.ofFn b) hbs
              refine ⟨r, (hmem_children_iff r).mpr ⟨List.ofFn b, hbs, hr⟩, ?_⟩
              rw [hrval]
              exact hval
          rcases hroot01 with h | h <;> rcases heval01 with e | e <;>
            simp [h, e] at hiff ⊢
      | all =>
          obtain ⟨root, hred, hroot_iff⟩ :=
            reduceChunk_all_fst_eq_one_iff hchildren_ne hchildren_01
          refine ⟨root, by simp [hred], ?_⟩
          have hroot01 := reduceChunk_fst_eq_zero_or_one .all hchildren_01 hred
          have heval01 := IntSplitQBF.evalPrefix_eq_zero_or_one
            (⟨.all, xs, c⟩ :: (qs ++ restQs)) φ
          have hiff : root.1 = 1 ↔
              IntSplitQBF.evalPrefix (⟨.all, xs, c⟩ :: (qs ++ restQs)) φ = 1 := by
            rw [hroot_iff, IntSplitQBF.evalPrefix_cons_all_eq_one_iff]
            constructor
            · intro hall b hb
              have hbs : List.ofFn b ∈ accountedBitLists ⟨.all, xs, c⟩ := (hofFn_iff b).mpr hb
              obtain ⟨r, hr, hrval⟩ := hchild (List.ofFn b) hbs
              have hr1 := hall r ((hmem_children_iff r).mpr ⟨List.ofFn b, hbs, hr⟩)
              rw [← hrval]
              exact hr1
            · intro hall p hp
              obtain ⟨bs, hbs, hpeq⟩ := (hmem_children_iff p).mp hp
              obtain ⟨r, hr, hrval⟩ := hchild bs hbs
              have hpr : p = r := by
                have := hpeq.symm.trans hr
                injection this
              subst hpr
              obtain ⟨b, hb, hlist⟩ := htoBit bs hbs
              rw [hrval, ← hlist]
              exact hall b hb
          rcases hroot01 with h | h <;> rcases heval01 with e | e <;>
            simp [h, e] at hiff ⊢

/-- **End-to-End Soundness of Offline Splitting and Bottom-Up Tree Merging**
(Sections 4–5, `main.tex:592-602, 628-660`):
for any well-formed `Φ : IntSplitQBF V` with `NonemptyAccounted Φ`, any splitting depth `d`,
and any leaf runtime assignment `time : IntSplitQBF V → T`, evaluating every sub-problem
generated by `offlineSplit Φ d` and reducing bottom-up with `mergeTree (offlineSplitLayers Φ d)`
produces a singleton `[root]` whose result code `root.1` equals `Φ.eval` and whose runtime
`root.2` is realized by one of the sub-problem leaves. -/
theorem offlineSplit_merge_sound {V T : Type*} [DecidableEq V] [LinearOrder T]
    {Φ : IntSplitQBF V} (hwf : Φ.WellFormed) (hne : Φ.NonemptyAccounted)
    (d : ℕ) (time : IntSplitQBF V → T) :
    ∃ root : ℕ × T,
      mergeTree (offlineSplitLayers Φ d)
        ((offlineSplit Φ d).map fun sub ↦ (sub.eval, time sub)) = [root] ∧
      root.1 = Φ.eval ∧
      ∃ sub ∈ offlineSplit Φ d, time sub = root.2 := by
  let Φs := Φ.sortByEfficiency
  let splitQs := takeByDepth d Φs.qprefix
  let restQs := dropByDepth d Φs.qprefix
  have hwf_s : Φs.WellFormed := IntSplitQBF.wellFormed_sortByEfficiency hwf
  have hne_s : Φs.NonemptyAccounted := IntSplitQBF.nonemptyAccounted_sortByEfficiency hne
  have hpart : splitQs ++ restQs = Φs.qprefix := takeByDepth_append_dropByDepth d Φs.qprefix
  have hnd_s : ((splitQs ++ restQs).flatMap AnnotatedQuantifier.vars).Nodup := by
    rw [IntSplitQBF.wellFormed_iff] at hwf_s
    rw [hpart]
    simpa [IntSplitQBF.boundVars_eq] using hwf_s.2.1
  have hne_split : ∀ q ∈ splitQs, 0 < q.aeCount := by
    rw [IntSplitQBF.nonemptyAccounted_iff] at hne_s
    intro q hq
    exact hne_s q (by rw [← hpart]; exact List.mem_append_left _ hq)
  have hne_rest : ∀ q ∈ restQs, 0 < q.aeCount := by
    rw [IntSplitQBF.nonemptyAccounted_iff] at hne_s
    intro q hq
    exact hne_s q (by rw [← hpart]; exact List.mem_append_right _ hq)
  let mkSub : List (Literal V) → IntSplitQBF V := fun lits ↦
    ⟨splitQs.map (fun q ↦ ⟨.ex, q.vars, .top⟩) ++ restQs, Φs.matrix ++ assumptionClauses lits⟩
  have hleaf_eq :
      (offlineSplit Φ d).map (fun sub ↦ (sub.eval, time sub)) =
        (offlineSplitAssignments splitQs).map
          (fun lits ↦ ((mkSub lits).eval, time (mkSub lits))) := by
    rw [offlineSplit, List.map_map]
    rfl
  obtain ⟨root, hmerge, hroot1⟩ :=
    mergeTree_offlineSplitAssignments_spec splitQs restQs hne_split Φs.matrix
      (fun lits ↦ ((mkSub lits).eval, time (mkSub lits))) (by
        intro lits hlits
        dsimp only [mkSub]
        rw [IntSplitQBF.eval_eq_evalPrefix]
        exact evalPrefix_unitClause_prefix_eq_restrict splitQs restQs lits hnd_s hne_rest
          (map_fst_mem_offlineSplitAssignments hlits) Φs.matrix)
  have hnd_orig : Φ.boundVars.Nodup := (IntSplitQBF.wellFormed_iff Φ).mp hwf |>.2.1
  have heval_eq : IntSplitQBF.evalPrefix (splitQs ++ restQs) Φs.matrix = Φ.eval := by
    rw [hpart, ← IntSplitQBF.eval_eq_evalPrefix, IntSplitQBF.eval_sortByEfficiency hnd_orig]
  have hmerge' :
      mergeTree (offlineSplitLayers Φ d)
        ((offlineSplit Φ d).map fun sub ↦ (sub.eval, time sub)) = [root] := by
    rw [hleaf_eq]
    exact hmerge
  have htime : ∃ sub ∈ offlineSplit Φ d, time sub = root.2 := by
    have hmem_leaf := mergeTree_time_mem_leaves (offlineSplitLayers Φ d)
      ((offlineSplit Φ d).map fun sub ↦ (sub.eval, time sub)) root (by rw [hmerge']; simp)
    rcases hmem_leaf with ⟨l, hl, hleq⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨sub, hsub, rfl⟩
    exact ⟨sub, hsub, hleq⟩
  exact ⟨root, hmerge', hroot1.trans heval_eq, htime⟩

/-- **End-to-End Soundness under Assumption 1 (`CorrectIntSplits`)**:
when the int-split annotations are correct, offline splitting followed by bottom-up tree merging
decides the exact truth value of the underlying unconstrained `Cslib.Logic.PL.QBF` formula
(`main.tex:343-350, 628-660`). -/
theorem offlineSplit_merge_sound_of_correct {V T : Type*} [DecidableEq V] [LinearOrder T]
    {Φ : IntSplitQBF V} (hwf : Φ.WellFormed) (hne : Φ.NonemptyAccounted)
    (hcorr : Φ.CorrectIntSplits) (d : ℕ) (time : IntSplitQBF V → T) (σ : V → Bool) :
    ∃ root : ℕ × T,
      mergeTree (offlineSplitLayers Φ d)
        ((offlineSplit Φ d).map fun sub ↦ (sub.eval, time sub)) = [root] ∧
      (root.1 = 1 ↔ Φ.toQBF.eval σ = true) := by
  obtain ⟨root, hmerge, hroot1, _⟩ := offlineSplit_merge_sound hwf hne d time
  exact ⟨root, hmerge, by
    rw [hroot1]
    exact IntSplitQBF.eval_eq_one_iff_toQBF_of_correct hwf hcorr σ⟩

end Merging

end Papers.arxiv_2304_08308
