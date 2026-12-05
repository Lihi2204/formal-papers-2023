module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.GuardedQP
public import Papers.arxiv_2310_04118.Complexity

import Mathlib.Tactic.Linarith

/-!
# CQ Splitting, Atomic Reduction, Atom-Splitting, and Cartesian Product Decomposition

This module formalizes the splitting and atomic-reduction machinery of Appendix B
(`def:split`, `def:atom-consistent`, `claim:equal-after-reduction`,
`claim:cq-is-cart-prod-on-consistent-db`) of `arXiv:2310.04118`:

- **Self-join counterexample & sharp repairs (`claim:equal-after-reduction`)**: naive
  `CQ.atomicReduce` fails on `H(x,y) ← R(x) ∧ R(y) ∧ x ≤ c`
  (`atomicReduction_selfJoin_counterexample`); we prove `claim_equal_after_reduction` for
  self-join-free CQs AND the unconditional atom-splitting repair (`CQ.atomSplit`,
  `CQ.atomSplitReduce`, `CQ.atomSplit_eval_eq`, `CQ.atomSplit_isFreeConnex_iff`,
  `CQ.atomSplit_isQHierarchical_iff`) valid for all CQs.
- **Cartesian product decomposition (`claim_cq_is_cart_prod_on_consistent_db`)**: on any atomically
  consistent database `db`, `⌈Q⌉_db(ν) = ⌈Qrel⌉_db(ν) * ⌈Qineq⌉_db(ν)`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. `FOFormula` and `CQ.atomsFormula` Evaluation Helpers -/

section EvalHelpers

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

private theorem list_perm_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter fun x => !p x) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans List.perm_middle.symm
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons a

omit [DecidableEq R] [DecidableEq C] in
private theorem mem_foldr_vars {arity : R → ℕ} {l : List (CQAtom arity C)} {v : Var} :
    v ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, v ∈ a.vars := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

public theorem CQ.eval_atomsFormula_eq_prod (db : Database K Voc)
    {as : List (CQAtom arity C)} (hne : as ≠ []) (ν : Var → ℕ+) :
    (CQ.atomsFormula as).eval db ν = (as.map fun a => a.eval db ν).prod := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a <;> simp [CQAtom.toFormula_eq, CQAtom.eval_eq]
    | cons b bs =>
      have ih' := ih (List.cons_ne_nil b bs)
      simp only [CQ.atomsFormula_cons_cons, FOFormula.eval_and,
        List.map_cons, List.prod_cons, ih']
      cases a <;> rfl

public theorem CQ.eval_atomsFormula_perm (db : Database K Voc)
    {as₁ as₂ : List (CQAtom arity C)} (hne₁ : as₁ ≠ []) (hp : as₁.Perm as₂) (ν : Var → ℕ+) :
    (CQ.atomsFormula as₁).eval db ν = (CQ.atomsFormula as₂).eval db ν := by
  have hne₂ : as₂ ≠ [] := fun h => hne₁ (by rw [h] at hp; exact hp.eq_nil)
  rw [CQ.eval_atomsFormula_eq_prod db hne₁, CQ.eval_atomsFormula_eq_prod db hne₂]
  exact (hp.map _).prod_eq

public theorem FOFormula.eval_ex_comm (db : Database K Voc) {φ : FOFormula arity C}
    (hsafe : φ.IsSafe) (x y : Var) (ν : Var → ℕ+) :
    FOFormula.eval db (.ex x (.ex y φ)) ν = FOFormula.eval db (.ex y (.ex x φ)) ν := by
  by_cases hxy : x = y
  · subst hxy; rfl
  have hsy : (FOFormula.ex y φ).IsSafe := hsafe
  have hsx : (FOFormula.ex x φ).IsSafe := hsafe
  by_cases hx : x ∈ φ.freeVars <;> by_cases hy : y ∈ φ.freeVars
  · have hx' : x ∈ (FOFormula.ex y φ).freeVars := Finset.mem_erase.mpr ⟨hxy, hx⟩
    have hy' : y ∈ (FOFormula.ex x φ).freeVars := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    rw [FOFormula.eval_ex_eq_sum db hsy hx', FOFormula.eval_ex_eq_sum db hsx hy']
    simp_rw [FOFormula.eval_ex_eq_sum db hsafe hy, FOFormula.eval_ex_eq_sum db hsafe hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hupd : Function.update (Function.update ν x (Nat.succPNat b.val)) y (Nat.succPNat a.val) =
        Function.update (Function.update ν y (Nat.succPNat a.val)) x (Nat.succPNat b.val) :=
      Function.update_comm hxy _ _ _
    exact congrArg (FOFormula.eval db φ) hupd
  · have hx' : x ∈ (FOFormula.ex y φ).freeVars := Finset.mem_erase.mpr ⟨hxy, hx⟩
    have hy' : y ∉ (FOFormula.ex x φ).freeVars := fun h => hy (Finset.mem_erase.mp h).2
    rw [FOFormula.eval_ex_eq_sum db hsy hx']
    have hrhs : FOFormula.eval db (.ex y (.ex x φ)) ν = FOFormula.eval db (.ex x φ) ν := by
      simp only [
        FOFormula.eval_ex, hy', ↓reduceIte]
    rw [hrhs, FOFormula.eval_ex_eq_sum db hsafe hx]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [
      FOFormula.eval_ex, hy, ↓reduceIte]
  · have hx' : x ∉ (FOFormula.ex y φ).freeVars := fun h => hx (Finset.mem_erase.mp h).2
    have hy' : y ∈ (FOFormula.ex x φ).freeVars := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
    rw [FOFormula.eval_ex_eq_sum db hsx hy']
    have hlhs : FOFormula.eval db (.ex x (.ex y φ)) ν = FOFormula.eval db (.ex y φ) ν := by
      simp only [
        FOFormula.eval_ex, hx', ↓reduceIte]
    rw [hlhs, FOFormula.eval_ex_eq_sum db hsafe hy]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [
      FOFormula.eval_ex, hx, ↓reduceIte]
  · have hx' : x ∉ (FOFormula.ex y φ).freeVars := fun h => hx (Finset.mem_erase.mp h).2
    have hy' : y ∉ (FOFormula.ex x φ).freeVars := fun h => hy (Finset.mem_erase.mp h).2
    simp only [
      FOFormula.eval_ex, hx, hy, hx', hy', ↓reduceIte]

public theorem FOFormula.eval_exList_append (db : Database K Voc) (ys₁ ys₂ : List Var)
    (φ : FOFormula arity C) (ν : Var → ℕ+) :
    FOFormula.eval db (FOFormula.exList (ys₁ ++ ys₂) φ) ν =
      FOFormula.eval db (FOFormula.exList ys₁ (FOFormula.exList ys₂ φ)) ν := by
  induction ys₁ generalizing ν with
  | nil => rfl
  | cons y ys ih =>
    have hfv : (FOFormula.exList (ys ++ ys₂) φ).freeVars =
        (FOFormula.exList ys (FOFormula.exList ys₂ φ)).freeVars := by
      simp only [FOFormula.exList_freeVars]
      ext z; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_append]; tauto
    simp only [List.cons_append, FOFormula.exList_cons]
    rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv]
    split_ifs
    · exact finsum_congr fun d => ih _
    · exact ih ν

public theorem FOFormula.eval_exList_filter_freeVars (db : Database K Voc)
    (ys : List Var) (φ : FOFormula arity C) (ν : Var → ℕ+) :
    (FOFormula.exList ys φ).eval db ν =
      (FOFormula.exList (ys.filter fun y => y ∈ φ.freeVars) φ).eval db ν := by
  induction ys generalizing ν with
  | nil => rfl
  | cons y rest ih =>
    by_cases hy : y ∈ φ.freeVars
    · simp only [List.filter_cons, decide_eq_true hy, ↓reduceIte, FOFormula.exList_cons]
      have hfv' : (FOFormula.exList rest φ).freeVars =
          (FOFormula.exList (rest.filter fun z => z ∈ φ.freeVars) φ).freeVars := by
        simp only [FOFormula.exList_freeVars]
        ext z; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        tauto
      rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv']
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih ν
    · simp only [List.filter_cons, decide_eq_false hy, Bool.false_eq_true, ↓reduceIte,
        FOFormula.exList_cons]
      have hy' : y ∉ (FOFormula.exList rest φ).freeVars := by
        rw [FOFormula.exList_freeVars]; intro h; exact hy (Finset.mem_sdiff.mp h).1
      simp only [
        FOFormula.eval_ex, hy', ↓reduceIte]
      exact ih ν

public theorem FOFormula.eval_exList_congr_toFinset (db : Database K Voc) {φ : FOFormula arity C}
    (hsafe : φ.IsSafe) {ys₁ ys₂ : List Var} (heq : ys₁.toFinset = ys₂.toFinset) (ν : Var → ℕ+) :
    FOFormula.eval db (FOFormula.exList ys₁ φ) ν =
      FOFormula.eval db (FOFormula.exList ys₂ φ) ν := by
  have hdedup : ∀ ys : List Var, ∀ μ, FOFormula.eval db (FOFormula.exList ys φ) μ =
        FOFormula.eval db (FOFormula.exList ys.dedup φ) μ := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y rest ih =>
      intro μ
      by_cases hmem : y ∈ rest
      · rw [List.dedup_cons_of_mem hmem]
        have hfv : y ∉ (FOFormula.exList rest φ).freeVars := by
          rw [FOFormula.exList_freeVars]
          simp [List.mem_toFinset, hmem]
        simp only [FOFormula.exList_cons, FOFormula.eval_ex, hfv, ↓reduceIte]
        exact ih μ
      · rw [List.dedup_cons_of_notMem hmem]
        have hfv : (FOFormula.exList rest φ).freeVars =
            (FOFormula.exList rest.dedup φ).freeVars := by
          simp only [FOFormula.exList_freeVars, List.toFinset_dedup]
        simp only [FOFormula.exList_cons]
        rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv]
        split_ifs
        · exact finsum_congr fun d => ih _
        · exact ih μ
  have hperm : ∀ {l₁ l₂ : List Var}, l₁.Perm l₂ → ∀ μ, FOFormula.eval db (FOFormula.exList l₁ φ) μ =
        FOFormula.eval db (FOFormula.exList l₂ φ) μ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => intro _; rfl
    | cons x _ ih =>
      rename_i l₁' l₂' hp'
      intro μ
      have htf : l₁'.toFinset = l₂'.toFinset := by
        ext z; simp only [List.mem_toFinset]; exact hp'.mem_iff
      have hfv : (FOFormula.exList l₁' φ).freeVars = (FOFormula.exList l₂' φ).freeVars := by
        simp only [FOFormula.exList_freeVars, htf]
      simp only [FOFormula.exList_cons]
      rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv]
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
    | swap x y l =>
      intro μ
      simp only [FOFormula.exList_cons]
      exact FOFormula.eval_ex_comm db (FOFormula.exList_isSafe hsafe) y x μ
    | trans _ _ ih₁ ih₂ => intro μ; exact (ih₁ μ).trans (ih₂ μ)
  rw [hdedup ys₁ ν, hdedup ys₂ ν]
  have hp : ys₁.dedup.Perm ys₂.dedup := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_dedup ys₁) (List.nodup_dedup ys₂)]
    intro z
    rw [List.mem_dedup, List.mem_dedup, ← List.mem_toFinset, ← List.mem_toFinset, heq]
  exact hperm hp ν

private theorem eval_ex_and_left_split (db : Database K Voc) {φ₁ φ₂ : FOFormula arity C}
    (hs₁ : φ₁.IsSafe) (hs₂ : φ₂.IsSafe) {x : Var} (hx : x ∉ φ₂.freeVars) (ν : Var → ℕ+) :
    FOFormula.eval db (.ex x (.and φ₁ φ₂)) ν =
      FOFormula.eval db (.ex x φ₁) ν * FOFormula.eval db φ₂ ν := by
  have hs12 : (FOFormula.and φ₁ φ₂).IsSafe := ⟨hs₁, hs₂⟩
  by_cases hx₁ : x ∈ φ₁.freeVars
  · have hxu : x ∈ (FOFormula.and φ₁ φ₂).freeVars := Finset.mem_union_left _ hx₁
    rw [FOFormula.eval_ex_eq_sum db hs12 hxu, FOFormula.eval_ex_eq_sum db hs₁ hx₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [FOFormula.eval_and]
    congr 1
    exact FOFormula.eval_congr db fun z hz =>
      Function.update_of_ne (fun h : z = x => hx (h ▸ hz)) _ _
  · have hxu : x ∉ (FOFormula.and φ₁ φ₂).freeVars := by
      simp only [FOFormula.freeVars_and, Finset.mem_union, not_or]; exact ⟨hx₁, hx⟩
    simp only [FOFormula.eval_and, FOFormula.eval_ex, hxu, hx₁, ↓reduceIte]

private theorem eval_ex_and_right_split (db : Database K Voc) {φ₁ φ₂ : FOFormula arity C}
    (hs₁ : φ₁.IsSafe) (hs₂ : φ₂.IsSafe) {x : Var} (hx : x ∉ φ₁.freeVars) (ν : Var → ℕ+) :
    FOFormula.eval db (.ex x (.and φ₁ φ₂)) ν =
      FOFormula.eval db φ₁ ν * FOFormula.eval db (.ex x φ₂) ν := by
  have hs12 : (FOFormula.and φ₁ φ₂).IsSafe := ⟨hs₁, hs₂⟩
  by_cases hx₂ : x ∈ φ₂.freeVars
  · have hxu : x ∈ (FOFormula.and φ₁ φ₂).freeVars := Finset.mem_union_right _ hx₂
    rw [FOFormula.eval_ex_eq_sum db hs12 hxu, FOFormula.eval_ex_eq_sum db hs₂ hx₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [FOFormula.eval_and]
    congr 1
    exact FOFormula.eval_congr db fun z hz =>
      Function.update_of_ne (fun h : z = x => hx (h ▸ hz)) _ _
  · have hxu : x ∉ (FOFormula.and φ₁ φ₂).freeVars := by
      simp only [FOFormula.freeVars_and, Finset.mem_union, not_or]; exact ⟨hx, hx₂⟩
    simp only [FOFormula.eval_and, FOFormula.eval_ex, hxu, hx₂, ↓reduceIte]

public theorem FOFormula.eval_exList_and_disjoint (db : Database K Voc) {φ₁ φ₂ : FOFormula arity C}
    (hs₁ : φ₁.IsSafe) (hs₂ : φ₂.IsSafe) {ys₁ ys₂ : List Var}
    (h1 : ∀ y ∈ ys₁, y ∉ φ₂.freeVars) (h2 : ∀ y ∈ ys₂, y ∉ φ₁.freeVars) (ν : Var → ℕ+) :
    FOFormula.eval db (FOFormula.exList (ys₁ ++ ys₂) (.and φ₁ φ₂)) ν =
      FOFormula.eval db (FOFormula.exList ys₁ φ₁) ν *
        FOFormula.eval db (FOFormula.exList ys₂ φ₂) ν := by
  have hleft : ∀ (l : List Var) (ψ₁ ψ₂ : FOFormula arity C),
      ψ₁.IsSafe → ψ₂.IsSafe → (∀ y ∈ l, y ∉ ψ₂.freeVars) → ∀ μ,
      FOFormula.eval db (FOFormula.exList l (.and ψ₁ ψ₂)) μ =
        FOFormula.eval db (FOFormula.exList l ψ₁) μ * FOFormula.eval db ψ₂ μ := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _; rfl
    | cons y rest ih =>
      intro ψ₁ ψ₂ hs₁' hs₂' hnot μ
      have hy : y ∉ ψ₂.freeVars := hnot y List.mem_cons_self
      have hrest : ∀ z ∈ rest, z ∉ ψ₂.freeVars :=
        fun z hz => hnot z (List.mem_cons_of_mem y hz)
      have hfv_eq : (FOFormula.exList rest (.and ψ₁ ψ₂)).freeVars =
          (FOFormula.and (FOFormula.exList rest ψ₁) ψ₂).freeVars := by
        simp only [FOFormula.exList_freeVars, FOFormula.freeVars_and]
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨h1 | h2, hnr⟩
          · exact Or.inl ⟨h1, hnr⟩
          · exact Or.inr h2
        · rintro (⟨h1, hnr⟩ | h2)
          · exact ⟨Or.inl h1, hnr⟩
          · exact ⟨Or.inr h2, fun h => hrest z h h2⟩
      have hstep : FOFormula.eval db (.ex y (FOFormula.exList rest (.and ψ₁ ψ₂))) μ =
          FOFormula.eval db (.ex y (.and (FOFormula.exList rest ψ₁) ψ₂)) μ := by
        rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv_eq]
        split_ifs
        · exact finsum_congr fun d => ih ψ₁ ψ₂ hs₁' hs₂' hrest _
        · exact ih ψ₁ ψ₂ hs₁' hs₂' hrest μ
      rw [FOFormula.exList_cons, hstep,
        eval_ex_and_left_split db (FOFormula.exList_isSafe hs₁') hs₂' hy μ]; rfl
  have hright : ∀ (l : List Var) (ψ₁ ψ₂ : FOFormula arity C),
      ψ₁.IsSafe → ψ₂.IsSafe → (∀ y ∈ l, y ∉ ψ₁.freeVars) → ∀ μ,
      FOFormula.eval db (FOFormula.exList l (.and ψ₁ ψ₂)) μ =
        FOFormula.eval db ψ₁ μ * FOFormula.eval db (FOFormula.exList l ψ₂) μ := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ _; rfl
    | cons y rest ih =>
      intro ψ₁ ψ₂ hs₁' hs₂' hnot μ
      have hy : y ∉ ψ₁.freeVars := hnot y List.mem_cons_self
      have hrest : ∀ z ∈ rest, z ∉ ψ₁.freeVars :=
        fun z hz => hnot z (List.mem_cons_of_mem y hz)
      have hfv_eq : (FOFormula.exList rest (.and ψ₁ ψ₂)).freeVars =
          (FOFormula.and ψ₁ (FOFormula.exList rest ψ₂)).freeVars := by
        simp only [FOFormula.exList_freeVars, FOFormula.freeVars_and]
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨h1 | h2, hnr⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hnr⟩
        · rintro (h1 | ⟨h2, hnr⟩)
          · exact ⟨Or.inl h1, fun h => hrest z h h1⟩
          · exact ⟨Or.inr h2, hnr⟩
      have hstep : FOFormula.eval db (.ex y (FOFormula.exList rest (.and ψ₁ ψ₂))) μ =
          FOFormula.eval db (.ex y (.and ψ₁ (FOFormula.exList rest ψ₂))) μ := by
        rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv_eq]
        split_ifs
        · exact finsum_congr fun d => ih ψ₁ ψ₂ hs₁' hs₂' hrest _
        · exact ih ψ₁ ψ₂ hs₁' hs₂' hrest μ
      rw [FOFormula.exList_cons, hstep,
        eval_ex_and_right_split db hs₁' (FOFormula.exList_isSafe hs₂') hy μ]; rfl
  rw [FOFormula.eval_exList_append db ys₁ ys₂]
  have hfv_mid : (FOFormula.exList ys₂ (.and φ₁ φ₂)).freeVars =
      (FOFormula.and φ₁ (FOFormula.exList ys₂ φ₂)).freeVars := by
    simp only [FOFormula.exList_freeVars, FOFormula.freeVars_and]
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨h1 | h2, hnr⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h2, hnr⟩
    · rintro (h1 | ⟨h2, hnr⟩)
      · exact ⟨Or.inl h1, fun h => h2 z h h1⟩
      · exact ⟨Or.inr h2, hnr⟩
  have hrep : ∀ l : List Var, ∀ μ,
      FOFormula.eval db (FOFormula.exList l (FOFormula.exList ys₂ (.and φ₁ φ₂))) μ =
        FOFormula.eval db (FOFormula.exList l (.and φ₁ (FOFormula.exList ys₂ φ₂))) μ := by
    intro l
    induction l with
    | nil => intro μ; exact hright ys₂ φ₁ φ₂ hs₁ hs₂ h2 μ
    | cons y rest ih =>
      intro μ
      have hfv : (FOFormula.exList rest (FOFormula.exList ys₂ (.and φ₁ φ₂))).freeVars =
          (FOFormula.exList rest (.and φ₁ (FOFormula.exList ys₂ φ₂))).freeVars := by
        simp only [FOFormula.exList_freeVars, hfv_mid]
      simp only [FOFormula.exList_cons]
      rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv]
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
  rw [hrep ys₁ ν]
  refine hleft ys₁ φ₁ (FOFormula.exList ys₂ φ₂) hs₁ (FOFormula.exList_isSafe hs₂) ?_ ν
  intro y hy hmem
  rw [FOFormula.exList_freeVars] at hmem
  exact h1 y hy (Finset.mem_sdiff.mp hmem).1
end EvalHelpers

/-! ## 2. CQ Splitting (`def:split`) & Pure-Inequality CQs -/

section SplitDefs

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- A CQ whose body consists solely of inequality atoms (no relational atoms). -/
@[expose] public def CQ.HasOnlyIneq (Q : CQ arity C Voc) : Prop :=
  ∀ a ∈ Q.atoms, a.isRel = false

/-- Uncovered inequality atoms of a CQ `Q`. -/
@[expose] public noncomputable def CQ.uncoveredIneqs (Q : CQ arity C Voc) : List (CQAtom arity C) :=
  Q.atoms.filter fun a =>
    match a with
    | .rel _ _ => false
    | .le x _ => @decide (¬ Q.IsCoveredVar x) (Classical.propDecidable _)

/-- The inequality part `Q_ineq` of `Split(Q) = (Q_rel, Q_ineq)` (`def:split`). -/
@[expose] public def IsIneqPart (Q Qineq : CQ arity C Voc) : Prop :=
  Qineq.HasOnlyIneq ∧
  (∀ x : Var, x ∈ Qineq.freeVars ↔ x ∈ Q.freeVars ∧ ¬ Q.IsCoveredVar x) ∧
  ((Q.uncoveredIneqs ≠ [] ∧ Qineq.atoms.Perm Q.uncoveredIneqs) ∨
   (Q.uncoveredIneqs = [] ∧ ∀ a ∈ Qineq.atoms, ∃ x, a = .le x .one))
end SplitDefs

/-! ## 3. Atomic Reduction: Self-Join Counterexample & Repairs (`claim:equal-after-reduction`) -/

section AtomicReduction

/-- **Compiling Counterexample to naive `claim:equal-after-reduction` on self-joins**:
Consider `Q : H(x, y) ← R(x) ∧ R(y) ∧ x ≤ c` over `Voc = ({R}, {1, c})` and `K = ℕ`, on `db` with
`db(c) = 1` and `R^db = {1 ↦ 1, 2 ↦ 1}`.
- On `db`, `(1, 2)` satisfies `R(1) ∧ R(2) ∧ 1 ≤ 1`, so `Q.evalHead db (1, 2) = 1 ≠ 0`.
- Naive `Q.atomicReduce db` removes `2` from `R` (failing `R(x) ∧ x ≤ c`), so
  `Q.evalHead (Q.atomicReduce db) (1, 2) = 0 ≠ 1`. -/
public theorem atomicReduction_selfJoin_counterexample :
    ∃ (R C : Type) (arity : R → ℕ) (_ : DecidableEq R) (_ : DecidableEq C)
      (Voc : Vocab arity C) (Q : CQ arity C Voc) (db : Database ℕ Voc),
      Q.ansEnum db ≠ Q.ansEnum (Q.atomicReduce db) := by
  let arity : Bool → ℕ := fun b => if b then 2 else 1
  let Voc : Vocab arity Unit :=
    { rels := {false}
      consts := {.one, .sym ()}
      one_mem := by simp }
  let Q : CQ arity Unit Voc :=
    { head := true
      head_not_mem := by simp [Voc]
      headVars := fun i => if i.val = 0 then 0 else 1
      boundVars := []
      atoms := [.rel false (fun _ => 0), .rel false (fun _ => 1), .le 0 (.sym ())]
      atoms_nonempty := by simp
      atoms_overVoc := by
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> simp [CQAtom.OverVoc_eq, Voc]
      headVars_eq_free := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, List.toFinset_nil,
          Finset.sdiff_empty, List.foldr_cons, List.foldr_nil, CQAtom.vars_eq, Finset.union_empty,
          Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [arity]
        · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl)
          · exact ⟨⟨0, by decide⟩, rfl⟩
          · exact ⟨⟨1, by decide⟩, rfl⟩
          · exact ⟨⟨0, by decide⟩, rfl⟩ }
  let d1 : Fin (arity false) → ℕ+ := fun _ => 1
  let d2 : Fin (arity false) → ℕ+ := fun _ => 2
  let db : Database ℕ Voc :=
    { constVal := fun _ _ => 1
      constVal_one := rfl
      relVal := fun r hr =>
        have hr' : r = false := by simpa [Voc] using hr
        hr' ▸ (Finsupp.single d1 1 + Finsupp.single d2 1) }
  refine ⟨Bool, Unit, arity, inferInstance, inferInstance, Voc, Q, db, ?_⟩
  intro heq
  let t : Fin (arity Q.head) → ℕ+ := fun i => if i.val = 0 then 1 else 2
  have hm : TupleMatchesVars t Q.headVars := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Q, t] at hij ⊢
  have hv0 : valuationOfTuple Q.headVars t 0 = 1 :=
    valuationOfTuple_apply hm ⟨0, by decide⟩
  have hv1 : valuationOfTuple Q.headVars t 1 = 2 :=
    valuationOfTuple_apply hm ⟨1, by decide⟩
  have hcomp0 : valuationOfTuple Q.headVars t ∘ (fun _ : Fin (arity false) => (0 : Var)) = d1 := by
    funext _; exact hv0
  have hcomp1 : valuationOfTuple Q.headVars t ∘ (fun _ : Fin (arity false) => (1 : Var)) = d2 := by
    funext _; exact hv1
  have hd12 : d1 ≠ d2 := fun h => by
    have := congrFun h ⟨0, by decide⟩; simp [d1, d2] at this
  have hb : Q.boundVars = [] := rfl
  have ha : Q.atoms = [.rel false (fun _ => 0), .rel false (fun _ => 1), .le 0 (.sym ())] := rfl
  have hmem1 : (t, (1 : ℕ)) ∈ Q.ansEnum db := by
    refine ⟨?_, Nat.one_ne_zero⟩
    change Q.toFOQuery.evalHead db t = 1
    rw [Q.toFOQuery.evalHead_apply db t]
    change (if TupleMatchesVars t Q.headVars then
      Q.bodyFormula.eval db (valuationOfTuple Q.headVars t) else 0) = 1
    split_ifs
    rw [CQ.bodyFormula_eq, hb, FOFormula.exList_nil,
      CQ.eval_atomsFormula_eq_prod db Q.atoms_nonempty, ha]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, CQAtom.eval_eq,
      hcomp0, hcomp1, hv0]
    simp [Voc, db, hd12, hd12.symm]
  have hnot2 : (t, (1 : ℕ)) ∉ Q.ansEnum (Q.atomicReduce db) := by
    rintro ⟨heval, _⟩
    change Q.toFOQuery.evalHead (Q.atomicReduce db) t = 1 at heval
    rw [Q.toFOQuery.evalHead_apply (Q.atomicReduce db) t] at heval
    change (if TupleMatchesVars t Q.headVars then
      Q.bodyFormula.eval (Q.atomicReduce db) (valuationOfTuple Q.headVars t) else 0) = 1 at heval
    split_ifs at heval
    have hzero : (Q.atomicReduce db).relVal false (by simp [Voc]) d2 = 0 := by
      simp only [CQ.atomicReduce_eq]
      split_ifs with hall
      · exfalso
        have hbad := hall (fun _ => 0) (by simp [Q]) (fun _ _ _ => rfl) ⟨0, by decide⟩
          (.sym ()) (by simp [Voc]) (by simp [Q])
        simp [d2, db] at hbad
      · rfl
    rw [CQ.bodyFormula_eq, hb, FOFormula.exList_nil,
      CQ.eval_atomsFormula_eq_prod (Q.atomicReduce db) Q.atoms_nonempty, ha] at heval
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, CQAtom.eval_eq,
      hcomp1] at heval
    have hrf : false ∈ Voc.rels := by simp [Voc]
    simp [hrf, hzero] at heval
  exact hnot2 (heq ▸ hmem1)

public theorem atomicReduce_isAtomConsistent {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) : Q.IsAtomConsistent (Q.atomicReduce db) := by
  intro r args hr hmem d hne hmatch i c hc hle
  simp only [CQ.atomicReduce_eq] at hne
  split_ifs at hne with hall
  · exact hall args hmem hmatch i c hc hle
  · exact absurd rfl hne

public theorem atomicReduce_size_le {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) : (Q.atomicReduce db).size ≤ db.size := by
  classical
  rw [Database.size_eq]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left _ ?_) _
  refine Finset.card_le_card fun d hd => ?_
  rw [Finsupp.mem_support_iff] at hd ⊢
  simp only [CQ.atomicReduce_eq] at hd
  split_ifs at hd with h
  · exact hd
  · exact absurd rfl hd

public theorem claim_equal_after_reduction_eval {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (hsjf : Q.IsSelfJoinFree) (db : Database K Voc) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν = Q.bodyFormula.eval (Q.atomicReduce db) ν := by
  have huniq : ∀ r (args₁ args₂ : Fin (arity r) → Var),
      CQAtom.rel r args₁ ∈ Q.atoms → CQAtom.rel r args₂ ∈ Q.atoms → args₁ = args₂ := by
    intro r args₁ args₂ h1 h2
    have haux : ∀ (as : List (CQAtom arity C)),
        (as.filterMap fun a => match a with | .rel s _ => some s | .le _ _ => none).Nodup →
        CQAtom.rel r args₁ ∈ as → CQAtom.rel r args₂ ∈ as → args₁ = args₂ := by
      intro as
      induction as with
      | nil => intro _ h; cases h
      | cons a rest ih =>
        intro hnd h1' h2'
        cases a with
        | le _ _ =>
          simp only [List.filterMap_cons] at hnd
          rcases List.mem_cons.mp h1' with h | h1''
          · cases h
          rcases List.mem_cons.mp h2' with h | h2''
          · cases h
          exact ih hnd h1'' h2''
        | rel s sargs =>
          simp only [List.filterMap_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp h1' with h1eq | h1'' <;>
          rcases List.mem_cons.mp h2' with h2eq | h2''
          · cases h1eq; cases h2eq; rfl
          · cases h1eq
            exfalso; exact hnd.1 (List.mem_filterMap.mpr ⟨.rel r args₂, h2'', rfl⟩)
          · cases h2eq
            exfalso; exact hnd.1 (List.mem_filterMap.mpr ⟨.rel r args₁, h1'', rfl⟩)
          · exact ih hnd.2 h1'' h2''
    exact haux Q.atoms hsjf h1 h2
  have hatoms : ∀ μ : Var → ℕ+, (CQ.atomsFormula Q.atoms).eval db μ =
        (CQ.atomsFormula Q.atoms).eval (Q.atomicReduce db) μ := by
    intro μ
    rw [CQ.eval_atomsFormula_eq_prod db Q.atoms_nonempty,
        CQ.eval_atomsFormula_eq_prod (Q.atomicReduce db) Q.atoms_nonempty]
    by_cases hall : ∀ x c (hc : c ∈ Voc.consts), CQAtom.le x c ∈ Q.atoms → μ x ≤ db.constVal c hc
    · congr 1
      refine List.map_congr_left fun a ha => ?_
      cases a with
      | le x c => rfl
      | rel r args =>
        simp only [CQAtom.eval_eq]
        split_ifs with hr
        · simp only [CQ.atomicReduce_eq]
          split_ifs with hcond
          · rfl
          · exfalso; apply hcond
            intro args' hmem' _ i c hc hle
            have heq := huniq r args args' ha hmem'
            subst heq
            exact hall (args i) c hc hle
        · rfl
    · push Not at hall
      rcases hall with ⟨x, c, hc, hle, hgt⟩
      have hzero : ∀ db' : Database K Voc, db'.constVal = db.constVal →
          (Q.atoms.map fun a => a.eval db' μ).prod = 0 := by
        intro db' hcv
        refine List.prod_eq_zero (List.mem_map.mpr ⟨.le x c, hle, ?_⟩)
        simp only [CQAtom.eval_eq, hc, ↓reduceDIte]
        split_ifs with hle'
        · exact absurd hle' (by simpa [hcv] using not_le_of_gt hgt)
        · rfl
      rw [hzero db rfl, hzero (Q.atomicReduce db) rfl]
  have hlift : ∀ ys : List Var, ∀ μ, (FOFormula.exList ys (CQ.atomsFormula Q.atoms)).eval db μ =
        (FOFormula.exList ys (CQ.atomsFormula Q.atoms)).eval (Q.atomicReduce db) μ := by
    intro ys
    induction ys with
    | nil => exact hatoms
    | cons y rest ih =>
      intro μ
      simp only [FOFormula.exList_cons]
      rw [FOFormula.eval_ex, FOFormula.eval_ex]
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
  exact hlift Q.boundVars ν

public theorem claim_equal_after_reduction {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (hsjf : Q.IsSelfJoinFree) (db : Database K Voc) :
    Q.ansEnum db = Q.ansEnum (Q.atomicReduce db) := by
  ext ⟨d, v⟩
  change Q.toFOQuery.evalHead db d = v ∧ v ≠ 0 ↔
    Q.toFOQuery.evalHead (Q.atomicReduce db) d = v ∧ v ≠ 0
  have h1 := Q.toFOQuery.evalHead_apply db d
  have h2 := Q.toFOQuery.evalHead_apply (Q.atomicReduce db) d
  rw [h1, h2]
  split_ifs with hm
  · simp only [CQ.toFOQuery_eq, claim_equal_after_reduction_eval Q hsjf db]
  · rfl

/-! ### Atom-Splitting Repair (Unconditional for ALL CQs, Including Self-Joins) -/

/-- Fresh relation symbols for atom-splitting: `.head` is the fresh head symbol of arity
`arity Q.head`, and `.atom i` is a dedicated copy of the relation at atom index `i`. -/
public inductive AtomSplitRel (n : ℕ) where
  | head
  | atom (i : Fin n)
deriving DecidableEq

/-- Reindex a tuple along an arity equality `h : n = m` without dependent `cast`. -/
@[expose] public def finCast {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) : Fin n → α :=
  fun i => f ⟨i.val, h ▸ i.isLt⟩

/-- Arity of atom-split relation symbols for `Q`. -/
@[expose] public def CQ.atomSplitArity {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    AtomSplitRel Q.atoms.length → ℕ
  | .head => arity Q.head
  | .atom i => match Q.atoms[i] with | .rel r _ => arity r | .le _ _ => 0

/-- Vocabulary of the atom-split query `Q.atomSplit`: one fresh relation `.atom i` per relational
atom index `i` of `Q`, with the same constant symbols as `Voc`. -/
@[expose] public def CQ.atomSplitVoc {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    Vocab Q.atomSplitArity C where
  rels := (Finset.univ.filter fun i : Fin Q.atoms.length => (Q.atoms[i]).isRel = true).image
    AtomSplitRel.atom
  consts := Voc.consts
  one_mem := Voc.one_mem

/-- The `i`-th atom of `Q.atomSplit`: replaces `.rel r args` with `.rel (.atom i) args`. -/
@[expose] public def CQ.atomSplitAtom {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (i : Fin Q.atoms.length) :
    CQAtom Q.atomSplitArity C :=
  match h : Q.atoms[i] with
  | .rel r args => .rel (.atom i) (finCast (by simp [CQ.atomSplitArity, h]) args)
  | .le x c => .le x c

public theorem CQ.atomSplitAtom_rel {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (i : Fin Q.atoms.length)
    {r : R} {args : Fin (arity r) → Var} (h : Q.atoms[i] = .rel r args) :
    Q.atomSplitAtom i = .rel (.atom i) (finCast (by simp [CQ.atomSplitArity, h]) args) := by
  unfold CQ.atomSplitAtom
  split
  · rename_i r' args' h'; rw [h] at h'; cases h'; rfl
  · rename_i x c h'; rw [h] at h'; cases h'

public theorem CQ.atomSplitAtom_le {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (i : Fin Q.atoms.length)
    {x : Var} {c : ConstSym C} (h : Q.atoms[i] = .le x c) :
    Q.atomSplitAtom i = .le x c := by
  unfold CQ.atomSplitAtom
  split
  · rename_i r' args' h'; rw [h] at h'; cases h'
  · rename_i x' c' h'; rw [h] at h'; cases h'; rfl

public theorem CQ.atomSplitAtom_vars {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (i : Fin Q.atoms.length) :
    (Q.atomSplitAtom i).vars = (Q.atoms[i]).vars := by
  cases heq : Q.atoms[i] with
  | rel r args =>
    rw [Q.atomSplitAtom_rel i heq]
    ext v
    simp only [CQAtom.vars_eq, Finset.mem_image, Finset.mem_univ, true_and, finCast]
    have har : Q.atomSplitArity (.atom i) = arity r := by simp [CQ.atomSplitArity, heq]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, har ▸ j.isLt⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨⟨j.val, har.symm ▸ j.isLt⟩, rfl⟩
  | le x c =>
    rw [Q.atomSplitAtom_le i heq]
    simp [CQAtom.vars_eq]

public theorem CQ.atomSplitAtom_isRel {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) (i : Fin Q.atoms.length) :
    (Q.atomSplitAtom i).isRel = (Q.atoms[i]).isRel := by
  cases heq : Q.atoms[i] with
  | rel r args => rw [Q.atomSplitAtom_rel i heq]; rfl
  | le x c => rw [Q.atomSplitAtom_le i heq]; rfl

/-- Atom-split query `Q.atomSplit`: always self-join-free, same variable bags as `Q`. -/
@[expose] public def CQ.atomSplit {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    CQ Q.atomSplitArity C Q.atomSplitVoc where
  head := .head
  head_not_mem := by simp [CQ.atomSplitVoc]
  headVars := Q.headVars
  boundVars := Q.boundVars
  atoms := (List.finRange Q.atoms.length).map Q.atomSplitAtom
  atoms_nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
    exact Q.atoms_nonempty (List.eq_nil_of_length_eq_zero hlen)
  atoms_overVoc := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    have hov := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt)
    cases heq : Q.atoms[i] with
    | rel r args =>
      rw [Q.atomSplitAtom_rel i heq]
      simp only [CQAtom.OverVoc_eq, CQ.atomSplitVoc, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨i, by simp [heq, CQAtom.isRel_eq], rfl⟩
    | le x c =>
      rw [Q.atomSplitAtom_le i heq]
      rw [heq] at hov; exact hov
  headVars_eq_free := by
    have hfold : ((List.finRange Q.atoms.length).map Q.atomSplitAtom).foldr
        (fun a s => a.vars ∪ s) ∅ = Q.atoms.foldr (fun a s => a.vars ∪ s) ∅ := by
      ext v
      rw [mem_foldr_vars, mem_foldr_vars]
      constructor
      · rintro ⟨a, ha, hv⟩
        rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
        rw [Q.atomSplitAtom_vars i] at hv
        exact ⟨Q.atoms[i], List.getElem_mem i.isLt, hv⟩
      · rintro ⟨a, ha, hv⟩
        rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
        exact ⟨Q.atomSplitAtom ⟨k, hk⟩, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
          (Q.atomSplitAtom_vars ⟨k, hk⟩).symm ▸ hv⟩
    rw [hfold]
    exact Q.headVars_eq_free

/-- Atom-split reduced database for `Q` on `db`: each copy `.atom i` of `R(args)` receives the
tuples of `R^db` matching `args` and satisfying all inequalities of `Q` covered by `args`. -/
@[expose] public noncomputable def CQ.atomSplitReduce {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) : Database K Q.atomSplitVoc where
  constVal := db.constVal
  constVal_one := db.constVal_one
  relVal := fun s hs =>
    match s with
    | .head => False.elim (by simp [CQ.atomSplitVoc] at hs)
    | .atom i =>
      match h : Q.atoms[i] with
      | .le _ _ =>
        False.elim (by
          simp only [CQ.atomSplitVoc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at hs
          rcases hs with ⟨j, hj, hjeq⟩
          cases hjeq
          simp [h, CQAtom.isRel_eq] at hj)
      | .rel r args =>
        have hr : r ∈ Voc.rels := by
          have hov := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt)
          rw [h] at hov; exact hov
        have har : Q.atomSplitArity (.atom i) = arity r := by simp [CQ.atomSplitArity, h]
        Finsupp.onFinset
          ((db.relVal r hr).support.image fun d => finCast har d)
          (fun d =>
            let d' : Fin (arity r) → ℕ+ := finCast har.symm d
            @ite _ (TupleMatchesVars d' args ∧
                ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
                  CQAtom.le (args j) c ∈ Q.atoms → d' j ≤ db.constVal c hc)
              (Classical.propDecidable _) (db.relVal r hr d') 0)
          (by
            intro d hd
            simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
            refine Finset.mem_image.mpr ⟨finCast har.symm d, Finsupp.mem_support_iff.mpr hd.2, ?_⟩
            funext j; rfl)

public theorem CQ.atomSplit_isSelfJoinFree {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    Q.atomSplit.IsSelfJoinFree := by
  rw [CQ.IsSelfJoinFree_eq, CQ.relSymbols_eq]; unfold CQ.atomSplit
  dsimp only
  have hsym : ∀ k s args, Q.atomSplitAtom k = .rel s args → s = .atom k := by
    intro k s args heq
    unfold CQ.atomSplitAtom at heq; split at heq <;> cases heq; rfl
  have haux : ∀ (f : CQAtom Q.atomSplitArity C → Option (AtomSplitRel Q.atoms.length)),
      (∀ r args, f (.rel r args) = some r) → (∀ x c, f (.le x c) = none) →
      ∀ l : List (Fin Q.atoms.length), l.Nodup → ((l.map Q.atomSplitAtom).filterMap f).Nodup := by
    intro f hfr hfl l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons i rest ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      simp only [List.map_cons, List.filterMap_cons]
      cases hm : Q.atomSplitAtom i with
      | le x c => rw [hfl]; exact ih hnd'
      | rel s args =>
        rcases hsym i s args hm with rfl
        rw [hfr]
        refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
        intro hmem
        rcases List.mem_filterMap.mp hmem with ⟨a, ha, haeq⟩
        rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
        cases hmj : Q.atomSplitAtom j with
        | le x c => rw [hmj, hfl] at haeq; cases haeq
        | rel s' args' =>
          rw [hmj, hfr] at haeq; cases haeq
          have hj' := hsym j (.atom i) args' hmj; cases hj'; exact hnot hj
  exact haux _ (fun _ _ => rfl) (fun _ _ => rfl) (List.finRange Q.atoms.length)
    (List.nodup_finRange _)

public theorem CQ.atomSplitReduce_relVal_rel {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) (i : Fin Q.atoms.length) {r : R} {args : Fin (arity r) → Var}
    (heq : Q.atoms[i] = .rel r args) (hr : r ∈ Voc.rels)
    (hs : AtomSplitRel.atom i ∈ Q.atomSplitVoc.rels)
    (har : Q.atomSplitArity (.atom i) = arity r)
    (d : Fin (Q.atomSplitArity (.atom i)) → ℕ+) :
    (Q.atomSplitReduce db).relVal (.atom i) hs d =
      let d' : Fin (arity r) → ℕ+ := finCast har.symm d
      @ite _ (TupleMatchesVars d' args ∧
          ∀ (j : Fin (arity r)) (c : ConstSym C) (hc : c ∈ Voc.consts),
            CQAtom.le (args j) c ∈ Q.atoms → d' j ≤ db.constVal c hc)
        (Classical.propDecidable _) (db.relVal r hr d') 0 := by
  classical
  unfold CQ.atomSplitReduce
  dsimp only
  split
  · rename_i x c h'; rw [heq] at h'; cases h'
  · rename_i r' args' h'
    rw [heq] at h'; cases h'
    simp only [Finsupp.onFinset_apply]

public theorem CQ.atomSplitReduce_isAtomConsistent {K R C : Type*} [Zero K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) : Q.atomSplit.IsAtomConsistent (Q.atomSplitReduce db) := by
  classical
  intro s sargs hs hmem d hne _ j c hc hle
  cases s with
  | head => simp [CQ.atomSplitVoc] at hs
  | atom i =>
    have hmem_le : CQAtom.le (sargs j) c ∈ Q.atoms := by
      rcases List.mem_map.mp hle with ⟨k, _, hk⟩
      cases hka : Q.atoms[k] with
      | rel _ _ => rw [Q.atomSplitAtom_rel k hka] at hk; cases hk
      | le x c' =>
        rw [Q.atomSplitAtom_le k hka] at hk
        cases hk
        exact hka ▸ List.getElem_mem k.isLt
    rcases List.mem_map.mp hmem with ⟨i', _, hi'⟩
    have hi_eq : i' = i := by
      unfold CQ.atomSplitAtom at hi'
      split at hi' <;> cases hi'; rfl
    rcases hi_eq with rfl
    cases heq : Q.atoms[i'] with
    | le _ _ =>
      rw [Q.atomSplitAtom_le i' heq] at hi'; cases hi'
    | rel r args =>
      have hr : r ∈ Voc.rels := by
        have hov := Q.atoms_overVoc Q.atoms[i'] (List.getElem_mem i'.isLt)
        rw [heq] at hov; exact hov
      have har : Q.atomSplitArity (.atom i') = arity r := by simp [CQ.atomSplitArity, heq]
      rw [Q.atomSplitAtom_rel i' heq] at hi'
      have hsargs : sargs = finCast har args := eq_of_heq (CQAtom.rel.inj hi').2.symm
      rw [Q.atomSplitReduce_relVal_rel db i' heq hr hs har d] at hne
      dsimp only at hne
      split_ifs at hne with hcond
      · have hle' : CQAtom.le (args ⟨j.val, har ▸ j.isLt⟩) c ∈ Q.atoms := by
          simpa [hsargs, finCast] using hmem_le
        exact hcond.2 ⟨j.val, har ▸ j.isLt⟩ c hc hle'
      · exact absurd rfl hne

public theorem CQ.atomSplit_eval_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν = Q.atomSplit.bodyFormula.eval (Q.atomSplitReduce db) ν := by
  classical
  have hatoms : ∀ μ : Var → ℕ+, (CQ.atomsFormula Q.atoms).eval db μ =
        (CQ.atomsFormula Q.atomSplit.atoms).eval (Q.atomSplitReduce db) μ := by
    intro μ
    rw [CQ.eval_atomsFormula_eq_prod db Q.atoms_nonempty,
        CQ.eval_atomsFormula_eq_prod (Q.atomSplitReduce db) Q.atomSplit.atoms_nonempty]
    by_cases hall : ∀ x c (hc : c ∈ Voc.consts), CQAtom.le x c ∈ Q.atoms → μ x ≤ db.constVal c hc
    · have hmap_eq : Q.atoms.map (fun a => a.eval db μ) =
          Q.atomSplit.atoms.map (fun a => a.eval (Q.atomSplitReduce db) μ) := by
        apply List.ext_getElem (by simp [CQ.atomSplit])
        intro k hk1 _
        have hk : k < Q.atoms.length := by simpa using hk1
        simp only [List.getElem_map, CQ.atomSplit, List.getElem_finRange]
        let i : Fin Q.atoms.length := ⟨k, hk⟩
        change (Q.atoms[i]).eval db μ = (Q.atomSplitAtom i).eval (Q.atomSplitReduce db) μ
        cases heq : Q.atoms[i] with
        | rel r args =>
          have hr : r ∈ Voc.rels := by
            have hov := Q.atoms_overVoc Q.atoms[i] (List.getElem_mem i.isLt)
            rw [heq] at hov; exact hov
          have hs : AtomSplitRel.atom i ∈ Q.atomSplitVoc.rels := by
            simp only [CQ.atomSplitVoc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨i, by simp [heq, CQAtom.isRel_eq], rfl⟩
          have har : Q.atomSplitArity (.atom i) = arity r := by simp [CQ.atomSplitArity, heq]
          rw [Q.atomSplitAtom_rel i heq]
          simp only [CQAtom.eval_eq, hr, hs, ↓reduceDIte]
          rw [Q.atomSplitReduce_relVal_rel db i heq hr hs har]
          dsimp only
          have hcomp : finCast har.symm (μ ∘ finCast har args) = μ ∘ args := by
            funext j; rfl
          split_ifs with hcond
          · rw [hcomp]
          · exfalso; apply hcond
            rw [hcomp]
            exact ⟨fun j₁ j₂ hjeq => by simp [hjeq], fun j c hc hle => hall (args j) c hc hle⟩
        | le x c =>
          rw [Q.atomSplitAtom_le i heq]; rfl
      rw [hmap_eq]
    · push Not at hall
      rcases hall with ⟨x, c, hc, hle, hgt⟩
      have h1 : (Q.atoms.map fun a => a.eval db μ).prod = 0 := by
        refine List.prod_eq_zero (List.mem_map.mpr ⟨.le x c, hle, ?_⟩)
        simp only [CQAtom.eval_eq, hc, ↓reduceDIte]
        have hnot : ¬ (μ x ≤ db.constVal c hc) := not_le_of_gt hgt
        simp only [hnot, ↓reduceIte]
      have hle_split : CQAtom.le x c ∈ Q.atomSplit.atoms := by
        rcases List.getElem_of_mem hle with ⟨k, hk, hkeq⟩
        refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
        exact Q.atomSplitAtom_le ⟨k, hk⟩ hkeq
      have h2 : (Q.atomSplit.atoms.map fun a => a.eval (Q.atomSplitReduce db) μ).prod = 0 := by
        refine List.prod_eq_zero (List.mem_map.mpr ⟨.le x c, hle_split, ?_⟩)
        simp only [CQAtom.eval_eq, CQ.atomSplitVoc, hc, ↓reduceDIte, CQ.atomSplitReduce]
        have hnot : ¬ (μ x ≤ db.constVal c hc) := not_le_of_gt hgt
        simp only [hnot, ↓reduceIte]
      rw [h1, h2]
  have hfv : (CQ.atomsFormula Q.atoms).freeVars = (CQ.atomsFormula Q.atomSplit.atoms).freeVars := by
    rw [CQ.atomsFormula_freeVars Q.atoms_nonempty,
        CQ.atomsFormula_freeVars Q.atomSplit.atoms_nonempty]
    ext v
    rw [mem_foldr_vars, mem_foldr_vars]
    constructor
    · rintro ⟨a, ha, hv⟩
      rcases List.getElem_of_mem ha with ⟨k, hk, rfl⟩
      exact ⟨Q.atomSplitAtom ⟨k, hk⟩, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
        (Q.atomSplitAtom_vars ⟨k, hk⟩).symm ▸ hv⟩
    · rintro ⟨a, ha, hv⟩
      rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
      rw [Q.atomSplitAtom_vars i] at hv
      exact ⟨Q.atoms[i], List.getElem_mem i.isLt, hv⟩
  have hlift : ∀ ys : List Var, ∀ μ, (FOFormula.exList ys (CQ.atomsFormula Q.atoms)).eval db μ =
        (FOFormula.exList ys (CQ.atomsFormula Q.atomSplit.atoms)).eval
          (Q.atomSplitReduce db) μ := by
    intro ys
    induction ys with
    | nil => exact hatoms
    | cons y rest ih =>
      intro μ
      have hfv' : (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).freeVars =
          (FOFormula.exList rest (CQ.atomsFormula Q.atomSplit.atoms)).freeVars := by
        simp only [FOFormula.exList_freeVars, hfv]
      simp only [FOFormula.exList_cons]
      rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv']
      split_ifs
      · exact finsum_congr fun d => ih _
      · exact ih μ
  exact hlift Q.boundVars ν

public theorem CQ.atomSplit_ansEnum_eq {K R C : Type*} [CommSemiring K] {arity : R → ℕ}
    [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc)
    (db : Database K Voc) :
    Q.ansEnum db = Q.atomSplit.ansEnum (Q.atomSplitReduce db) := by
  ext ⟨d, v⟩
  change Q.toFOQuery.evalHead db d = v ∧ v ≠ 0 ↔
    Q.atomSplit.toFOQuery.evalHead (Q.atomSplitReduce db) d = v ∧ v ≠ 0
  have h1 := Q.toFOQuery.evalHead_apply db d
  have h2 := Q.atomSplit.toFOQuery.evalHead_apply (Q.atomSplitReduce db) d
  rw [h1, h2]
  change (if TupleMatchesVars d Q.headVars then
      Q.bodyFormula.eval db (valuationOfTuple Q.headVars d)
      else 0) = v ∧ v ≠ 0 ↔
    (if TupleMatchesVars d Q.headVars then
      Q.atomSplit.bodyFormula.eval (Q.atomSplitReduce db) (valuationOfTuple Q.headVars d)
      else 0) = v ∧ v ≠ 0
  split_ifs with hm
  · rw [Q.atomSplit_eval_eq db]
  · rfl

public theorem CQ.atomSplit_isFreeConnex_iff {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    Q.atomSplit.IsFreeConnex ↔ Q.IsFreeConnex := by
  have hlen : Q.atomSplit.atoms.length = Q.atoms.length := by
    change ((List.finRange Q.atoms.length).map Q.atomSplitAtom).length = Q.atoms.length
    rw [List.length_map, List.length_finRange]
  let e : Fin Q.atomSplit.atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  let e1 : Fin (Q.atomSplit.atoms.length + 1) ≃ Fin (Q.atoms.length + 1) := finCongr (by omega)
  have hget : ∀ i : Fin Q.atomSplit.atoms.length, Q.atomSplit.atoms[i] = Q.atomSplitAtom (e i) := by
    intro i
    have hi : i.val < ((List.finRange Q.atoms.length).map Q.atomSplitAtom).length := i.isLt
    change ((List.finRange Q.atoms.length).map Q.atomSplitAtom)[i.val]'hi = Q.atomSplitAtom (e i)
    rw [List.getElem_map, List.getElem_finRange]; rfl
  have hbags : ∀ i, (Q.atomSplit.atoms[i]).vars = (Q.atoms[e i]).vars := fun i => by
    rw [hget i, Q.atomSplitAtom_vars]
  have hhbags : ∀ i, Q.atomSplit.headExtBags i = Q.headExtBags (e1 i) := by
    intro i
    cases i using Fin.lastCases with
    | last =>
      have hl : e1 (Fin.last Q.atomSplit.atoms.length) = Fin.last Q.atoms.length := by
        apply Fin.ext; simp [e1]
      rw [hl]
      simp only [CQ.headExtBags_eq, Fin.snoc_last]; rfl
    | cast j =>
      have hc : e1 j.castSucc = (e j).castSucc := by apply Fin.ext; simp [e1, e]
      rw [hc]
      simpa [CQ.headExtBags_eq] using hbags j
  constructor
  · rintro ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
    refine ⟨⟨T.map e.toEmbedding, ?_⟩, ⟨T'.map e1.toEmbedding, ?_⟩⟩
    · rw [← isJoinTreeOn_iff_cq]
      have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv e
      convert h using 1
      funext j
      simpa [Function.comp] using (hbags (e.symm j)).symm
    · rw [← isJoinTreeOn_iff_cq]
      have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv e1
      convert h using 1
      funext j
      simpa [Function.comp] using (hhbags (e1.symm j)).symm
  · rintro ⟨⟨T, hT⟩, ⟨T', hT'⟩⟩
    refine ⟨⟨T.map e.symm.toEmbedding, ?_⟩, ⟨T'.map e1.symm.toEmbedding, ?_⟩⟩
    · rw [← isJoinTreeOn_iff_cq]
      have h := (isJoinTreeOn_iff_cq.mpr hT).mapEquiv e.symm
      convert h using 1
      funext j
      exact hbags j
    · rw [← isJoinTreeOn_iff_cq]
      have h := (isJoinTreeOn_iff_cq.mpr hT').mapEquiv e1.symm
      convert h using 1
      funext j
      exact hhbags j

public theorem CQ.atomSplit_isQHierarchical_iff {R C : Type*} {arity : R → ℕ} [DecidableEq R]
    [DecidableEq C] {Voc : Vocab arity C} (Q : CQ arity C Voc) :
    Q.atomSplit.IsQHierarchical ↔ Q.IsQHierarchical := by
  have hlen : Q.atomSplit.atoms.length = Q.atoms.length := by
    change ((List.finRange Q.atoms.length).map Q.atomSplitAtom).length = Q.atoms.length
    rw [List.length_map, List.length_finRange]
  let e : Fin Q.atomSplit.atoms.length ≃ Fin Q.atoms.length := finCongr hlen
  have hget : ∀ i : Fin Q.atomSplit.atoms.length, Q.atomSplit.atoms[i] = Q.atomSplitAtom (e i) := by
    intro i
    have hi : i.val < ((List.finRange Q.atoms.length).map Q.atomSplitAtom).length := i.isLt
    change ((List.finRange Q.atoms.length).map Q.atomSplitAtom)[i.val]'hi = Q.atomSplitAtom (e i)
    rw [List.getElem_map, List.getElem_finRange]; rfl
  have hmap : ∀ x, Q.atomSplit.relAtomIndices x = (Q.relAtomIndices x).map e.symm.toEmbedding := by
    intro x
    ext i
    simp only [CQ.relAtomIndices_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, hget i, Q.atomSplitAtom_isRel, Q.atomSplitAtom_vars]
    constructor
    · intro h; exact ⟨e i, h, e.symm_apply_apply i⟩
    · rintro ⟨j, hj, rfl⟩; simpa using hj
  have hfv : Q.atomSplit.freeVars = Q.freeVars := rfl
  rw [CQ.IsQHierarchical_eq, CQ.IsQHierarchical_eq]
  simp only [hfv, hmap, Finset.map_subset_map, Finset.map_ssubset_map, Finset.disjoint_map]

public theorem finCast_apply {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) (i : Fin n) :
    finCast h f i = f ⟨i.val, h ▸ i.isLt⟩ := rfl
section AtomSplitAPI
variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
  (Q : CQ arity C Voc)
public theorem CQ.atomSplitArity_head : Q.atomSplitArity .head = arity Q.head := rfl
public theorem CQ.atomSplitArity_atom (i : Fin Q.atoms.length) :
    Q.atomSplitArity (.atom i) = match Q.atoms[i] with | .rel r _ => arity r | .le _ _ => 0 := rfl
public theorem CQ.atomSplitVoc_rels : Q.atomSplitVoc.rels =
    (Finset.univ.filter fun i : Fin Q.atoms.length => (Q.atoms[i]).isRel = true).image .atom := rfl
public theorem CQ.atomSplitVoc_consts : Q.atomSplitVoc.consts = Voc.consts := rfl
public theorem CQ.atomSplit_head : Q.atomSplit.head = .head := rfl
public theorem CQ.atomSplit_headVars : Q.atomSplit.headVars = Q.headVars := rfl
public theorem CQ.atomSplit_boundVars : Q.atomSplit.boundVars = Q.boundVars := rfl
public theorem CQ.atomSplit_atoms :
    Q.atomSplit.atoms = (List.finRange Q.atoms.length).map Q.atomSplitAtom := rfl
public theorem CQ.atomSplitReduce_constVal {K : Type*} [Zero K] (db : Database K Voc)
    (c : ConstSym C) (hc : c ∈ Q.atomSplitVoc.consts) :
    (Q.atomSplitReduce db).constVal c hc = db.constVal c hc := rfl
end AtomSplitAPI
end AtomicReduction

/-! ## 4. Cartesian Product Decomposition (`claim:cq-is-cart-prod-on-consistent-db`) -/

section CartProd

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

/-- **Claim (`claim:cq-is-cart-prod-on-consistent-db`)**: If `db` is atomically consistent with `Q`
and `(Qrel, Qineq)` is a split of `Q`, then for every valuation `ν`,
`⌈Q⌉_db(ν) = ⌈Qrel⌉_db(ν) * ⌈Qineq⌉_db(ν)`. -/
public theorem claim_cq_is_cart_prod_on_consistent_db (Q Qrel Qineq : CQ arity C Voc)
    (hrel : IsRelPart Q Qrel) (hineq : IsIneqPart Q Qineq)
    (db : Database K Voc) (hcons : Q.IsAtomConsistent db) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν =
      Qrel.bodyFormula.eval db ν * Qineq.bodyFormula.eval db ν := by
  classical
  let isCovIneq : CQAtom arity C → Bool := fun a =>
    match a with | .rel _ _ => false | .le x _ => decide (Q.IsCoveredVar x)
  let relAtoms := Q.atoms.filter fun a => a.isRel
  let covIneqs := Q.atoms.filter isCovIneq
  let uncovIneqs := Q.uncoveredIneqs
  have hrel_ne : relAtoms ≠ [] := fun h => Qrel.atoms_nonempty (by
    have hp : Qrel.atoms.Perm relAtoms := hrel.1
    rw [h] at hp
    exact hp.eq_nil)
  have hrc_ne : relAtoms ++ covIneqs ≠ [] := List.append_ne_nil_of_left_ne_nil hrel_ne _
  have hperm_all : Q.atoms.Perm (relAtoms ++ covIneqs ++ uncovIneqs) := by
    have h1 := list_perm_filter_not (fun a : CQAtom arity C => a.isRel) Q.atoms
    have h2 := list_perm_filter_not isCovIneq (Q.atoms.filter fun a => !a.isRel)
    have hcov_eq : (Q.atoms.filter fun a => !a.isRel).filter isCovIneq = covIneqs := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      cases a <;> simp [isCovIneq, CQAtom.isRel_eq]
    have huncov_eq : (Q.atoms.filter fun a => !a.isRel).filter (fun a => !isCovIneq a) =
        uncovIneqs := by
      rw [List.filter_filter]
      refine List.filter_congr fun a _ => ?_
      cases a <;> simp [isCovIneq, CQAtom.isRel_eq]
    rw [hcov_eq, huncov_eq] at h2
    exact (h1.trans (h2.append_left relAtoms)).trans (by rw [List.append_assoc])
  have hcov_absorb : ∀ μ : Var → ℕ+, (CQ.atomsFormula (relAtoms ++ covIneqs)).eval db μ =
        (CQ.atomsFormula Qrel.atoms).eval db μ := by
    intro μ
    rw [CQ.eval_atomsFormula_eq_prod db hrc_ne, CQ.eval_atomsFormula_eq_prod db Qrel.atoms_nonempty,
        List.map_append, List.prod_append, (hrel.1.map _).prod_eq]
    by_cases hprod0 : (relAtoms.map fun a => a.eval db μ).prod = 0
    · rw [hprod0, zero_mul]
    · suffices h1 : (covIneqs.map fun a => a.eval db μ).prod = 1 by rw [h1, mul_one]
      refine List.prod_eq_one fun k hk => ?_
      rcases List.mem_map.mp hk with ⟨a, ha, rfl⟩
      rcases List.mem_filter.mp ha with ⟨haQ, hcov_a⟩
      cases a with
      | rel _ _ => simp [isCovIneq] at hcov_a
      | le x c =>
        simp only [isCovIneq, decide_eq_true_eq] at hcov_a
        rcases hcov_a with ⟨b, hbQ, hbrel, hxb⟩
        cases b with
        | le _ _ => simp [CQAtom.isRel_eq] at hbrel
        | rel r args =>
          have hb_mem : CQAtom.rel r args ∈ relAtoms := List.mem_filter.mpr ⟨hbQ, rfl⟩
          have hb_ne : (CQAtom.rel r args).eval db μ ≠ 0 := fun h0 =>
            hprod0 (List.prod_eq_zero (List.mem_map.mpr ⟨.rel r args, hb_mem, h0⟩))
          have hr : r ∈ Voc.rels := Q.atoms_overVoc _ hbQ
          have hc : c ∈ Voc.consts := Q.atoms_overVoc _ haQ
          rcases Finset.mem_image.mp hxb with ⟨i, _, hxi⟩
          have hrel_ne' : db.relVal r hr (μ ∘ args) ≠ 0 := by
            simpa [CQAtom.eval_eq, hr] using hb_ne
          have hle := hcons r args hr hbQ (μ ∘ args) hrel_ne'
            (fun j₁ j₂ hj => by simp [hj]) i c hc (hxi.symm ▸ haQ)
          have hle' : μ x ≤ db.constVal c hc := by simpa [hxi] using hle
          simp only [CQAtom.eval_eq, hc, ↓reduceDIte, hle', ↓reduceIte]
  have hone_eval : ∀ (as : List (CQAtom arity C)), as ≠ [] →
      (∀ a ∈ as, ∃ x, a = .le x .one) → ∀ (ys : List Var),
      (∀ v ∈ (CQ.atomsFormula as).freeVars, v ∈ ys) →
      ∀ μ, (FOFormula.exList ys (CQ.atomsFormula as)).eval db μ = 1 := by
    intro as hne hall ys hcov_ys
    have hatom1 : ∀ μ : Var → ℕ+, (CQ.atomsFormula as).eval db μ =
        if ∀ v ∈ (CQ.atomsFormula as).freeVars, μ v = 1 then 1 else 0 := by
      intro μ
      rw [CQ.eval_atomsFormula_eq_prod db hne, CQ.atomsFormula_freeVars hne]
      split_ifs with h1
      · refine List.prod_eq_one fun k hk => ?_
        rcases List.mem_map.mp hk with ⟨a, ha, rfl⟩
        rcases hall a ha with ⟨x, rfl⟩
        have hx : x ∈ as.foldr (fun a s => a.vars ∪ s) ∅ :=
          mem_foldr_vars.mpr ⟨.le x .one, ha, Finset.mem_singleton_self x⟩
        simp [CQAtom.eval_eq, Voc.one_mem, db.constVal_one, h1 x hx]
      · push Not at h1
        rcases h1 with ⟨v, hv, hne1⟩
        rcases mem_foldr_vars.mp hv with ⟨a, ha, hva⟩
        rcases hall a ha with ⟨x, rfl⟩
        have hvx : v = x := Finset.mem_singleton.mp hva
        subst hvx
        refine List.prod_eq_zero (List.mem_map.mpr ⟨.le v .one, ha, ?_⟩)
        have hnotle : ¬ (μ v ≤ (1 : ℕ+)) := fun hle => hne1 (PNat.eq (by
          have hp : 0 < (μ v : ℕ) := (μ v).pos
          have hle' : (μ v : ℕ) ≤ 1 := hle
          change (μ v : ℕ) = 1
          omega))
        simp only [CQAtom.eval_eq, Voc.one_mem, db.constVal_one, ↓reduceDIte, hnotle, ↓reduceIte]
    have hind : ∀ (l : List Var) (φ : FOFormula arity C), φ.IsSafe →
        (∀ μ, φ.eval db μ = if ∀ v ∈ φ.freeVars, μ v = 1 then 1 else 0) →
        ∀ μ, (FOFormula.exList l φ).eval db μ =
          if ∀ v ∈ (FOFormula.exList l φ).freeVars, μ v = 1 then 1 else 0 := by
      intro l
      induction l with
      | nil => intro φ _ hφ μ; exact hφ μ
      | cons y rest ih =>
        intro φ hs hφ μ
        have ih' := ih φ hs hφ
        change (FOFormula.ex y (FOFormula.exList rest φ)).eval db μ =
          if ∀ v ∈ (FOFormula.exList rest φ).freeVars.erase y, μ v = 1 then 1 else 0
        by_cases hy : y ∈ (FOFormula.exList rest φ).freeVars
        · rw [FOFormula.eval_ex_eq_sum db (FOFormula.exList_isSafe hs) hy]
          have hterm : ∀ d : Fin db.maxVal,
              (FOFormula.exList rest φ).eval db (Function.update μ y (Nat.succPNat d.val)) =
                if ∀ v ∈ (FOFormula.exList rest φ).freeVars,
                  Function.update μ y (Nat.succPNat d.val) v = 1 then 1 else 0 :=
            fun d => ih' (Function.update μ y (Nat.succPNat d.val))
          have hsum_eq : (∑ d : Fin db.maxVal, (FOFormula.exList rest φ).eval db
                (Function.update μ y ⟨d.val + 1, Nat.succ_pos _⟩)) =
              ∑ d : Fin db.maxVal, if ∀ v ∈ (FOFormula.exList rest φ).freeVars,
                  Function.update μ y (Nat.succPNat d.val) v = 1 then 1 else 0 :=
            Finset.sum_congr rfl fun d _ => hterm d
          rw [hsum_eq]
          by_cases hrest1 : ∀ v ∈ (FOFormula.exList rest φ).freeVars.erase y, μ v = 1
          · simp only [eq_true hrest1, ↓reduceIte]
            have hsingle : ∀ d : Fin db.maxVal, (if ∀ v ∈ (FOFormula.exList rest φ).freeVars,
                    Function.update μ y (Nat.succPNat d.val) v = 1 then (1 : K) else 0) =
                if d.val = 0 then 1 else 0 := by
              intro d
              by_cases hd0 : d.val = 0
              · simp only [hd0, ↓reduceIte]
                split_ifs with hall'
                · rfl
                · exfalso; apply hall'
                  intro v hv
                  by_cases hvy : v = y
                  · subst hvy; simp only [Function.update_self]; apply PNat.eq; simp
                  · rw [Function.update_of_ne hvy]
                    exact hrest1 v (Finset.mem_erase.mpr ⟨hvy, hv⟩)
              · simp only [hd0, ↓reduceIte]
                split_ifs with hall'
                · exfalso; have h1 := hall' y hy
                  simp only [Function.update_self] at h1
                  have h2 := congrArg PNat.val h1
                  simp only [Nat.succPNat_coe, PNat.val_ofNat] at h2; omega
                · rfl
            simp_rw [hsingle]
            rw [Finset.sum_eq_single ⟨0, db.maxVal.pos⟩]
            · simp
            · intro d _ hne
              have hd0 : d.val ≠ 0 := fun h0 => hne (Fin.ext h0)
              simp only [hd0, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [eq_false hrest1, ↓reduceIte]
            refine Finset.sum_eq_zero fun d _ => ?_
            split_ifs with hall'
            · exfalso
              apply hrest1
              intro v hv
              rcases Finset.mem_erase.mp hv with ⟨hvy, hvf⟩
              have hv1 := hall' v hvf
              rwa [Function.update_of_ne hvy] at hv1
            · rfl
        · simp only [FOFormula.eval_ex, hy, ↓reduceIte, ih', Finset.erase_eq_of_notMem hy]
    intro μ
    rw [hind ys (CQ.atomsFormula as) (CQ.atomsFormula_isConj as).isSafe hatom1 μ]
    split_ifs with hall_vac
    · rfl
    · exfalso; apply hall_vac
      intro v hv
      rw [FOFormula.exList_freeVars] at hv
      exact absurd (List.mem_toFinset.mpr (hcov_ys v (Finset.mem_sdiff.mp hv).1))
        (Finset.mem_sdiff.mp hv).2
  have hcov_vars : ∀ v, v ∈ (CQ.atomsFormula Qrel.atoms).freeVars ↔ Q.IsCoveredVar v := by
    intro v
    rw [CQ.atomsFormula_freeVars Qrel.atoms_nonempty, mem_foldr_vars]
    constructor
    · rintro ⟨a, ha, hv⟩
      have ha' := List.mem_filter.mp (hrel.1.subset ha)
      exact ⟨a, ha'.1, ha'.2, hv⟩
    · rintro ⟨a, haQ, harel, hv⟩
      exact ⟨a, hrel.1.symm.subset (List.mem_filter.mpr ⟨haQ, harel⟩), hv⟩
  have hcov_ineq_sub : ∀ v, v ∈ (CQ.atomsFormula (relAtoms ++ covIneqs)).freeVars ↔
      Q.IsCoveredVar v := by
    intro v
    rw [CQ.atomsFormula_freeVars hrc_ne, mem_foldr_vars]
    constructor
    · rintro ⟨a, ha, hv⟩
      rcases List.mem_append.mp ha with har | hac
      · rcases List.mem_filter.mp har with ⟨haQ, harel⟩
        exact ⟨a, haQ, harel, hv⟩
      · rcases List.mem_filter.mp hac with ⟨_, hcov_a⟩
        cases a with
        | rel _ _ => simp [isCovIneq] at hcov_a
        | le x c =>
          have : v = x := Finset.mem_singleton.mp hv
          subst this; simpa [isCovIneq] using hcov_a
    · rintro ⟨a, haQ, harel, hv⟩
      exact ⟨a, List.mem_append_left _ (List.mem_filter.mpr ⟨haQ, harel⟩), hv⟩
  rcases hineq.2.2 with ⟨hunc_ne, hperm_ineq⟩ | ⟨hunc_nil, hall_one⟩
  · -- Case 1: `uncovIneqs ≠ []`
    have hunc_vars : ∀ v, v ∈ (CQ.atomsFormula Qineq.atoms).freeVars → ¬ Q.IsCoveredVar v := by
      intro v hv
      rw [CQ.atomsFormula_freeVars Qineq.atoms_nonempty, mem_foldr_vars] at hv
      rcases hv with ⟨a, ha, hva⟩
      have ha' := List.mem_filter.mp (hperm_ineq.subset ha)
      cases a with
      | rel _ _ => simp at ha'
      | le x c =>
        have : v = x := Finset.mem_singleton.mp hva
        subst this; simpa [CQ.uncoveredIneqs] using ha'.2
    have hatom_split : ∀ μ, (CQ.atomsFormula Q.atoms).eval db μ =
        (FOFormula.and (CQ.atomsFormula Qrel.atoms) (CQ.atomsFormula Qineq.atoms)).eval db μ := by
      intro μ
      rw [CQ.eval_atomsFormula_perm db Q.atoms_nonempty hperm_all,
          CQ.eval_atomsFormula_eq_prod db (List.append_ne_nil_of_left_ne_nil hrc_ne _),
          List.map_append, List.prod_append,
          ← CQ.eval_atomsFormula_eq_prod db hrc_ne, hcov_absorb μ,
          ← CQ.eval_atomsFormula_eq_prod db hunc_ne,
          CQ.eval_atomsFormula_perm db hunc_ne hperm_ineq.symm]; rfl
    have hfv_atoms : (CQ.atomsFormula Q.atoms).freeVars =
        (FOFormula.and (CQ.atomsFormula Qrel.atoms) (CQ.atomsFormula Qineq.atoms)).freeVars := by
      rw [CQ.atomsFormula_freeVars Q.atoms_nonempty, FOFormula.freeVars_and]
      ext v
      simp only [Finset.mem_union, hcov_vars]
      rw [mem_foldr_vars, CQ.atomsFormula_freeVars Qineq.atoms_nonempty, mem_foldr_vars]
      constructor
      · rintro ⟨a, ha, hv⟩
        rcases List.mem_append.mp (hperm_all.subset ha) with harc | hau
        · exact Or.inl ((hcov_ineq_sub v).mp (by
            rw [CQ.atomsFormula_freeVars hrc_ne, mem_foldr_vars]; exact ⟨a, harc, hv⟩))
        · exact Or.inr ⟨a, hperm_ineq.symm.subset hau, hv⟩
      · rintro (hc | ⟨a, ha, hv⟩)
        · rcases mem_foldr_vars.mp (by
              rw [← CQ.atomsFormula_freeVars hrc_ne]; exact (hcov_ineq_sub v).mpr hc)
            with ⟨a, ha, hv⟩
          exact ⟨a, hperm_all.symm.subset (List.mem_append_left _ ha), hv⟩
        · exact ⟨a, hperm_all.symm.subset (List.mem_append_right _ (hperm_ineq.subset ha)), hv⟩
    have hrep : ∀ l : List Var, ∀ μ, (FOFormula.exList l (CQ.atomsFormula Q.atoms)).eval db μ =
          (FOFormula.exList l
            (.and (CQ.atomsFormula Qrel.atoms) (CQ.atomsFormula Qineq.atoms))).eval db μ := by
      intro l
      induction l with
      | nil => exact hatom_split
      | cons y rest ih =>
        intro μ
        have hfv' : (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).freeVars =
            (FOFormula.exList rest
              (.and (CQ.atomsFormula Qrel.atoms) (CQ.atomsFormula Qineq.atoms))).freeVars := by
          simp only [FOFormula.exList_freeVars, hfv_atoms]
        simp only [FOFormula.exList_cons]
        rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv']
        split_ifs
        · exact finsum_congr fun d => ih _
        · exact ih μ
    let bQ := Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Q.atoms).freeVars
    let bR := Qrel.boundVars.filter fun y => y ∈ (CQ.atomsFormula Qrel.atoms).freeVars
    let bI := Qineq.boundVars.filter fun y => y ∈ (CQ.atomsFormula Qineq.atoms).freeVars
    have hb_eq : bQ.toFinset = (bR ++ bI).toFinset := by
      ext y
      simp only [bQ, bR, bI, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_filter, decide_eq_true_eq]
      have hfreeQ : y ∈ Q.freeVars ↔ y ∈ (CQ.atomsFormula Q.atoms).freeVars ∧ y ∉ Q.boundVars := by
        rw [CQ.freeVars_eq, Q.headVars_eq_free, CQ.atomsFormula_freeVars Q.atoms_nonempty]
        simp [List.mem_toFinset]
      have hfreeR : y ∈ Qrel.freeVars ↔
          y ∈ (CQ.atomsFormula Qrel.atoms).freeVars ∧ y ∉ Qrel.boundVars := by
        rw [CQ.freeVars_eq, Qrel.headVars_eq_free, CQ.atomsFormula_freeVars Qrel.atoms_nonempty]
        simp [List.mem_toFinset]
      have hfreeI : y ∈ Qineq.freeVars ↔
          y ∈ (CQ.atomsFormula Qineq.atoms).freeVars ∧ y ∉ Qineq.boundVars := by
        rw [CQ.freeVars_eq, Qineq.headVars_eq_free, CQ.atomsFormula_freeVars Qineq.atoms_nonempty]
        simp [List.mem_toFinset]
      have hrel_fv := hrel.2 y
      have hineq_fv := hineq.2.1 y
      have hcv := hcov_vars y
      have hunc := hunc_vars y
      have hat := Finset.ext_iff.mp hfv_atoms y
      simp only [FOFormula.freeVars_and, Finset.mem_union] at hat
      constructor
      · rintro ⟨hybQ, hyatQ⟩
        have hy_not_fvQ : y ∉ Q.freeVars := fun h => (hfreeQ.mp h).2 hybQ
        rcases hat.mp hyatQ with hyR | hyI
        · left
          refine ⟨?_, hyR⟩
          by_contra hy_not_bR
          exact hy_not_fvQ (hrel_fv.mp (hfreeR.mpr ⟨hyR, hy_not_bR⟩)).1
        · right
          refine ⟨?_, hyI⟩
          by_contra hy_not_bI
          exact hy_not_fvQ (hineq_fv.mp (hfreeI.mpr ⟨hyI, hy_not_bI⟩)).1
      · rintro (⟨hybR, hyR⟩ | ⟨hybI, hyI⟩)
        · refine ⟨?_, hat.mpr (Or.inl hyR)⟩
          by_contra hy_not_bQ
          have hfvQ : y ∈ Q.freeVars := hfreeQ.mpr ⟨hat.mpr (Or.inl hyR), hy_not_bQ⟩
          have hfvR : y ∈ Qrel.freeVars := hrel_fv.mpr ⟨hfvQ, hcv.mp hyR⟩
          exact (hfreeR.mp hfvR).2 hybR
        · refine ⟨?_, hat.mpr (Or.inr hyI)⟩
          by_contra hy_not_bQ
          have hfvQ : y ∈ Q.freeVars := hfreeQ.mpr ⟨hat.mpr (Or.inr hyI), hy_not_bQ⟩
          have hfvI : y ∈ Qineq.freeVars := hineq_fv.mpr ⟨hfvQ, hunc hyI⟩
          exact (hfreeI.mp hfvI).2 hybI
    have hsafeR := (CQ.atomsFormula_isConj Qrel.atoms).isSafe
    have hsafeI := (CQ.atomsFormula_isConj Qineq.atoms).isSafe
    have hsafeRI : (FOFormula.and (CQ.atomsFormula Qrel.atoms)
        (CQ.atomsFormula Qineq.atoms)).IsSafe := ⟨hsafeR, hsafeI⟩
    rw [CQ.bodyFormula_eq, CQ.bodyFormula_eq, CQ.bodyFormula_eq, hrep Q.boundVars ν,
        FOFormula.eval_exList_filter_freeVars db Q.boundVars _ ν,
        FOFormula.eval_exList_filter_freeVars db Qrel.boundVars _ ν,
        FOFormula.eval_exList_filter_freeVars db Qineq.boundVars _ ν]
    have hfilt_eq : (Q.boundVars.filter fun y =>
        y ∈ (FOFormula.and (CQ.atomsFormula Qrel.atoms) (CQ.atomsFormula Qineq.atoms)).freeVars) =
        bQ := by
      simp only [bQ, hfv_atoms]
    rw [hfilt_eq, FOFormula.eval_exList_congr_toFinset db hsafeRI hb_eq ν,
        FOFormula.eval_exList_and_disjoint db hsafeR hsafeI
          (fun y hy hmem => hunc_vars y hmem ((hcov_vars y).mp (by
            simpa [bR] using (List.mem_filter.mp hy).2)))
          (fun y hy hmem => hunc_vars y (by simpa [bI] using (List.mem_filter.mp hy).2)
            ((hcov_vars y).mp hmem)) ν]
  · -- Case 2: `uncovIneqs = []` (`Qineq` evaluates identically to `1`!)
    have hQineq_fv_empty : Qineq.freeVars = ∅ := by
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hv
      have hunc_v : ¬ Q.IsCoveredVar v := ((hineq.2.1 v).mp hv).2
      have hv_body : v ∈ Q.atoms.foldr (fun a s => a.vars ∪ s) ∅ := by
        have hvQ : v ∈ Q.freeVars := ((hineq.2.1 v).mp hv).1
        rw [CQ.freeVars_eq, Q.headVars_eq_free] at hvQ
        exact (Finset.mem_sdiff.mp hvQ).1
      rcases mem_foldr_vars.mp hv_body with ⟨a, haQ, hva⟩
      cases a with
      | rel r args => exact hunc_v ⟨.rel r args, haQ, rfl, hva⟩
      | le x c =>
        have : v = x := Finset.mem_singleton.mp hva
        subst this
        have hmem_unc : CQAtom.le v c ∈ Q.uncoveredIneqs :=
          List.mem_filter.mpr ⟨haQ, by simp [hunc_v]⟩
        rw [hunc_nil] at hmem_unc; cases hmem_unc
    have hQineq_one : Qineq.bodyFormula.eval db ν = 1 := by
      apply hone_eval Qineq.atoms Qineq.atoms_nonempty hall_one Qineq.boundVars
      intro v hv
      by_contra hnot
      have hv_free : v ∈ Qineq.freeVars := by
        rw [CQ.freeVars_eq, Qineq.headVars_eq_free, ← CQ.atomsFormula_freeVars Qineq.atoms_nonempty]
        exact Finset.mem_sdiff.mpr ⟨hv, by simpa [List.mem_toFinset] using hnot⟩
      rw [hQineq_fv_empty] at hv_free; exact Finset.notMem_empty v hv_free
    rw [hQineq_one, mul_one]
    have hperm_rc : Q.atoms.Perm (relAtoms ++ covIneqs) := by
      simpa [uncovIneqs, hunc_nil] using hperm_all
    have hatom_eq : ∀ μ, (CQ.atomsFormula Q.atoms).eval db μ =
        (CQ.atomsFormula Qrel.atoms).eval db μ := fun μ => by
      rw [CQ.eval_atomsFormula_perm db Q.atoms_nonempty hperm_rc, hcov_absorb μ]
    have hfv_eq : (CQ.atomsFormula Q.atoms).freeVars = (CQ.atomsFormula Qrel.atoms).freeVars := by
      ext v
      rw [CQ.atomsFormula_freeVars Q.atoms_nonempty, hcov_vars, ← hcov_ineq_sub,
          CQ.atomsFormula_freeVars hrc_ne, mem_foldr_vars, mem_foldr_vars]
      exact ⟨fun ⟨a, ha, hv⟩ => ⟨a, hperm_rc.subset ha, hv⟩,
             fun ⟨a, ha, hv⟩ => ⟨a, hperm_rc.symm.subset ha, hv⟩⟩
    have hrep : ∀ l : List Var, ∀ μ, (FOFormula.exList l (CQ.atomsFormula Q.atoms)).eval db μ =
          (FOFormula.exList l (CQ.atomsFormula Qrel.atoms)).eval db μ := by
      intro l
      induction l with
      | nil => exact hatom_eq
      | cons y rest ih =>
        intro μ
        have hfv' : (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).freeVars =
            (FOFormula.exList rest (CQ.atomsFormula Qrel.atoms)).freeVars := by
          simp only [FOFormula.exList_freeVars, hfv_eq]
        simp only [FOFormula.exList_cons]
        rw [FOFormula.eval_ex, FOFormula.eval_ex, hfv']
        split_ifs
        · exact finsum_congr fun d => ih _
        · exact ih μ
    have hb_eq : (Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Qrel.atoms).freeVars).toFinset =
        (Qrel.boundVars.filter fun y => y ∈ (CQ.atomsFormula Qrel.atoms).freeVars).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      have hfreeQ : y ∈ Q.freeVars ↔
          y ∈ (CQ.atomsFormula Qrel.atoms).freeVars ∧ y ∉ Q.boundVars := by
        rw [CQ.freeVars_eq, Q.headVars_eq_free, ← CQ.atomsFormula_freeVars Q.atoms_nonempty, hfv_eq]
        simp [List.mem_toFinset]
      have hfreeR : y ∈ Qrel.freeVars ↔
          y ∈ (CQ.atomsFormula Qrel.atoms).freeVars ∧ y ∉ Qrel.boundVars := by
        rw [CQ.freeVars_eq, Qrel.headVars_eq_free, CQ.atomsFormula_freeVars Qrel.atoms_nonempty]
        simp [List.mem_toFinset]
      have hrel_fv := hrel.2 y
      have hcv := hcov_vars y
      constructor
      · rintro ⟨hybQ, hyR⟩
        refine ⟨?_, hyR⟩
        by_contra hy_not_bR
        exact (hfreeQ.mp (hrel_fv.mp (hfreeR.mpr ⟨hyR, hy_not_bR⟩)).1).2 hybQ
      · rintro ⟨hybR, hyR⟩
        refine ⟨?_, hyR⟩
        by_contra hy_not_bQ
        exact (hfreeR.mp (hrel_fv.mpr ⟨hfreeQ.mpr ⟨hyR, hy_not_bQ⟩, hcv.mp hyR⟩)).2 hybR
    have hsafeR := (CQ.atomsFormula_isConj Qrel.atoms).isSafe
    rw [CQ.bodyFormula_eq, CQ.bodyFormula_eq, hrep Q.boundVars ν,
        FOFormula.eval_exList_filter_freeVars db Q.boundVars _ ν,
        FOFormula.eval_exList_filter_freeVars db Qrel.boundVars _ ν,
        FOFormula.eval_exList_congr_toFinset db hsafeR hb_eq ν]
end CartProd

end
end Papers.arxiv_2310_04118
