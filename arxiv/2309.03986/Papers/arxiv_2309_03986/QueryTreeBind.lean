module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-Horizon `QueryTree` Composition and Relabeling

This module defines partial-tree composition `QueryTree.bindOpt` and query relabeling
`QueryTree.mapQuery` on `QueryTree`, establishing exact output-probability, total-query, and
per-query-count identities together with monotonicity lemmas used for unbounded `SeqStrategy.bind`
sandwiches.

## Main declarations

- `QueryTree.outputProb_none_add_sum_some`
- `QueryTree.bindOpt`, `QueryTree.bindOpt_outputProb_mono`,
  `QueryTree.bindOpt_expectedTotalQueries_mono`, `QueryTree.bindOpt_expectedQueryCount_mono`,
  `QueryTree.bindOpt_outputProb`, `QueryTree.bindOpt_expectedTotalQueries`,
  `QueryTree.bindOpt_expectedQueryCount`
- `QueryTree.mapQuery`, `QueryTree.mapQuery_outputProb`, `QueryTree.mapQuery_expectedTotalQueries`,
  `QueryTree.mapQuery_expectedQueryCount_of_notMem`, `QueryTree.mapQuery_expectedQueryCount_const`

## Source correspondence

- `journal_paper.tex`:
  - Finite-horizon tree composition and query-site relabeling supporting Algorithms 1–6.

## Formalization Notes

None.
-/

public section

open Real Set

namespace Papers.arxiv_2309_03986

namespace QueryTree

variable {Q Q' α β : Type*}

/-- Sum of all `outputProb`s over `Option α` in a `QueryTree Q (Option α)`:
`T.outputProb ν none + ∑ a : α, T.outputProb ν (some a) = 1`. -/
theorem outputProb_none_add_sum_some [Fintype α] [DecidableEq α]
    (T : QueryTree Q (Option α)) (ν : Q → ℝ) :
    T.outputProb ν none + ∑ a : α, T.outputProb ν (some a) = 1 := by
  have hsum_opt : ∑ x : Option α, T.outputProb ν x = 1 := by
    rw [← T.sum_outputProb_eq_one ν]
  have hsplit : ∑ x : Option α, T.outputProb ν x =
      T.outputProb ν none + ∑ a : α, T.outputProb ν (some a) :=
    Fintype.sum_option (fun x ↦ T.outputProb ν x)
  linarith

/-- Composes a partial tree `T : QueryTree Q (Option α)` with continuation trees
`K : α → QueryTree Q (Option β)`, leaving unhalted `none` leaves as `none`. -/
def bindOpt : QueryTree Q (Option α) → (α → QueryTree Q (Option β)) → QueryTree Q (Option β)
  | leaf none, _ => leaf none
  | leaf (some a), K => K a
  | node q onF onT, K => node q (onF.bindOpt K) (onT.bindOpt K)

@[simp]
theorem bindOpt_leaf_none (K : α → QueryTree Q (Option β)) :
    (leaf none : QueryTree Q (Option α)).bindOpt K = leaf none := (rfl)

@[simp]
theorem bindOpt_leaf_some (a : α) (K : α → QueryTree Q (Option β)) :
    (leaf (some a) : QueryTree Q (Option α)).bindOpt K = K a := (rfl)

@[simp]
theorem bindOpt_node (q : Q) (onF onT : QueryTree Q (Option α))
    (K : α → QueryTree Q (Option β)) :
    (node q onF onT).bindOpt K = node q (onF.bindOpt K) (onT.bindOpt K) := (rfl)

theorem bindOpt_outputProb_mono [DecidableEq β]
    (T : QueryTree Q (Option α)) {K₁ K₂ : α → QueryTree Q (Option β)}
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (b : β)
    (hle : ∀ a : α, (K₁ a).outputProb ν (some b) ≤ (K₂ a).outputProb ν (some b)) :
    (T.bindOpt K₁).outputProb ν (some b) ≤ (T.bindOpt K₂).outputProb ν (some b) := by
  induction T with
  | leaf x => cases x with | none => exact le_rfl | some a => exact hle a
  | node q onF onT ihF ihT =>
    simp only [bindOpt_node, outputProb_node]
    exact add_le_add (mul_le_mul_of_nonneg_left ihF (sub_nonneg.mpr (hν q).right))
      (mul_le_mul_of_nonneg_left ihT (hν q).left)

theorem bindOpt_expectedTotalQueries_mono
    (T : QueryTree Q (Option α)) {K₁ K₂ : α → QueryTree Q (Option β)}
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1)
    (hle : ∀ a : α, (K₁ a).expectedTotalQueries ν ≤ (K₂ a).expectedTotalQueries ν) :
    (T.bindOpt K₁).expectedTotalQueries ν ≤ (T.bindOpt K₂).expectedTotalQueries ν := by
  induction T with
  | leaf x => cases x with | none => exact le_rfl | some a => exact hle a
  | node q onF onT ihF ihT =>
    simp only [bindOpt_node, expectedTotalQueries_node]
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ihF (sub_nonneg.mpr (hν q).right)))
      (mul_le_mul_of_nonneg_left ihT (hν q).left)

theorem bindOpt_expectedQueryCount_mono [DecidableEq Q]
    (T : QueryTree Q (Option α)) {K₁ K₂ : α → QueryTree Q (Option β)}
    {ν : Q → ℝ} (hν : ∀ q, ν q ∈ Set.Icc 0 1) (q₀ : Q)
    (hle : ∀ a : α, (K₁ a).expectedQueryCount ν q₀ ≤ (K₂ a).expectedQueryCount ν q₀) :
    (T.bindOpt K₁).expectedQueryCount ν q₀ ≤ (T.bindOpt K₂).expectedQueryCount ν q₀ := by
  induction T with
  | leaf x => cases x with | none => exact le_rfl | some a => exact hle a
  | node q onF onT ihF ihT =>
    simp only [bindOpt_node, expectedQueryCount_node]
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ihF (sub_nonneg.mpr (hν q).right)))
      (mul_le_mul_of_nonneg_left ihT (hν q).left)

/-- Exact output probability formula for `QueryTree.bindOpt`. -/
theorem bindOpt_outputProb [Fintype α] [DecidableEq α] [DecidableEq β]
    (T : QueryTree Q (Option α)) (K : α → QueryTree Q (Option β)) (ν : Q → ℝ) (b : β) :
    (T.bindOpt K).outputProb ν (some b) =
      ∑ a : α, T.outputProb ν (some a) * (K a).outputProb ν (some b) := by
  induction T with
  | leaf x => cases x with | none => simp | some a₀ => simp
  | node q onF onT ihF ihT =>
    simp only [bindOpt_node, outputProb_node, ihF, ihT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Exact expected total queries formula for `QueryTree.bindOpt`. -/
theorem bindOpt_expectedTotalQueries [Fintype α] [DecidableEq α]
    (T : QueryTree Q (Option α)) (K : α → QueryTree Q (Option β)) (ν : Q → ℝ) :
    (T.bindOpt K).expectedTotalQueries ν =
      T.expectedTotalQueries ν +
        ∑ a : α, T.outputProb ν (some a) * (K a).expectedTotalQueries ν := by
  induction T with
  | leaf x => cases x with | none => simp | some a₀ => simp
  | node q onF onT ihF ihT =>
    simp only [bindOpt_node, expectedTotalQueries_node, outputProb_node, ihF, ihT]
    have hsum :
        (1 - ν q) * ∑ a : α, onF.outputProb ν (some a) * (K a).expectedTotalQueries ν +
          ν q * ∑ a : α, onT.outputProb ν (some a) * (K a).expectedTotalQueries ν =
        ∑ a : α, ((1 - ν q) * onF.outputProb ν (some a) +
          ν q * onT.outputProb ν (some a)) * (K a).expectedTotalQueries ν := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith

/-- Exact per-query expected count formula for `QueryTree.bindOpt`. -/
theorem bindOpt_expectedQueryCount [Fintype α] [DecidableEq α] [DecidableEq Q]
    (T : QueryTree Q (Option α)) (K : α → QueryTree Q (Option β)) (ν : Q → ℝ) (q : Q) :
    (T.bindOpt K).expectedQueryCount ν q =
      T.expectedQueryCount ν q +
        ∑ a : α, T.outputProb ν (some a) * (K a).expectedQueryCount ν q := by
  induction T with
  | leaf x => cases x with | none => simp | some a₀ => simp
  | node q₀ onF onT ihF ihT =>
    simp only [bindOpt_node, expectedQueryCount_node, outputProb_node, ihF, ihT]
    have hsum :
        (1 - ν q₀) * ∑ a : α, onF.outputProb ν (some a) * (K a).expectedQueryCount ν q +
          ν q₀ * ∑ a : α, onT.outputProb ν (some a) * (K a).expectedQueryCount ν q =
        ∑ a : α, ((1 - ν q₀) * onF.outputProb ν (some a) +
          ν q₀ * onT.outputProb ν (some a)) * (K a).expectedQueryCount ν q := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    linarith

/-- Relabels query sites along `f : Q → Q'` while preserving outcomes. -/
def mapQuery (f : Q → Q') : QueryTree Q α → QueryTree Q' α
  | leaf a => leaf a
  | node q onF onT => node (f q) (onF.mapQuery f) (onT.mapQuery f)

@[simp]
theorem mapQuery_leaf (f : Q → Q') (a : α) : (leaf a).mapQuery f = leaf a := (rfl)

@[simp]
theorem mapQuery_node (f : Q → Q') (q : Q) (onF onT : QueryTree Q α) :
    (node q onF onT).mapQuery f = node (f q) (onF.mapQuery f) (onT.mapQuery f) := (rfl)

theorem mapQuery_outputProb [DecidableEq α] (f : Q → Q') (T : QueryTree Q α)
    (ν : Q' → ℝ) (a : α) :
    (T.mapQuery f).outputProb ν a = T.outputProb (ν ∘ f) a := by
  induction T with
  | leaf b => simp
  | node q onF onT ihF ihT =>
    simp only [mapQuery_node, outputProb_node, ihF, ihT, Function.comp_apply]

theorem mapQuery_expectedTotalQueries (f : Q → Q') (T : QueryTree Q α) (ν : Q' → ℝ) :
    (T.mapQuery f).expectedTotalQueries ν = T.expectedTotalQueries (ν ∘ f) := by
  induction T with
  | leaf b => simp
  | node q onF onT ihF ihT =>
    simp only [mapQuery_node, expectedTotalQueries_node, ihF, ihT, Function.comp_apply]

theorem mapQuery_expectedQueryCount_of_notMem [DecidableEq Q'] {f : Q → Q'}
    (T : QueryTree Q α) (ν : Q' → ℝ) {q' : Q'} (hq' : ∀ q : Q, f q ≠ q') :
    (T.mapQuery f).expectedQueryCount ν q' = 0 := by
  induction T with
  | leaf b => simp
  | node q onF onT ihF ihT =>
    simp only [mapQuery_node, expectedQueryCount_node, hq' q, ↓reduceIte, ihF, ihT,
      mul_zero, add_zero]

theorem mapQuery_expectedQueryCount_const [DecidableEq Q'] (q₀ : Q')
    (T : QueryTree Unit α) (ν : Q' → ℝ) :
    (T.mapQuery fun _ : Unit ↦ q₀).expectedQueryCount ν q₀ =
      T.expectedTotalQueries (fun _ : Unit ↦ ν q₀) := by
  induction T with
  | leaf b => simp
  | node _ onF onT ihF ihT =>
    simp only [mapQuery_node, expectedQueryCount_node, ↓reduceIte, expectedTotalQueries_node,
      ihF, ihT]

end QueryTree

end Papers.arxiv_2309_03986
