module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05335.Bifurcations
public import Papers.arxiv_2308_05335.EigenvalueMatching
public import Papers.arxiv_2308_05335.MigrationAndGrid

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive Predictor-Corrector Sampling

Formalization of Section 5 from Davide Pradovera and Alessandro Borghi,
*"Match-based solution of general parametric eigenvalue problems"*
(`arXiv:2308.05335`, `ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Midpoint and quarter-point test grids**: `Papers.arxiv_2308_05335.gridMidpoints`,
  `Papers.arxiv_2308_05335.gridMidpoints_mem_Ioo`,
  `Papers.arxiv_2308_05335.gridMidpoints_strictMono`,
  `Papers.arxiv_2308_05335.gridLeftQuarterpoints`,
  `Papers.arxiv_2308_05335.gridRightQuarterpoints`.
- **Pointwise matched max-error & refinement criterion**:
  `Papers.arxiv_2308_05335.unbalancedMatchedMaxError`,
  `Papers.arxiv_2308_05335.unbalancedMatchedMaxError_le_unbalancedPairLoss`,
  `Papers.arxiv_2308_05335.unbalancedPairLoss_le_min_mul_unbalancedMatchedMaxError`,
  `Papers.arxiv_2308_05335.needsMidpointRefinement`,
  `Papers.arxiv_2308_05335.needsMidpointRefinementStrict`,
  `Papers.arxiv_2308_05335.not_needsMidpointRefinementStrict_iff`.
- **Adaptive grid refinement & convergence fixed point**:
  `Papers.arxiv_2308_05335.adaptiveRefinedNodeSet`,
  `Papers.arxiv_2308_05335.disjoint_grid_flaggedMidpoints`,
  `Papers.arxiv_2308_05335.adaptiveRefinedNodeSet_card`,
  `Papers.arxiv_2308_05335.adaptiveRefinedNodeSet_eq_iff`,
  `Papers.arxiv_2308_05335.card_lt_adaptiveRefinedNodeSet_card_iff`,
  `Papers.arxiv_2308_05335.midpointRefinementFlags`.
- **Sub-grid crossing fooling counterexample**: `Papers.arxiv_2308_05335.foolBranch1`,
  `Papers.arxiv_2308_05335.foolBranch2`, `Papers.arxiv_2308_05335.foolCrossingMatrix`,
  `Papers.arxiv_2308_05335.foolCrossingMatrix_midpoint_fools_adaptive`,
  `Papers.arxiv_2308_05335.foolCrossingMatrix_quarterpoint_triggers_refinement`.

## Source correspondence

Corresponds to `ex_article.tex` (`\label{sec:4}`, lines 373–422):
- `\label{algo:adaptive}`, line `\ref{item:refine}`: `gridMidpoints`, `gridMidpoints_mem_Ioo`,
  `gridMidpoints_strictMono`, `adaptiveRefinedNodeSet`, `disjoint_grid_flaggedMidpoints`,
  `adaptiveRefinedNodeSet_card`, `adaptiveRefinedNodeSet_eq_iff`,
  `card_lt_adaptiveRefinedNodeSet_card_iff`, `midpointRefinementFlags`.
- Line `\ref{item:test}` and migration-count variant (`ex_article.tex:403-409`):
  `unbalancedMatchedMaxError`, `unbalancedMatchedMaxError_le_unbalancedPairLoss`,
  `unbalancedPairLoss_le_min_mul_unbalancedMatchedMaxError`, `needsMidpointRefinement`,
  `needsMidpointRefinementStrict`, `not_needsMidpointRefinementStrict_iff`.
- `\label{rem:fooled}`, `\label{fig:fooled}` (`ex_article.tex:411-422`): `gridLeftQuarterpoints`,
  `gridRightQuarterpoints`, `foolBranch1`, `foolBranch2`, `foolCrossingMatrix`,
  `foolCrossingMatrix_midpoint_fools_adaptive`,
  `foolCrossingMatrix_quarterpoint_triggers_refinement`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

/-! ### Midpoint and quarter-point test grids -/

/-- Midpoint test grid `p̂_j = (p_j + p_{j+1}) / 2` over the `S + 1` subintervals of `grid`. -/
def gridMidpoints {S : ℕ} (grid : Fin (S + 2) → ℝ) : Fin (S + 1) → ℝ :=
  fun j ↦ (grid j.castSucc + grid j.succ) / 2

lemma gridMidpoints_def {S : ℕ} (grid : Fin (S + 2) → ℝ) :
    gridMidpoints grid = fun j ↦ (grid j.castSucc + grid j.succ) / 2 := rfl

@[simp, grind =]
lemma gridMidpoints_apply {S : ℕ} (grid : Fin (S + 2) → ℝ) (j : Fin (S + 1)) :
    gridMidpoints grid j = (grid j.castSucc + grid j.succ) / 2 := rfl

/-- Each midpoint `gridMidpoints grid j` lies strictly inside `(grid j.castSucc, grid j.succ)`
whenever `grid` is strictly increasing. -/
theorem gridMidpoints_mem_Ioo {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (j : Fin (S + 1)) :
    grid j.castSucc < gridMidpoints grid j ∧ gridMidpoints grid j < grid j.succ := by
  have hlt : grid j.castSucc < grid j.succ := hgrid Fin.castSucc_lt_succ
  simp only [gridMidpoints_apply]; constructor <;> linarith

/-- The midpoint test grid of a strictly increasing grid is strictly increasing. -/
theorem gridMidpoints_strictMono {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid) :
    StrictMono (gridMidpoints grid) := by
  intro j₁ j₂ hj
  have hlt₁ : grid j₁.castSucc < grid j₂.castSucc := hgrid (Fin.castSucc_lt_castSucc_iff.mpr hj)
  have hlt₂ : grid j₁.succ < grid j₂.succ := hgrid (Fin.succ_lt_succ_iff.mpr hj)
  simp only [gridMidpoints_apply]; linarith

/-- Every midpoint lies in the closed outer grid interval `[grid 0, grid (Fin.last (S + 1))]`. -/
theorem gridMidpoints_mem_Icc {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (j : Fin (S + 1)) :
    gridMidpoints grid j ∈ Set.Icc (grid 0) (grid (Fin.last (S + 1))) := by
  obtain ⟨hlo, hhi⟩ := gridMidpoints_mem_Ioo hgrid j
  refine ⟨le_trans (hgrid.monotone (Fin.zero_le _)) hlo.le,
    le_trans hhi.le (hgrid.monotone (Fin.le_last _))⟩

/-- No midpoint coincides with any existing node of a strictly increasing grid. -/
theorem gridMidpoints_ne_grid {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (j : Fin (S + 1)) (k : Fin (S + 2)) : gridMidpoints grid j ≠ grid k := by
  obtain ⟨hlo, hhi⟩ := gridMidpoints_mem_Ioo hgrid j
  rcases le_or_gt k.val j.val with hle | hgt
  · have hk : k ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hle
    exact ne_of_gt (lt_of_le_of_lt (hgrid.monotone hk) hlo)
  · have hk : j.succ ≤ k := Fin.le_iff_val_le_val.mpr hgt
    exact ne_of_lt (lt_of_lt_of_le hhi (hgrid.monotone hk))

/-- Left quarter-point test grid `(3 p_j + p_{j+1}) / 4` over the `S + 1` subintervals. -/
def gridLeftQuarterpoints {S : ℕ} (grid : Fin (S + 2) → ℝ) : Fin (S + 1) → ℝ :=
  fun j ↦ (3 * grid j.castSucc + grid j.succ) / 4

lemma gridLeftQuarterpoints_def {S : ℕ} (grid : Fin (S + 2) → ℝ) :
    gridLeftQuarterpoints grid = fun j ↦ (3 * grid j.castSucc + grid j.succ) / 4 := rfl

@[simp, grind =]
lemma gridLeftQuarterpoints_apply {S : ℕ} (grid : Fin (S + 2) → ℝ) (j : Fin (S + 1)) :
    gridLeftQuarterpoints grid j = (3 * grid j.castSucc + grid j.succ) / 4 := rfl

/-- Right quarter-point test grid `(p_j + 3 p_{j+1}) / 4` over the `S + 1` subintervals. -/
def gridRightQuarterpoints {S : ℕ} (grid : Fin (S + 2) → ℝ) : Fin (S + 1) → ℝ :=
  fun j ↦ (grid j.castSucc + 3 * grid j.succ) / 4

lemma gridRightQuarterpoints_def {S : ℕ} (grid : Fin (S + 2) → ℝ) :
    gridRightQuarterpoints grid = fun j ↦ (grid j.castSucc + 3 * grid j.succ) / 4 := rfl

@[simp, grind =]
lemma gridRightQuarterpoints_apply {S : ℕ} (grid : Fin (S + 2) → ℝ) (j : Fin (S + 1)) :
    gridRightQuarterpoints grid j = (grid j.castSucc + 3 * grid j.succ) / 4 := rfl

/-- Both quarter-points lie strictly between `grid j.castSucc` and `grid j.succ` when `grid` is
strictly increasing. -/
theorem gridQuarterpoints_mem_Ioo {S : ℕ} {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (j : Fin (S + 1)) :
    gridLeftQuarterpoints grid j ∈ Set.Ioo (grid j.castSucc) (grid j.succ) ∧
      gridRightQuarterpoints grid j ∈ Set.Ioo (grid j.castSucc) (grid j.succ) := by
  have hlt : grid j.castSucc < grid j.succ := hgrid Fin.castSucc_lt_succ
  simp only [gridLeftQuarterpoints_apply, gridRightQuarterpoints_apply, Set.mem_Ioo]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Pointwise matched max-error and refinement criteria -/

/-- Maximum pairwise distance `max_{i=1..min(Ñ,N)} ‖pred (σ i) - ref (τ i)‖` across the matched
eigenvalue pairs (returning `0` when `min Ntilde N = 0`). -/
def unbalancedMatchedMaxError {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) : ℝ :=
  if h : 0 < min Ntilde N then
    (Finset.univ (α := Fin (min Ntilde N))).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
        ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖)
  else 0

lemma unbalancedMatchedMaxError_def {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) :
    unbalancedMatchedMaxError pred ref σ τ =
      if h : 0 < min Ntilde N then
        (Finset.univ (α := Fin (min Ntilde N))).sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun i ↦ ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
            ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖)
      else 0 := rfl

/-- When `min Ntilde N = 0`, the matched max-error vanishes. -/
theorem unbalancedMatchedMaxError_eq_zero_of_min_eq_zero {Ntilde N : ℕ}
    (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde))
    (τ : Equiv.Perm (Fin N)) (hmin : min Ntilde N = 0) :
    unbalancedMatchedMaxError pred ref σ τ = 0 := by
  rw [unbalancedMatchedMaxError_def, dite_eq_right (fun h ↦ absurd h (by omega))]

/-- Every matched pair distance is bounded above by `unbalancedMatchedMaxError`. -/
theorem norm_sub_le_unbalancedMatchedMaxError {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N))
    (i : Fin (min Ntilde N)) :
    ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
      ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖ ≤
      unbalancedMatchedMaxError pred ref σ τ := by
  rw [unbalancedMatchedMaxError_def, dite_eq_left i.pos]
  exact Finset.le_sup' (fun k : Fin (min Ntilde N) ↦
    ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) k)) -
      ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) k))‖) (Finset.mem_univ i)

/-- Nonnegativity of `unbalancedMatchedMaxError`. -/
theorem unbalancedMatchedMaxError_nonneg {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) :
    0 ≤ unbalancedMatchedMaxError pred ref σ τ := by
  rw [unbalancedMatchedMaxError_def]
  split_ifs with h
  · exact le_trans (norm_nonneg _) (Finset.le_sup' (fun k : Fin (min Ntilde N) ↦
      ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) k)) -
        ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) k))‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Upper-bound characterization of `unbalancedMatchedMaxError`. -/
theorem unbalancedMatchedMaxError_le_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (r : ℝ) :
    unbalancedMatchedMaxError pred ref σ τ ≤ r ↔
      0 ≤ r ∧ ∀ i : Fin (min Ntilde N),
        ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
          ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖ ≤ r := by
  rw [unbalancedMatchedMaxError_def]
  split_ifs with h
  · refine ⟨fun hle ↦ ⟨le_trans (norm_nonneg _) ((Finset.le_sup' (fun i : Fin (min Ntilde N) ↦
        ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
          ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖)
        (Finset.mem_univ ⟨0, h⟩)).trans hle),
      fun i ↦ (Finset.le_sup' (fun k : Fin (min Ntilde N) ↦
        ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) k)) -
          ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) k))‖)
        (Finset.mem_univ i)).trans hle⟩,
      fun ⟨_, hall⟩ ↦ Finset.sup'_le _ _ fun i _ ↦ hall i⟩
  · refine ⟨fun hr ↦ ⟨hr, fun i ↦ False.elim (h i.pos)⟩, fun ⟨hr, _⟩ ↦ hr⟩

/-- Strict lower-bound characterization of `unbalancedMatchedMaxError` for `0 ≤ r`. -/
theorem lt_unbalancedMatchedMaxError_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) {r : ℝ}
    (hr : 0 ≤ r) :
    r < unbalancedMatchedMaxError pred ref σ τ ↔
      ∃ i : Fin (min Ntilde N),
        r < ‖pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) -
          ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i))‖ := by
  rw [← not_iff_not, not_lt, not_exists, unbalancedMatchedMaxError_le_iff]
  simp [hr]

/-- Vanishing of `unbalancedMatchedMaxError` characterizes exact agreement on all matched pairs. -/
theorem unbalancedMatchedMaxError_eq_zero_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) :
    unbalancedMatchedMaxError pred ref σ τ = 0 ↔
      ∀ i : Fin (min Ntilde N),
        pred (σ (Fin.castLE (Nat.min_le_left Ntilde N) i)) =
          ref (τ (Fin.castLE (Nat.min_le_right Ntilde N) i)) := by
  rw [le_antisymm_iff, unbalancedMatchedMaxError_le_iff]
  refine ⟨fun ⟨⟨_, hall⟩, _⟩ i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hall i)),
    fun heq ↦ ⟨⟨le_rfl, fun i ↦ by simp [heq i]⟩, unbalancedMatchedMaxError_nonneg pred ref σ τ⟩⟩

/-- The `ℓ^∞` matched error never exceeds the `ℓ^1` unbalanced matching loss. -/
theorem unbalancedMatchedMaxError_le_unbalancedPairLoss {Ntilde N : ℕ}
    (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde))
    (τ : Equiv.Perm (Fin N)) :
    unbalancedMatchedMaxError pred ref σ τ ≤
      unbalancedPairLoss (eigenvalueCost pred ref) σ τ := by
  rw [unbalancedMatchedMaxError_le_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [unbalancedPairLoss_apply]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  · rw [unbalancedPairLoss_apply]
    simpa only [eigenvalueCost_apply] using
      Finset.single_le_sum (f := fun j : Fin (min Ntilde N) ↦
        eigenvalueCost pred ref (σ (Fin.castLE (Nat.min_le_left Ntilde N) j))
          (τ (Fin.castLE (Nat.min_le_right Ntilde N) j)))
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The `ℓ^1` unbalanced matching loss is at most `min Ntilde N` times the `ℓ^∞` matched error. -/
theorem unbalancedPairLoss_le_min_mul_unbalancedMatchedMaxError {Ntilde N : ℕ}
    (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde))
    (τ : Equiv.Perm (Fin N)) :
    unbalancedPairLoss (eigenvalueCost pred ref) σ τ ≤
      (min Ntilde N : ℝ) * unbalancedMatchedMaxError pred ref σ τ := by
  rw [unbalancedPairLoss_apply]
  have hsum := Finset.sum_le_card_nsmul (Finset.univ (α := Fin (min Ntilde N)))
    (fun i ↦ eigenvalueCost pred ref (σ (Fin.castLE (Nat.min_le_left Ntilde N) i))
      (τ (Fin.castLE (Nat.min_le_right Ntilde N) i)))
    (unbalancedMatchedMaxError pred ref σ τ)
    (fun i _ ↦ norm_sub_le_unbalancedMatchedMaxError pred ref σ τ i)
  simpa [nsmul_eq_mul] using hsum

/-- Standard midpoint refinement predicate (`ex_article.tex:405`): flag test point for
refinement iff the matched max-error strictly exceeds `ε`. -/
def needsMidpointRefinement {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) : Prop :=
  ε < unbalancedMatchedMaxError pred ref σ τ

lemma needsMidpointRefinement_def {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    needsMidpointRefinement pred ref σ τ ε ↔
      ε < unbalancedMatchedMaxError pred ref σ τ := Iff.rfl

@[simp, grind =]
lemma needsMidpointRefinement_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    needsMidpointRefinement pred ref σ τ ε ↔
      ε < unbalancedMatchedMaxError pred ref σ τ := Iff.rfl

/-- Count-sensitive refinement predicate (`ex_article.tex:409`): also treat any mismatch
`Ntilde ≠ N` in eigenvalue counts as a failure triggering refinement. -/
def needsMidpointRefinementStrict {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) : Prop :=
  Ntilde ≠ N ∨ ε < unbalancedMatchedMaxError pred ref σ τ

lemma needsMidpointRefinementStrict_def {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    needsMidpointRefinementStrict pred ref σ τ ε ↔
      Ntilde ≠ N ∨ ε < unbalancedMatchedMaxError pred ref σ τ := Iff.rfl

@[simp, grind =]
lemma needsMidpointRefinementStrict_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ) (ref : Fin N → ℂ)
    (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    needsMidpointRefinementStrict pred ref σ τ ε ↔
      Ntilde ≠ N ∨ ε < unbalancedMatchedMaxError pred ref σ τ := Iff.rfl

/-- Standard midpoint refinement implies count-sensitive refinement. -/
theorem needsMidpointRefinement_imp_strict {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    needsMidpointRefinement pred ref σ τ ε →
      needsMidpointRefinementStrict pred ref σ τ ε :=
  Or.inr

/-- Passing the count-sensitive refinement test requires equal eigenvalue counts `Ntilde = N`
and matched max-error `≤ ε`. -/
theorem not_needsMidpointRefinementStrict_iff {Ntilde N : ℕ} (pred : Fin Ntilde → ℂ)
    (ref : Fin N → ℂ) (σ : Equiv.Perm (Fin Ntilde)) (τ : Equiv.Perm (Fin N)) (ε : ℝ) :
    ¬ needsMidpointRefinementStrict pred ref σ τ ε ↔
      Ntilde = N ∧ unbalancedMatchedMaxError pred ref σ τ ≤ ε := by
  simp [needsMidpointRefinementStrict_iff, not_or]

/-! ### One predictor-corrector step and convergence fixed-point -/

/-- Updated finite set of collocation points after inserting the midpoints of all subintervals
flagged by `flagged : Fin (S + 1) → Bool`. -/
def adaptiveRefinedNodeSet {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (flagged : Fin (S + 1) → Bool) : Finset ℝ :=
  (Finset.univ.image grid) ∪
    ((Finset.univ.filter fun j ↦ flagged j = true).image (gridMidpoints grid))

lemma adaptiveRefinedNodeSet_def {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (flagged : Fin (S + 1) → Bool) :
    adaptiveRefinedNodeSet grid flagged =
      (Finset.univ.image grid) ∪
        ((Finset.univ.filter fun j ↦ flagged j = true).image (gridMidpoints grid)) := rfl

@[simp, grind =]
lemma mem_adaptiveRefinedNodeSet_iff {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (flagged : Fin (S + 1) → Bool) (x : ℝ) :
    x ∈ adaptiveRefinedNodeSet grid flagged ↔
      (∃ k : Fin (S + 2), grid k = x) ∨
        (∃ j : Fin (S + 1), flagged j = true ∧ gridMidpoints grid j = x) := by
  simp [adaptiveRefinedNodeSet_def]

/-- Boolean convergence flag (`converged` at the end of the `for` loop in `\label{algo:adaptive}`):
`true` iff no test midpoint was flagged for refinement. -/
def adaptiveStepConverged {S : ℕ} (flagged : Fin (S + 1) → Bool) : Bool :=
  decide (∀ j : Fin (S + 1), flagged j = false)

lemma adaptiveStepConverged_def {S : ℕ} (flagged : Fin (S + 1) → Bool) :
    adaptiveStepConverged flagged = decide (∀ j : Fin (S + 1), flagged j = false) := rfl

@[simp, grind =]
lemma adaptiveStepConverged_eq_true_iff {S : ℕ} (flagged : Fin (S + 1) → Bool) :
    adaptiveStepConverged flagged = true ↔ ∀ j : Fin (S + 1), flagged j = false := by
  simp [adaptiveStepConverged_def]

/-- Every existing collocation point remains in `adaptiveRefinedNodeSet grid flagged`. -/
theorem image_grid_subset_adaptiveRefinedNodeSet {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (flagged : Fin (S + 1) → Bool) :
    Finset.univ.image grid ⊆ adaptiveRefinedNodeSet grid flagged :=
  Finset.subset_union_left

/-- Both outer interval endpoints `grid 0` and `grid (Fin.last (S + 1))` are preserved under
adaptive refinement. -/
theorem endpoints_mem_adaptiveRefinedNodeSet {S : ℕ} (grid : Fin (S + 2) → ℝ)
    (flagged : Fin (S + 1) → Bool) :
    grid 0 ∈ adaptiveRefinedNodeSet grid flagged ∧
      grid (Fin.last (S + 1)) ∈ adaptiveRefinedNodeSet grid flagged :=
  ⟨image_grid_subset_adaptiveRefinedNodeSet grid flagged
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    image_grid_subset_adaptiveRefinedNodeSet grid flagged
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

/-- Every node in `adaptiveRefinedNodeSet grid flagged` stays within
`[grid 0, grid (Fin.last (S + 1))]` whenever `grid` is strictly increasing. -/
theorem adaptiveRefinedNodeSet_subset_Icc {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (flagged : Fin (S + 1) → Bool) {x : ℝ}
    (hx : x ∈ adaptiveRefinedNodeSet grid flagged) :
    x ∈ Set.Icc (grid 0) (grid (Fin.last (S + 1))) := by
  rcases (mem_adaptiveRefinedNodeSet_iff grid flagged x).mp hx with ⟨k, rfl⟩ | ⟨j, _, rfl⟩
  · exact ⟨hgrid.monotone (Fin.zero_le k), hgrid.monotone (Fin.le_last k)⟩
  · exact gridMidpoints_mem_Icc hgrid j

/-- When `grid` is strictly increasing, the original collocation nodes and the newly inserted
midpoints are disjoint. -/
theorem disjoint_grid_flaggedMidpoints {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (flagged : Fin (S + 1) → Bool) :
    Disjoint (Finset.univ.image grid)
      ((Finset.univ.filter fun j ↦ flagged j = true).image (gridMidpoints grid)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨k, -, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨j, -, hj⟩
  exact gridMidpoints_ne_grid hgrid j k hj

/-- Exact node count of `adaptiveRefinedNodeSet grid flagged` for a strictly increasing grid. -/
theorem adaptiveRefinedNodeSet_card {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (flagged : Fin (S + 1) → Bool) :
    (adaptiveRefinedNodeSet grid flagged).card =
      (S + 2) + (Finset.univ.filter fun j ↦ flagged j = true).card := by
  rw [adaptiveRefinedNodeSet_def,
    Finset.card_union_of_disjoint (disjoint_grid_flaggedMidpoints hgrid flagged),
    Finset.card_image_of_injective _ hgrid.injective,
    Finset.card_image_of_injective _ (gridMidpoints_strictMono hgrid).injective,
    Finset.card_univ, Fintype.card_fin]

/-- Convergence fixed-point characterization: the collocation node set
is unchanged iff no subinterval is flagged (`converged = true`). -/
theorem adaptiveRefinedNodeSet_eq_iff {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (flagged : Fin (S + 1) → Bool) :
    adaptiveRefinedNodeSet grid flagged = Finset.univ.image grid ↔
      ∀ j : Fin (S + 1), flagged j = false := by
  have hcard0 : (Finset.univ.image grid).card = S + 2 := by
    rw [Finset.card_image_of_injective _ hgrid.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun heq j ↦ ?_, fun hall ↦ ?_⟩
  · have hc := congrArg Finset.card heq
    rw [adaptiveRefinedNodeSet_card hgrid flagged, hcard0, Nat.add_eq_left,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact Bool.eq_false_iff.mpr (hc (Finset.mem_univ j))
  · have hemp : Finset.univ.filter (fun j : Fin (S + 1) ↦ flagged j = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; simp [hall j]
    simp [adaptiveRefinedNodeSet_def, hemp]

/-- Strict cardinality growth characterization: the collocation set strictly grows iff at least
one midpoint is flagged. -/
theorem card_lt_adaptiveRefinedNodeSet_card_iff {S : ℕ} {grid : Fin (S + 2) → ℝ}
    (hgrid : StrictMono grid) (flagged : Fin (S + 1) → Bool) :
    (Finset.univ.image grid).card < (adaptiveRefinedNodeSet grid flagged).card ↔
      ∃ j : Fin (S + 1), flagged j = true := by
  have hcard0 : (Finset.univ.image grid).card = S + 2 := by
    rw [Finset.card_image_of_injective _ hgrid.injective, Finset.card_univ, Fintype.card_fin]
  rw [hcard0, adaptiveRefinedNodeSet_card hgrid flagged, Nat.lt_add_right_iff_pos,
    Finset.card_pos, Finset.filter_nonempty_iff]
  simp

/-- Refinement flag vector produced by comparing predicted tuples `pred j` against reference
tuples `ref j` under optimal matches `(σ j, τ j)` with tolerance `ε`. -/
def midpointRefinementFlags {S Ntilde N : ℕ} (pred : Fin (S + 1) → Fin Ntilde → ℂ)
    (ref : Fin (S + 1) → Fin N → ℂ) (σ : Fin (S + 1) → Equiv.Perm (Fin Ntilde))
    (τ : Fin (S + 1) → Equiv.Perm (Fin N)) (ε : ℝ) : Fin (S + 1) → Bool :=
  fun j ↦ @decide (needsMidpointRefinement (pred j) (ref j) (σ j) (τ j) ε)
    (Classical.propDecidable _)

lemma midpointRefinementFlags_def {S Ntilde N : ℕ} (pred : Fin (S + 1) → Fin Ntilde → ℂ)
    (ref : Fin (S + 1) → Fin N → ℂ) (σ : Fin (S + 1) → Equiv.Perm (Fin Ntilde))
    (τ : Fin (S + 1) → Equiv.Perm (Fin N)) (ε : ℝ) :
    midpointRefinementFlags pred ref σ τ ε =
      fun j ↦ @decide (needsMidpointRefinement (pred j) (ref j) (σ j) (τ j) ε)
        (Classical.propDecidable _) := rfl

@[simp, grind =]
lemma midpointRefinementFlags_apply {S Ntilde N : ℕ} (pred : Fin (S + 1) → Fin Ntilde → ℂ)
    (ref : Fin (S + 1) → Fin N → ℂ) (σ : Fin (S + 1) → Equiv.Perm (Fin Ntilde))
    (τ : Fin (S + 1) → Equiv.Perm (Fin N)) (ε : ℝ) (j : Fin (S + 1)) :
    midpointRefinementFlags pred ref σ τ ε j =
      @decide (needsMidpointRefinement (pred j) (ref j) (σ j) (τ j) ε)
        (Classical.propDecidable _) := rfl

/-- End-to-end predictor-corrector convergence theorem: one adaptive sweep leaves the grid
unchanged iff every midpoint matched max-error is at most `ε`. -/
theorem adaptiveRefinedNodeSet_midpointRefinementFlags_eq_iff {S Ntilde N : ℕ}
    {grid : Fin (S + 2) → ℝ} (hgrid : StrictMono grid)
    (pred : Fin (S + 1) → Fin Ntilde → ℂ) (ref : Fin (S + 1) → Fin N → ℂ)
    (σ : Fin (S + 1) → Equiv.Perm (Fin Ntilde))
    (τ : Fin (S + 1) → Equiv.Perm (Fin N)) (ε : ℝ) :
    adaptiveRefinedNodeSet grid (midpointRefinementFlags pred ref σ τ ε) =
      Finset.univ.image grid ↔
      ∀ j : Fin (S + 1), unbalancedMatchedMaxError (pred j) (ref j) (σ j) (τ j) ≤ ε := by
  rw [adaptiveRefinedNodeSet_eq_iff hgrid]
  simp [midpointRefinementFlags_apply]

/-! ### Sub-grid crossing fooling counterexample -/

/-- First smooth polynomial eigenvalue branch `λ¹(p) = 4 p² - 2 p` in the sub-grid crossing
counterexample. -/
def foolBranch1 (p : ℝ) : ℂ :=
  ((4 * p ^ 2 - 2 * p : ℝ) : ℂ)

lemma foolBranch1_def (p : ℝ) :
    foolBranch1 p = ((4 * p ^ 2 - 2 * p : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma foolBranch1_apply (p : ℝ) :
    foolBranch1 p = ((4 * p ^ 2 - 2 * p : ℝ) : ℂ) := rfl

/-- Second smooth polynomial eigenvalue branch `λ²(p) = 2 - (4 p² - 2 p)` in the sub-grid
crossing counterexample. -/
def foolBranch2 (p : ℝ) : ℂ :=
  ((2 - (4 * p ^ 2 - 2 * p) : ℝ) : ℂ)

lemma foolBranch2_def (p : ℝ) :
    foolBranch2 p = ((2 - (4 * p ^ 2 - 2 * p) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma foolBranch2_apply (p : ℝ) :
    foolBranch2 p = ((2 - (4 * p ^ 2 - 2 * p) : ℝ) : ℂ) := rfl

/-- Explicit `2 × 2` diagonal analytic matrix pencil `diag(λ - λ¹(p), λ - λ²(p))` exhibiting a
sub-grid crossing invisible to midpoint testing on `[0, 1]`. -/
def foolCrossingMatrix (lam : ℂ) (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![lam - foolBranch1 p, lam - foolBranch2 p]

lemma foolCrossingMatrix_def (lam : ℂ) (p : ℝ) :
    foolCrossingMatrix lam p =
      Matrix.diagonal ![lam - foolBranch1 p, lam - foolBranch2 p] := rfl

@[simp, grind =]
lemma foolCrossingMatrix_apply (lam : ℂ) (p : ℝ) (i j : Fin 2) :
    foolCrossingMatrix lam p i j =
      Matrix.diagonal ![lam - foolBranch1 p, lam - foolBranch2 p] i j := rfl

lemma foolCrossingMatrix_det (lam : ℂ) (p : ℝ) :
    (foolCrossingMatrix lam p).det = (lam - foolBranch1 p) * (lam - foolBranch2 p) := by
  rw [foolCrossingMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]; simp

/-- Analyticity of `lam ↦ (foolCrossingMatrix lam p).det` on `ℂ`. -/
theorem foolCrossingMatrix_det_analyticAt (lam : ℂ) (p : ℝ) :
    AnalyticAt ℂ (fun z ↦ (foolCrossingMatrix z p).det) lam := by
  simp_rw [foolCrossingMatrix_det]; fun_prop

private lemma analyticOrderNatAt_mul_sub_two_roots {a b : ℂ} (hab : a ≠ b) :
    analyticOrderNatAt (fun z : ℂ ↦ (z - a) * (z - b)) a = 1 := by
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ (z - a) * (z - b)) a := by fun_prop
  have hm : HasDerivAt (fun z : ℂ ↦ (z - a) * (z - b)) (1 * (a - b) + (a - a) * 1) a :=
    HasDerivAt.mul ((hasDerivAt_id a).sub_const a) ((hasDerivAt_id a).sub_const b)
  have hord : analyticOrderAt (fun z : ℂ ↦ (z - a) * (z - b)) a = 1 :=
    hana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp)
      (by rw [hm.deriv]; ring_nf; exact sub_ne_zero.mpr hab)
  simp [analyticOrderNatAt, hord]

private lemma isExactEigenvalueSample_pair_univ {a b : ℂ} (hab : a ≠ b) :
    IsExactEigenvalueSample (fun z : ℂ ↦ (z - a) * (z - b)) Set.univ ![a, b] := by
  refine ⟨fun i ↦ ⟨Set.mem_univ _, by fin_cases i <;> simp⟩, fun z _ hz0 ↦ ?_⟩
  rcases mul_eq_zero.mp hz0 with ha | hb
  · obtain rfl := sub_eq_zero.mp ha
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![z, b] : Fin 2 → ℂ) i = z) = {0} := by
      ext i; fin_cases i <;> simp [hab.symm]
    rw [hf, Finset.card_singleton, analyticOrderNatAt_mul_sub_two_roots hab]
  · obtain rfl := sub_eq_zero.mp hb
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ (![a, z] : Fin 2 → ℂ) i = z) = {1} := by
      ext i; fin_cases i <;> simp [hab]
    have hcomm : (fun w : ℂ ↦ (w - a) * (w - z)) = fun w ↦ (w - z) * (w - a) := by
      ext w; ring
    rw [hf, Finset.card_singleton, hcomm, analyticOrderNatAt_mul_sub_two_roots hab.symm]

/-- Exact branch values of `foolBranch1` and `foolBranch2` at `p = 0`, `1/2`, `1`, and `3/4`. -/
theorem foolBranch_evals :
    (foolBranch1 0 = 0 ∧ foolBranch2 0 = 2) ∧
      (foolBranch1 (1 / 2) = 0 ∧ foolBranch2 (1 / 2) = 2) ∧
      (foolBranch1 1 = 2 ∧ foolBranch2 1 = 0) ∧
      (foolBranch1 (3 / 4) = ((3 / 4 : ℝ) : ℂ) ∧
        foolBranch2 (3 / 4) = ((5 / 4 : ℝ) : ℂ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [foolBranch1_apply, foolBranch2_apply] <;> push_cast <;> norm_num

/-- Exact eigenvalue samples of `foolCrossingMatrix` at `p = 0`, `p = 1/2`, `p = 1`, and
`p = 3/4`. -/
theorem foolCrossingMatrix_exact_samples :
    IsExactEigenvalueSample (fun z ↦ (foolCrossingMatrix z 0).det) Set.univ ![0, 2] ∧
      IsExactEigenvalueSample (fun z ↦ (foolCrossingMatrix z (1 / 2)).det) Set.univ ![0, 2] ∧
      IsExactEigenvalueSample (fun z ↦ (foolCrossingMatrix z 1).det) Set.univ ![2, 0] ∧
      IsExactEigenvalueSample (fun z ↦ (foolCrossingMatrix z (3 / 4)).det) Set.univ
        ![((3 / 4 : ℝ) : ℂ), ((5 / 4 : ℝ) : ℂ)] := by
  have h02 : (0 : ℂ) ≠ 2 := by norm_num
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have h34 : ((3 / 4 : ℝ) : ℂ) ≠ ((5 / 4 : ℝ) : ℂ) := by
    exact_mod_cast (by norm_num : (3 / 4 : ℝ) ≠ 5 / 4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun z ↦ (foolCrossingMatrix z 0).det) = fun z ↦ (z - 0) * (z - 2) := by
      ext z; rw [foolCrossingMatrix_det, foolBranch_evals.1.1, foolBranch_evals.1.2]
    rw [hfn]; exact isExactEigenvalueSample_pair_univ h02
  · have hfn : (fun z ↦ (foolCrossingMatrix z (1 / 2)).det) = fun z ↦ (z - 0) * (z - 2) := by
      ext z; rw [foolCrossingMatrix_det, foolBranch_evals.2.1.1, foolBranch_evals.2.1.2]
    rw [hfn]; exact isExactEigenvalueSample_pair_univ h02
  · have hfn : (fun z ↦ (foolCrossingMatrix z 1).det) = fun z ↦ (z - 2) * (z - 0) := by
      ext z; rw [foolCrossingMatrix_det, foolBranch_evals.2.2.1.1, foolBranch_evals.2.2.1.2]
    rw [hfn]; exact isExactEigenvalueSample_pair_univ h20
  · have hfn : (fun z ↦ (foolCrossingMatrix z (3 / 4)).det) =
        fun z ↦ (z - ((3 / 4 : ℝ) : ℂ)) * (z - ((5 / 4 : ℝ) : ℂ)) := by
      ext z; rw [foolCrossingMatrix_det, foolBranch_evals.2.2.2.1, foolBranch_evals.2.2.2.2]
    rw [hfn]; exact isExactEigenvalueSample_pair_univ h34

/-- At `p* = (1 + √5) / 4 ∈ (1/2, 1)`, the two exact branches cross (`foolBranch1 p* = 1 =
foolBranch2 p*`). -/
theorem foolBranch_crossing_at_golden :
    let pStar : ℝ := (1 + Real.sqrt 5) / 4
    pStar ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ foolBranch1 pStar = 1 ∧ foolBranch2 pStar = 1 := by
  intro pStar
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hlt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hquad : 4 * pStar ^ 2 - 2 * pStar = 1 := by
    dsimp only [pStar]; linear_combination hsq / 4
  refine ⟨⟨by dsimp only [pStar]; linarith, by dsimp only [pStar]; linarith⟩, ?_, ?_⟩
  · simp [foolBranch1_apply, hquad]
  · simp [foolBranch2_apply, hquad]; norm_num

/-- Midpoint fooling theorem: on `grid = ![0, 1]`,
optimal balanced matching between `![0, 2]` (at `p = 0`) and `![2, 0]` (at `p = 1`) pairs `0 ↔ 0`
and `2 ↔ 2` with zero loss, yielding constant approximate curves `0` and `2`. At the midpoint
`p̂₀ = 1/2`, the matched max-error is `0`, so adaptive refinement terminates immediately for every
`ε > 0`, despite approximation error `2` at `p = 1` and distance `1` from the crossing at
`p* = (1 + √5) / 4`. -/
theorem foolCrossingMatrix_midpoint_fools_adaptive :
    let grid : Fin 2 → ℝ := ![0, 1]
    let lam0 : Fin 2 → ℂ := ![0, 2]
    let lam1 : Fin 2 → ℂ := ![2, 0]
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let predMid : Fin 1 → Fin 2 → ℂ :=
      fun j i ↦ affineMatchedCurve 0 1 lam0 lam1 1 τ i (gridMidpoints grid j)
    let refMid : Fin 1 → Fin 2 → ℂ :=
      fun j ↦ ![foolBranch1 (gridMidpoints grid j), foolBranch2 (gridMidpoints grid j)]
    StrictMono grid ∧
      gridMidpoints grid 0 = 1 / 2 ∧
      IsOptimalPairMatch (eigenvalueCost lam0 lam1) 1 τ ∧
      balancedPairLoss lam0 lam1 1 τ = 0 ∧
      (∀ p : ℝ, affineMatchedCurve 0 1 lam0 lam1 1 τ 0 p = 0) ∧
      (∀ p : ℝ, affineMatchedCurve 0 1 lam0 lam1 1 τ 1 p = 2) ∧
      unbalancedMatchedMaxError (predMid 0) (refMid 0) 1 1 = 0 ∧
      (∀ ε : ℝ, 0 < ε →
        adaptiveRefinedNodeSet grid
          (midpointRefinementFlags predMid refMid (fun _ ↦ 1) (fun _ ↦ 1) ε) =
            Finset.univ.image grid) ∧
      ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 0 1 - foolBranch1 1‖ = 2 ∧
      ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 1 1 - foolBranch2 1‖ = 2 ∧
      (∀ i : Fin 2,
        ‖affineMatchedCurve 0 1 lam0 lam1 1 τ i ((1 + Real.sqrt 5) / 4) -
          foolBranch1 ((1 + Real.sqrt 5) / 4)‖ = 1) := by
  intro grid lam0 lam1 τ predMid refMid
  have hgrid : StrictMono grid := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    norm_num [grid]
  have hmid : gridMidpoints grid 0 = 1 / 2 := by simp [gridMidpoints_apply, grid]
  have hloss0 : balancedPairLoss lam0 lam1 1 τ = 0 := by
    simp [balancedPairLoss_apply, Fin.sum_univ_two, lam0, lam1, τ]
  have hopt : IsOptimalPairMatch (eigenvalueCost lam0 lam1) 1 τ := by
    intro σ' τ'
    have h0 : matrixPairLoss (eigenvalueCost lam0 lam1) 1 τ = 0 := hloss0
    rw [h0, matrixPairLoss_apply]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hc0 : ∀ p : ℝ, affineMatchedCurve 0 1 lam0 lam1 1 τ 0 p = 0 := fun p ↦ by
    simp [affineMatchedCurve_apply, lam0, lam1, τ]
  have hc1 : ∀ p : ℝ, affineMatchedCurve 0 1 lam0 lam1 1 τ 1 p = 2 := fun p ↦ by
    simp [affineMatchedCurve_apply, lam0, lam1, τ]; ring
  have hpred0 : predMid 0 = lam0 := by
    ext i; fin_cases i
    · simpa [predMid, lam0] using hc0 (gridMidpoints grid 0)
    · simpa [predMid, lam0] using hc1 (gridMidpoints grid 0)
  have href0 : refMid 0 = lam0 := by
    ext i; fin_cases i <;> simp [refMid, lam0, grid] <;> norm_num
  have herr0 : unbalancedMatchedMaxError (predMid 0) (refMid 0) 1 1 = 0 := by
    rw [hpred0, href0]
    exact (unbalancedMatchedMaxError_eq_zero_iff lam0 lam0 1 1).mpr fun _ ↦ rfl
  have hadapt : ∀ ε : ℝ, 0 < ε →
      adaptiveRefinedNodeSet grid
        (midpointRefinementFlags predMid refMid (fun _ ↦ 1) (fun _ ↦ 1) ε) =
          Finset.univ.image grid := fun ε hε ↦
    (adaptiveRefinedNodeSet_midpointRefinementFlags_eq_iff hgrid _ _ _ _ ε).mpr fun j ↦ by
      fin_cases j
      change unbalancedMatchedMaxError (predMid 0) (refMid 0) 1 1 ≤ ε
      rw [herr0]
      exact hε.le
  have he1 : ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 0 1 - foolBranch1 1‖ = 2 := by
    rw [hc0 1, foolBranch_evals.2.2.1.1, zero_sub, norm_neg]
    norm_num [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  have he2 : ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 1 1 - foolBranch2 1‖ = 2 := by
    rw [hc1 1, foolBranch_evals.2.2.1.2, sub_zero]
    norm_num [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  have hcross : ∀ i : Fin 2,
      ‖affineMatchedCurve 0 1 lam0 lam1 1 τ i ((1 + Real.sqrt 5) / 4) -
        foolBranch1 ((1 + Real.sqrt 5) / 4)‖ = 1 := by
    intro i
    rw [foolBranch_crossing_at_golden.2.1]
    fin_cases i
    · change ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 0 ((1 + Real.sqrt 5) / 4) - 1‖ = 1
      rw [hc0 ((1 + Real.sqrt 5) / 4), zero_sub, norm_neg, norm_one]
    · change ‖affineMatchedCurve 0 1 lam0 lam1 1 τ 1 ((1 + Real.sqrt 5) / 4) - 1‖ = 1
      rw [hc1 ((1 + Real.sqrt 5) / 4), show (2 : ℂ) - 1 = 1 by norm_num, norm_one]
  exact ⟨hgrid, hmid, hopt, hloss0, hc0, hc1, herr0, hadapt, he1, he2, hcross⟩

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h0 : σ 0 = 0
  · left; ext i; fin_cases i
    · simp [h0]
    · have h1 : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h | h
      · exact absurd h h1
      · simp [h]
  · right
    have h0' : σ 0 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h | h
      · exact absurd h h0
      · exact h
    ext i; fin_cases i
    · simp [h0']
    · have h1 : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h0'.symm)) (by decide)
      rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h | h
      · simp [h]
      · exact absurd h h1

/-- Quarter-point refinement countermeasure (`\label{rem:fooled}`, line 421): testing at the
right quarter-point `q = gridRightQuarterpoints ![0, 1] 0 = 3/4` compares the predicted affine
curves `affineMatchedCurve 0 1 lam0 lam1 1 τMatch · q` against exact
`![foolBranch1 q, foolBranch2 q]`. Every optimal match pairs `0 ↔ 3/4` and `2 ↔ 5/4` with matched
max-error `3/4`, triggering refinement whenever `ε < 3/4`. -/
theorem foolCrossingMatrix_quarterpoint_triggers_refinement :
    let grid : Fin 2 → ℝ := ![0, 1]
    let lam0 : Fin 2 → ℂ := ![0, 2]
    let lam1 : Fin 2 → ℂ := ![2, 0]
    let τMatch : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let q : ℝ := gridRightQuarterpoints grid 0
    let pred : Fin 2 → ℂ := fun i ↦ affineMatchedCurve 0 1 lam0 lam1 1 τMatch i q
    let ref : Fin 2 → ℂ := ![foolBranch1 q, foolBranch2 q]
    q = 3 / 4 ∧
      IsOptimalUnbalancedMatch (eigenvalueCost pred ref) 1 1 ∧
      ∀ (σ τ : Equiv.Perm (Fin 2)),
        IsOptimalUnbalancedMatch (eigenvalueCost pred ref) σ τ →
          unbalancedMatchedMaxError pred ref σ τ = 3 / 4 ∧
          ∀ ε : ℝ, ε < 3 / 4 → needsMidpointRefinement pred ref σ τ ε := by
  intro grid lam0 lam1 τMatch q pred ref
  have hq : q = 3 / 4 := by simp [q, gridRightQuarterpoints_apply, grid]
  let pred₀ : Fin 2 → ℂ := ![0, 2]
  let ref₀ : Fin 2 → ℂ := ![((3 / 4 : ℝ) : ℂ), ((5 / 4 : ℝ) : ℂ)]
  have hpred : pred = pred₀ := by
    ext i; fin_cases i
    · simp [pred, pred₀, affineMatchedCurve_apply, lam0, lam1, τMatch]
    · simp [pred, pred₀, affineMatchedCurve_apply, lam0, lam1, τMatch]; ring
  have href : ref = ref₀ := by
    ext i; fin_cases i <;> simp [ref, ref₀, hq] <;> norm_num
  have h0_34 : ‖(0 : ℂ) - ((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h2_54 : ‖(2 : ℂ) - ((5 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [show (2 : ℂ) - ((5 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hsum_fin2 (f : Fin (min 2 2) → ℝ) :
      (∑ i, f i) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    let g : Fin 2 → ℝ := fun i ↦ f ⟨i.1, i.2⟩
    have hg : (∑ i : Fin (min 2 2), f i) = ∑ i : Fin 2, g i :=
      Fintype.sum_equiv (finCongr (Nat.min_self 2)) f g fun i ↦ rfl
    rw [hg, Fin.sum_univ_two]
    rfl
  have hloss_eq (σ : Equiv.Perm (Fin 2)) :
      unbalancedPairLoss (eigenvalueCost pred₀ ref₀) σ σ = 3 / 2 := by
    simp only [unbalancedPairLoss_apply]
    rw [hsum_fin2]
    rcases perm_fin2_cases σ with rfl | rfl
    · simp only [Equiv.Perm.coe_one, id_eq, Fin.castLE_mk, eigenvalueCost_apply, pred₀, ref₀]
      norm_num [show (0 : ℂ) - ((3 / 4 : ℝ) : ℂ) = -((3 / 4 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) - ((5 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
    · simp only [Fin.castLE_mk, eigenvalueCost_apply, pred₀, ref₀]
      norm_num [show (0 : ℂ) - ((3 / 4 : ℝ) : ℂ) = -((3 / 4 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) - ((5 / 4 : ℝ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num]
  have hloss_ne (σ : Equiv.Perm (Fin 2)) :
      unbalancedPairLoss (eigenvalueCost pred₀ ref₀) σ (σ * Equiv.swap 0 1) = 5 / 2 := by
    simp only [unbalancedPairLoss_apply]
    rw [hsum_fin2]
    rcases perm_fin2_cases σ with rfl | rfl
    · simp only [Equiv.Perm.coe_one, id_eq, one_mul, Fin.castLE_mk, eigenvalueCost_apply, pred₀,
        ref₀]
      norm_num [show (0 : ℂ) - ((5 / 4 : ℝ) : ℂ) = -((5 / 4 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) - ((3 / 4 : ℝ) : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.castLE_mk, eigenvalueCost_apply,
        pred₀, ref₀]
      norm_num [show (0 : ℂ) - ((5 / 4 : ℝ) : ℂ) = -((5 / 4 : ℝ) : ℂ) by norm_num,
        show (2 : ℂ) - ((3 / 4 : ℝ) : ℂ) = ((5 / 4 : ℝ) : ℂ) by norm_num]
  have hopt11 : IsOptimalUnbalancedMatch (eigenvalueCost pred₀ ref₀) 1 1 := by
    intro σ' τ'
    rw [hloss_eq 1]
    rcases perm_fin2_cases σ' with rfl | rfl <;> rcases perm_fin2_cases τ' with rfl | rfl
    · rw [hloss_eq 1]
    · have h := hloss_ne 1; rw [one_mul] at h; rw [h]; norm_num
    · have h := hloss_ne (Equiv.swap 0 1)
      have hsw : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
      rw [hsw] at h; rw [h]; norm_num
    · rw [hloss_eq (Equiv.swap 0 1)]
  refine ⟨hq, ?_, fun σ τ hopt ↦ ?_⟩
  · simpa only [← hpred, ← href] using hopt11
  · rw [hpred, href] at hopt ⊢
    have hle : unbalancedPairLoss (eigenvalueCost pred₀ ref₀) σ τ ≤ 3 / 2 := by
      have h := hopt 1 1; rw [hloss_eq 1] at h; exact h
    have hσeqτ : σ = τ := by
      rcases perm_fin2_cases σ with rfl | rfl <;> rcases perm_fin2_cases τ with rfl | rfl
      · rfl
      · have h := hloss_ne 1; rw [one_mul] at h; linarith
      · have h := hloss_ne (Equiv.swap 0 1)
        have hsw : Equiv.swap (0 : Fin 2) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
        rw [hsw] at h; linarith
      · rfl
    subst hσeqτ
    have herr : unbalancedMatchedMaxError pred₀ ref₀ σ σ = 3 / 4 := by
      rw [unbalancedMatchedMaxError_def, dite_eq_left (by decide : 0 < min 2 2)]
      rw [le_antisymm_iff]
      constructor
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rcases perm_fin2_cases σ with rfl | rfl <;> fin_cases i
        · simp [pred₀, ref₀]
        · simp [pred₀, ref₀]; norm_num [show (2 : ℂ) - 5 / 4 = ((3 / 4 : ℝ) : ℂ) by norm_num]
        · simp [pred₀, ref₀]; norm_num [show (2 : ℂ) - 5 / 4 = ((3 / 4 : ℝ) : ℂ) by norm_num]
        · simp [pred₀, ref₀]
      · have h0 := Finset.le_sup' (fun i : Fin (min 2 2) ↦
          ‖pred₀ (σ (Fin.castLE (Nat.min_le_left 2 2) i)) -
            ref₀ (σ (Fin.castLE (Nat.min_le_right 2 2) i))‖)
          (Finset.mem_univ (⟨0, by decide⟩ : Fin (min 2 2)))
        rcases perm_fin2_cases σ with rfl | rfl
        · simpa [pred₀, ref₀, h0_34] using h0
        · simpa [pred₀, ref₀] using h2_54.symm.trans_le h0
    exact ⟨herr, fun ε hε ↦ by simpa [needsMidpointRefinement_iff, herr] using hε⟩

end Papers.arxiv_2308_05335
