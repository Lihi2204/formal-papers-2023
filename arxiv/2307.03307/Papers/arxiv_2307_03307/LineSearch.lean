module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v3),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2307_03307.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation

/-!
# Constrained Line Search, Monotonicity, Binary Search, and Newton Backtracking

This module formalizes the one-dimensional bang-for-buck line-search theory and step-size routines
of `arXiv:2307.03307v3` (Ju, Yesil, Sun, Chekuri, and Solomonik) under standard Lean axioms:

1. **Positivity, nonnegativity, and potential decrease invariants**: sign bounds for
   `lineSearchPsi` and `lineSearchPhiOn`, potential identity `mwuPotentialOn_add_smul_sub`,
   bang-for-buck characterization `mwuPotentialOn_le_iff_one_le_bangForBuckOn`, and active-set
   restriction monotonicity `mwuPotentialOn_drop_le`.
2. **Convexity, concavity, derivatives, and monotonicity**: convexity of `lineSearchPsi`,
   concavity of `lineSearchPhiOn`, slope-derivative inequalities, secant monotonicity of
   `Ψ(α) / α` and `Φ(α) / α`, and monotonicity of `bangForBuckOn`, `purePackingBangForBuck`, and
   `pureCoveringBangForBuck` on `(0, ∞)`.
3. **Exponential search, binary search, covering truncation, and Newton backtracking**:
   exponential-search termination `exists_expSearch_stop`, bisection `bisectStep`, literal vs.
   repaired binary-search loops (`literalBinSearchBracket`, `repairedBinSearchBracket`,
   `repairedBinSearchBracket_spec`, `literalBinSearch_not_eps_relative_counterexample`), exact
   covering truncation `coverTruncStep`, combined step-size routine `repairedStepSize`
   (`repairedStepSize_spec`), Newton update `newtonStepOn` (`hasDerivAt_bangForBuckOn`), and
   multiplicative backtracking `exists_multiplicative_backtrack`.

## Main declarations

- `Papers.arxiv_2307_03307.lineSearchPsi_nonneg`, `Papers.arxiv_2307_03307.lineSearchPsi_pos`,
  `Papers.arxiv_2307_03307.lineSearchPhiOn_nonneg`,
  `Papers.arxiv_2307_03307.mwuPotentialOn_add_smul_sub`,
  `Papers.arxiv_2307_03307.mwuPotentialOn_le_iff_one_le_bangForBuckOn`,
  `Papers.arxiv_2307_03307.mwuPotentialOn_drop_le`
- `Papers.arxiv_2307_03307.convexOn_univ_lineSearchPsi`,
  `Papers.arxiv_2307_03307.concaveOn_univ_lineSearchPhiOn`,
  `Papers.arxiv_2307_03307.lineSearchPsi_le_mul_deriv`,
  `Papers.arxiv_2307_03307.mul_deriv_le_lineSearchPhiOn`,
  `Papers.arxiv_2307_03307.monotoneOn_lineSearchPsi_div`,
  `Papers.arxiv_2307_03307.antitoneOn_lineSearchPhiOn_div`,
  `Papers.arxiv_2307_03307.bangForBuckOn_antitoneOn`,
  `Papers.arxiv_2307_03307.antitoneOn_purePackingBangForBuck`,
  `Papers.arxiv_2307_03307.monotoneOn_pureCoveringBangForBuck`
- `Papers.arxiv_2307_03307.exists_expSearch_stop`, `Papers.arxiv_2307_03307.bisectStep`,
  `Papers.arxiv_2307_03307.literalBinSearchBracket`,
  `Papers.arxiv_2307_03307.repairedBinSearchBracket`,
  `Papers.arxiv_2307_03307.repairedBinSearchBracket_spec`,
  `Papers.arxiv_2307_03307.literalBinSearch_not_eps_relative_counterexample`,
  `Papers.arxiv_2307_03307.coverTruncStep`, `Papers.arxiv_2307_03307.coverTruncStep_spec`,
  `Papers.arxiv_2307_03307.repairedStepSize`, `Papers.arxiv_2307_03307.repairedStepSize_spec`,
  `Papers.arxiv_2307_03307.newtonStepOn`, `Papers.arxiv_2307_03307.hasDerivAt_bangForBuckOn`,
  `Papers.arxiv_2307_03307.exists_multiplicative_backtrack`

## Source correspondence

- `sample-authordraft.tex:1314-1334`: `lineSearchPsi_nonneg`,
  `lineSearchPsi_pos`, `lineSearchPhiOn_nonneg`, `lineSearchPhiOn_pos`,
  `mwuPotentialOn_add_smul_sub`, `mwuPotentialOn_le_iff_one_le_bangForBuckOn`,
  `mwuPotentialOn_drop_le`, `antitoneOn_purePackingBangForBuck`,
  `monotoneOn_pureCoveringBangForBuck`.
- `sample-authordraft.tex:1371-1383`: `convexOn_univ_lineSearchPsi`,
  `concaveOn_univ_lineSearchPhiOn`, `hasDerivAt_lineSearchPsi`, `hasDerivAt_lineSearchPhiOn`,
  `lineSearchPsi_le_mul_deriv`, `hasDerivAt_lineSearchPsi_div`, `deriv_lineSearchPsi_div_nonneg`,
  `mul_deriv_le_lineSearchPhiOn`, `hasDerivAt_lineSearchPhiOn_div`,
  `deriv_lineSearchPhiOn_div_nonpos`, `monotoneOn_lineSearchPsi_div`,
  `antitoneOn_lineSearchPhiOn_div`, `bangForBuckOn_antitoneOn`.
- `sample-authordraft.tex:1445-1504`:
  `exists_expSearch_stop`, `bisectStep`, `literalBinSearchAux`, `literalBinSearchBracket`,
  `repairedBinSearchAux`, `repairedBinSearchBracket`, `repairedBinSearchBracket_spec`,
  `literalBinSearch_not_eps_relative_counterexample`, `coverTruncStep`, `coverTruncStep_spec`,
  `one_le_bangForBuckOn_coverTruncStep`, `repairedStepSize`, `repairedStepSize_spec`.
- `sample-authordraft.tex:1512-1530`: `newtonStepOn`, `hasDerivAt_bangForBuckOn`,
  `deriv_bangForBuckOn_nonpos`, `exists_multiplicative_backtrack`.

## Formalization Notes

See `README.md#formalization-notes`:
1. In `sample-authordraft.tex:1491`, the binary-search `while` guard is printed as
   `ub - lb > (1 - ε) lb` rather than `ub - lb > ε lb` (`(ub - lb) / lb > ε`,
   `sample-authordraft.tex:1451-1452`). Theorem `literalBinSearch_not_eps_relative_counterexample`
   exhibits a feasible `2 × 2` positive LP where the `L1491` guard halts after one bisection at
   `(3 / 2, 2)` with `(ub - lb) / lb = 1 / 3 > 1 / 10 = ε` (and relative step gap `1 / 6 > ε`
   below a feasible step), while `repairedBinSearchBracket_spec` proves the `ub - lb > ε lb` guard.
2. In `sample-authordraft.tex:1485-1487`, returning raw `α = 2 ^ p` when `min(z + α dz) ≥ 1`
   can overshoot packing constraints (`Convergence.lean`); `coverTruncStep` truncates to
   `min_{k ∈ S}(z_k + α dz_k) = 1` while preserving `1 ≤ bangForBuckOn`.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators Matrix

/-! ### 1. Positivity, Nonnegativity, and Potential Decrease Invariants -/

/-- Nonnegativity of `lineSearchPsi η y dy α` when `0 < η`, `dy ≥ 0`, and `0 ≤ α`. -/
theorem lineSearchPsi_nonneg {mP : Type*} [Fintype mP] [Nonempty mP]
    {η : ℝ} (hη : 0 < η) (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j)
    {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ lineSearchPsi η y dy α := by
  rw [lineSearchPsi_def, smax_def, smax_def, sub_nonneg]
  exact smaxOn_mono Finset.univ_nonempty hη fun j _ ↦
    le_add_of_nonneg_right (mul_nonneg hα (hdy j))

/-- Strict positivity of `lineSearchPsi η y dy α` when `0 < η`, `dy ≥ 0` has a positive coordinate,
and `0 < α`. -/
theorem lineSearchPsi_pos {mP : Type*} [Fintype mP]
    {η : ℝ} (hη : 0 < η) (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j)
    (hdy_pos : ∃ j, 0 < dy j) {α : ℝ} (hα : 0 < α) :
    0 < lineSearchPsi η y dy α := by
  rcases hdy_pos with ⟨j₀, hj₀⟩
  rw [lineSearchPsi_def, smax_def, smax_def, sub_pos]
  refine smaxOn_strictMono_of_exists_lt hη
    (fun j _ ↦ le_add_of_nonneg_right (mul_nonneg hα.le (hdy j)))
    ⟨j₀, Finset.mem_univ j₀, lt_add_of_pos_right (y j₀) (mul_pos hα hj₀)⟩

/-- Nonnegativity of `lineSearchPhiOn S η z dz α` when `S.Nonempty`, `0 < η`, `dz ≥ 0` on `S`, and
`0 ≤ α`. -/
theorem lineSearchPhiOn_nonneg {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k)
    {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ lineSearchPhiOn S η z dz α := by
  rw [lineSearchPhiOn_def, sub_nonneg]
  exact sminOn_mono hS hη fun k hk ↦ le_add_of_nonneg_right (mul_nonneg hα (hdz k hk))

/-- Strict positivity of `lineSearchPhiOn S η z dz α` when `0 < η`, `dz ≥ 0` on `S` with at least
one positive entry on `S`, and `0 < α`. -/
theorem lineSearchPhiOn_pos {mC : Type*} {S : Finset mC}
    {η : ℝ} (hη : 0 < η) (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k)
    (hdz_pos : ∃ k ∈ S, 0 < dz k) {α : ℝ} (hα : 0 < α) :
    0 < lineSearchPhiOn S η z dz α := by
  rcases hdz_pos with ⟨k₀, hk₀, hk₀_pos⟩
  have hS : S.Nonempty := ⟨k₀, hk₀⟩
  rw [lineSearchPhiOn_def, sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div, sub_pos]
  refine div_lt_div_of_pos_right (neg_lt_neg ?_) hη
  rw [Finset.logSumExp_def, Finset.logSumExp_def]
  refine Real.log_lt_log (Finset.sum_exp_pos hS _) (Finset.sum_lt_sum
    (fun k hk ↦ Real.exp_le_exp.mpr ?_) ⟨k₀, hk₀, Real.exp_lt_exp.mpr ?_⟩)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hα.le (hdz k hk))) hη.le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact neg_lt_neg (mul_lt_mul_of_pos_left (lt_add_of_pos_right (z k₀) (mul_pos hα hk₀_pos)) hη)

/-- Exact potential change `mwuPotentialOn S η P C (x + α • d) - mwuPotentialOn S η P C x =
lineSearchPsi η (P *ᵥ x) (P *ᵥ d) α - lineSearchPhiOn S η (C *ᵥ x) (C *ᵥ d) α`. -/
theorem mwuPotentialOn_add_smul_sub {mP mC n : Type*} [Fintype mP] [Fintype n]
    (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) (x d : n → ℝ) (α : ℝ) :
    mwuPotentialOn S η P C (x + α • d) - mwuPotentialOn S η P C x =
      lineSearchPsi η (P *ᵥ x) (P *ᵥ d) α - lineSearchPhiOn S η (C *ᵥ x) (C *ᵥ d) α := by
  rw [mwuPotentialOn_def, mwuPotentialOn_def, lineSearchPsi_def, lineSearchPhiOn_def,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  ring

/-- Equivalence between potential non-increase `mwuPotentialOn S η P C (x + α • d) ≤
mwuPotentialOn S η P C x` and the bang-for-buck condition `1 ≤ bangForBuckOn` when `0 < Ψ(α)`. -/
theorem mwuPotentialOn_le_iff_one_le_bangForBuckOn {mP mC n : Type*} [Fintype mP] [Fintype n]
    (S : Finset mC) (η : ℝ) (P : Matrix mP n ℝ) (C : Matrix mC n ℝ)
    {x d : n → ℝ} {α : ℝ} (hPsi : 0 < lineSearchPsi η (P *ᵥ x) (P *ᵥ d) α) :
    mwuPotentialOn S η P C (x + α • d) ≤ mwuPotentialOn S η P C x ↔
      1 ≤ bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d) α := by
  rw [← sub_nonpos, mwuPotentialOn_add_smul_sub, sub_nonpos, bangForBuckOn_def, one_le_div hPsi]

/-- Potential monotonicity across both a bang-for-buck step and active covering-set restriction
`T ⊆ S` (`T.Nonempty`). -/
theorem mwuPotentialOn_drop_le {mP mC n : Type*} [Fintype mP] [Fintype n]
    {T S : Finset mC} (hT : T.Nonempty) (hTS : T ⊆ S) {η : ℝ} (hη : 0 < η)
    (P : Matrix mP n ℝ) (C : Matrix mC n ℝ) {x d : n → ℝ} {α : ℝ}
    (hPsi : 0 < lineSearchPsi η (P *ᵥ x) (P *ᵥ d) α)
    (hb4b : 1 ≤ bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d) α) :
    mwuPotentialOn T η P C (x + α • d) ≤ mwuPotentialOn S η P C x := by
  have hsub : mwuPotentialOn T η P C (x + α • d) ≤ mwuPotentialOn S η P C (x + α • d) := by
    rw [mwuPotentialOn_def, mwuPotentialOn_def]
    exact sub_le_sub_left (sminOn_subset_ge hT hTS hη _) _
  exact hsub.trans ((mwuPotentialOn_le_iff_one_le_bangForBuckOn S η P C hPsi).mpr hb4b)

/-! ### 2. Convexity, Concavity, Derivatives, and Bang-for-Buck Monotonicity -/

/-- Global convexity of `lineSearchPsi η y dy` on `Set.univ` for `0 < η`. -/
theorem convexOn_univ_lineSearchPsi {mP : Type*} [Fintype mP] [Nonempty mP]
    {η : ℝ} (hη : 0 < η) (y dy : mP → ℝ) :
    ConvexOn ℝ Set.univ (lineSearchPsi η y dy) := by
  refine ⟨convex_univ, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : y + (a * α₁ + b * α₂) • dy = a • (y + α₁ • dy) + b • (y + α₂ • dy) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc y j + (a * α₁ + b * α₂) * dy j
        = (a + b) * y j + (a * α₁ + b * α₂) * dy j := by rw [hab, one_mul]
      _ = a * (y j + α₁ * dy j) + b * (y j + α₂ * dy j) := by ring
  have hconv := (convexOn_univ_smaxOn Finset.univ_nonempty hη).2
    (Set.mem_univ (y + α₁ • dy)) (Set.mem_univ (y + α₂ • dy)) ha hb hab
  simp only [lineSearchPsi_def, smax_def, smul_eq_mul] at hconv ⊢
  rw [hlin]
  have h1 : (a + b) * smaxOn Finset.univ η y = smaxOn Finset.univ η y := by rw [hab, one_mul]
  linarith

/-- Global concavity of `lineSearchPhiOn S η z dz` on `Set.univ` for `S.Nonempty` and `0 < η`. -/
theorem concaveOn_univ_lineSearchPhiOn {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (z dz : mC → ℝ) :
    ConcaveOn ℝ Set.univ (lineSearchPhiOn S η z dz) := by
  refine ⟨convex_univ, fun α₁ _ α₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : z + (a * α₁ + b * α₂) • dz = a • (z + α₁ • dz) + b • (z + α₂ • dz) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc z k + (a * α₁ + b * α₂) * dz k
        = (a + b) * z k + (a * α₁ + b * α₂) * dz k := by rw [hab, one_mul]
      _ = a * (z k + α₁ * dz k) + b * (z k + α₂ * dz k) := by ring
  have hconc := (concaveOn_univ_sminOn hS hη).2
    (Set.mem_univ (z + α₁ • dz)) (Set.mem_univ (z + α₂ • dz)) ha hb hab
  simp only [lineSearchPhiOn_def, smul_eq_mul] at hconc ⊢
  rw [hlin]
  have h1 : (a + b) * sminOn S η z = sminOn S η z := by rw [hab, one_mul]
  linarith

/-- Scalar derivative of `lineSearchPsi η y dy` at `α`. -/
theorem hasDerivAt_lineSearchPsi {mP : Type*} [Fintype mP]
    {η : ℝ} (hη : η ≠ 0) (y dy : mP → ℝ) (α : ℝ) :
    HasDerivAt (lineSearchPsi η y dy)
      (∑ j : mP, gradSmax η (y + α • dy) j * dy j) α := by
  classical
  rcases isEmpty_or_nonempty mP with hEmp | hNe
  · convert hasDerivAt_const α (0 : ℝ) using 1
    · ext t; simp [lineSearchPsi_def, smax_def, smaxOn_def]
    · simp
  · convert (hasDerivAt_smaxOn_line Finset.univ_nonempty hη y dy α).sub_const (smax η y) using 1
    · ext t; simp [lineSearchPsi_def, smax_def]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [gradSmaxOn_of_mem _ _ hj, gradSmax_apply]

/-- Scalar derivative of `lineSearchPhiOn S η z dz` at `α`. -/
theorem hasDerivAt_lineSearchPhiOn {mC : Type*} [DecidableEq mC] {S : Finset mC}
    (hS : S.Nonempty) {η : ℝ} (hη : η ≠ 0) (z dz : mC → ℝ) (α : ℝ) :
    HasDerivAt (lineSearchPhiOn S η z dz)
      (∑ k ∈ S, gradSminOn S η (z + α • dz) k * dz k) α := by
  convert (hasDerivAt_sminOn_line hS hη z dz α).sub_const (sminOn S η z) using 1
  ext t; exact lineSearchPhiOn_def S η z dz t

/-- Convex slope-derivative inequality `Ψ(α) ≤ α * Ψ'(α)` for `0 ≤ α` and `0 < η`. -/
theorem lineSearchPsi_le_mul_deriv {mP : Type*} [Fintype mP] [Nonempty mP]
    {η : ℝ} (hη : 0 < η) (y dy : mP → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    lineSearchPsi η y dy α ≤ α * deriv (lineSearchPsi η y dy) α := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp
  · have hsl := (convexOn_univ_lineSearchPsi hη y dy).slope_le_deriv
      (Set.mem_univ 0) (Set.mem_univ α) hpos
      (hasDerivAt_lineSearchPsi hη.ne' y dy α).differentiableAt
    rw [slope_def_field, lineSearchPsi_zero, sub_zero, sub_zero] at hsl
    exact (div_le_iff₀' hpos).mp hsl

/-- Quotient derivative identity `(Ψ(α) / α)' = (Ψ'(α) - Ψ(α) / α) / α` for `α ≠ 0`. -/
theorem hasDerivAt_lineSearchPsi_div {mP : Type*} [Fintype mP]
    {η : ℝ} (hη : η ≠ 0) (y dy : mP → ℝ) {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ lineSearchPsi η y dy t / t)
      ((deriv (lineSearchPsi η y dy) α - lineSearchPsi η y dy α / α) / α) α := by
  have hd := hasDerivAt_lineSearchPsi hη y dy α
  have hq := hd.div (hasDerivAt_id α) hα
  rw [← hd.deriv] at hq
  convert hq using 1
  · rfl
  · simp only [id_eq]; field_simp [hα]

/-- Nonnegativity of `(Ψ(α) / α)'` on `(0, ∞)`. -/
theorem deriv_lineSearchPsi_div_nonneg {mP : Type*} [Fintype mP] [Nonempty mP]
    {η : ℝ} (hη : 0 < η) (y dy : mP → ℝ) {α : ℝ} (hα : 0 < α) :
    0 ≤ deriv (fun t ↦ lineSearchPsi η y dy t / t) α := by
  rw [(hasDerivAt_lineSearchPsi_div hη.ne' y dy hα.ne').deriv]
  exact div_nonneg (sub_nonneg.mpr ((div_le_iff₀' hα).mpr
    (lineSearchPsi_le_mul_deriv hη y dy hα.le))) hα.le

/-- Concave slope-derivative inequality `α * Φ'(α) ≤ Φ(α)` for `0 ≤ α` and `0 < η`. -/
theorem mul_deriv_le_lineSearchPhiOn {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (z dz : mC → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    α * deriv (lineSearchPhiOn S η z dz) α ≤ lineSearchPhiOn S η z dz α := by
  classical
  rcases hα.eq_or_lt with rfl | hpos
  · simp
  · have hsl := (concaveOn_univ_lineSearchPhiOn hS hη z dz).deriv_le_slope
      (Set.mem_univ 0) (Set.mem_univ α) hpos
      (hasDerivAt_lineSearchPhiOn hS hη.ne' z dz α).differentiableAt
    rw [slope_def_field, lineSearchPhiOn_zero, sub_zero, sub_zero] at hsl
    exact (le_div_iff₀' hpos).mp hsl

/-- Quotient derivative identity `(Φ(α) / α)' = (Φ'(α) - Φ(α) / α) / α` for `α ≠ 0`. -/
theorem hasDerivAt_lineSearchPhiOn_div {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : η ≠ 0) (z dz : mC → ℝ) {α : ℝ} (hα : α ≠ 0) :
    HasDerivAt (fun t ↦ lineSearchPhiOn S η z dz t / t)
      ((deriv (lineSearchPhiOn S η z dz) α - lineSearchPhiOn S η z dz α / α) / α) α := by
  classical
  have hd := hasDerivAt_lineSearchPhiOn hS hη z dz α
  have hq := hd.div (hasDerivAt_id α) hα
  rw [← hd.deriv] at hq
  convert hq using 1
  · rfl
  · simp only [id_eq]; field_simp [hα]

/-- Nonpositivity of `(Φ(α) / α)'` on `(0, ∞)`. -/
theorem deriv_lineSearchPhiOn_div_nonpos {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (z dz : mC → ℝ) {α : ℝ} (hα : 0 < α) :
    deriv (fun t ↦ lineSearchPhiOn S η z dz t / t) α ≤ 0 := by
  rw [(hasDerivAt_lineSearchPhiOn_div hS hη.ne' z dz hα.ne').deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((le_div_iff₀' hα).mpr
    (mul_deriv_le_lineSearchPhiOn hS hη z dz hα.le))) hα.le

/-- Monotonicity of the secant slope `α ↦ lineSearchPsi η y dy α / α` on `(0, ∞)`. -/
theorem monotoneOn_lineSearchPsi_div {mP : Type*} [Fintype mP] [Nonempty mP]
    {η : ℝ} (hη : 0 < η) (y dy : mP → ℝ) :
    MonotoneOn (fun α ↦ lineSearchPsi η y dy α / α) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun α hα ↦ (hasDerivAt_lineSearchPsi_div hη.ne' y dy
      (Set.mem_Ioi.mp hα).ne').continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun α hα ↦ (hasDerivAt_lineSearchPsi_div hη.ne' y dy
      (Set.mem_Ioi.mp hα).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; exact fun α hα ↦ deriv_lineSearchPsi_div_nonneg hη y dy hα

/-- Antitonicity of the secant slope `α ↦ lineSearchPhiOn S η z dz α / α` on `(0, ∞)`. -/
theorem antitoneOn_lineSearchPhiOn_div {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {η : ℝ} (hη : 0 < η) (z dz : mC → ℝ) :
    AntitoneOn (fun α ↦ lineSearchPhiOn S η z dz α / α) (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun α hα ↦ (hasDerivAt_lineSearchPhiOn_div hS hη.ne' z dz
      (Set.mem_Ioi.mp hα).ne').continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun α hα ↦ (hasDerivAt_lineSearchPhiOn_div hS hη.ne' z dz
      (Set.mem_Ioi.mp hα).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; exact fun α hα ↦ deriv_lineSearchPhiOn_div_nonpos hS hη z dz hα

/-- The bang-for-buck functional `bangForBuckOn S η y dy z dz` is antitone (non-increasing) on
`(0, ∞)` when `0 < η`, `S.Nonempty`, `dy ≥ 0` has a positive coordinate, and `dz ≥ 0` on `S`. -/
theorem bangForBuckOn_antitoneOn {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k) :
    AntitoneOn (bangForBuckOn S η y dy z dz) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  rcases hdy_pos with ⟨j₀, hj₀⟩
  have _ : Nonempty mP := ⟨j₀⟩
  have hα₁_pos : 0 < α₁ := hα₁
  have hα₂_pos : 0 < α₂ := hα₂
  have hPhi_anti := antitoneOn_lineSearchPhiOn_div hS hη z dz hα₁ hα₂ h₁₂
  have hPsi_mono := monotoneOn_lineSearchPsi_div hη y dy hα₁ hα₂ h₁₂
  have hPhi₂_nn : 0 ≤ lineSearchPhiOn S η z dz α₂ / α₂ :=
    div_nonneg (lineSearchPhiOn_nonneg hS hη z hdz hα₂_pos.le) hα₂_pos.le
  have hPsi₁_pos : 0 < lineSearchPsi η y dy α₁ / α₁ :=
    div_pos (lineSearchPsi_pos hη y hdy ⟨j₀, hj₀⟩ hα₁_pos) hα₁_pos
  rw [bangForBuckOn_def, bangForBuckOn_def,
    ← div_div_div_cancel_right₀ hα₂_pos.ne' (lineSearchPhiOn S η z dz α₂),
    ← div_div_div_cancel_right₀ hα₁_pos.ne' (lineSearchPhiOn S η z dz α₁)]
  exact div_le_div₀ (hPhi₂_nn.trans hPhi_anti) hPhi_anti hPsi₁_pos hPsi_mono

/-- Antitonicity of `purePackingBangForBuck η y dy d` on `(0, ∞)`. -/
theorem antitoneOn_purePackingBangForBuck {mP n : Type*} [Fintype mP] [Fintype n]
    {η : ℝ} (hη : 0 < η) (y : mP → ℝ) {dy : mP → ℝ}
    (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    {d : n → ℝ} (hd : 0 ≤ ∑ i : n, d i) :
    AntitoneOn (purePackingBangForBuck η y dy d) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  rcases hdy_pos with ⟨j₀, hj₀⟩
  have _ : Nonempty mP := ⟨j₀⟩
  have hα₁_pos : 0 < α₁ := hα₁
  have hα₂_pos : 0 < α₂ := hα₂
  have hPsi₁_pos : 0 < lineSearchPsi η y dy α₁ / α₁ :=
    div_pos (lineSearchPsi_pos hη y hdy ⟨j₀, hj₀⟩ hα₁_pos) hα₁_pos
  have heq : ∀ α : ℝ, α ≠ 0 →
      purePackingBangForBuck η y dy d α = (∑ i : n, d i) / (lineSearchPsi η y dy α / α) := by
    intro α hα; rw [purePackingBangForBuck_def]; field_simp [hα]
  rw [heq α₂ hα₂_pos.ne', heq α₁ hα₁_pos.ne']
  exact div_le_div_of_nonneg_left hd hPsi₁_pos (monotoneOn_lineSearchPsi_div hη y dy hα₁ hα₂ h₁₂)

/-- Monotonicity of `pureCoveringBangForBuck S η z dz d` on `(0, ∞)`. -/
theorem monotoneOn_pureCoveringBangForBuck {mC n : Type*} [Fintype n]
    {S : Finset mC} {η : ℝ} (hη : 0 < η) (z : mC → ℝ) {dz : mC → ℝ}
    (hdz : ∀ k ∈ S, 0 ≤ dz k) (hdz_pos : ∃ k ∈ S, 0 < dz k)
    {d : n → ℝ} (hd : 0 ≤ ∑ i : n, d i) :
    MonotoneOn (pureCoveringBangForBuck S η z dz d) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ h₁₂
  rcases hdz_pos with ⟨k₀, hk₀, hk₀_pos⟩
  have hS : S.Nonempty := ⟨k₀, hk₀⟩
  have hα₁_pos : 0 < α₁ := hα₁
  have hα₂_pos : 0 < α₂ := hα₂
  have hPhi₂_pos : 0 < lineSearchPhiOn S η z dz α₂ / α₂ :=
    div_pos (lineSearchPhiOn_pos hη z hdz ⟨k₀, hk₀, hk₀_pos⟩ hα₂_pos) hα₂_pos
  have heq : ∀ α : ℝ, α ≠ 0 →
      pureCoveringBangForBuck S η z dz d α =
        (∑ i : n, d i) / (lineSearchPhiOn S η z dz α / α) := by
    intro α hα; rw [pureCoveringBangForBuck_def]; field_simp [hα]
  rw [heq α₁ hα₁_pos.ne', heq α₂ hα₂_pos.ne']
  exact div_le_div_of_nonneg_left hd hPhi₂_pos
    (antitoneOn_lineSearchPhiOn_div hS hη z dz hα₁ hα₂ h₁₂)

/-! ### 3. Exponential Search, Binary Search, Covering Truncation, and Newton Backtracking -/

/-- Unconditional termination of exponential step-size doubling `α = 2 ^ p`: there exists `p : ℕ`
such that either `bangForBuckOn S η y dy z dz (2 ^ p) < 1` or all active covering constraints reach
`1 ≤ z_k + 2 ^ p * dz_k`. -/
theorem exists_expSearch_stop {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy_pos : ∃ j, 0 < dy j)
    (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k) :
    ∃ p : ℕ, bangForBuckOn S η y dy z dz ((2 : ℝ) ^ p) < 1 ∨
      1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k) := by
  by_cases hdz_all : ∀ k ∈ S, 0 < dz k
  · rcases S.exists_mem_eq_inf' hS dz with ⟨k₁, hk₁, hδ_eq⟩
    have hδ_pos : 0 < S.inf' hS dz := by rw [hδ_eq]; exact hdz_all k₁ hk₁
    rcases pow_unbounded_of_one_lt
      ((1 - S.inf' hS z) / S.inf' hS dz) (by norm_num : (1 : ℝ) < 2) with ⟨p, hp⟩
    refine ⟨p, Or.inr (S.le_inf' hS _ fun k hk ↦ ?_)⟩
    have hmul : 1 - S.inf' hS z < (2 : ℝ) ^ p * S.inf' hS dz := (div_lt_iff₀ hδ_pos).mp hp
    have hprod : (2 : ℝ) ^ p * S.inf' hS dz ≤ (2 : ℝ) ^ p * dz k :=
      mul_le_mul_of_nonneg_left (S.inf'_le dz hk) (by positivity)
    linarith [S.inf'_le z hk]
  · push Not at hdz_all
    rcases hdz_all with ⟨k₀, hk₀, hk₀_le⟩
    have hk₀_zero : dz k₀ = 0 := le_antisymm hk₀_le (hdz k₀ hk₀)
    rcases hdy_pos with ⟨j₀, hj₀⟩
    set B := max 0 (z k₀ - sminOn S η z)
    rcases pow_unbounded_of_one_lt
      ((B + smax η y - y j₀) / dy j₀) (by norm_num : (1 : ℝ) < 2) with ⟨p, hp⟩
    refine ⟨p, Or.inl ?_⟩
    have hPhi_le : lineSearchPhiOn S η z dz ((2 : ℝ) ^ p) ≤ B := by
      rw [lineSearchPhiOn_def]
      have hmin : sminOn S η (z + ((2 : ℝ) ^ p) • dz) ≤ z k₀ := by
        refine (sminOn_le_min hS hη _).trans ((S.inf'_le _ hk₀).trans ?_)
        simp [hk₀_zero]
      exact (sub_le_sub_right hmin _).trans (le_max_right 0 _)
    have hPsi_gt : B < lineSearchPsi η y dy ((2 : ℝ) ^ p) := by
      have hmul : B + smax η y - y j₀ < (2 : ℝ) ^ p * dy j₀ := (div_lt_iff₀ hj₀).mp hp
      have hne : (Finset.univ : Finset mP).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      have hsmax : y j₀ + (2 : ℝ) ^ p * dy j₀ ≤ smax η (y + ((2 : ℝ) ^ p) • dy) := by
        rw [smax_def]
        exact (Finset.le_sup' (y + ((2 : ℝ) ^ p) • dy) (Finset.mem_univ j₀)).trans
          (max_le_smaxOn hne hη _)
      rw [lineSearchPsi_def]; linarith
    have hPsi_pos : 0 < lineSearchPsi η y dy ((2 : ℝ) ^ p) := (le_max_left 0 _).trans_lt hPsi_gt
    rw [bangForBuckOn_def]
    exact (div_lt_one hPsi_pos).mpr (hPhi_le.trans_lt hPsi_gt)

/-- Single bisection update on `[ab.1, ab.2]` testing `1 ≤ f ((ab.1 + ab.2) / 2)`. -/
noncomputable def bisectStep (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (ab.1 + ab.2) / 2
  if 1 ≤ f mid then (mid, ab.2) else (ab.1, mid)

lemma bisectStep_def (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectStep f ab =
      (let mid := (ab.1 + ab.2) / 2
       if 1 ≤ f mid then (mid, ab.2) else (ab.1, mid)) := by rfl

private lemma bisectStep_width (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    (bisectStep f ab).2 - (bisectStep f ab).1 = (ab.2 - ab.1) / 2 := by
  rw [bisectStep_def]; dsimp only; split_ifs <;> ring

private lemma bisectStep_invariant {f : ℝ → ℝ} {ab : ℝ × ℝ}
    (hlt : ab.1 < ab.2) (hlb : 1 ≤ f ab.1) (hub : f ab.2 < 1) :
    ab.1 ≤ (bisectStep f ab).1 ∧ (bisectStep f ab).1 < (bisectStep f ab).2 ∧
      (bisectStep f ab).2 ≤ ab.2 ∧ 1 ≤ f (bisectStep f ab).1 ∧ f (bisectStep f ab).2 < 1 := by
  rw [bisectStep_def]; dsimp only
  split_ifs with hmid
  · exact ⟨by linarith, by linarith, le_rfl, hmid, hub⟩
  · exact ⟨le_rfl, by linarith, by linarith, hlb, not_le.mp hmid⟩

/-- Fuel-bounded execution of the literal binary-search loop `while (1 - ε) * lb < ub - lb`. -/
noncomputable def literalBinSearchAux (f : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, ab => ab
  | fuel + 1, ab =>
    if (1 - ε) * ab.1 < ab.2 - ab.1 then literalBinSearchAux f ε fuel (bisectStep f ab) else ab

/-- Literal binary-search bracket loop with stopping guard `ub - lb ≤ (1 - ε) * lb`. -/
noncomputable def literalBinSearchBracket (f : ℝ → ℝ) (ε : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  literalBinSearchAux f ε (Nat.clog 2 ⌈(ab.2 - ab.1) / ((1 - ε) * ab.1)⌉₊ + 1) ab

lemma literalBinSearchBracket_def (f : ℝ → ℝ) (ε : ℝ) (ab : ℝ × ℝ) :
    literalBinSearchBracket f ε ab =
      literalBinSearchAux f ε (Nat.clog 2 ⌈(ab.2 - ab.1) / ((1 - ε) * ab.1)⌉₊ + 1) ab := by rfl

/-- Fuel-bounded execution of the repaired binary-search loop `while ε * lb < ub - lb`. -/
noncomputable def repairedBinSearchAux (f : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, ab => ab
  | fuel + 1, ab =>
    if ε * ab.1 < ab.2 - ab.1 then repairedBinSearchAux f ε fuel (bisectStep f ab) else ab

/-- Repaired binary-search bracket loop enforcing `(ub - lb) / lb ≤ ε`. -/
noncomputable def repairedBinSearchBracket (f : ℝ → ℝ) (ε : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  repairedBinSearchAux f ε (Nat.clog 2 ⌈(ab.2 - ab.1) / (ε * ab.1)⌉₊) ab

lemma repairedBinSearchBracket_def (f : ℝ → ℝ) (ε : ℝ) (ab : ℝ × ℝ) :
    repairedBinSearchBracket f ε ab =
      repairedBinSearchAux f ε (Nat.clog 2 ⌈(ab.2 - ab.1) / (ε * ab.1)⌉₊) ab := by rfl

private lemma repairedBinSearchAux_invariant {f : ℝ → ℝ} (ε : ℝ) :
    ∀ (fuel : ℕ) {ab : ℝ × ℝ}, ab.1 < ab.2 → 1 ≤ f ab.1 → f ab.2 < 1 →
      ab.1 ≤ (repairedBinSearchAux f ε fuel ab).1 ∧
        (repairedBinSearchAux f ε fuel ab).1 < (repairedBinSearchAux f ε fuel ab).2 ∧
        (repairedBinSearchAux f ε fuel ab).2 ≤ ab.2 ∧
        1 ≤ f (repairedBinSearchAux f ε fuel ab).1 ∧
        f (repairedBinSearchAux f ε fuel ab).2 < 1
  | 0, _, hlt, hlb, hub => ⟨le_rfl, hlt, le_rfl, hlb, hub⟩
  | fuel + 1, ab, hlt, hlb, hub => by
    simp only [repairedBinSearchAux]
    split_ifs with hcond
    · obtain ⟨h1, h2, h3, h4, h5⟩ := bisectStep_invariant hlt hlb hub
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := repairedBinSearchAux_invariant ε fuel h2 h4 h5
      exact ⟨h1.trans ih1, ih2, ih3.trans h3, ih4, ih5⟩
    · exact ⟨le_rfl, hlt, le_rfl, hlb, hub⟩

private lemma repairedBinSearchAux_width (f : ℝ → ℝ) (ε : ℝ) :
    ∀ (fuel : ℕ) (ab : ℝ × ℝ),
      (repairedBinSearchAux f ε fuel ab).2 - (repairedBinSearchAux f ε fuel ab).1 ≤
        max (ε * (repairedBinSearchAux f ε fuel ab).1) ((ab.2 - ab.1) / (2 : ℝ) ^ fuel)
  | 0, ab => by simp only [repairedBinSearchAux, pow_zero, div_one]; exact le_max_right _ _
  | fuel + 1, ab => by
    simp only [repairedBinSearchAux]
    split_ifs with hcond
    · refine (repairedBinSearchAux_width f ε fuel (bisectStep f ab)).trans ?_
      rw [bisectStep_width, div_div, ← pow_succ']
    · exact (not_lt.mp hcond).trans (le_max_left _ _)

/-- Correctness and `ε`-relative accuracy of `repairedBinSearchBracket`: starting from any valid
bracket `0 < ab.1 < ab.2` with `1 ≤ f ab.1` and `f ab.2 < 1`, the returned bracket `(lb', ub')`
satisfies `ab.1 ≤ lb' < ub' ≤ ab.2`, `1 ≤ f lb'`, `f ub' < 1`, and `(ub' - lb') / lb' ≤ ε`. -/
theorem repairedBinSearchBracket_spec {f : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    {ab : ℝ × ℝ} (hpos : 0 < ab.1) (hlt : ab.1 < ab.2)
    (hlb : 1 ≤ f ab.1) (hub : f ab.2 < 1) :
    let res := repairedBinSearchBracket f ε ab
    ab.1 ≤ res.1 ∧ res.1 < res.2 ∧ res.2 ≤ ab.2 ∧
      1 ≤ f res.1 ∧ f res.2 < 1 ∧ (res.2 - res.1) / res.1 ≤ ε := by
  dsimp only
  rw [repairedBinSearchBracket_def]
  set K := Nat.clog 2 ⌈(ab.2 - ab.1) / (ε * ab.1)⌉₊
  obtain ⟨h1, h2, h3, h4, h5⟩ := repairedBinSearchAux_invariant ε K hlt hlb hub
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  rw [div_le_iff₀ (hpos.trans_le h1)]
  refine (repairedBinSearchAux_width f ε K ab).trans (max_le le_rfl ?_)
  have hK_nat : ⌈(ab.2 - ab.1) / (ε * ab.1)⌉₊ ≤ 2 ^ K :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  have hK_real : (ab.2 - ab.1) / (ε * ab.1) ≤ (2 : ℝ) ^ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK_nat)
  have hdiv : (ab.2 - ab.1) / (2 : ℝ) ^ K ≤ ε * ab.1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), mul_comm]
    exact (div_le_iff₀ (mul_pos hε hpos)).mp hK_real
  exact hdiv.trans (mul_le_mul_of_nonneg_left h1 hε.le)

/-- Genuine `2 × 2` positive-LP counterexample showing that the literal binary-search stopping
guard `ub - lb > (1 - ε) * lb` halts after a single bisection on `(1, 2)` at `(3 / 2, 2)` with
relative width `(ub' - lb') / lb' = 1 / 3 > 1 / 10 = ε` and relative step gap `1 / 6 > ε` below the
feasible step `7 / 4`. -/
theorem literalBinSearch_not_eps_relative_counterexample :
    let ε : ℝ := 1 / 10
    let η : ℝ := mwuEta 4 ε
    let S : Finset (Fin 2) := Finset.univ
    ∃ (P C : Matrix (Fin 2) (Fin 2) ℝ) (xStar x d : Fin 2 → ℝ),
      (∀ j i, 0 ≤ P j i) ∧ (∀ i, ∃ j, 0 < P j i) ∧ (∀ k i, 0 ≤ C k i) ∧
      IsMixedPCFeasible P C xStar ∧
      x = mwuInit ε P ∧ (∀ i, 0 ≤ d i) ∧ (∃ j, 0 < (P *ᵥ d) j) ∧
      let f := bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d)
      1 ≤ f 1 ∧ 1 ≤ f (3 / 2) ∧ 1 ≤ f (7 / 4) ∧ f 2 < 1 ∧
      (∀ k, (C *ᵥ (x + (1 : ℝ) • d)) k < 1) ∧
      (∀ k, (C *ᵥ (x + (2 : ℝ) • d)) k < 1) ∧
      let res := literalBinSearchBracket f ε (1, 2)
      res = (3 / 2, 2) ∧ res.2 - res.1 ≤ (1 - ε) * res.1 ∧
      ε < (res.2 - res.1) / res.1 ∧ ε < ((7 / 4 : ℝ) - res.1) / res.1 := by
  dsimp only
  set ε : ℝ := 1 / 10
  set η : ℝ := mwuEta 4 ε
  set S : Finset (Fin 2) := Finset.univ
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 3 / 4], ![3 / 4, 3 / 4]]
  let xStar : Fin 2 → ℝ := ![1, 1]
  let x : Fin 2 → ℝ := mwuInit ε P
  let d : Fin 2 → ℝ := ![1 / 100, 0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hη_eq : η = 200 * Real.log 2 := by
    have h4 : Real.log ((4 : ℕ) : ℝ) = 2 * Real.log 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [show η = mwuEta 4 ε from rfl, mwuEta_def, h4]; norm_num [ε]; ring
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hcolP : ∀ i : Fin 2, colInfNorm P i = 1 := fun i ↦ by
    rw [colInfNorm_def]
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    simp only [hne, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le hne _ fun j _ ↦ by fin_cases j <;> fin_cases i <;> norm_num [P])
      ((?_ : (1 : ℝ) ≤ |P i i|).trans (Finset.le_sup' (fun r ↦ |P r i|) (Finset.mem_univ i)))
    fin_cases i <;> norm_num [P]
  have hx_eq : x = ![1 / 20, 1 / 20] := by
    ext i; fin_cases i <;> simp [x, mwuInit_apply, hcolP, ε] <;> norm_num
  have hy_eq : P *ᵥ x = ![1 / 20, 1 / 20] := by
    ext j; fin_cases j <;> simp [P, hx_eq, Matrix.mulVec, dotProduct]
  have hdy_eq : P *ᵥ d = ![1 / 100, 0] := by
    ext j; fin_cases j <;> simp [P, d, Matrix.mulVec, dotProduct]
  have hz_eq : C *ᵥ x = ![3 / 40, 3 / 40] := by
    ext k; fin_cases k <;> simp [C, hx_eq, Matrix.mulVec, dotProduct] <;> norm_num
  have hdz_eq : C *ᵥ d = ![3 / 400, 3 / 400] := by
    ext k; fin_cases k <;> simp [C, d, Matrix.mulVec, dotProduct] <;> norm_num
  have hdy_nn : ∀ j, 0 ≤ (P *ᵥ d) j := fun j ↦ by fin_cases j <;> simp [hdy_eq]
  have hdy_p : ∃ j, 0 < (P *ᵥ d) j := ⟨0, by simp [hdy_eq]⟩
  have hPhi_val : ∀ α : ℝ, lineSearchPhiOn S η (C *ᵥ x) (C *ᵥ d) α =
      ((3 / 2) * α * Real.log 2) / η := fun α ↦ by
    rw [lineSearchPhiOn_def, sminOn_def, sminOn_def, hz_eq, hdz_eq]
    have hshift : ((![3 / 40, 3 / 40] : Fin 2 → ℝ) + α • ![3 / 400, 3 / 400]) =
        fun k ↦ (![3 / 40, 3 / 40] : Fin 2 → ℝ) k + α * (3 / 400) := by
      ext k; fin_cases k <;> simp [smul_eq_mul]
    rw [hshift, Finset.softmin_add_const Finset.univ_nonempty hη_pos.ne', add_sub_cancel_left,
      hη_eq]
    field_simp [hlog2_pos.ne']; ring
  have hPsi_val : ∀ α : ℝ, lineSearchPsi η (P *ᵥ x) (P *ᵥ d) α =
      Real.log ((Real.exp (2 * α * Real.log 2) + 1) / 2) / η := fun α ↦ by
    rw [lineSearchPsi_def, smax_def, smax_def, smaxOn_def, smaxOn_def, hy_eq, hdy_eq,
      Finset.logSumExp_def, Finset.logSumExp_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
    have hexp_add : Real.exp (η * (1 / 20 + α * (1 / 100))) + Real.exp (η * (1 / 20)) =
        Real.exp (η * (1 / 20)) * (Real.exp (2 * α * Real.log 2) + 1) := by
      rw [show η * (1 / 20 + α * (1 / 100)) = η * (1 / 20) + 2 * α * Real.log 2 by
        rw [hη_eq]; ring, Real.exp_add]; ring
    rw [hexp_add, show Real.exp (η * (1 / 20)) + Real.exp (η * (1 / 20)) =
        Real.exp (η * (1 / 20)) * 2 by ring,
      Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (by norm_num),
      Real.log_div (by positivity) (by norm_num)]
    ring
  set f := bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d)
  have hf_ge : ∀ {α : ℝ}, 0 < α →
      Real.log ((Real.exp (2 * α * Real.log 2) + 1) / 2) ≤ (3 / 2) * α * Real.log 2 → 1 ≤ f α :=
    fun {α} hα hle ↦ by
      rw [show f = bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d) from rfl,
        bangForBuckOn_def, one_le_div (lineSearchPsi_pos hη_pos _ hdy_nn hdy_p hα),
        hPsi_val α, hPhi_val α]
      exact div_le_div_of_nonneg_right hle hη_pos.le
  have hexp_pow : ∀ k : ℕ, Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := fun k ↦ by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hf1 : 1 ≤ f 1 := hf_ge zero_lt_one <| by
    rw [show (2 : ℝ) * 1 * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num, hexp_pow 2]
    have hlog := Real.log_lt_log (by positivity) (by norm_num : ((2 ^ 2 + 1) / 2 : ℝ) ^ 2 < 2 ^ 3)
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hf32 : 1 ≤ f (3 / 2) := hf_ge (by norm_num) <| by
    rw [show (2 : ℝ) * (3 / 2) * Real.log 2 = (3 : ℕ) * Real.log 2 by norm_num, hexp_pow 3]
    have hlog := Real.log_lt_log (by positivity) (by norm_num : ((2 ^ 3 + 1) / 2 : ℝ) ^ 4 < 2 ^ 9)
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  have hf74 : 1 ≤ f (7 / 4) := hf_ge (by norm_num) <| by
    have hsq : (Real.exp (2 * (7 / 4) * Real.log 2)) ^ (2 : ℕ) = 128 := by
      rw [← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (2 * (7 / 4) * Real.log 2) = (7 : ℕ) * Real.log 2 by push_cast; ring,
        hexp_pow 7]; norm_num
    have hlt_rat : (Real.exp (2 * (7 / 4) * Real.log 2) + 1) / 2 < 431 / 70 := by
      nlinarith [Real.exp_pos (2 * (7 / 4) * Real.log 2)]
    have hlog1 := Real.log_lt_log (by positivity) hlt_rat
    have hlog2 := Real.log_lt_log (by positivity) (by norm_num : (431 / 70 : ℝ) ^ 8 < 2 ^ 21)
    rw [Real.log_pow, Real.log_pow] at hlog2; linarith
  have hf2 : f 2 < 1 := by
    rw [show f = bangForBuckOn S η (P *ᵥ x) (P *ᵥ d) (C *ᵥ x) (C *ᵥ d) from rfl,
      bangForBuckOn_def, div_lt_one (lineSearchPsi_pos hη_pos _ hdy_nn hdy_p (by norm_num)),
      hPsi_val 2, hPhi_val 2]
    refine div_lt_div_of_pos_right ?_ hη_pos
    rw [show (2 : ℝ) * 2 * Real.log 2 = (4 : ℕ) * Real.log 2 by norm_num, hexp_pow 4,
      show (3 / 2 : ℝ) * 2 * Real.log 2 = Real.log 8 by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hres : literalBinSearchBracket f ε (1, 2) = (3 / 2, 2) := by
    rw [literalBinSearchBracket_def]
    have hceil : ⌈((2 : ℝ) - 1) / ((1 - ε) * 1)⌉₊ = 2 := by
      rw [show ((2 : ℝ) - 1) / ((1 - ε) * 1) = 10 / 9 by norm_num [ε]]
      exact le_antisymm (Nat.ceil_le.mpr (by norm_num))
        (Nat.lt_ceil.mpr (by norm_num : ((1 : ℕ) : ℝ) < 10 / 9))
    rw [hceil, show Nat.clog 2 2 = 1 from Nat.clog_eq_one (by decide) (by decide)]
    have hc1 : (1 - ε) * 1 < 2 - 1 := by norm_num [ε]
    have hbs : bisectStep f (1, 2) = (3 / 2, 2) := by
      rw [bisectStep_def]; dsimp only
      rw [show ((1 : ℝ) + 2) / 2 = 3 / 2 by norm_num]; simp [hf32]
    have hc2 : ¬ ((1 - ε) * (3 / 2) < 2 - 3 / 2) := by norm_num [ε]
    simp only [literalBinSearchAux, hc1, hc2, hbs, ↓reduceIte]
  refine ⟨P, C, xStar, x, d,
    fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [P],
    fun i ↦ ⟨i, by fin_cases i <;> norm_num [P]⟩,
    fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [C], ?_, rfl,
    fun i ↦ by fin_cases i <;> norm_num [d], hdy_p,
    hf1, hf32, hf74, hf2, ?_, ?_, hres,
    by rw [hres]; norm_num [ε], by rw [hres]; norm_num [ε], by rw [hres]; norm_num [ε]⟩
  · rw [isMixedPCFeasible_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [xStar],
      fun j ↦ by fin_cases j <;> simp [P, xStar, Matrix.mulVec, dotProduct],
      fun k ↦ by fin_cases k <;> simp [C, xStar, Matrix.mulVec, dotProduct] <;> norm_num⟩
  · intro k; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz_eq, hdz_eq]; fin_cases k <;> norm_num
  · intro k; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz_eq, hdz_eq]; fin_cases k <;> norm_num

/-- Exact covering-boundary truncation step `max_{k ∈ S} (1 - z_k) / dz_k` (`0` when `S = ∅`). -/
noncomputable def coverTruncStep {mC : Type*} (S : Finset mC) (z dz : mC → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS (fun k ↦ (1 - z k) / dz k) else 0

lemma coverTruncStep_def {mC : Type*} (S : Finset mC) (z dz : mC → ℝ) :
    coverTruncStep S z dz =
      if hS : S.Nonempty then S.sup' hS (fun k ↦ (1 - z k) / dz k) else 0 := by rfl

@[simp]
lemma coverTruncStep_of_nonempty {mC : Type*} {S : Finset mC} (hS : S.Nonempty) (z dz : mC → ℝ) :
    coverTruncStep S z dz = S.sup' hS (fun k ↦ (1 - z k) / dz k) := by
  simp [coverTruncStep_def, hS]

/-- When `z_k < 1` on `S` (`S.Nonempty`) and some `0 < α` satisfies `1 ≤ min_{k ∈ S}(z_k + α dz_k)`,
`coverTruncStep S z dz` lies in `(0, α]` and achieves `min_{k ∈ S}(z_k + α_cov dz_k) = 1`. -/
theorem coverTruncStep_spec {mC : Type*} {S : Finset mC} (hS : S.Nonempty)
    {z dz : mC → ℝ} (hz_lt : ∀ k ∈ S, z k < 1) {α : ℝ} (hα : 0 < α)
    (hcov : 1 ≤ S.inf' hS (fun k ↦ z k + α * dz k)) :
    0 < coverTruncStep S z dz ∧
      coverTruncStep S z dz ≤ α ∧
      S.inf' hS (fun k ↦ z k + coverTruncStep S z dz * dz k) = 1 := by
  have hdz_pos : ∀ k ∈ S, 0 < dz k := fun k hk ↦ by
    have hk_cov : 1 ≤ z k + α * dz k := hcov.trans (S.inf'_le (fun r ↦ z r + α * dz r) hk)
    exact pos_of_mul_pos_right (by linarith [hz_lt k hk]) hα.le
  rw [coverTruncStep_of_nonempty hS]
  rcases hS with ⟨k₀, hk₀⟩
  have hpos : 0 < S.sup' ⟨k₀, hk₀⟩ (fun k ↦ (1 - z k) / dz k) :=
    (div_pos (sub_pos.mpr (hz_lt k₀ hk₀)) (hdz_pos k₀ hk₀)).trans_le
      (S.le_sup' (fun k ↦ (1 - z k) / dz k) hk₀)
  have hle : S.sup' ⟨k₀, hk₀⟩ (fun k ↦ (1 - z k) / dz k) ≤ α :=
    S.sup'_le ⟨k₀, hk₀⟩ _ fun k hk ↦ by
      rw [div_le_iff₀ (hdz_pos k hk)]
      linarith [hcov.trans (S.inf'_le (fun r ↦ z r + α * dz r) hk)]
  refine ⟨hpos, hle, le_antisymm ?_ ?_⟩
  · rcases S.exists_mem_eq_sup' ⟨k₀, hk₀⟩ (fun k ↦ (1 - z k) / dz k) with ⟨k₁, hk₁, hk₁_eq⟩
    refine (S.inf'_le _ hk₁).trans ?_
    rw [hk₁_eq, div_mul_cancel₀ _ (hdz_pos k₁ hk₁).ne']
    linarith
  · refine S.le_inf' ⟨k₀, hk₀⟩ _ fun k hk ↦ ?_
    have hmul : 1 - z k ≤ S.sup' ⟨k₀, hk₀⟩ (fun r ↦ (1 - z r) / dz r) * dz k :=
      (div_le_iff₀ (hdz_pos k hk)).mp (S.le_sup' (fun r ↦ (1 - z r) / dz r) hk)
    linarith

/-- Truncating `α` down to `coverTruncStep S z dz` preserves `1 ≤ bangForBuckOn`. -/
theorem one_le_bangForBuckOn_coverTruncStep {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    {z dz : mC → ℝ} (hz_lt : ∀ k ∈ S, z k < 1) {α : ℝ} (hα : 0 < α)
    (hcov : 1 ≤ S.inf' hS (fun k ↦ z k + α * dz k))
    (hb4b : 1 ≤ bangForBuckOn S η y dy z dz α) :
    1 ≤ bangForBuckOn S η y dy z dz (coverTruncStep S z dz) := by
  have hdz_nn : ∀ k ∈ S, 0 ≤ dz k := fun k hk ↦ by
    have hk_cov : 1 ≤ z k + α * dz k := hcov.trans (S.inf'_le (fun r ↦ z r + α * dz r) hk)
    exact (pos_of_mul_pos_right (by linarith [hz_lt k hk]) hα.le).le
  obtain ⟨hc_pos, hc_le, _⟩ := coverTruncStep_spec hS hz_lt hα hcov
  exact hb4b.trans (bangForBuckOn_antitoneOn hS hη y hdy hdy_pos z hdz_nn hc_pos hα hc_le)

/-- Repaired exponential-plus-binary line-search step-size routine combining exponential doubling,
`ε`-relative binary search, and exact covering-boundary truncation `coverTruncStep`. -/
noncomputable def repairedStepSize {mP mC : Type*} [Fintype mP]
    (S : Finset mC) (η : ℝ) (y dy : mP → ℝ) (z dz : mC → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact if hS : S.Nonempty then
    let f := bangForBuckOn S η y dy z dz
    let stopPred (p : ℕ) : Prop :=
      f ((2 : ℝ) ^ p) < 1 ∨ 1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k)
    if hstop : ∃ p : ℕ, stopPred p then
      let p := Nat.find hstop
      if 1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k) ∧ 1 ≤ f ((2 : ℝ) ^ p) then
        coverTruncStep S z dz
      else if p = 0 then
        1
      else
        let ab := repairedBinSearchBracket f ε ((2 : ℝ) ^ (p - 1), (2 : ℝ) ^ p)
        if 1 ≤ S.inf' hS (fun k ↦ z k + ab.1 * dz k) then
          coverTruncStep S z dz
        else
          ab.1
    else 1
  else 1

/-- Specification of `repairedStepSize`: whenever `1 ≤ bangForBuckOn S η y dy z dz 1`, `z_k < 1` on
`S`, and `0 < ε`, the returned step size `α` satisfies `0 < α`, `1 ≤ bangForBuckOn ... α`,
`min_{k ∈ S}(z_k + α dz_k) ≤ 1`, and either hits the covering boundary `= 1` or achieves an
`ε`-relative bracket `(α, ub)` with `1 ≤ α` and `bangForBuckOn ... ub < 1`. -/
theorem repairedStepSize_spec {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    {z dz : mC → ℝ} (hz_lt : ∀ k ∈ S, z k < 1) (hdz : ∀ k ∈ S, 0 ≤ dz k)
    {ε : ℝ} (hε : 0 < ε) (hf1 : 1 ≤ bangForBuckOn S η y dy z dz 1) :
    let α := repairedStepSize S η y dy z dz ε
    0 < α ∧ 1 ≤ bangForBuckOn S η y dy z dz α ∧
      S.inf' hS (fun k ↦ z k + α * dz k) ≤ 1 ∧
      (S.inf' hS (fun k ↦ z k + α * dz k) = 1 ∨
        (1 ≤ α ∧ ∃ ub, α < ub ∧ bangForBuckOn S η y dy z dz ub < 1 ∧ (ub - α) / α ≤ ε)) := by
  classical
  set f := bangForBuckOn S η y dy z dz
  let stopPred (p : ℕ) : Prop :=
    f ((2 : ℝ) ^ p) < 1 ∨ 1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k)
  have hstop : ∃ p : ℕ, stopPred p := exists_expSearch_stop hS hη y hdy_pos z hdz
  have hdef : repairedStepSize S η y dy z dz ε =
      (let p := Nat.find hstop
       if 1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k) ∧ 1 ≤ f ((2 : ℝ) ^ p) then
         coverTruncStep S z dz
       else if p = 0 then
         1
       else
         let ab := repairedBinSearchBracket f ε ((2 : ℝ) ^ (p - 1), (2 : ℝ) ^ p)
         if 1 ≤ S.inf' hS (fun k ↦ z k + ab.1 * dz k) then
           coverTruncStep S z dz
         else
           ab.1) := by
    unfold repairedStepSize
    rw [dite_eq_left hS]
    dsimp only
    rw [dite_eq_left hstop]
  dsimp only
  rw [hdef]
  set p := Nat.find hstop
  have hp_spec : stopPred p := Nat.find_spec hstop
  dsimp only
  by_cases hearly : 1 ≤ S.inf' hS (fun k ↦ z k + (2 : ℝ) ^ p * dz k) ∧ 1 ≤ f ((2 : ℝ) ^ p)
  · simp only [hearly, and_self, ↓reduceIte]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    obtain ⟨hc_pos, _, hc_eq⟩ := coverTruncStep_spec hS hz_lt hpow_pos hearly.1
    exact ⟨hc_pos, one_le_bangForBuckOn_coverTruncStep hS hη y hdy hdy_pos hz_lt
      hpow_pos hearly.1 hearly.2, hc_eq.le, Or.inl hc_eq⟩
  · simp only [hearly, ↓reduceIte]
    by_cases hp0 : p = 0
    · exfalso
      have hf_lt : f ((2 : ℝ) ^ p) < 1 :=
        hp_spec.elim id fun hcov ↦ not_le.mp fun hge ↦ hearly ⟨hcov, hge⟩
      rw [hp0, pow_zero] at hf_lt
      exact not_lt_of_ge hf1 hf_lt
    · simp only [hp0, ↓reduceIte]
      have hf_lt : f ((2 : ℝ) ^ p) < 1 :=
        hp_spec.elim id fun hcov ↦ not_le.mp fun hge ↦ hearly ⟨hcov, hge⟩
      have hq_lt : p - 1 < p := Nat.sub_lt (Nat.pos_of_ne_zero hp0) zero_lt_one
      have hq_min : ¬ stopPred (p - 1) := Nat.find_min hstop hq_lt
      dsimp only [stopPred] at hq_min
      push Not at hq_min
      have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := zero_lt_one.trans_le hpow_ge_one
      have hpow_lt : (2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ p :=
        pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hq_lt
      obtain ⟨h1, h2, _, h4, h5, h6⟩ :=
        repairedBinSearchBracket_spec (f := f) (ab := ((2 : ℝ) ^ (p - 1), (2 : ℝ) ^ p))
          hε hpow_pos hpow_lt hq_min.1 hf_lt
      set ab := repairedBinSearchBracket f ε ((2 : ℝ) ^ (p - 1), (2 : ℝ) ^ p)
      by_cases hcov_bin : 1 ≤ S.inf' hS (fun k ↦ z k + ab.1 * dz k)
      · simp only [hcov_bin, ↓reduceIte]
        obtain ⟨hc_pos, _, hc_eq⟩ := coverTruncStep_spec hS hz_lt (hpow_pos.trans_le h1) hcov_bin
        exact ⟨hc_pos, one_le_bangForBuckOn_coverTruncStep hS hη y hdy hdy_pos hz_lt
          (hpow_pos.trans_le h1) hcov_bin h4, hc_eq.le, Or.inl hc_eq⟩
      · simp only [hcov_bin, ↓reduceIte]
        exact ⟨hpow_pos.trans_le h1, h4, (not_le.mp hcov_bin).le,
          Or.inr ⟨hpow_ge_one.trans h1, ab.2, h2, h5, h6⟩⟩

/-- Newton root-finding update `α - (f(α) - 1) / f'(α)` for `g(α) = bangForBuckOn ... α - 1 = 0`. -/
noncomputable def newtonStepOn {mP mC : Type*} [Fintype mP]
    (S : Finset mC) (η : ℝ) (y dy : mP → ℝ) (z dz : mC → ℝ) (α : ℝ) : ℝ :=
  α - (bangForBuckOn S η y dy z dz α - 1) / deriv (bangForBuckOn S η y dy z dz) α

lemma newtonStepOn_def {mP mC : Type*} [Fintype mP]
    (S : Finset mC) (η : ℝ) (y dy : mP → ℝ) (z dz : mC → ℝ) (α : ℝ) :
    newtonStepOn S η y dy z dz α =
      α - (bangForBuckOn S η y dy z dz α - 1) / deriv (bangForBuckOn S η y dy z dz) α := by rfl

/-- Exact derivative of `bangForBuckOn S η y dy z dz` at `0 < α`. -/
theorem hasDerivAt_bangForBuckOn {mP mC : Type*} [Fintype mP] [DecidableEq mC]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    (z dz : mC → ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (bangForBuckOn S η y dy z dz)
      (((∑ k ∈ S, gradSminOn S η (z + α • dz) k * dz k) * lineSearchPsi η y dy α -
        lineSearchPhiOn S η z dz α *
          (∑ j : mP, gradSmax η (y + α • dy) j * dy j)) /
        lineSearchPsi η y dy α ^ 2) α := by
  have hPsi_pos : 0 < lineSearchPsi η y dy α := lineSearchPsi_pos hη y hdy hdy_pos hα
  convert (hasDerivAt_lineSearchPhiOn hS hη.ne' z dz α).div
    (hasDerivAt_lineSearchPsi hη.ne' y dy α) hPsi_pos.ne' using 1
  ext t; exact bangForBuckOn_def S η y dy z dz t

/-- Nonpositivity of `deriv (bangForBuckOn S η y dy z dz) α` for `0 < α`. -/
theorem deriv_bangForBuckOn_nonpos {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k)
    {α : ℝ} (hα : 0 < α) :
    deriv (bangForBuckOn S η y dy z dz) α ≤ 0 := by
  classical
  rcases hdy_pos with ⟨j₀, hj₀⟩
  have _ : Nonempty mP := ⟨j₀⟩
  have hPsi_pos : 0 < lineSearchPsi η y dy α := lineSearchPsi_pos hη y hdy ⟨j₀, hj₀⟩ hα
  have hPhi_nn : 0 ≤ lineSearchPhiOn S η z dz α := lineSearchPhiOn_nonneg hS hη z hdz hα.le
  have hdPhi := hasDerivAt_lineSearchPhiOn hS hη.ne' z dz α
  have hdPsi := hasDerivAt_lineSearchPsi hη.ne' y dy α
  have hq : HasDerivAt (bangForBuckOn S η y dy z dz)
      ((deriv (lineSearchPhiOn S η z dz) α * lineSearchPsi η y dy α -
        lineSearchPhiOn S η z dz α * deriv (lineSearchPsi η y dy) α) /
        lineSearchPsi η y dy α ^ 2) α := by
    rw [hdPhi.deriv, hdPsi.deriv]
    exact hasDerivAt_bangForBuckOn hS hη y hdy ⟨j₀, hj₀⟩ z dz hα
  rw [hq.deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hprod : α * (deriv (lineSearchPhiOn S η z dz) α * lineSearchPsi η y dy α -
      lineSearchPhiOn S η z dz α * deriv (lineSearchPsi η y dy) α) ≤ 0 := by
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_deriv_le_lineSearchPhiOn hS hη z dz hα.le) hPsi_pos.le
    have hm2 := mul_le_mul_of_nonneg_left (lineSearchPsi_le_mul_deriv hη y dy hα.le) hPhi_nn
    linarith
  exact nonpos_of_mul_nonpos_right hprod hα

/-- Multiplicative backtracking after Newton search: for any `0 < ε < 1`, positive estimate
`0 < α₀`, and `1 ≤ bangForBuckOn S η y dy z dz 1`, there exists `p : ℕ` such that the damped step
`(1 - ε) ^ p * α₀ > 0` restores `1 ≤ bangForBuckOn S η y dy z dz ((1 - ε) ^ p * α₀)`. -/
theorem exists_multiplicative_backtrack {mP mC : Type*} [Fintype mP]
    {S : Finset mC} (hS : S.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : mP → ℝ) {dy : mP → ℝ} (hdy : ∀ j, 0 ≤ dy j) (hdy_pos : ∃ j, 0 < dy j)
    (z : mC → ℝ) {dz : mC → ℝ} (hdz : ∀ k ∈ S, 0 ≤ dz k)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hf1 : 1 ≤ bangForBuckOn S η y dy z dz 1) :
    ∃ p : ℕ, 0 < (1 - ε) ^ p * α₀ ∧
      1 ≤ bangForBuckOn S η y dy z dz ((1 - ε) ^ p * α₀) := by
  rcases exists_pow_lt_of_lt_one (div_pos one_pos hα₀) (sub_lt_self 1 hε_pos) with ⟨p, hp⟩
  have hstep_pos : 0 < (1 - ε) ^ p * α₀ := mul_pos (pow_pos (sub_pos.mpr hε_lt) p) hα₀
  exact ⟨p, hstep_pos, hf1.trans (bangForBuckOn_antitoneOn hS hη y hdy hdy_pos z hdz
    hstep_pos zero_lt_one ((lt_div_iff₀ hα₀).mp hp).le)⟩

end Papers.arxiv_2307_03307
