module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v1), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2308_16731.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_16731.MeasureExtension

/-!
# Algorithmic Details: Burer–Monteiro Factorization, Augmented Lagrangian, and Location Extraction

Formalization of the Burer–Monteiro reformulation, equality-constrained augmented Lagrangian
saddle-point theory, and unique-minimizer location extraction from Appendix B.1 of Letourneau,
Jones, Morse, and Langston (`arXiv:2308.16731v1`; tail-moment truncation and Chebyshev moment
matrices appear in `Papers.«arxiv-2308.16731».TailAndChebyshev`):

1. **Burer–Monteiro SDP factorization, normalization, and full-problem equivalence**
   (`posSemidef_iff_exists_mul_transpose_self`, `moment_eq_zero_of_posSemidef_of_zero`,
   `exists_normalized_product_moments`, `exists_normalized_isMomentReformFeasible`,
   `IsBurerMonteiroFeasible`, `BMConstraintIdx`, `bmEqConstraints`,
   `isMomentReformFeasible_of_isBurerMonteiroFeasible`,
   `exists_isBurerMonteiroFeasible_of_isMomentReformFeasible`,
   `image_momentReformObj_bmEqConstraints_eq`,
   `sInf_momentReformObj_bmEqConstraints_eq_polyMinValue`,
   `IsBMUnnormalizedFeasible`, `bmUnnormalized_unbounded_counterexample`,
   `abs_moment_le_zeroth_of_posSemidef`, `bmMomentBox`,
   `bmEqConstraints_eq_zero_subset_bmMomentBox`,
   `le_one_iff_exists_sq_slack`, `abs_prod_moments_le_one`):
   exact equivalence between positive semidefiniteness `A.PosSemidef` and full-rank factorization
   `A = R * Rᵀ`, rescaling equivalence normalizing `μ^(l)_{i,0} = 1` for `i ≥ 2` with
   `μ^(l)_{0,0} ≥ 0` and `∑_l μ^(l)_{0,0} = 1`, full-problem equivalence between
   `IsMomentReformFeasible` / `momentReformObj` (`\label{eq:reformulationcontinuous}`) and the
   `K = L * D * ((d + 1)^2 + d^2 + 1) + 1` scalar equality-constraint Burer–Monteiro system
   (`bmEqConstraints`, `\label{eq:reformulationcontinuous_BM_general}`), unboundedness of the
   unnormalized display when `∑_l μ^(l)_{1,0} = 1` is omitted, containment of the feasible locus
   inside `bmMomentBox D d L = {x | ∀ l i k, |μ l i k| ≤ 1}`, squared-slack representation of
   scalar upper bounds, and redundant product moment bounds `-1 ≤ ∏ i, μ_i ≤ 1`.
2. **Equality-constrained augmented Lagrangian and saddle-point optimality**
   (`eqAugLag`, `isGlobalMinOn_of_saddlePoint_eqAugLag`, `isGlobalMin_of_saddlePoint_eqAugLag`,
   `isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag`,
   `isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag_bmMomentBox`, `eqAugLag_dualStep`,
   `bmAugLag_unbounded_below_counterexample`, `exists_saddlePoint_bmAugLag_bmMomentBox_dimThree`):
   the augmented Lagrangian `L_γ(x; λ) = f(x) + ∑_k λ_k c_k(x) + (γ / 2) ∑_k c_k(x)^2`, exact
   primal feasibility and global optimality of every saddle point over any domain `U` containing
   the feasible locus (such as `bmMomentBox D d L`), counterexample showing that the unconstrained
   augmented Lagrangian is unbounded below (`¬ BddBelow`) at `D = 3, d = 1, L = 1` for
   `p(x) = x_0 ∈ polyDegreeBounded 3 1` and every `γ` and `λ`, an explicit non-degenerate
   `D = 3, d = 2, L = 1` saddle-point witness on `bmMomentBox 3 2 1` for
   `p(x) = x_0^2 + x_1^2 + x_2^2 ∈ polyDegreeBounded 3 2`, and the exact linear dual
   gradient-ascent step `λ + γ c(x)`.
3. **Unique-minimizer optimal location extraction** (`extractCoord`,
   `extractCoord_eq_of_scaled_dirac`, `extractPoint`, `extractPoint_zero_eq_of_unit_tail_dirac`,
   `extractPoint_unnormalized_counterexample`):
   recovering `x^*_i = μ^(l)_{i,1} / μ^(l)_{i,0}` for general scaled Dirac factors, and showing
   that the denominator `∏_j μ^(l)_{j,0}` agrees on coordinate `0` under the unit-tail
   normalization `μ_{j,0} = 1` (`j ≥ 1`) while requiring `μ_{i,0}` in general.

## Main declarations

* Burer–Monteiro, normalization & full-problem equivalence:
  - `Papers.«arxiv-2308.16731».posSemidef_iff_exists_mul_transpose_self`,
  - `Papers.«arxiv-2308.16731».le_one_iff_exists_sq_slack`,
  - `Papers.«arxiv-2308.16731».abs_prod_moments_le_one`,
  - `Papers.«arxiv-2308.16731».prod_moments_mem_Icc`,
  - `Papers.«arxiv-2308.16731».moment_eq_zero_of_posSemidef_of_zero`,
  - `Papers.«arxiv-2308.16731».exists_normalized_product_moments`,
  - `Papers.«arxiv-2308.16731».exists_normalized_isMomentReformFeasible`,
  - `Papers.«arxiv-2308.16731».IsBurerMonteiroFeasible`,
  - `Papers.«arxiv-2308.16731».BMConstraintIdx`,
  - `Papers.«arxiv-2308.16731».card_bmConstraintIdx`,
  - `Papers.«arxiv-2308.16731».bmEqConstraints`,
  - `Papers.«arxiv-2308.16731».bmEqConstraints_eq_zero_iff`,
  - `Papers.«arxiv-2308.16731».isMomentReformFeasible_of_isBurerMonteiroFeasible`,
  - `Papers.«arxiv-2308.16731».exists_isBurerMonteiroFeasible_of_isMomentReformFeasible`,
  - `Papers.«arxiv-2308.16731».image_momentReformObj_bmEqConstraints_eq`,
  - `Papers.«arxiv-2308.16731».sInf_momentReformObj_bmEqConstraints_eq_polyMinValue`,
  - `Papers.«arxiv-2308.16731».IsBMUnnormalizedFeasible`,
  - `Papers.«arxiv-2308.16731».bmUnnormalized_unbounded_counterexample`,
  - `Papers.«arxiv-2308.16731».abs_moment_le_zeroth_of_posSemidef`,
  - `Papers.«arxiv-2308.16731».bmMomentBox`,
  - `Papers.«arxiv-2308.16731».bmEqConstraints_eq_zero_subset_bmMomentBox`.
* Augmented Lagrangian & location extraction:
  - `Papers.«arxiv-2308.16731».eqAugLag`,
  - `Papers.«arxiv-2308.16731».eqAugLag_def`,
  - `Papers.«arxiv-2308.16731».isGlobalMinOn_of_saddlePoint_eqAugLag`,
  - `Papers.«arxiv-2308.16731».isGlobalMin_of_saddlePoint_eqAugLag`,
  - `Papers.«arxiv-2308.16731».isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag`,
  - `Papers.«arxiv-2308.16731».isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag_bmMomentBox`,
  - `Papers.«arxiv-2308.16731».eqAugLag_dualStep`,
  - `Papers.«arxiv-2308.16731».bmAugLag_unbounded_below_counterexample`,
  - `Papers.«arxiv-2308.16731».exists_saddlePoint_bmAugLag_bmMomentBox_dimThree`,
  - `Papers.«arxiv-2308.16731».extractCoord`,
  - `Papers.«arxiv-2308.16731».extractCoord_eq_of_scaled_dirac`,
  - `Papers.«arxiv-2308.16731».extractPoint`,
  - `Papers.«arxiv-2308.16731».extractPoint_zero_eq_of_unit_tail_dirac`,
  - `Papers.«arxiv-2308.16731».extractPoint_unnormalized_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2308.16731v1`):
  - `\label{sec:algorithm}`, `\label{eq:reformulationcontinuous_BM}`,
    `\label{eq:reformulationcontinuous_BM_general}`, `\label{eq:augmented_lagrangian}`,
    `\label{alg:alternating_saddle_point}`:
    `posSemidef_iff_exists_mul_transpose_self`, `moment_eq_zero_of_posSemidef_of_zero`,
    `exists_normalized_product_moments`, `exists_normalized_isMomentReformFeasible`,
    `IsBurerMonteiroFeasible`, `BMConstraintIdx`, `card_bmConstraintIdx`, `bmEqConstraints`,
    `isMomentReformFeasible_of_isBurerMonteiroFeasible`,
    `exists_isBurerMonteiroFeasible_of_isMomentReformFeasible`,
    `image_momentReformObj_bmEqConstraints_eq`,
    `sInf_momentReformObj_bmEqConstraints_eq_polyMinValue`,
    `IsBMUnnormalizedFeasible`, `bmUnnormalized_unbounded_counterexample`,
    `bmMomentBox`, `bmEqConstraints_eq_zero_subset_bmMomentBox`,
    `eqAugLag`, `isGlobalMinOn_of_saddlePoint_eqAugLag`, `isGlobalMin_of_saddlePoint_eqAugLag`,
    `isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag`,
    `isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag_bmMomentBox`, `eqAugLag_dualStep`,
    `bmAugLag_unbounded_below_counterexample`, `exists_saddlePoint_bmAugLag_bmMomentBox_dimThree`.
  - `\label{sec:optimal_location}`, `\label{alg:solution_extraction}`:
    `extractCoord`, `extractCoord_eq_of_scaled_dirac`, `extractPoint`,
    `extractPoint_zero_eq_of_unit_tail_dirac`, `extractPoint_unnormalized_counterexample`.
  - `\label{sec:algdetails}`, `\label{eq:redundant_constraint}`:
    `le_one_iff_exists_sq_slack`, `abs_prod_moments_le_one`, `prod_moments_mem_Icc`.

## Formalization Notes

* In `\label{eq:reformulationcontinuous_BM}` (`arXiv:2308.16731v1`), the displayed constraints omit
  the total unit-mass equation `∑_l μ^(l)_{1,0} = 1` (counted by `+ 1` in
  `K = L · D ((d + 1)^2 + d^2 + 1) + 1`), without which the objective is unbounded below on
  `p = -1` (`bmUnnormalized_unbounded_counterexample`); `\label{eq:reformulationcontinuous_BM}`
  and `\label{eq:reformulationcontinuous_BM_general}` also write `ℝ^{(d+1) × D × L}` instead of
  `ℝ^{(2d+1) × D × L}`; the primal subproblem claim (`main.tex` line 902) that the penalty term
  makes the unconstrained augmented Lagrangian bounded below fails for `D ≥ 3` even for
  `p(x) = x_0 ∈ polyDegreeBounded 3 1` because the `D`-fold product-moment objective grows as
  `M^D` while the equality constraints are affine in `μ`
  (`bmAugLag_unbounded_below_counterexample`); and the second line of
  the dual update in `\label{sec:algorithm}` (`main.tex` line 909) writes the scalar `γ ∑_k c_k^2`
  in place of the vector `γ c` (`eqAugLag_dualStep`).
* In `\label{sec:optimal_location}`, dividing a single 1D factor moment `μ^(l)_{i,1}` by the full
  product `∏_j μ^(l)_{j,0}` instead of `μ^(l)_{i,0}` recovers `x^*_i` only when the remaining
  product `∏_{j ≠ i} μ^(l)_{j,0}` equals `1` (e.g. coordinate `i = 0` under unit-tail normalization,
  or all coordinates when every `μ^(l)_{j,0} = 1`); in general `μ^(l)_{i,1} / μ^(l)_{i,0} = x^*_i`
  (`extractCoord_eq_of_scaled_dirac`, `extractPoint_unnormalized_counterexample`).
-/

public section

open Matrix MeasureTheory
open scoped Polynomial

namespace Papers.arxiv_2308_16731

/-! ### Section 1: Burer–Monteiro SDP Factorization, Normalization, and Redundant Bounds -/

section BurerMonteiroAndBounds

/-- **Full-rank Burer–Monteiro PSD characterization**: a real `n × n` matrix `A` is positive
semidefinite if and only if `A = R * Rᵀ` for some `n × n` real matrix `R`. -/
theorem posSemidef_iff_exists_mul_transpose_self {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) :
    A.PosSemidef ↔ ∃ R : Matrix n n ℝ, A = R * Rᵀ := by
  classical
  constructor
  · intro hA
    have hH : A.IsHermitian := hA.isHermitian
    let V : Matrix n n ℝ := ↑hH.eigenvectorUnitary
    let ev : n → ℝ := hH.eigenvalues
    have hev_nn : ∀ i : n, 0 ≤ ev i := fun i ↦ hA.eigenvalues_nonneg i
    have hspec : A = V * diagonal ev * Vᵀ := by
      have h := hH.spectral_theorem
      simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
        Matrix.mul_assoc] using h
    let R : Matrix n n ℝ := V * diagonal (fun i ↦ Real.sqrt (ev i))
    refine ⟨R, ?_⟩
    have hdiag_symm : (diagonal fun i : n ↦ Real.sqrt (ev i))ᵀ =
        diagonal fun i : n ↦ Real.sqrt (ev i) := diagonal_transpose _
    have hdiag_sq :
        diagonal (fun i : n ↦ Real.sqrt (ev i)) * diagonal (fun i : n ↦ Real.sqrt (ev i)) =
          diagonal ev := by
      rw [diagonal_mul_diagonal]
      ext i j
      rw [diagonal_apply, diagonal_apply]
      split_ifs with h
      · exact Real.mul_self_sqrt (hev_nn i)
      · rfl
    calc A = V * diagonal ev * Vᵀ := hspec
      _ = V * (diagonal (fun i ↦ Real.sqrt (ev i)) *
            diagonal (fun i ↦ Real.sqrt (ev i))) * Vᵀ := by rw [hdiag_sq]
      _ = R * Rᵀ := by
          simp only [R, transpose_mul, hdiag_symm, Matrix.mul_assoc]
  · rintro ⟨R, rfl⟩
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose R

/-- Squared-slack Burer–Monteiro representation of scalar upper bounds: `u ≤ 1` if and only if
`1 - u = t ^ 2` for some `t : ℝ`. -/
theorem le_one_iff_exists_sq_slack (u : ℝ) :
    u ≤ 1 ↔ ∃ t : ℝ, 1 - u = t ^ 2 := by
  constructor
  · intro hu
    exact ⟨Real.sqrt (1 - u), (Real.sq_sqrt (by linarith)).symm⟩
  · rintro ⟨t, ht⟩
    nlinarith [sq_nonneg t]

/-- If every univariate scalar moment satisfies `|μ i| ≤ 1`, then the product moment satisfies
`|∏ i, μ i| ≤ 1`. -/
theorem abs_prod_moments_le_one {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i : ι, |μ i| ≤ 1) :
    |∏ i : ι, μ i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg (μ i)) fun i _ ↦ hμ i

/-- Redundant product-moment box constraint: if `|μ i| ≤ 1` for every coordinate `i`, then
`∏ i, μ i ∈ [-1, 1]`. -/
theorem prod_moments_mem_Icc {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i : ι, |μ i| ≤ 1) :
    (∏ i : ι, μ i) ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.mem_Icc.mpr (abs_le.mp (abs_prod_moments_le_one hμ))

/-- **Coordinate-mass normalization for product moment tables**: given `D + 1` coordinates
`Fin (D + 1)` and `L` components with nonnegative zeroth moments `0 ≤ μ l i 0` (and vanishing
higher moments whenever a component's zeroth moment vanishes), there exists a rescaled table `ν`
with `0 ≤ ν l 0 0`, `ν l i 0 = 1` for all `i ≠ 0`, and identical product moments
`∏ i, ν l i (n i) = ∏ i, μ l i (n i)` for every multi-index `n` and every component `l`, while
preserving all nonnegative homogeneous cones (`ν l i = c • μ l i` with `0 ≤ c` or
`ν l i = δ_{k,0}`). -/
theorem exists_normalized_product_moments {L D M : ℕ}
    (μ : Fin L → Fin (D + 1) → Fin (M + 1) → ℝ)
    (h0_nonneg : ∀ l i, 0 ≤ μ l i 0)
    (hzero_dom : ∀ l i k, μ l i 0 = 0 → μ l i k = 0) :
    ∃ ν : Fin L → Fin (D + 1) → Fin (M + 1) → ℝ,
      (∀ l, 0 ≤ ν l 0 0) ∧
      (∀ l (i : Fin (D + 1)), i ≠ 0 → ν l i 0 = 1) ∧
      (∀ l (n : Fin (D + 1) → Fin (M + 1)),
        (∏ i : Fin (D + 1), ν l i (n i)) = ∏ i : Fin (D + 1), μ l i (n i)) ∧
      (∀ l i, (∃ c : ℝ, 0 ≤ c ∧ ν l i = c • μ l i) ∨
        ν l i = fun k ↦ if k = 0 then 1 else 0) := by
  classical
  let P : Fin L → ℝ := fun l ↦ ∏ i : Fin (D + 1), μ l i 0
  let ν : Fin L → Fin (D + 1) → Fin (M + 1) → ℝ := fun l i k ↦
    if hP : P l = 0 then
      if i = 0 then 0 else if k = 0 then 1 else 0
    else if i = 0 then
      (∏ j ∈ Finset.univ.erase 0, μ l j 0) * μ l 0 k
    else
      (μ l i 0)⁻¹ * μ l i k
  refine ⟨ν, fun l ↦ ?_, fun l i hi ↦ ?_, fun l n ↦ ?_, fun l i ↦ ?_⟩
  · simp only [ν]
    split_ifs with hP
    · norm_num
    · exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ h0_nonneg l j) (h0_nonneg l 0)
  · simp only [ν, hi, ↓reduceIte]
    split_ifs with hP
    · rfl
    · have h_ne : μ l i 0 ≠ 0 := fun h0 ↦ hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      exact inv_mul_cancel₀ h_ne
  · by_cases hP : P l = 0
    · obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hP
      have hrhs : ∏ i : Fin (D + 1), μ l i (n i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (hzero_dom l i₀ (n i₀) hi₀)
      have hlhs : ∏ i : Fin (D + 1), ν l i (n i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [ν, hP])
      rw [hlhs, hrhs]
    · have h_ne : ∀ i : Fin (D + 1), μ l i 0 ≠ 0 := fun i h0 ↦
        hP (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (D + 1)))]
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (D + 1)))]
      have h0_eq : ν l 0 (n 0) = (∏ j ∈ Finset.univ.erase 0, μ l j 0) * μ l 0 (n 0) := by
        simp [ν, hP]
      have herase :
          ∏ j ∈ Finset.univ.erase (0 : Fin (D + 1)), ν l j (n j) =
            (∏ j ∈ Finset.univ.erase 0, (μ l j 0)⁻¹) *
              ∏ j ∈ Finset.univ.erase 0, μ l j (n j) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        simp [ν, hP, hj0]
      have hprod_inv :
          (∏ j ∈ Finset.univ.erase (0 : Fin (D + 1)), μ l j 0) *
            (∏ j ∈ Finset.univ.erase (0 : Fin (D + 1)), (μ l j 0)⁻¹) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ mul_inv_cancel₀ (h_ne j)
      rw [h0_eq, herase]
      linear_combination -(μ l 0 (n 0) * ∏ a ∈ Finset.univ.erase 0, μ l a (n a)) * hprod_inv
  · by_cases hP : P l = 0
    · by_cases hi : i = 0
      · subst hi
        left
        refine ⟨0, le_rfl, ?_⟩
        ext k; simp [ν, hP]
      · right
        ext k; simp [ν, hP, hi]
    · by_cases hi : i = 0
      · subst hi
        left
        refine ⟨∏ j ∈ Finset.univ.erase 0, μ l j 0,
          Finset.prod_nonneg fun j _ ↦ h0_nonneg l j, ?_⟩
        ext k; simp [ν, hP]
      · left
        refine ⟨(μ l i 0)⁻¹, inv_nonneg.mpr (h0_nonneg l i), ?_⟩
        ext k; simp [ν, hP, hi]

/-- If both `momentMatrixOneD d v` and `localizingMatrixBoxOneD d v` are positive semidefinite
and `v 0 = 0`, then every entry `v k` (`0 ≤ k ≤ 2 * d`) vanishes. -/
theorem moment_eq_zero_of_posSemidef_of_zero {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (h0 : (momentMatrixOneD d v).PosSemidef)
    (h1 : (localizingMatrixBoxOneD d v).PosSemidef)
    (hv0 : v 0 = 0) (k : Fin (2 * d + 1)) :
    v k = 0 := by
  have heven : ∀ m : ℕ, (hm : m ≤ d) → v ⟨2 * m, by omega⟩ = 0 := by
    intro m hm
    induction m with
    | zero => simpa using hv0
    | succ m ih =>
      have hm_lt : m < d := Nat.lt_of_succ_le hm
      have hdiag_loc : 0 ≤ localizingMatrixBoxOneD d v ⟨m, hm_lt⟩ ⟨m, hm_lt⟩ := by
        simpa [localizingMatrixBoxOneD_apply] using h1.diag_nonneg (i := (⟨m, hm_lt⟩ : Fin d))
      rw [localizingMatrixBoxOneD_apply] at hdiag_loc
      have hdiag_mom : 0 ≤ momentMatrixOneD d v ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ := by
        simpa [momentMatrixOneD_apply] using
          h0.diag_nonneg (i := (⟨m + 1, by omega⟩ : Fin (d + 1)))
      rw [momentMatrixOneD_apply] at hdiag_mom
      have hprev : v ⟨m + m, by omega⟩ = 0 := by
        convert ih (Nat.le_of_lt hm_lt) using 2
        ext; dsimp; omega
      have hnext_le : v ⟨m + m + 2, by omega⟩ ≤ 0 := by linarith
      have hnext_ge : 0 ≤ v ⟨m + 1 + (m + 1), by omega⟩ := hdiag_mom
      have hidx : (⟨2 * (m + 1), by omega⟩ : Fin (2 * d + 1)) = ⟨m + 1 + (m + 1), by omega⟩ := by
        ext; dsimp; omega
      have hidx2 : (⟨m + m + 2, by omega⟩ : Fin (2 * d + 1)) = ⟨m + 1 + (m + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [hidx2] at hnext_le
      rw [hidx]
      exact le_antisymm hnext_le hnext_ge
  let m : ℕ := min k.1 d
  let n : ℕ := k.1 - m
  have hm_le : m ≤ d := Nat.min_le_right k.1 d
  have hn_le : n ≤ d := by
    dsimp [n, m]
    rcases le_total k.1 d with hkd | hdk
    · rw [min_eq_left hkd]; omega
    · rw [min_eq_right hdk]; omega
  have hmn_eq : m + n = k.1 := by
    dsimp [n, m]; exact Nat.add_sub_of_le (Nat.min_le_left k.1 d)
  by_cases hmn : m = n
  · have hidx : k = ⟨2 * m, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx]
    exact heven m hm_le
  · let im : Fin (d + 1) := ⟨m, by omega⟩
    let in_ : Fin (d + 1) := ⟨n, by omega⟩
    have hne : im ≠ in_ := fun h ↦ hmn (congrArg Fin.val h)
    by_contra hvk
    let t : ℝ := -1 / (2 * v k)
    let w : Fin (d + 1) → ℝ := fun j ↦ if j = im then t else if j = in_ then 1 else 0
    have hquad : 0 ≤ w ⬝ᵥ (momentMatrixOneD d v *ᵥ w) := by
      simpa only [star_trivial] using h0.dotProduct_mulVec_nonneg w
    have hsupp : ∀ j : Fin (d + 1), j ∉ ({im, in_} : Finset (Fin (d + 1))) → w j = 0 := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [w, hj.1, hj.2]
    have hmul : ∀ r : Fin (d + 1), (momentMatrixOneD d v *ᵥ w) r =
        momentMatrixOneD d v r im * t + momentMatrixOneD d v r in_ := fun r ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (s₁ := {im, in_}) (s₂ := Finset.univ)
        (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, mul_zero], Finset.sum_pair hne]
      simp [w, hne.symm]
    have hmm : momentMatrixOneD d v im im = 0 := by
      rw [momentMatrixOneD_apply]
      convert heven m hm_le using 2
      ext; dsimp [im]; omega
    have hnn : momentMatrixOneD d v in_ in_ = 0 := by
      rw [momentMatrixOneD_apply]
      convert heven n hn_le using 2
      ext; dsimp [in_]; omega
    have hmin_entry : momentMatrixOneD d v im in_ = v k := by
      rw [momentMatrixOneD_apply]
      congr 1; ext; dsimp [im, in_]; exact hmn_eq
    have hmin_symm : momentMatrixOneD d v in_ im = v k := by
      rw [← hmin_entry, momentMatrixOneD_apply, momentMatrixOneD_apply]
      congr 1; ext; dsimp; exact Nat.add_comm _ _
    have hexpand : w ⬝ᵥ (momentMatrixOneD d v *ᵥ w) = 2 * t * v k := by
      rw [dotProduct, ← Finset.sum_subset (s₁ := {im, in_}) (s₂ := Finset.univ)
        (Finset.subset_univ _) fun j _ hj ↦ by rw [hsupp j hj, zero_mul],
        Finset.sum_pair hne, hmul im, hmul in_]
      simp only [w, ↓reduceIte, hne.symm, hmm, hnn, hmin_entry, hmin_symm]
      ring
    rw [hexpand] at hquad
    have hcalc : 2 * t * v k = -1 := by
      dsimp [t]; field_simp [hvk]
    linarith

/-- **Normalized feasible representative for `IsMomentReformFeasible`**: for `0 < D`, every
feasible product-moment array `μ` admits a rescaled feasible array `ν` with `0 ≤ ν l ⟨0, hD⟩ 0`,
`ν l i 0 = 1` for every `i ≠ ⟨0, hD⟩`, and identical product moments
`prodMomentSum d ν α = prodMomentSum d μ α` for every multi-index `α : Fin D →₀ ℕ`. -/
theorem exists_normalized_isMomentReformFeasible {D d L : ℕ} (hD : 0 < D)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : IsMomentReformFeasible D d L μ) :
    ∃ ν : Fin L → Fin D → Fin (2 * d + 1) → ℝ,
      IsMomentReformFeasible D d L ν ∧
      (∀ l : Fin L, 0 ≤ ν l ⟨0, hD⟩ 0) ∧
      (∀ l : Fin L, ∀ i : Fin D, i ≠ ⟨0, hD⟩ → ν l i 0 = 1) ∧
      (∀ α : Fin D →₀ ℕ, prodMomentSum d ν α = prodMomentSum d μ α) := by
  obtain ⟨D', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  obtain ⟨hpsd, hmass⟩ := isMomentReformFeasible_iff.mp hμ
  obtain ⟨ν, hν0, hν_tail, hν_prod, hν_cone⟩ :=
    exists_normalized_product_moments μ
      (fun l i ↦ moment_zero_nonneg_of_posSemidef_momentMatrixOneD (hpsd l i).1)
      (fun l i k hi0 ↦ moment_eq_zero_of_posSemidef_of_zero (hpsd l i).1 (hpsd l i).2 hi0 k)
  have hν_feas : IsMomentReformFeasible (D' + 1) d L ν := by
    refine isMomentReformFeasible_iff.mpr ⟨fun l i ↦ ?_, ?_⟩
    · rcases hν_cone l i with ⟨c, hc, hci⟩ | hci
      · rw [hci, momentMatrixOneD_smul, localizingMatrixBoxOneD_smul]
        exact ⟨(hpsd l i).1.smul hc, (hpsd l i).2.smul hc⟩
      · have hdirac : ν l i = diracMomentVec d 0 := by
          ext k
          rw [hci, diracMomentVec_apply]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hk_val : k.1 ≠ 0 := fun hv ↦ hk0 (Fin.ext hv)
            simp [hk0, zero_pow hk_val]
        rw [hdirac]
        exact ⟨posSemidef_momentMatrixOneD_diracMomentVec d 0,
          posSemidef_localizingMatrixBoxOneD_diracMomentVec d
            (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)⟩
    · rw [← hmass]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simpa using hν_prod l (fun _ ↦ 0)
  refine ⟨ν, hν_feas, hν0, hν_tail, fun α ↦ ?_⟩
  rw [prodMomentSum_def, prodMomentSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlt : ∀ i : Fin (D' + 1), α i < 2 * d + 1
  · have h1 : (∏ i : Fin (D' + 1), momentVecExtend d (ν l i) (α i)) =
        ∏ i : Fin (D' + 1), ν l i ⟨α i, hlt i⟩ :=
      Finset.prod_congr rfl fun i _ ↦ momentVecExtend_of_lt _ (hlt i)
    have h2 : (∏ i : Fin (D' + 1), momentVecExtend d (μ l i) (α i)) =
        ∏ i : Fin (D' + 1), μ l i ⟨α i, hlt i⟩ :=
      Finset.prod_congr rfl fun i _ ↦ momentVecExtend_of_lt _ (hlt i)
    rw [h1, h2]
    exact hν_prod l (fun i ↦ ⟨α i, hlt i⟩)
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (momentVecExtend_of_ge _ hi₀),
      Finset.prod_eq_zero (Finset.mem_univ i₀) (momentVecExtend_of_ge _ hi₀)]

/-- Feasibility predicate for the normalized Burer–Monteiro SDP reformulation
(`\label{eq:reformulationcontinuous_BM}` with the unit-mass constraint restored):
`M_d(μ^(l)_i) = R^(l)_i (R^(l)_i)ᵀ`, `M_{d-1}(μ^(l)_i; 1 - x_i^2) = S^(l)_i (S^(l)_i)ᵀ`,
`μ^(l)_{0,0} ≥ 0`, `μ^(l)_{i,0} = 1` for `i ≠ 0`, and `∑_l μ^(l)_{0,0} = 1`. -/
def IsBurerMonteiroFeasible (D d L : ℕ) (hD : 0 < D)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ l i, momentMatrixOneD d (μ l i) = R l i * (R l i)ᵀ) ∧
  (∀ l i, localizingMatrixBoxOneD d (μ l i) = S l i * (S l i)ᵀ) ∧
  (∀ l, 0 ≤ μ l ⟨0, hD⟩ 0) ∧
  (∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → μ l i 0 = 1) ∧
  (∑ l : Fin L, μ l ⟨0, hD⟩ 0) = 1

theorem isBurerMonteiroFeasible_def (D d L : ℕ) (hD : 0 < D)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ) :
    IsBurerMonteiroFeasible D d L hD μ R S =
      ((∀ l i, momentMatrixOneD d (μ l i) = R l i * (R l i)ᵀ) ∧
       (∀ l i, localizingMatrixBoxOneD d (μ l i) = S l i * (S l i)ᵀ) ∧
       (∀ l, 0 ≤ μ l ⟨0, hD⟩ 0) ∧
       (∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → μ l i 0 = 1) ∧
       (∑ l : Fin L, μ l ⟨0, hD⟩ 0) = 1) := by
  rfl

@[simp, grind =]
theorem isBurerMonteiroFeasible_iff {D d L : ℕ} {hD : 0 < D}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    {R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ} :
    IsBurerMonteiroFeasible D d L hD μ R S ↔
      (∀ l i, momentMatrixOneD d (μ l i) = R l i * (R l i)ᵀ) ∧
      (∀ l i, localizingMatrixBoxOneD d (μ l i) = S l i * (S l i)ᵀ) ∧
      (∀ l, 0 ≤ μ l ⟨0, hD⟩ 0) ∧
      (∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → μ l i 0 = 1) ∧
      (∑ l : Fin L, μ l ⟨0, hD⟩ 0) = 1 := by
  rfl

/-- Scalar equality-constraint index type for `\label{eq:reformulationcontinuous_BM_general}`:
for each `(l, i)`, `(d + 1)^2` Hankel matrix entries, `d^2` localizing matrix entries, and `1`
zeroth-moment normalization / slack constraint, plus `1` global unit-mass constraint. -/
abbrev BMConstraintIdx (D d L : ℕ) : Type :=
  (Fin L × Fin D × (Fin (d + 1) × Fin (d + 1) ⊕ Fin d × Fin d ⊕ Unit)) ⊕ Unit

/-- Total number of scalar equality constraints `K = L * D * ((d + 1)^2 + d^2 + 1) + 1`. -/
theorem card_bmConstraintIdx (D d L : ℕ) :
    Fintype.card (BMConstraintIdx D d L) = L * D * ((d + 1) ^ 2 + d ^ 2 + 1) + 1 := by
  simp [BMConstraintIdx]
  ring

/-- Scalar equality-constraint map `c_k(μ, R, S, t)` for
`\label{eq:reformulationcontinuous_BM_general}`, using squared slack `μ l 0 0 - (t l)^2 = 0` for
`μ l 0 0 ≥ 0`. -/
noncomputable def bmEqConstraints (D d L : ℕ) (hD : 0 < D)
    (x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
          (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
          (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
         (Fin L → ℝ))
    (k : BMConstraintIdx D d L) : ℝ :=
  match k with
  | Sum.inl (l, i, Sum.inl (m, n)) =>
      (momentMatrixOneD d (x.1.1 l i) - x.1.2.1 l i * (x.1.2.1 l i)ᵀ) m n
  | Sum.inl (l, i, Sum.inr (Sum.inl (m, n))) =>
      (localizingMatrixBoxOneD d (x.1.1 l i) - x.1.2.2 l i * (x.1.2.2 l i)ᵀ) m n
  | Sum.inl (l, i, Sum.inr (Sum.inr ())) =>
      if i = ⟨0, hD⟩ then x.1.1 l i 0 - (x.2 l) ^ 2 else x.1.1 l i 0 - 1
  | Sum.inr () =>
      (∑ l : Fin L, x.1.1 l ⟨0, hD⟩ 0) - 1

theorem bmEqConstraints_def (D d L : ℕ) (hD : 0 < D)
    (x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
          (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
          (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
         (Fin L → ℝ))
    (k : BMConstraintIdx D d L) :
    bmEqConstraints D d L hD x k =
      match k with
      | Sum.inl (l, i, Sum.inl (m, n)) =>
          (momentMatrixOneD d (x.1.1 l i) - x.1.2.1 l i * (x.1.2.1 l i)ᵀ) m n
      | Sum.inl (l, i, Sum.inr (Sum.inl (m, n))) =>
          (localizingMatrixBoxOneD d (x.1.1 l i) - x.1.2.2 l i * (x.1.2.2 l i)ᵀ) m n
      | Sum.inl (l, i, Sum.inr (Sum.inr ())) =>
          if i = ⟨0, hD⟩ then x.1.1 l i 0 - (x.2 l) ^ 2 else x.1.1 l i 0 - 1
      | Sum.inr () =>
          (∑ l : Fin L, x.1.1 l ⟨0, hD⟩ 0) - 1 := by
  rfl

/-- Exact equivalence between `bmEqConstraints D d L hD x = 0` and
`IsBurerMonteiroFeasible D d L hD` with squared-slack variables `t`. -/
theorem bmEqConstraints_eq_zero_iff {D d L : ℕ} {hD : 0 < D}
    {x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
          (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
          (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
         (Fin L → ℝ)} :
    bmEqConstraints D d L hD x = 0 ↔
      IsBurerMonteiroFeasible D d L hD x.1.1 x.1.2.1 x.1.2.2 ∧
        ∀ l : Fin L, x.1.1 l ⟨0, hD⟩ 0 = (x.2 l) ^ 2 := by
  constructor
  · intro hx
    have hM : ∀ l i, momentMatrixOneD d (x.1.1 l i) = x.1.2.1 l i * (x.1.2.1 l i)ᵀ := fun l i ↦ by
      ext m n
      exact sub_eq_zero.mp (congrFun hx (Sum.inl (l, i, Sum.inl (m, n))))
    have hL : ∀ l i, localizingMatrixBoxOneD d (x.1.1 l i) =
        x.1.2.2 l i * (x.1.2.2 l i)ᵀ := fun l i ↦ by
      ext m n
      exact sub_eq_zero.mp (congrFun hx (Sum.inl (l, i, Sum.inr (Sum.inl (m, n)))))
    have hsq : ∀ l : Fin L, x.1.1 l ⟨0, hD⟩ 0 = (x.2 l) ^ 2 := fun l ↦ by
      have h0 := congrFun hx (Sum.inl (l, ⟨0, hD⟩, Sum.inr (Sum.inr ())))
      simp only [bmEqConstraints_def, ↓reduceIte, Pi.zero_apply] at h0
      exact sub_eq_zero.mp h0
    have htail : ∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → x.1.1 l i 0 = 1 := fun l i hi ↦ by
      have hi0 := congrFun hx (Sum.inl (l, i, Sum.inr (Sum.inr ())))
      simp only [bmEqConstraints_def, hi, ↓reduceIte, Pi.zero_apply] at hi0
      exact sub_eq_zero.mp hi0
    have hmass : (∑ l : Fin L, x.1.1 l ⟨0, hD⟩ 0) = 1 := by
      have hm := congrFun hx (Sum.inr ())
      simp only [bmEqConstraints_def, Pi.zero_apply] at hm
      exact sub_eq_zero.mp hm
    exact ⟨⟨hM, hL, fun l ↦ by rw [hsq l]; exact sq_nonneg (x.2 l), htail, hmass⟩, hsq⟩
  · rintro ⟨⟨hM, hL, _, htail, hmass⟩, hsq⟩
    ext k
    rcases k with ⟨l, i, ⟨m, n⟩ | ⟨m, n⟩ | ⟨⟩⟩ | ⟨⟩
    · simp [bmEqConstraints_def, hM l i]
    · simp [bmEqConstraints_def, hL l i]
    · simp only [bmEqConstraints_def, Pi.zero_apply]
      by_cases hi : i = ⟨0, hD⟩
      · subst hi; simp [hsq l]
      · simp [hi, htail l i hi]
    · simp [bmEqConstraints_def, hmass]

/-- Every Burer–Monteiro feasible tuple projects to a feasible point of
`IsMomentReformFeasible D d L`. -/
theorem isMomentReformFeasible_of_isBurerMonteiroFeasible {D d L : ℕ} {hD : 0 < D}
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    {R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    {S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hbm : IsBurerMonteiroFeasible D d L hD μ R S) :
    IsMomentReformFeasible D d L μ := by
  obtain ⟨hM, hL, _, htail, hmass⟩ := hbm
  refine isMomentReformFeasible_iff.mpr ⟨fun l i ↦ ?_, ?_⟩
  · rw [hM l i, hL l i]
    exact ⟨(posSemidef_iff_exists_mul_transpose_self _).mpr ⟨R l i, rfl⟩,
      (posSemidef_iff_exists_mul_transpose_self _).mpr ⟨S l i, rfl⟩⟩
  · rw [← hmass]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hD⟩ : Fin D))]
    have herase : (∏ i ∈ Finset.univ.erase (⟨0, hD⟩ : Fin D), μ l i 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ htail l i (Finset.ne_of_mem_erase hi)
    rw [herase, mul_one]

/-- Every feasible moment array `μ` of `IsMomentReformFeasible D d L` (`0 < D`) lifts to a
normalized Burer–Monteiro feasible tuple `(ν, R, S, t)` with `bmEqConstraints D d L hD = 0` and
identical product moments `prodMomentSum d ν α = prodMomentSum d μ α`. -/
theorem exists_isBurerMonteiroFeasible_of_isMomentReformFeasible {D d L : ℕ} (hD : 0 < D)
    {μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ}
    (hμ : IsMomentReformFeasible D d L μ) :
    ∃ (ν : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
      (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)
      (t : Fin L → ℝ),
      bmEqConstraints D d L hD ((ν, R, S), t) = 0 ∧
      IsBurerMonteiroFeasible D d L hD ν R S ∧
      (∀ α : Fin D →₀ ℕ, prodMomentSum d ν α = prodMomentSum d μ α) := by
  obtain ⟨ν, hν_feas, hν0, hν_tail, hν_prod⟩ := exists_normalized_isMomentReformFeasible hD hμ
  obtain ⟨hpsd, hmass⟩ := isMomentReformFeasible_iff.mp hν_feas
  choose R hR using fun l i ↦ (posSemidef_iff_exists_mul_transpose_self _).mp (hpsd l i).1
  choose S hS using fun l i ↦ (posSemidef_iff_exists_mul_transpose_self _).mp (hpsd l i).2
  let t : Fin L → ℝ := fun l ↦ Real.sqrt (ν l ⟨0, hD⟩ 0)
  have hmass_ν : (∑ l : Fin L, ν l ⟨0, hD⟩ 0) = 1 := by
    rw [← hmass]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hD⟩ : Fin D))]
    have herase : (∏ i ∈ Finset.univ.erase (⟨0, hD⟩ : Fin D), ν l i 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ hν_tail l i (Finset.ne_of_mem_erase hi)
    rw [herase, mul_one]
  have hbm : IsBurerMonteiroFeasible D d L hD ν R S := ⟨hR, hS, hν0, hν_tail, hmass_ν⟩
  have hsq : ∀ l : Fin L, ν l ⟨0, hD⟩ 0 = (t l) ^ 2 := fun l ↦
    (Real.sq_sqrt (hν0 l)).symm
  exact ⟨ν, R, S, t, bmEqConstraints_eq_zero_iff.mpr ⟨hbm, hsq⟩, hbm, hν_prod⟩

/-- **Exact objective-image equivalence** between `\label{eq:reformulationcontinuous_BM_general}`
and `\label{eq:reformulationcontinuous}` for `0 < D`. -/
theorem image_momentReformObj_bmEqConstraints_eq {D d L : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) :
    ((fun x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
                (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
                (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
               (Fin L → ℝ) ↦
        momentReformObj d L p x.1.1) '' {x | bmEqConstraints D d L hD x = 0}) =
      momentReformObj d L p '' {μ | IsMomentReformFeasible D d L μ} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.1.1, isMomentReformFeasible_of_isBurerMonteiroFeasible
      (bmEqConstraints_eq_zero_iff.mp hx).1, rfl⟩
  · rintro ⟨μ, hμ, rfl⟩
    obtain ⟨ν, R, S, t, hzero, _, hprod⟩ :=
      exists_isBurerMonteiroFeasible_of_isMomentReformFeasible hD hμ
    refine ⟨((ν, R, S), t), hzero, ?_⟩
    simp only [momentReformObj_def]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hprod α]

/-- **Global minimum value equivalence for the Burer–Monteiro reformulation**: for `0 < D`,
`0 < L`, and `p.totalDegree ≤ d`, the infimum of `momentReformObj d L p` over the
equality-constrained Burer–Monteiro feasible set `{x | bmEqConstraints D d L hD x = 0}` equals
`polyMinValue D p`. -/
theorem sInf_momentReformObj_bmEqConstraints_eq_polyMinValue {D d L : ℕ}
    (hD : 0 < D) (hL : 0 < L) {p : MvPolynomial (Fin D) ℝ} (hp : p.totalDegree ≤ d) :
    sInf ((fun x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
                    (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
                    (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
                   (Fin L → ℝ) ↦
            momentReformObj d L p x.1.1) '' {x | bmEqConstraints D d L hD x = 0}) =
      polyMinValue D p := by
  rw [image_momentReformObj_bmEqConstraints_eq hD p,
    sInf_momentReformObj_eq_polyMinValue hD hL hp]

/-- Unnormalized Burer–Monteiro constraints as displayed in `\label{eq:reformulationcontinuous_BM}`
(`main.tex:873-878`) without the total unit-mass constraint `∑_l μ^(l)_{0,0} = 1`. -/
def IsBMUnnormalizedFeasible (D d L : ℕ) (hD : 0 < D)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ l i, momentMatrixOneD d (μ l i) = R l i * (R l i)ᵀ) ∧
  (∀ l i, localizingMatrixBoxOneD d (μ l i) = S l i * (S l i)ᵀ) ∧
  (∀ l, 0 ≤ μ l ⟨0, hD⟩ 0) ∧
  (∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → μ l i 0 = 1)

theorem isBMUnnormalizedFeasible_def (D d L : ℕ) (hD : 0 < D)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
    (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ) :
    IsBMUnnormalizedFeasible D d L hD μ R S =
      ((∀ l i, momentMatrixOneD d (μ l i) = R l i * (R l i)ᵀ) ∧
       (∀ l i, localizingMatrixBoxOneD d (μ l i) = S l i * (S l i)ᵀ) ∧
       (∀ l, 0 ≤ μ l ⟨0, hD⟩ 0) ∧
       (∀ l (i : Fin D), i ≠ ⟨0, hD⟩ → μ l i 0 = 1)) := by
  rfl

/-- **Counterexample to unnormalized `\label{eq:reformulationcontinuous_BM}`**: omitting the
unit-mass constraint `∑_l μ^(l)_{1,0} = 1` makes the problem unbounded below on `p = -1` (whereas
`polyMinValue D (-1) = -1`): for every `D ≥ 1`, `L ≥ 1`, `d : ℕ`, and `c ≥ 0`, there exists a
tuple satisfying `IsBMUnnormalizedFeasible` with objective `-c`. -/
theorem bmUnnormalized_unbounded_counterexample {D d L : ℕ} (hD : 0 < D) (hL : 0 < L)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ)
      (R : Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (S : Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ),
      IsBMUnnormalizedFeasible D d L hD μ R S ∧
      momentReformObj d L (-1 : MvPolynomial (Fin D) ℝ) μ = -c := by
  let l0 : Fin L := ⟨0, hL⟩
  let i0 : Fin D := ⟨0, hD⟩
  let μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ := fun l i ↦
    if l = l0 ∧ i = i0 then c • diracMomentVec d 0
    else if i = i0 then 0
    else diracMomentVec d 0
  have hpsd_M : ∀ l i, (momentMatrixOneD d (μ l i)).PosSemidef := fun l i ↦ by
    dsimp only [μ]
    split_ifs
    · rw [momentMatrixOneD_smul]
      exact (posSemidef_momentMatrixOneD_diracMomentVec d 0).smul hc
    · rw [momentMatrixOneD_zero]
      exact Matrix.PosSemidef.zero
    · exact posSemidef_momentMatrixOneD_diracMomentVec d 0
  have hpsd_L : ∀ l i, (localizingMatrixBoxOneD d (μ l i)).PosSemidef := fun l i ↦ by
    dsimp only [μ]
    split_ifs
    · rw [localizingMatrixBoxOneD_smul]
      exact (posSemidef_localizingMatrixBoxOneD_diracMomentVec d
        (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)).smul hc
    · rw [localizingMatrixBoxOneD_zero]
      exact Matrix.PosSemidef.zero
    · exact posSemidef_localizingMatrixBoxOneD_diracMomentVec d
        (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
  choose R hR using fun l i ↦ (posSemidef_iff_exists_mul_transpose_self _).mp (hpsd_M l i)
  choose S hS using fun l i ↦ (posSemidef_iff_exists_mul_transpose_self _).mp (hpsd_L l i)
  refine ⟨μ, R, S, ⟨hR, hS, fun l ↦ ?_, fun l i hi ↦ ?_⟩, ?_⟩
  · dsimp only [μ, i0]
    by_cases hl : l = l0
    · simp [hl, hc]
    · simp [hl]
  · simp [μ, i0, hi]
  · have hp_neg : (-1 : MvPolynomial (Fin D) ℝ) = MvPolynomial.C (-1 : ℝ) := by simp
    rw [hp_neg, momentReformObj_C]
    have hsum : (∑ l : Fin L, ∏ i : Fin D, μ l i 0) = c := by
      rw [Finset.sum_eq_single l0]
      · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi0_val : μ l0 i0 0 = c := by
          simp [μ]
        have herase : (∏ i ∈ Finset.univ.erase i0, μ l0 i 0) = 1 := by
          refine Finset.prod_eq_one fun i hi ↦ ?_
          have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
          simp [μ, hne]
        rw [hi0_val, herase, mul_one]
      · intro l _ hl
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [μ, hl])
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ l0))
    rw [hsum]
    ring

/-- If both `momentMatrixOneD d v` and `localizingMatrixBoxOneD d v` are positive semidefinite,
then every truncated moment `v k` (`0 ≤ k ≤ 2 * d`) satisfies `|v k| ≤ v 0`. -/
theorem abs_moment_le_zeroth_of_posSemidef {d : ℕ} {v : Fin (2 * d + 1) → ℝ}
    (hM0 : (momentMatrixOneD d v).PosSemidef)
    (hM1 : (localizingMatrixBoxOneD d v).PosSemidef)
    (k : Fin (2 * d + 1)) :
    |v k| ≤ v 0 := by
  obtain ⟨m, hm_unit, _, hIcc, _, hset⟩ := exists_unitIntervalMeasure_of_posSemidef hM0 hM1
  have hv0 : 0 ≤ v 0 := moment_zero_nonneg_of_posSemidef_momentMatrixOneD hM0
  have : IsFiniteMeasure m := hm_unit.1
  rw [← hset k]
  have hint1 : IntegrableOn (fun x : ℝ ↦ |x ^ k.1|) (Set.Icc (-1 : ℝ) 1) m :=
    (continuous_id.pow k.1).abs.integrableOn_Icc
  have hint2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) m :=
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).integrableOn_Icc
  calc |∫ x in Set.Icc (-1 : ℝ) 1, x ^ k.1 ∂m|
      ≤ ∫ x in Set.Icc (-1 : ℝ) 1, |x ^ k.1| ∂m := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Set.Icc (-1 : ℝ) 1, (1 : ℝ) ∂m := by
        refine setIntegral_mono_on hint1 hint2 measurableSet_Icc fun x hx ↦ ?_
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    _ = (m (Set.Icc (-1 : ℝ) 1)).toReal := by simp [Measure.real]
    _ = v 0 := by rw [hIcc, ENNReal.toReal_ofReal hv0]

/-- Canonical bounded-moment box `{((μ, R, S), t) | ∀ l i k, |μ l i k| ≤ 1}` containing the
Burer–Monteiro equality-constraint feasible locus `{x | bmEqConstraints D d L hD x = 0}`. -/
def bmMomentBox (D d L : ℕ) :
    Set (((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
          (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
          (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
         (Fin L → ℝ)) :=
  {x | ∀ l i k, |x.1.1 l i k| ≤ 1}

theorem bmMomentBox_def (D d L : ℕ) :
    bmMomentBox D d L = {x | ∀ l i k, |x.1.1 l i k| ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_bmMomentBox_iff {D d L : ℕ}
    {x : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
          (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
          (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
         (Fin L → ℝ)} :
    x ∈ bmMomentBox D d L ↔ ∀ l i k, |x.1.1 l i k| ≤ 1 := by
  rfl

/-- Every equality-feasible Burer–Monteiro tuple lies in `bmMomentBox D d L`. -/
theorem bmEqConstraints_eq_zero_subset_bmMomentBox {D d L : ℕ} (hD : 0 < D) :
    {x | bmEqConstraints D d L hD x = 0} ⊆ bmMomentBox D d L := by
  intro x hx l i k
  have hbm : IsBurerMonteiroFeasible D d L hD x.1.1 x.1.2.1 x.1.2.2 :=
    (bmEqConstraints_eq_zero_iff.mp hx).1
  have hfeas : IsMomentReformFeasible D d L x.1.1 :=
    isMomentReformFeasible_of_isBurerMonteiroFeasible hbm
  have hk_le : |x.1.1 l i k| ≤ x.1.1 l i 0 :=
    abs_moment_le_zeroth_of_posSemidef (hfeas.1 l i).1 (hfeas.1 l i).2 k
  obtain ⟨_, _, h0_nn, htail, hmass⟩ := hbm
  have hi0_le : x.1.1 l i 0 ≤ 1 := by
    by_cases hi : i = ⟨0, hD⟩
    · subst hi
      rw [← hmass]
      exact Finset.single_le_sum (fun l' _ ↦ h0_nn l') (Finset.mem_univ l)
    · rw [htail l i hi]
  exact hk_le.trans hi0_le

end BurerMonteiroAndBounds

/-! ### Section 2: Equality-Constrained Augmented Lagrangian & Location Extraction -/

section AugmentedLagrangianAndExtraction

/-- Equality-constrained augmented Lagrangian
`L_γ(x; λ) = f(x) + ∑_k λ_k c_k(x) + (γ / 2) ∑_k c_k(x)^2`. -/
noncomputable def eqAugLag {X K : Type*} [Fintype K] (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ)
    (x : X) (lam : K → ℝ) : ℝ :=
  f x + ∑ k : K, lam k * c x k + (γ / 2) * ∑ k : K, (c x k) ^ 2

theorem eqAugLag_def {X K : Type*} [Fintype K] (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ)
    (x : X) (lam : K → ℝ) :
    eqAugLag f c γ x lam =
      f x + ∑ k : K, lam k * c x k + (γ / 2) * ∑ k : K, (c x k) ^ 2 := by
  rfl

/-- At any feasible point `c x = 0`, `eqAugLag f c γ x lam = f x`. -/
@[simp, grind =]
theorem eqAugLag_of_eq_zero {X K : Type*} [Fintype K] (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ)
    {x : X} (hx : c x = 0) (lam : K → ℝ) :
    eqAugLag f c γ x lam = f x := by
  simp [eqAugLag_def, hx]

/-- **Domain-restricted saddle-point global optimality**: if `(xStar, lamStar)` is a saddle point
of `eqAugLag f c γ` over `U × (K → ℝ)`, then `xStar` is equality-feasible (`c xStar = 0`) and
globally minimizes `f` over `U ∩ {x : X | c x = 0}`. -/
theorem isGlobalMinOn_of_saddlePoint_eqAugLag {X K : Type*} [Fintype K]
    (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ) (U : Set X)
    {xStar : X} {lamStar : K → ℝ}
    (hmax : ∀ lam : K → ℝ, eqAugLag f c γ xStar lam ≤ eqAugLag f c γ xStar lamStar)
    (hmin : ∀ x ∈ U, eqAugLag f c γ xStar lamStar ≤ eqAugLag f c γ x lamStar) :
    c xStar = 0 ∧ IsMinOn f (U ∩ {x : X | c x = 0}) xStar := by
  have hfeas : c xStar = 0 := by
    ext k
    by_contra hne
    let lam' : K → ℝ := fun j ↦ lamStar j + c xStar j
    have hle := hmax lam'
    simp only [eqAugLag_def, lam', add_mul, Finset.sum_add_distrib] at hle
    have hsum_le : ∑ j : K, (c xStar j) ^ 2 ≤ 0 := by
      have hrew : ∑ j : K, c xStar j * c xStar j = ∑ j : K, (c xStar j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (sq (c xStar j)).symm
      linarith
    have hsum_zero : ∑ j : K, (c xStar j) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hk0 : (c xStar k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum_zero k (Finset.mem_univ k)
    exact hne (sq_eq_zero_iff.mp hk0)
  refine ⟨hfeas, fun x hx ↦ ?_⟩
  change f xStar ≤ f x
  have h1 := hmin x hx.1
  rw [eqAugLag_of_eq_zero f c γ hfeas lamStar, eqAugLag_of_eq_zero f c γ hx.2 lamStar] at h1
  exact h1

/-- **Unconstrained saddle-point global optimality**: if `(xStar, lamStar)` is a global saddle
point of `eqAugLag f c γ`, then `c xStar = 0` and `xStar` minimizes `f` over `{x | c x = 0}`. -/
theorem isGlobalMin_of_saddlePoint_eqAugLag {X K : Type*} [Fintype K]
    (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ)
    {xStar : X} {lamStar : K → ℝ}
    (hmax : ∀ lam : K → ℝ, eqAugLag f c γ xStar lam ≤ eqAugLag f c γ xStar lamStar)
    (hmin : ∀ x : X, eqAugLag f c γ xStar lamStar ≤ eqAugLag f c γ x lamStar) :
    c xStar = 0 ∧ IsMinOn f {x : X | c x = 0} xStar := by
  obtain ⟨hc, hminU⟩ :=
    isGlobalMinOn_of_saddlePoint_eqAugLag f c γ Set.univ hmax fun x _ ↦ hmin x
  refine ⟨hc, fun x hx ↦ hminU ⟨Set.mem_univ x, hx⟩⟩

/-- **Burer–Monteiro augmented Lagrangian saddle-point optimality**: for any primal domain `U`
containing the equality-feasible locus `{x | bmEqConstraints D d L hD x = 0}` (such as
`bmMomentBox D d L`), any saddle point `(xStar, lamStar)` of `eqAugLag` over `U × (K → ℝ)` yields
a feasible point of both `IsBurerMonteiroFeasible` and `IsMomentReformFeasible` that globally
minimizes `momentReformObj d L p` over `{μ | IsMomentReformFeasible D d L μ}` (achieving
`polyMinValue D p` when `0 < L` and `p.totalDegree ≤ d`). -/
theorem isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag {D d L : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) (γ : ℝ)
    {U : Set (((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
               (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
               (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
              (Fin L → ℝ))}
    (hU : {x | bmEqConstraints D d L hD x = 0} ⊆ U)
    {xStar : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
              (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
              (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
             (Fin L → ℝ)}
    {lamStar : BMConstraintIdx D d L → ℝ}
    (hmax : ∀ lam : BMConstraintIdx D d L → ℝ,
      eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lam ≤
        eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lamStar)
    (hmin : ∀ x ∈ U,
      eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lamStar ≤
        eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ x lamStar) :
    IsBurerMonteiroFeasible D d L hD xStar.1.1 xStar.1.2.1 xStar.1.2.2 ∧
      IsMomentReformFeasible D d L xStar.1.1 ∧
      IsMinOn (momentReformObj d L p) {μ | IsMomentReformFeasible D d L μ} xStar.1.1 := by
  obtain ⟨hc0, hmin_bm⟩ :=
    isGlobalMinOn_of_saddlePoint_eqAugLag (fun x ↦ momentReformObj d L p x.1.1)
      (bmEqConstraints D d L hD) γ U hmax hmin
  have hbm : IsBurerMonteiroFeasible D d L hD xStar.1.1 xStar.1.2.1 xStar.1.2.2 :=
    (bmEqConstraints_eq_zero_iff.mp hc0).1
  have hfeas : IsMomentReformFeasible D d L xStar.1.1 :=
    isMomentReformFeasible_of_isBurerMonteiroFeasible hbm
  refine ⟨hbm, hfeas, fun μ hμ ↦ ?_⟩
  obtain ⟨ν, R, S, t, hzero, _, hprod⟩ :=
    exists_isBurerMonteiroFeasible_of_isMomentReformFeasible hD hμ
  have hle : momentReformObj d L p xStar.1.1 ≤ momentReformObj d L p ν :=
    hmin_bm ⟨hU hzero, hzero⟩
  have heq : momentReformObj d L p ν = momentReformObj d L p μ := by
    simp only [momentReformObj_def]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hprod α]
  exact hle.trans_eq heq

/-- Specialization of `isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag` to the canonical
bounded-moment box `bmMomentBox D d L`. -/
theorem isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag_bmMomentBox {D d L : ℕ} (hD : 0 < D)
    (p : MvPolynomial (Fin D) ℝ) (γ : ℝ)
    {xStar : ((Fin L → Fin D → Fin (2 * d + 1) → ℝ) ×
              (Fin L → Fin D → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) ×
              (Fin L → Fin D → Matrix (Fin d) (Fin d) ℝ)) ×
             (Fin L → ℝ)}
    {lamStar : BMConstraintIdx D d L → ℝ}
    (hmax : ∀ lam : BMConstraintIdx D d L → ℝ,
      eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lam ≤
        eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lamStar)
    (hmin : ∀ x ∈ bmMomentBox D d L,
      eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ xStar lamStar ≤
        eqAugLag (fun x ↦ momentReformObj d L p x.1.1) (bmEqConstraints D d L hD) γ x lamStar) :
    IsBurerMonteiroFeasible D d L hD xStar.1.1 xStar.1.2.1 xStar.1.2.2 ∧
      IsMomentReformFeasible D d L xStar.1.1 ∧
      IsMinOn (momentReformObj d L p) {μ | IsMomentReformFeasible D d L μ} xStar.1.1 :=
  isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag hD p γ
    (bmEqConstraints_eq_zero_subset_bmMomentBox hD) hmax hmin

/-- Dual gradient-ascent step identity for `eqAugLag`: updating `lam` along the true dual gradient
`c x` increases `eqAugLag` by `γ * ∑_k c_k(x)^2`. -/
theorem eqAugLag_dualStep {X K : Type*} [Fintype K] (f : X → ℝ) (c : X → K → ℝ) (γ : ℝ)
    (x : X) (lam : K → ℝ) :
    eqAugLag f c γ x (fun k ↦ lam k + γ * c x k) =
      eqAugLag f c γ x lam + γ * ∑ k : K, (c x k) ^ 2 := by
  simp only [eqAugLag_def, add_mul, Finset.sum_add_distrib]
  have hsq : ∑ k : K, γ * c x k * c x k = γ * ∑ k : K, (c x k) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma momentReformObj_add {D : ℕ} (d L : ℕ) (p q : MvPolynomial (Fin D) ℝ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentReformObj d L (p + q) μ = momentReformObj d L p μ + momentReformObj d L q μ := by
  classical
  have hsub1 : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
  have h1 : momentReformObj d L (p + q) μ =
      ∑ α ∈ p.support ∪ q.support, (p + q).coeff α * prodMomentSum d μ α := by
    rw [momentReformObj_def]
    refine Finset.sum_subset hsub1 fun α _ hα ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
  have h2 : momentReformObj d L p μ =
      ∑ α ∈ p.support ∪ q.support, p.coeff α * prodMomentSum d μ α := by
    rw [momentReformObj_def]
    refine Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
  have h3 : momentReformObj d L q μ =
      ∑ α ∈ p.support ∪ q.support, q.coeff α * prodMomentSum d μ α := by
    rw [momentReformObj_def]
    refine Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [add_mul]

private lemma momentReformObj_monomial_one {D : ℕ} (d L : ℕ) (α : Fin D →₀ ℕ)
    (μ : Fin L → Fin D → Fin (2 * d + 1) → ℝ) :
    momentReformObj d L (MvPolynomial.monomial α (1 : ℝ)) μ = prodMomentSum d μ α := by
  classical
  simp [momentReformObj_def, MvPolynomial.support_monomial, MvPolynomial.coeff_monomial]

/-- **Counterexample to unconstrained boundedness of the Burer–Monteiro augmented Lagrangian
(`main.tex` line 902)**: for `D = 3`, `d = 1`, `L = 1`, and the degree-`1` polynomial
`p(x) = x_0 ∈ polyDegreeBounded 3 1`, the `3`-fold product-moment objective
`momentReformObj 1 1 p μ = μ 0 0 1 * μ 0 1 0 * μ 0 2 0` grows cubically (`-M^3`) along
`μ 0 0 1 = -M`, `μ 0 1 0 = μ 0 2 0 = M` while `bmEqConstraints` is affine in `μ` (quadratic
penalty). Consequently, for every penalty parameter `γ : ℝ` and every multiplier vector `lam`,
the unconstrained augmented Lagrangian `eqAugLag` is unbounded below (`¬ BddBelow`),
demonstrating why primal domain restriction (`U = bmMomentBox`) is essential. -/
theorem bmAugLag_unbounded_below_counterexample (γ : ℝ)
    (lam : BMConstraintIdx 3 1 1 → ℝ) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ∈ polyDegreeBounded 3 1 ∧
    ¬ BddBelow (Set.range fun x ↦
      eqAugLag (fun x ↦ momentReformObj 1 1 (MvPolynomial.X 0) x.1.1)
        (bmEqConstraints 3 1 1 (by omega)) γ x lam) := by
  refine ⟨by simp [polyDegreeBounded_def, MvPolynomial.X], ?_⟩
  rintro ⟨B, hB⟩
  let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let μM : ℝ → Fin 1 → Fin 3 → Fin 3 → ℝ :=
    fun M _ i k ↦ if i = 0 then (if k = 1 then -M else 0) else (if k = 0 then M else 0)
  let xM : ℝ → ((Fin 1 → Fin 3 → Fin 3 → ℝ) ×
                (Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) ×
                (Fin 1 → Fin 3 → Matrix (Fin 1) (Fin 1) ℝ)) ×
               (Fin 1 → ℝ) :=
    fun M ↦ ((μM M, 0, 0), 0)
  have hobj : ∀ M : ℝ, momentReformObj 1 1 p (μM M) = -M ^ 3 := fun M ↦ by
    have hp_eq : p = MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
    rw [hp_eq, momentReformObj_monomial_one, prodMomentSum_def, Fin.sum_univ_one,
      Fin.prod_univ_three]
    have h0 : momentVecExtend 1 (μM M 0 0) ((Finsupp.single (0 : Fin 3) 1) 0) = -M := by
      simp [momentVecExtend_of_lt, μM]
    have h1 : momentVecExtend 1 (μM M 0 1) ((Finsupp.single (0 : Fin 3) 1) 1) = M := by
      simp [momentVecExtend_of_lt, μM]
    have h2 : momentVecExtend 1 (μM M 0 2) ((Finsupp.single (0 : Fin 3) 1) 2) = M := by
      simp [momentVecExtend_of_lt, μM]
    rw [h0, h1, h2]
    ring
  let c0 : BMConstraintIdx 3 1 1 → ℝ := fun k ↦ bmEqConstraints 3 1 1 (by omega) (xM 0) k
  let c1 : BMConstraintIdx 3 1 1 → ℝ := fun k ↦ bmEqConstraints 3 1 1 (by omega) (xM 1) k - c0 k
  have hc_aff : ∀ (M : ℝ) (k : BMConstraintIdx 3 1 1),
      bmEqConstraints 3 1 1 (by omega) (xM M) k = c0 k + M * c1 k := by
    intro M k
    rcases k with ⟨l, i, ⟨m, n⟩ | ⟨m, n⟩ | ⟨⟩⟩ | ⟨⟩
    · simp only [c0, c1, bmEqConstraints_def, xM, μM, Pi.zero_apply, Matrix.zero_mul, sub_zero,
        momentMatrixOneD_apply]
      split_ifs <;> ring
    · simp only [c0, c1, bmEqConstraints_def, xM, μM, Pi.zero_apply, Matrix.zero_mul, sub_zero,
        localizingMatrixBoxOneD_apply]
      split_ifs <;> ring
    · simp only [c0, c1, bmEqConstraints_def, xM, μM, Pi.zero_apply]
      split_ifs <;> ring
    · simp only [c0, c1, bmEqConstraints_def, xM, μM, Fin.sum_univ_one]
      split_ifs <;> ring
  let L0 : ℝ := ∑ k, lam k * c0 k
  let L1 : ℝ := ∑ k, lam k * c1 k
  let Q0 : ℝ := ∑ k, (c0 k) ^ 2
  let Q1 : ℝ := ∑ k, 2 * c0 k * c1 k
  let Q2 : ℝ := ∑ k, (c1 k) ^ 2
  have heval : ∀ M : ℝ,
      eqAugLag (fun x ↦ momentReformObj 1 1 p x.1.1)
        (bmEqConstraints 3 1 1 (by omega)) γ (xM M) lam =
        -M ^ 3 + (γ / 2 * Q2) * M ^ 2 + (L1 + γ / 2 * Q1) * M + (L0 + γ / 2 * Q0) := by
    intro M
    rw [eqAugLag_def, hobj M]
    have hlin : (∑ k, lam k * bmEqConstraints 3 1 1 (by omega) (xM M) k) = L0 + L1 * M := by
      have hterm : ∀ k, lam k * (c0 k + M * c1 k) = lam k * c0 k + M * (lam k * c1 k) :=
        fun k ↦ by ring
      simp_rw [L0, L1, hc_aff, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hquad : (∑ k, (bmEqConstraints 3 1 1 (by omega) (xM M) k) ^ 2) =
        Q0 + Q1 * M + Q2 * M ^ 2 := by
      simp only [Q0, Q1, Q2, hc_aff]
      have hsq : ∀ k, (c0 k + M * c1 k) ^ 2 =
          (c0 k) ^ 2 + (2 * c0 k * c1 k) * M + (c1 k) ^ 2 * M ^ 2 := fun k ↦ by ring
      simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hlin, hquad]
    ring
  let A : ℝ := γ / 2 * Q2
  let C : ℝ := L1 + γ / 2 * Q1
  let D0 : ℝ := L0 + γ / 2 * Q0
  let M : ℝ := max 1 (|A| + |C| + |D0| + |B| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_big : |A| + |C| + |D0| + |B| + 1 ≤ M := le_max_right _ _
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hA : A * M ^ 2 ≤ |A| * M ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg M)
  have hC : C * M ≤ |C| * M ^ 2 := by
    calc C * M ≤ |C| * M := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      _ ≤ |C| * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg C)
  have hD0 : D0 ≤ |D0| * M ^ 2 := by
    calc D0 ≤ |D0| := le_abs_self D0
      _ = |D0| * 1 := (mul_one _).symm
      _ ≤ |D0| * M ^ 2 := mul_le_mul_of_nonneg_left hM2 (abs_nonneg D0)
  have hcube : (|A| + |C| + |D0| + |B| + 1) * M ^ 2 ≤ M ^ 3 := by
    have : M ^ 3 = M * M ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hM_big (sq_nonneg M)
  have hB_le : B ≤ -M ^ 3 + A * M ^ 2 + C * M + D0 := by
    simpa only [A, C, D0, ← heval M] using hB ⟨xM M, rfl⟩
  have hB_abs : -|B| ≤ B := neg_abs_le B
  have hB_M2 : |B| ≤ |B| * M ^ 2 := by nlinarith [abs_nonneg B]
  linarith

private lemma single_coord_bound {m r : ℝ} (hm : |m| ≤ 1) (hr : 0 ≤ r) :
    (1 / 2 : ℝ) * m ^ 2 ≤ r + 9 * (m - r) ^ 2 := by
  obtain ⟨hm_ge, hm_le⟩ := abs_le.mp hm
  by_cases hhalf : m ≤ 1 / 2
  · have hprod : 0 ≤ r * (1 - 2 * m) := mul_nonneg hr (by linarith)
    linarith [sq_nonneg m, sq_nonneg r, sq_nonneg (m - r)]
  · push Not at hhalf
    have hsq1 : (1 - m) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith [sq_nonneg (r - m + 1 / 2), sq_nonneg (m - r)]

private lemma cross_term_bound {m u1 u2 : ℝ} (hm : |m| ≤ 1) (hu2 : |u2| ≤ 1) :
    -((1 / 3 : ℝ) * m ^ 2 + (3 / 2) * (u1 - 1) ^ 2 + (3 / 2) * (u2 - 1) ^ 2) ≤
      m * (u1 * u2 - 1) := by
  have hm_sq : m ^ 2 ≤ 1 := by nlinarith [abs_le.mp hm]
  have hu2_sq : u2 ^ 2 ≤ 1 := by nlinarith [abs_le.mp hu2]
  have h1 : 0 ≤ m ^ 2 * (1 - u2 ^ 2) := mul_nonneg (sq_nonneg m) (by linarith)
  have h2 : 0 ≤ (m * u2 + 3 * (u1 - 1)) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (m + 3 * (u2 - 1)) ^ 2 := sq_nonneg _
  have hid : m * (u1 * u2 - 1) +
      ((1 / 3 : ℝ) * m ^ 2 + (3 / 2) * (u1 - 1) ^ 2 + (3 / 2) * (u2 - 1) ^ 2) =
      (1 / 6) * (m ^ 2 * (1 - u2 ^ 2)) + (1 / 6) * (m * u2 + 3 * (u1 - 1)) ^ 2 +
      (1 / 6) * (m + 3 * (u2 - 1)) ^ 2 := by ring
  linarith

private lemma dimThree_augLag_ineq {m0 m1 m2 r0 r1 r2 u0 u1 u2 : ℝ}
    (hm0 : |m0| ≤ 1) (hm1 : |m1| ≤ 1) (hm2 : |m2| ≤ 1)
    (hu1 : |u1| ≤ 1) (hu2 : |u2| ≤ 1)
    (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) :
    0 ≤ m0 * u1 * u2 + m1 * u0 * u2 + m2 * u0 * u1 -
      (m0 - r0) - (m1 - r1) - (m2 - r2) +
      9 * ((m0 - r0) ^ 2 + (m1 - r1) ^ 2 + (m2 - r2) ^ 2 +
           (u0 - 1) ^ 2 + (u1 - 1) ^ 2 + (u2 - 1) ^ 2) := by
  have hs0 := single_coord_bound hm0 hr0
  have hs1 := single_coord_bound hm1 hr1
  have hs2 := single_coord_bound hm2 hr2
  have hc0 := cross_term_bound hm0 hu2 (u1 := u1)
  have hc1 := cross_term_bound hm1 hu2 (u1 := u0)
  have hc2 := cross_term_bound hm2 hu1 (u1 := u0)
  have hid : m0 * u1 * u2 + m1 * u0 * u2 + m2 * u0 * u1 -
      (m0 - r0) - (m1 - r1) - (m2 - r2) +
      9 * ((m0 - r0) ^ 2 + (m1 - r1) ^ 2 + (m2 - r2) ^ 2 +
           (u0 - 1) ^ 2 + (u1 - 1) ^ 2 + (u2 - 1) ^ 2) =
      (r0 + 9 * (m0 - r0) ^ 2) + (r1 + 9 * (m1 - r1) ^ 2) + (r2 + 9 * (m2 - r2) ^ 2) +
      m0 * (u1 * u2 - 1) + m1 * (u0 * u2 - 1) + m2 * (u0 * u1 - 1) +
      9 * ((u0 - 1) ^ 2 + (u1 - 1) ^ 2 + (u2 - 1) ^ 2) := by ring
  linarith [sq_nonneg m0, sq_nonneg m1, sq_nonneg m2,
    sq_nonneg (u0 - 1), sq_nonneg (u1 - 1), sq_nonneg (u2 - 1)]

/-- **Non-degenerate `D = 3` saddle-point witness on `bmMomentBox`**: for `D = 3`, `d = 2`,
`L = 1`, `p(x) = x_0^2 + x_1^2 + x_2^2 ∈ polyDegreeBounded 3 2`, and `γ = 18`, there exists an
explicit saddle point `(xStar, lamStar)` of `eqAugLag` on `bmMomentBox 3 2 1` certifying global
optimality in `IsMomentReformFeasible 3 2 1` with objective equal to `polyMinValue 3 p`. -/
theorem exists_saddlePoint_bmAugLag_bmMomentBox_dimThree :
    let p : MvPolynomial (Fin 3) ℝ :=
      (MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2 + (MvPolynomial.X 2) ^ 2
    p ∈ polyDegreeBounded 3 2 ∧
    ∃ (xStar : ((Fin 1 → Fin 3 → Fin 5 → ℝ) ×
                (Fin 1 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) ×
                (Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)) ×
               (Fin 1 → ℝ))
      (lamStar : BMConstraintIdx 3 2 1 → ℝ),
      xStar ∈ bmMomentBox 3 2 1 ∧
      (∀ lam : BMConstraintIdx 3 2 1 → ℝ,
        eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
          (bmEqConstraints 3 2 1 (by omega)) 18 xStar lam ≤
          eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
            (bmEqConstraints 3 2 1 (by omega)) 18 xStar lamStar) ∧
      (∀ x ∈ bmMomentBox 3 2 1,
        eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
          (bmEqConstraints 3 2 1 (by omega)) 18 xStar lamStar ≤
          eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
            (bmEqConstraints 3 2 1 (by omega)) 18 x lamStar) ∧
      IsBurerMonteiroFeasible 3 2 1 (by omega) xStar.1.1 xStar.1.2.1 xStar.1.2.2 ∧
      IsMomentReformFeasible 3 2 1 xStar.1.1 ∧
      IsMinOn (momentReformObj 2 1 p) {μ | IsMomentReformFeasible 3 2 1 μ} xStar.1.1 ∧
      momentReformObj 2 1 p xStar.1.1 = polyMinValue 3 p := by
  intro p
  have hp_deg : p ∈ polyDegreeBounded 3 2 := by
    rw [mem_polyDegreeBounded_iff]
    have hX : ∀ i : Fin 3, ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2).totalDegree ≤ 2 :=
      fun i ↦ by
        refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
        have hi : (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
          simp [MvPolynomial.X]
        omega
    dsimp only [p]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hX 0) (hX 1))) (hX 2))
  refine ⟨hp_deg, ?_⟩
  let μStar : Fin 1 → Fin 3 → Fin 5 → ℝ := fun _ _ k ↦ if k = 0 then 1 else 0
  let RStar : Fin 1 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ _ m n ↦ if m = 0 ∧ n = 0 then 1 else 0
  let SStar : Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ m n ↦ if m = 0 ∧ n = 0 then 1 else 0
  let tStar : Fin 1 → ℝ := fun _ ↦ 1
  let xStar : ((Fin 1 → Fin 3 → Fin 5 → ℝ) ×
               (Fin 1 → Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) ×
               (Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)) ×
              (Fin 1 → ℝ) :=
    ((μStar, RStar, SStar), tStar)
  let lamStar : BMConstraintIdx 3 2 1 → ℝ := fun k ↦
    match k with
    | Sum.inl (_, _, Sum.inl (m, n)) => if m = 1 ∧ n = 1 then -1 else 0
    | _ => 0
  have hxStar_mem : xStar ∈ bmMomentBox 3 2 1 := by
    intro l i k
    dsimp [xStar, μStar]
    split_ifs <;> norm_num
  have hxStar_zero : bmEqConstraints 3 2 1 (by omega) xStar = 0 := by
    ext k
    rw [bmEqConstraints_def]
    rcases k with ⟨l, i, ⟨m, n⟩ | ⟨m, n⟩ | ⟨⟩⟩ | ⟨⟩
    · dsimp only
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.transpose_apply, Matrix.transpose_apply, Matrix.transpose_apply]
      simp only [Fin.ext_iff, Fin.val_zero, momentMatrixOneD_apply, xStar, μStar, RStar]
      by_cases hm : m = 0 <;> by_cases hn : n = 0
      · subst hm; subst hn; simp
      · subst hm; have hn0 : n.1 ≠ 0 := Fin.val_ne_of_ne hn; simp [hn0]
      · have hm0 : m.1 ≠ 0 := Fin.val_ne_of_ne hm; simp [hm0]
      · have hm0 : m.1 ≠ 0 := Fin.val_ne_of_ne hm; simp [hm0]
    · dsimp only
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.transpose_apply, Matrix.transpose_apply]
      simp only [Fin.ext_iff, Fin.val_zero, localizingMatrixBoxOneD_apply, xStar, μStar, SStar]
      by_cases hm : m = 0 <;> by_cases hn : n = 0
      · subst hm; subst hn; simp
      · subst hm; have hn0 : n.1 ≠ 0 := Fin.val_ne_of_ne hn; simp [hn0]
      · have hm0 : m.1 ≠ 0 := Fin.val_ne_of_ne hm; simp [hm0]
      · have hm0 : m.1 ≠ 0 := Fin.val_ne_of_ne hm; simp [hm0]
    · simp [xStar, μStar, tStar]
    · simp [xStar, μStar]
  have hobj_eval : ∀ μ : Fin 1 → Fin 3 → Fin 5 → ℝ,
      momentReformObj 2 1 p μ =
        μ 0 0 2 * μ 0 1 0 * μ 0 2 0 + μ 0 0 0 * μ 0 1 2 * μ 0 2 0 +
          μ 0 0 0 * μ 0 1 0 * μ 0 2 2 := fun μ ↦ by
    have hX2 : ∀ i : Fin 3,
        momentReformObj 2 1 ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ 2) μ =
          prodMomentSum 2 μ (Finsupp.single i 2) := fun i ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, momentReformObj_monomial_one]
    dsimp only [p]
    rw [momentReformObj_add, momentReformObj_add, hX2 0, hX2 1, hX2 2]
    have hp0 : prodMomentSum 2 μ (Finsupp.single 0 2) = μ 0 0 2 * μ 0 1 0 * μ 0 2 0 := by
      rw [prodMomentSum_def, Fin.sum_univ_one, Fin.prod_univ_three]
      simp [momentVecExtend_of_lt]
    have hp1 : prodMomentSum 2 μ (Finsupp.single 1 2) = μ 0 0 0 * μ 0 1 2 * μ 0 2 0 := by
      rw [prodMomentSum_def, Fin.sum_univ_one, Fin.prod_univ_three]
      simp [momentVecExtend_of_lt]
    have hp2 : prodMomentSum 2 μ (Finsupp.single 2 2) = μ 0 0 0 * μ 0 1 0 * μ 0 2 2 := by
      rw [prodMomentSum_def, Fin.sum_univ_one, Fin.prod_univ_three]
      simp [momentVecExtend_of_lt]
    rw [hp0, hp1, hp2]
  have hxStar_obj : momentReformObj 2 1 p xStar.1.1 = 0 := by
    rw [hobj_eval]
    simp [xStar, μStar]
  have hpolyMin : polyMinValue 3 p = 0 := by
    refine le_antisymm ?_ ?_
    · have h0 : MvPolynomial.eval (0 : Fin 3 → ℝ) p = 0 := by simp [p]
      calc polyMinValue 3 p ≤ MvPolynomial.eval (0 : Fin 3 → ℝ) p :=
            polyMinValue_le_eval p (zero_mem_hypercube 3)
        _ = 0 := h0
    · refine le_polyMinValue_iff.mpr fun x _ ↦ ?_
      simp only [p, map_add, map_pow, MvPolynomial.eval_X]
      positivity
  have hmax : ∀ lam : BMConstraintIdx 3 2 1 → ℝ,
      eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
        (bmEqConstraints 3 2 1 (by omega)) 18 xStar lam ≤
        eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
          (bmEqConstraints 3 2 1 (by omega)) 18 xStar lamStar := fun lam ↦ by
    rw [eqAugLag_of_eq_zero _ _ _ hxStar_zero, eqAugLag_of_eq_zero _ _ _ hxStar_zero]
  have hsum_split : ∀ f : BMConstraintIdx 3 2 1 → ℝ,
      (∑ k : BMConstraintIdx 3 2 1, f k) =
        (∑ i : Fin 3,
          ((∑ m : Fin (2 + 1), ∑ n : Fin (2 + 1), f (Sum.inl (0, i, Sum.inl (m, n)))) +
           (∑ m : Fin 2, ∑ n : Fin 2, f (Sum.inl (0, i, Sum.inr (Sum.inl (m, n))))) +
           f (Sum.inl (0, i, Sum.inr (Sum.inr ()))))) +
        f (Sum.inr ()) := fun f ↦ by
    simp only [BMConstraintIdx, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, Fin.default_eq_zero, add_assoc]
  have hr_nonneg : ∀ A : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ,
      0 ≤ (A * Aᵀ) 1 1 := fun A ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, ← sq]
    positivity
  have hmin : ∀ x ∈ bmMomentBox 3 2 1,
      eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
        (bmEqConstraints 3 2 1 (by omega)) 18 xStar lamStar ≤
        eqAugLag (fun x ↦ momentReformObj 2 1 p x.1.1)
          (bmEqConstraints 3 2 1 (by omega)) 18 x lamStar := by
    intro x hx
    rw [eqAugLag_of_eq_zero _ _ _ hxStar_zero, hxStar_obj, eqAugLag_def, hobj_eval]
    let r0 := (x.1.2.1 0 0 * (x.1.2.1 0 0)ᵀ) 1 1
    let r1 := (x.1.2.1 0 1 * (x.1.2.1 0 1)ᵀ) 1 1
    let r2 := (x.1.2.1 0 2 * (x.1.2.1 0 2)ᵀ) 1 1
    have hc0 : bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, 0, Sum.inl (1, 1))) =
        x.1.1 0 0 2 - r0 := by
      simp [bmEqConstraints_def, momentMatrixOneD_apply, r0]
    have hc1 : bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, 1, Sum.inl (1, 1))) =
        x.1.1 0 1 2 - r1 := by
      simp [bmEqConstraints_def, momentMatrixOneD_apply, r1]
    have hc2 : bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, 2, Sum.inl (1, 1))) =
        x.1.1 0 2 2 - r2 := by
      simp [bmEqConstraints_def, momentMatrixOneD_apply, r2]
    have hkm : bmEqConstraints 3 2 1 (by omega) x (Sum.inr ()) = x.1.1 0 0 0 - 1 := by
      simp [bmEqConstraints_def]
    have hkt1 : bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, 1, Sum.inr (Sum.inr ()))) =
        x.1.1 0 1 0 - 1 := by
      simp [bmEqConstraints_def]
    have hkt2 : bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, 2, Sum.inr (Sum.inr ()))) =
        x.1.1 0 2 0 - 1 := by
      simp [bmEqConstraints_def]
    have hlin_eq :
        (∑ k : BMConstraintIdx 3 2 1, lamStar k * bmEqConstraints 3 2 1 (by omega) x k) =
          -(x.1.1 0 0 2 - r0) - (x.1.1 0 1 2 - r1) - (x.1.1 0 2 2 - r2) := by
      rw [hsum_split]
      have hinner : ∀ i : Fin 3,
          (∑ m : Fin (2 + 1), ∑ n : Fin (2 + 1),
            lamStar (Sum.inl (0, i, Sum.inl (m, n))) *
              bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (m, n)))) =
            -bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (1, 1))) := fun i ↦ by
        rw [Finset.sum_eq_single (1 : Fin (2 + 1))]
        · rw [Finset.sum_eq_single (1 : Fin (2 + 1))]
          · simp [lamStar]
          · intro n _ hn; simp [lamStar, hn]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro m _ hm
          refine Finset.sum_eq_zero fun n _ ↦ ?_
          simp [lamStar, hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [lamStar, zero_mul, Finset.sum_const_zero, add_zero, hinner]
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, hc0, hc1, hc2]
      ring
    have hquad_ge :
        (x.1.1 0 0 2 - r0) ^ 2 + (x.1.1 0 1 2 - r1) ^ 2 + (x.1.1 0 2 2 - r2) ^ 2 +
        (x.1.1 0 0 0 - 1) ^ 2 + (x.1.1 0 1 0 - 1) ^ 2 + (x.1.1 0 2 0 - 1) ^ 2 ≤
          ∑ k : BMConstraintIdx 3 2 1, (bmEqConstraints 3 2 1 (by omega) x k) ^ 2 := by
      rw [hsum_split]
      have hdiag : ∀ i : Fin 3,
          (bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (1, 1)))) ^ 2 ≤
            ∑ m : Fin (2 + 1), ∑ n : Fin (2 + 1),
              (bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (m, n)))) ^ 2 :=
        fun i ↦
          (Finset.single_le_sum
            (f := fun n ↦
              (bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (1, n)))) ^ 2)
            (fun n _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin (2 + 1)))).trans
            (Finset.single_le_sum
              (f := fun m ↦ ∑ n : Fin (2 + 1),
                (bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inl (m, n)))) ^ 2)
              (fun m _ ↦ Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
              (Finset.mem_univ (1 : Fin (2 + 1))))
      have hloc : ∀ i : Fin 3,
          0 ≤ ∑ m : Fin 2, ∑ n : Fin 2,
            (bmEqConstraints 3 2 1 (by omega) x (Sum.inl (0, i, Sum.inr (Sum.inl (m, n))))) ^ 2 :=
        fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hslk0 : 0 ≤ (bmEqConstraints 3 2 1 (by omega) x
          (Sum.inl (0, 0, Sum.inr (Sum.inr ())))) ^ 2 := sq_nonneg _
      have hd0 := hdiag 0
      have hd1 := hdiag 1
      have hd2 := hdiag 2
      rw [hc0] at hd0
      rw [hc1] at hd1
      rw [hc2] at hd2
      have hl0 := hloc 0
      have hl1 := hloc 1
      have hl2 := hloc 2
      rw [Fin.sum_univ_three]
      rw [hkm, hkt1, hkt2]
      linarith
    have hineq := dimThree_augLag_ineq (u0 := x.1.1 0 0 0)
      (hx 0 0 2) (hx 0 1 2) (hx 0 2 2)
      (hx 0 1 0) (hx 0 2 0)
      (hr_nonneg (x.1.2.1 0 0)) (hr_nonneg (x.1.2.1 0 1)) (hr_nonneg (x.1.2.1 0 2))
    linarith
  obtain ⟨hbm, hfeas, hmin_glob⟩ :=
    isGlobalMin_momentReformObj_of_saddlePoint_bmAugLag_bmMomentBox (by omega) p 18 hmax hmin
  exact ⟨xStar, lamStar, hxStar_mem, hmax, hmin, hbm, hfeas, hmin_glob,
    hxStar_obj.trans hpolyMin.symm⟩

/-- Coordinate-normalized optimal-location extraction `x^*_i = μ_{i,1} / μ_{i,0}` for general
scaled 1D Dirac moment vectors. -/
noncomputable def extractCoord {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) : Fin D → ℝ :=
  fun i ↦ μ i ⟨1, by omega⟩ / μ i 0

theorem extractCoord_def {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) :
    extractCoord hM μ = fun i ↦ μ i ⟨1, by omega⟩ / μ i 0 := by
  rfl

@[simp, grind =]
theorem extractCoord_apply {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) (i : Fin D) :
    extractCoord hM μ i = μ i ⟨1, by omega⟩ / μ i 0 := by
  rfl

/-- Exact recovery of `xStar` by `extractCoord` for any component whose 1D marginals are nonzero
multiples `c_i • δ_{xStar_i}` (`μ i k = c_i * (xStar i) ^ k` with `c_i ≠ 0`). -/
theorem extractCoord_eq_of_scaled_dirac {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) (c xStar : Fin D → ℝ)
    (hc : ∀ i, c i ≠ 0)
    (hμ : ∀ i (k : Fin (M + 1)), μ i k = c i * (xStar i) ^ k.val) :
    extractCoord hM μ = xStar := by
  ext i
  rw [extractCoord_apply, hμ i ⟨1, by omega⟩, hμ i 0, Fin.val_zero, pow_one, pow_zero, mul_one]
  exact mul_div_cancel_left₀ (xStar i) (hc i)

/-- Product-mass-normalized location extraction `x^*_i = μ_{i,1} / ∏_j μ_{j,0}`. -/
noncomputable def extractPoint {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) : Fin D → ℝ :=
  fun i ↦ μ i ⟨1, by omega⟩ / ∏ j : Fin D, μ j 0

theorem extractPoint_def {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) :
    extractPoint hM μ = fun i ↦ μ i ⟨1, by omega⟩ / ∏ j : Fin D, μ j 0 := by
  rfl

@[simp, grind =]
theorem extractPoint_apply {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin D → Fin (M + 1) → ℝ) (i : Fin D) :
    extractPoint hM μ i = μ i ⟨1, by omega⟩ / ∏ j : Fin D, μ j 0 := by
  rfl

/-- Under unit-tail normalization (`μ j 0 = 1` for `j ≠ 0`) and positive mass `w = μ 0 0 ≠ 0`,
`extractPoint` recovers `xStar 0` on the first coordinate, and recovers all coordinates whenever
`w = 1`. -/
theorem extractPoint_zero_eq_of_unit_tail_dirac {D M : ℕ} (hM : 1 ≤ M)
    (μ : Fin (D + 1) → Fin (M + 1) → ℝ) (xStar : Fin (D + 1) → ℝ) {w : ℝ} (hw : w ≠ 0)
    (h0 : ∀ k : Fin (M + 1), μ 0 k = w * (xStar 0) ^ k.val)
    (htail : ∀ (i : Fin (D + 1)), i ≠ 0 → ∀ k : Fin (M + 1), μ i k = (xStar i) ^ k.val) :
    extractPoint hM μ 0 = xStar 0 ∧
      (w = 1 → extractPoint hM μ = xStar) := by
  have hprod : ∏ j : Fin (D + 1), μ j 0 = w := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (D + 1)))]
    have hμ0 : μ 0 0 = w := by simpa using h0 0
    have herase : ∏ j ∈ Finset.univ.erase (0 : Fin (D + 1)), μ j 0 = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        simpa using htail j (Finset.ne_of_mem_erase hj) 0
    rw [hμ0, herase, mul_one]
  refine ⟨?_, fun hw1 ↦ ?_⟩
  · rw [extractPoint_apply, hprod, h0 ⟨1, by omega⟩, pow_one]
    exact mul_div_cancel_left₀ (xStar 0) hw
  · ext i
    rw [extractPoint_apply, hprod, hw1, div_one]
    by_cases hi : i = 0
    · subst hi; simpa [hw1] using h0 ⟨1, by omega⟩
    · simpa using htail i hi ⟨1, by omega⟩

/-- Counterexample showing why `extractCoord` (`μ_{i,1} / μ_{i,0}`) rather than `extractPoint`
(`μ_{i,1} / ∏_j μ_{j,0}`) is needed when `0 < w < 1` and `D ≥ 2`: for two components of weight
`1 / 2` under unit-tail normalization (`μ 0 = (1/2) δ_1`, `μ 1 = δ_1`), `extractPoint` yields `2`
instead of `1` on coordinate `1`. -/
theorem extractPoint_unnormalized_counterexample :
    let μ : Fin 2 → Fin 2 → ℝ := fun i k ↦
      if i = 0 then (1 / 2 : ℝ) * (1 : ℝ) ^ k.val else (1 : ℝ) ^ k.val
    extractCoord (by omega) μ = (fun _ ↦ 1) ∧
      extractPoint (by omega) μ 1 = 2 := by
  intro μ
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [μ]
  · simp [μ]

end AugmentedLagrangianAndExtraction

end Papers.arxiv_2308_16731
