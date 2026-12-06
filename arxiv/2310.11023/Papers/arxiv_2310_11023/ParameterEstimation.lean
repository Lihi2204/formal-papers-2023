module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Xin-Yu Wang, "Robust
   Trading in a Generalized Lattice Market", arXiv:2310.11023 (v1),
   https://arxiv.org/abs/2310.11023v1, DOI: https://doi.org/10.1016/j.jedc.2025.105083. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11023.LatticeMarket
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Parameter Estimation for the Generalized Lattice Market

This module formalizes under standard Lean axioms the parameter estimation framework for the
generalized multi-asset lattice market from Chung-Han Hsieh and Xin-Yu Wang, *Robust Trading in a
Generalized Lattice Market* (`arXiv:2310.11023v1`).

## Main declarations

- `Papers.arxiv_2310_11023.estUpFactor`, `Papers.arxiv_2310_11023.estDownFactor`,
  `Papers.arxiv_2310_11023.estUpFactor_pow_eq`, `Papers.arxiv_2310_11023.estUpFactor_unique`,
  `Papers.arxiv_2310_11023.estUpFactor_mem_Ioo`,
  `Papers.arxiv_2310_11023.estDownFactor_pow_eq`,
  `Papers.arxiv_2310_11023.estDownFactor_unique`,
  `Papers.arxiv_2310_11023.estDownFactor_mem_Ioo`: geometric-mean estimators for upward and
  downward per-period return movement factors and their uniqueness and interval bounds.
- `Papers.arxiv_2310_11023.sampleMean`, `Papers.arxiv_2310_11023.sampleCenteredSqSum`,
  `Papers.arxiv_2310_11023.sampleCovSum`, `Papers.arxiv_2310_11023.sampleCorr`,
  `Papers.arxiv_2310_11023.estCorrMatrix`, `Papers.arxiv_2310_11023.estCorrMatrix_diag`,
  `Papers.arxiv_2310_11023.estCorrMatrix_symm`,
  `Papers.arxiv_2310_11023.abs_estCorrMatrix_le_one`: sample cross-asset correlation matrix with
  zero diagonal, symmetry, and Cauchy--Schwarz entrywise bound in `[-1, 1]`.
- `Papers.arxiv_2310_11023.responseVar`, `Papers.arxiv_2310_11023.condExp_responseVar_eq`:
  normalized response variable $Y_i(k) = (X_i(k) - d_i) / (u_i - d_i)$ and its conditional
  expectation given the lag-$m$ return history.
- `Papers.arxiv_2310_11023.binarizeReturn`, `Papers.arxiv_2310_11023.histResponse`,
  `Papers.arxiv_2310_11023.rssObjective`: binarized historical return series, response
  transformation, and residual sum of squares (RSS) objective.
- `Papers.arxiv_2310_11023.rowCondProb`, `Papers.arxiv_2310_11023.polyhedronBound`,
  `Papers.arxiv_2310_11023.polyhedronBound_le_half_imp`,
  `Papers.arxiv_2310_11023.lemma_markov_polyhedron_equiv_of_diag_zero`,
  `Papers.arxiv_2310_11023.lemma_markov_polyhedron_equiv_general`: equivalence between
  binary-history probability admissibility and the polyhedral norm constraint (both under
  $\Gamma_{i,i} = 0$ and in full generality).
- `Papers.arxiv_2310_11023.markovPolyhedronJoint`,
  `Papers.arxiv_2310_11023.markovPolyhedronSlice`,
  `Papers.arxiv_2310_11023.convex_markovPolyhedronJoint`,
  `Papers.arxiv_2310_11023.convex_markovPolyhedronSlice`,
  `Papers.arxiv_2310_11023.isClosed_markovPolyhedronSlice`,
  `Papers.arxiv_2310_11023.isCompact_markovPolyhedronSlice`,
  `Papers.arxiv_2310_11023.markovPolyhedronSlice_eq_iInter_halfspaces`: convexity, compactness,
  and finite half-space intersection representation of the Markov coefficient polyhedron.
- `Papers.arxiv_2310_11023.convexOn_rssObjective`,
  `Papers.arxiv_2310_11023.continuous_rssObjective`,
  `Papers.arxiv_2310_11023.exists_minimizer_constrained_rss`,
  `Papers.arxiv_2310_11023.exists_minimizer_constrained_rss_of_gamma_bound`: convexity,
  continuity, and existence of global minimizers for the constrained least-squares problem.

## Source correspondence

- Section 4.1: `estUpFactor`, `estDownFactor`, `estUpFactor_pow_eq`, `estUpFactor_unique`,
  `estUpFactor_mem_Ioo`, `estDownFactor_pow_eq`, `estDownFactor_unique`, `estDownFactor_mem_Ioo`.
- Section 4.2: `sampleMean`, `sampleCenteredSqSum`, `sampleCovSum`, `sampleCorr`, `estCorrMatrix`,
  `estCorrMatrix_diag`, `estCorrMatrix_symm`, `abs_estCorrMatrix_le_one`.
- Section 4.3, Equation (5): `responseVar`, `condExp_responseVar_eq`, `binarizeReturn`,
  `histResponse`, `rssObjective`.
- Section 4.3, Lemma 4.1 and Equation (6): `rowCondProb`, `polyhedronBound`,
  `polyhedronBound_le_half_imp`, `lemma_markov_polyhedron_equiv_of_diag_zero`,
  `lemma_markov_polyhedron_equiv_general`, `markovPolyhedronJoint`, `markovPolyhedronSlice`,
  `convex_markovPolyhedronJoint`, `convex_markovPolyhedronSlice`,
  `isClosed_markovPolyhedronSlice`, `isCompact_markovPolyhedronSlice`,
  `markovPolyhedronSlice_eq_iInter_halfspaces`.
- Section 4.3, Equation (7): `convexOn_rssObjective`,
  `continuous_rssObjective`, `exists_minimizer_constrained_rss`,
  `exists_minimizer_constrained_rss_of_gamma_bound`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2310_11023

section MovementFactorEstimators

/-- Geometric-mean estimator $\widehat{u}_i = (\prod_{j=1}^{k^+} (1 + x_i^+(j)))^{1/k^+} - 1$ for
the upward movement factor of an asset from $k^+$ positive return observations. -/
@[expose]
noncomputable def estUpFactor {kPos : ℕ} (xPos : Fin kPos → ℝ) : ℝ :=
  (∏ j : Fin kPos, (1 + xPos j)) ^ ((1 : ℝ) / kPos) - 1

/-- Unfolding equality for `estUpFactor`. -/
theorem estUpFactor_def {kPos : ℕ} (xPos : Fin kPos → ℝ) :
    estUpFactor xPos = (∏ j : Fin kPos, (1 + xPos j)) ^ ((1 : ℝ) / kPos) - 1 :=
  rfl

/-- Geometric-mean estimator $\widehat{d}_i = (\prod_{j=1}^{k^-} (1 + x_i^-(j)))^{1/k^-} - 1$ for
the downward movement factor of an asset from $k^-$ negative return observations. -/
@[expose]
noncomputable def estDownFactor {kNeg : ℕ} (xNeg : Fin kNeg → ℝ) : ℝ :=
  (∏ j : Fin kNeg, (1 + xNeg j)) ^ ((1 : ℝ) / kNeg) - 1

/-- Unfolding equality for `estDownFactor`. -/
theorem estDownFactor_def {kNeg : ℕ} (xNeg : Fin kNeg → ℝ) :
    estDownFactor xNeg = (∏ j : Fin kNeg, (1 + xNeg j)) ^ ((1 : ℝ) / kNeg) - 1 :=
  rfl

private lemma prod_lt_prod_of_pos : ∀ {n : ℕ}, 1 ≤ n →
    ∀ (f g : Fin n → ℝ), (∀ j, 0 < f j) → (∀ j, f j < g j) →
      ∏ j : Fin n, f j < ∏ j : Fin n, g j
  | 0, hn, _, _, _, _ => by omega
  | 1, _, f, g, _, hfg => by
    simpa [Fin.prod_univ_one] using hfg 0
  | n + 2, _, f, g, hf, hfg => by
    conv_lhs => rw [Fin.prod_univ_succ]
    conv_rhs => rw [Fin.prod_univ_succ]
    have hrec := prod_lt_prod_of_pos (by omega : 1 ≤ n + 1)
      (fun j : Fin (n + 1) ↦ f j.succ) (fun j : Fin (n + 1) ↦ g j.succ)
      (fun j ↦ hf j.succ) (fun j ↦ hfg j.succ)
    have hprod_nonneg : 0 ≤ ∏ j : Fin (n + 1), f j.succ :=
      Finset.prod_nonneg fun j _ ↦ (hf j.succ).le
    exact mul_lt_mul'' (hfg 0) hrec (hf 0).le hprod_nonneg

/-- The upward geometric-mean estimator solves $(1 + \widehat{u}_i)^{k^+} =
\prod_{j=1}^{k^+} (1 + x_i^+(j))$ whenever $k^+ \ge 1$ and $x_i^+(j) > -1$. -/
theorem estUpFactor_pow_eq {kPos : ℕ} (hk : 1 ≤ kPos) (xPos : Fin kPos → ℝ)
    (hx : ∀ j, -1 < xPos j) :
    (1 + estUpFactor xPos) ^ kPos = ∏ j : Fin kPos, (1 + xPos j) := by
  have hk_ne : (kPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_nonneg : 0 ≤ ∏ j : Fin kPos, (1 + xPos j) :=
    Finset.prod_nonneg fun j _ ↦ by linarith [hx j]
  rw [estUpFactor_def, add_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg,
    one_div_mul_cancel hk_ne, Real.rpow_one]

/-- Uniqueness of the upward movement factor estimator in $(-1, \infty)$: for $u > -1$ and
$k^+ \ge 1$, $(1 + u)^{k^+} = \prod_{j=1}^{k^+} (1 + x_i^+(j))$ if and only if
$u = \widehat{u}_i$. -/
theorem estUpFactor_unique {kPos : ℕ} (hk : 1 ≤ kPos) (xPos : Fin kPos → ℝ)
    (hx : ∀ j, -1 < xPos j) (u : ℝ) (hu : -1 < u) :
    (1 + u) ^ kPos = ∏ j : Fin kPos, (1 + xPos j) ↔ u = estUpFactor xPos := by
  constructor
  · intro heq
    have hk_ne : (kPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hu_nonneg : 0 ≤ 1 + u := by linarith
    have hpow := congrArg (fun t : ℝ ↦ t ^ ((1 : ℝ) / kPos)) heq
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_nonneg, mul_one_div_cancel hk_ne,
      Real.rpow_one] at hpow
    rw [estUpFactor_def]
    linarith
  · rintro rfl
    exact estUpFactor_pow_eq hk xPos hx

/-- If $k^+ \ge 1$ and every positive return satisfies $x_i^+(j) \in (0, 1)$, then the upward
geometric-mean estimator satisfies $\widehat{u}_i \in (0, 1)$. -/
theorem estUpFactor_mem_Ioo {kPos : ℕ} (hk : 1 ≤ kPos) (xPos : Fin kPos → ℝ)
    (hx : ∀ j, xPos j ∈ Set.Ioo 0 1) :
    estUpFactor xPos ∈ Set.Ioo 0 1 := by
  have h_one_lt : 1 < ∏ j : Fin kPos, (1 + xPos j) := by
    have hlt := prod_lt_prod_of_pos hk (fun _ : Fin kPos ↦ (1 : ℝ))
      (fun j : Fin kPos ↦ 1 + xPos j) (fun _ ↦ zero_lt_one) (fun j ↦ by linarith [(hx j).1])
    simpa using hlt
  have h_lt_two_pow : ∏ j : Fin kPos, (1 + xPos j) < (2 : ℝ) ^ kPos := by
    have hlt := prod_lt_prod_of_pos hk (fun j : Fin kPos ↦ 1 + xPos j)
      (fun _ : Fin kPos ↦ (2 : ℝ)) (fun j ↦ by linarith [(hx j).1])
      (fun j ↦ by linarith [(hx j).2])
    simpa using hlt
  have hexp_pos : 0 < (1 : ℝ) / kPos :=
    one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hk_ne : (kPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_nonneg : 0 ≤ ∏ j : Fin kPos, (1 + xPos j) := by linarith
  have hlow : 1 < (∏ j : Fin kPos, (1 + xPos j)) ^ ((1 : ℝ) / kPos) :=
    Real.one_lt_rpow h_one_lt hexp_pos
  have hhigh : (∏ j : Fin kPos, (1 + xPos j)) ^ ((1 : ℝ) / kPos) < 2 := by
    calc (∏ j : Fin kPos, (1 + xPos j)) ^ ((1 : ℝ) / kPos)
        < ((2 : ℝ) ^ kPos) ^ ((1 : ℝ) / kPos) :=
          Real.rpow_lt_rpow hprod_nonneg h_lt_two_pow hexp_pos
      _ = ((2 : ℝ) ^ (kPos : ℝ)) ^ ((1 : ℝ) / kPos) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((kPos : ℝ) * ((1 : ℝ) / kPos)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = 2 := by rw [mul_one_div_cancel hk_ne, Real.rpow_one]
  rw [estUpFactor_def]
  exact ⟨by linarith, by linarith⟩

/-- The downward geometric-mean estimator solves $(1 + \widehat{d}_i)^{k^-} =
\prod_{j=1}^{k^-} (1 + x_i^-(j))$ whenever $k^- \ge 1$ and $x_i^-(j) > -1$. -/
theorem estDownFactor_pow_eq {kNeg : ℕ} (hk : 1 ≤ kNeg) (xNeg : Fin kNeg → ℝ)
    (hx : ∀ j, -1 < xNeg j) :
    (1 + estDownFactor xNeg) ^ kNeg = ∏ j : Fin kNeg, (1 + xNeg j) :=
  estUpFactor_pow_eq hk xNeg hx

/-- Uniqueness of the downward movement factor estimator in $(-1, \infty)$: for $d > -1$ and
$k^- \ge 1$, $(1 + d)^{k^-} = \prod_{j=1}^{k^-} (1 + x_i^-(j))$ if and only if
$d = \widehat{d}_i$. -/
theorem estDownFactor_unique {kNeg : ℕ} (hk : 1 ≤ kNeg) (xNeg : Fin kNeg → ℝ)
    (hx : ∀ j, -1 < xNeg j) (d : ℝ) (hd : -1 < d) :
    (1 + d) ^ kNeg = ∏ j : Fin kNeg, (1 + xNeg j) ↔ d = estDownFactor xNeg :=
  estUpFactor_unique hk xNeg hx d hd

/-- If $k^- \ge 1$ and every negative return satisfies $x_i^-(j) \in (-1, 0)$, then the downward
geometric-mean estimator satisfies $\widehat{d}_i \in (-1, 0)$. -/
theorem estDownFactor_mem_Ioo {kNeg : ℕ} (hk : 1 ≤ kNeg) (xNeg : Fin kNeg → ℝ)
    (hx : ∀ j, xNeg j ∈ Set.Ioo (-1) 0) :
    estDownFactor xNeg ∈ Set.Ioo (-1) 0 := by
  have hprod_pos : 0 < ∏ j : Fin kNeg, (1 + xNeg j) :=
    Finset.prod_pos fun j _ ↦ by linarith [(hx j).1]
  have hprod_lt_one : ∏ j : Fin kNeg, (1 + xNeg j) < 1 := by
    have hlt := prod_lt_prod_of_pos hk (fun j : Fin kNeg ↦ 1 + xNeg j)
      (fun _ : Fin kNeg ↦ (1 : ℝ)) (fun j ↦ by linarith [(hx j).1])
      (fun j ↦ by linarith [(hx j).2])
    simpa using hlt
  have hexp_pos : 0 < (1 : ℝ) / kNeg :=
    one_div_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlow : 0 < (∏ j : Fin kNeg, (1 + xNeg j)) ^ ((1 : ℝ) / kNeg) :=
    Real.rpow_pos_of_pos hprod_pos _
  have hhigh : (∏ j : Fin kNeg, (1 + xNeg j)) ^ ((1 : ℝ) / kNeg) < 1 :=
    Real.rpow_lt_one hprod_pos.le hprod_lt_one hexp_pos
  rw [estDownFactor_def]
  exact ⟨by linarith, by linarith⟩

end MovementFactorEstimators

section SampleCorrelationMatrix

/-- Sample mean $\bar{x} = \frac{1}{l} \sum_{r=0}^{l-1} x_r$ of a historical return series of
length $l$. -/
@[expose]
noncomputable def sampleMean {l : ℕ} (x : Fin l → ℝ) : ℝ :=
  (∑ r : Fin l, x r) / l

/-- Unfolding equality for `sampleMean`. -/
theorem sampleMean_def {l : ℕ} (x : Fin l → ℝ) :
    sampleMean x = (∑ r : Fin l, x r) / l :=
  rfl

/-- Centered sum of squares $\sum_{r=0}^{l-1} (x_r - \bar{x})^2$ of a return series. -/
@[expose]
noncomputable def sampleCenteredSqSum {l : ℕ} (x : Fin l → ℝ) : ℝ :=
  ∑ r : Fin l, (x r - sampleMean x) ^ 2

/-- Unfolding equality for `sampleCenteredSqSum`. -/
theorem sampleCenteredSqSum_def {l : ℕ} (x : Fin l → ℝ) :
    sampleCenteredSqSum x = ∑ r : Fin l, (x r - sampleMean x) ^ 2 :=
  rfl

/-- Sample centered cross-product sum $\sum_{r=0}^{l-1} (x_r - \bar{x})(y_r - \bar{y})$ of two
return series. -/
@[expose]
noncomputable def sampleCovSum {l : ℕ} (x y : Fin l → ℝ) : ℝ :=
  ∑ r : Fin l, (x r - sampleMean x) * (y r - sampleMean y)

/-- Unfolding equality for `sampleCovSum`. -/
theorem sampleCovSum_def {l : ℕ} (x y : Fin l → ℝ) :
    sampleCovSum x y = ∑ r : Fin l, (x r - sampleMean x) * (y r - sampleMean y) :=
  rfl

/-- Sample Pearson correlation coefficient
$\mathrm{corr}(x, y) = \frac{\sum_r (x_r - \bar{x})(y_r - \bar{y})}
{\sqrt{(\sum_r (x_r - \bar{x})^2)(\sum_r (y_r - \bar{y})^2)}}$ (defaulting to $0$ when either
series has zero sample variance). -/
@[expose]
noncomputable def sampleCorr {l : ℕ} (x y : Fin l → ℝ) : ℝ :=
  sampleCovSum x y / Real.sqrt (sampleCenteredSqSum x * sampleCenteredSqSum y)

/-- Unfolding equality for `sampleCorr`. -/
theorem sampleCorr_def {l : ℕ} (x y : Fin l → ℝ) :
    sampleCorr x y =
      sampleCovSum x y / Real.sqrt (sampleCenteredSqSum x * sampleCenteredSqSum y) :=
  rfl

/-- Symmetry of the sample Pearson correlation coefficient: $\mathrm{corr}(x, y) =
\mathrm{corr}(y, x)$. -/
theorem sampleCorr_comm {l : ℕ} (x y : Fin l → ℝ) :
    sampleCorr x y = sampleCorr y x := by
  have hcov : sampleCovSum x y = sampleCovSum y x := by
    simp only [sampleCovSum_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [sampleCorr_def, sampleCorr_def, hcov, mul_comm]

/-- Cauchy--Schwarz bound $|\mathrm{corr}(x, y)| \le 1$ for any two return series of length $l$. -/
theorem abs_sampleCorr_le_one {l : ℕ} (x y : Fin l → ℝ) :
    |sampleCorr x y| ≤ 1 := by
  have hx_nonneg : 0 ≤ sampleCenteredSqSum x :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hy_nonneg : 0 ≤ sampleCenteredSqSum y :=
    Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hprod_nonneg : 0 ≤ sampleCenteredSqSum x * sampleCenteredSqSum y :=
    mul_nonneg hx_nonneg hy_nonneg
  by_cases hzero : sampleCenteredSqSum x * sampleCenteredSqSum y = 0
  · rw [sampleCorr_def, hzero, Real.sqrt_zero, div_zero, abs_zero]
    exact zero_le_one
  · have hpos : 0 < sampleCenteredSqSum x * sampleCenteredSqSum y :=
      lt_of_le_of_ne hprod_nonneg (Ne.symm hzero)
    have hsqrt_pos : 0 < Real.sqrt (sampleCenteredSqSum x * sampleCenteredSqSum y) :=
      Real.sqrt_pos.mpr hpos
    have hcs : (sampleCovSum x y) ^ 2 ≤ sampleCenteredSqSum x * sampleCenteredSqSum y := by
      simpa only [sampleCovSum_def, sampleCenteredSqSum_def] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun r : Fin l ↦ x r - sampleMean x) (fun r : Fin l ↦ y r - sampleMean y)
    have habs_le : |sampleCovSum x y| ≤
        Real.sqrt (sampleCenteredSqSum x * sampleCenteredSqSum y) :=
      Real.abs_le_sqrt hcs
    rw [sampleCorr_def, abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_one hsqrt_pos).mpr habs_le

/-- Estimated cross-asset correlation matrix $\widehat{\Gamma}$ with zero diagonal entries
$\widehat{\Gamma}_{i,i} = 0$ and off-diagonal sample correlations
$\widehat{\Gamma}_{i,j} = \mathrm{corr}(x_i^*, x_j^*)$ for $i \ne j$. -/
@[expose]
noncomputable def estCorrMatrix {n l : ℕ} (xHist : Fin n → Fin l → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else sampleCorr (xHist i) (xHist j)

/-- Unfolding equality for `estCorrMatrix`. -/
theorem estCorrMatrix_def {n l : ℕ} (xHist : Fin n → Fin l → ℝ) :
    estCorrMatrix xHist =
      Matrix.of fun i j ↦ if i = j then 0 else sampleCorr (xHist i) (xHist j) :=
  rfl

/-- Diagonal entries of the estimated correlation matrix vanish: $\widehat{\Gamma}_{i,i} = 0$. -/
@[simp]
theorem estCorrMatrix_diag {n l : ℕ} (xHist : Fin n → Fin l → ℝ) (i : Fin n) :
    estCorrMatrix xHist i i = 0 := by
  simp [estCorrMatrix_def]

/-- The estimated correlation matrix $\widehat{\Gamma}$ is symmetric. -/
theorem estCorrMatrix_symm {n l : ℕ} (xHist : Fin n → Fin l → ℝ) :
    (estCorrMatrix xHist).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, estCorrMatrix_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    exact sampleCorr_comm (xHist j) (xHist i)

/-- Every entry of the estimated correlation matrix satisfies $|\widehat{\Gamma}_{i,j}| \le 1$. -/
theorem abs_estCorrMatrix_le_one {n l : ℕ} (xHist : Fin n → Fin l → ℝ) (i j : Fin n) :
    |estCorrMatrix xHist i j| ≤ 1 := by
  simp only [estCorrMatrix_def, Matrix.of_apply]
  split_ifs with hij
  · simp
  · exact abs_sampleCorr_le_one (xHist i) (xHist j)

end SampleCorrelationMatrix

section ResponseAndMarkovPolyhedron

/-- Normalized response variable $Y_i(k) = (X_i(k) - d_i) / (u_i - d_i)$ for asset $i$ at
stage $k$. -/
@[expose]
noncomputable def responseVar {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  (X i k ω - cfg.d i) / (cfg.u i - cfg.d i)

/-- Unfolding equality for `responseVar`. -/
theorem responseVar_def {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    responseVar cfg X i k ω = (X i k ω - cfg.d i) / (cfg.u i - cfg.d i) :=
  rfl

@[simp, grind =]
theorem responseVar_apply {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    responseVar cfg X i k ω = (X i k ω - cfg.d i) / (cfg.u i - cfg.d i) :=
  rfl

/-- Conditional expectation identity $\mathbb{E}[Y_i(k) \mid X(k-1:k-m)] =
\Phi_{i,0} + \sum_{j=1}^m \Phi_{i,j} X_i(k-j) + \sum_{\ell=1}^n \Gamma_{i,\ell} X_\ell(k-1)$
almost surely for a generalized lattice process. -/
theorem condExp_responseVar_eq {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → ℕ → Ω → ℝ)
    (hbounds : InMovementBounds cfg) (hproc : IsGeneralizedLatticeProcess cfg μ X)
    (i : Fin n) (k : ℕ) :
    μ[responseVar cfg X i k | historySigma cfg X k] =ᵐ[μ]
      fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i := by
  have hcond := hproc.condExp_historySigma i k
  obtain ⟨_, hbin, -⟩ := (isGeneralizedLatticeProcess_iff cfg μ X).mp hproc
  let A : Set Ω := {ω | X i k ω = cfg.u i}
  have hud : cfg.u i - cfg.d i ≠ 0 := (hbounds.u_sub_d_pos i).ne'
  have h_ae : responseVar cfg X i k =ᵐ[μ] A.indicator (1 : Ω → ℝ) := by
    filter_upwards [hbin i k] with ω hω
    rw [responseVar_apply]
    rcases hω with hu | hd
    · have hmem : ω ∈ A := hu
      rw [hu, div_self hud, Set.indicator_of_mem hmem, Pi.one_apply]
    · have hnmem : ω ∉ A := by
        simp only [A, Set.mem_ofPred_eq, hd]
        exact (hbounds.u_ne_d i).symm
      rw [hd, sub_self, zero_div, Set.indicator_of_notMem hnmem]
  exact (condExp_congr_ae h_ae).trans hcond

/-- Binarization map
$x_i(j) = u_i \mathbb{1}_{\{x_i^*(j) \ge 0\}} + d_i \mathbb{1}_{\{x_i^*(j) < 0\}}$
converting a realized return $x$ into $\{u, d\}$. -/
@[expose]
noncomputable def binarizeReturn (u d x : ℝ) : ℝ :=
  if 0 ≤ x then u else d

/-- Unfolding equality for `binarizeReturn`. -/
theorem binarizeReturn_def (u d x : ℝ) :
    binarizeReturn u d x = if 0 ≤ x then u else d :=
  rfl

@[simp, grind =]
theorem binarizeReturn_apply (u d x : ℝ) :
    binarizeReturn u d x = if 0 ≤ x then u else d :=
  rfl

/-- Every binarized return belongs to $\{u, d\}$. -/
theorem binarizeReturn_eq_u_or_d (u d x : ℝ) :
    binarizeReturn u d x = u ∨ binarizeReturn u d x = d := by
  rw [binarizeReturn_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Historical normalized response value $y_i(k) = (x_i(k) - d_i) / (u_i - d_i)$. -/
@[expose]
noncomputable def histResponse (u d x : ℝ) : ℝ :=
  (x - d) / (u - d)

/-- Unfolding equality for `histResponse`. -/
theorem histResponse_def (u d x : ℝ) :
    histResponse u d x = (x - d) / (u - d) :=
  rfl

@[simp, grind =]
theorem histResponse_apply (u d x : ℝ) :
    histResponse u d x = (x - d) / (u - d) :=
  rfl

/-- Applying `histResponse u d` to `binarizeReturn u d x` yields a value in $[0, 1]$ whenever
$d < u$. -/
theorem histResponse_binarizeReturn_mem_Icc {u d : ℝ} (hud : d < u) (x : ℝ) :
    histResponse u d (binarizeReturn u d x) ∈ Set.Icc 0 1 := by
  have hne : u - d ≠ 0 := (sub_pos.mpr hud).ne'
  rw [histResponse_apply, binarizeReturn_apply]
  split_ifs
  · rw [div_self hne]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [sub_self, zero_div]
    exact ⟨le_rfl, zero_le_one⟩

/-- Residual sum of squares objective $\mathrm{RSS}(\Phi_{i,0}, \Phi_{i,1}, \dots, \Phi_{i,m})$
over $l$ chronologically ordered historical observations (`0` oldest to `l - 1` most recent):
for each target index $r \in \{0, \dots, l - m - 1\}$ (corresponding to stage $r + m$), the
$j$-th lag ($0 \le j < m$, representing $1$-based lag $j + 1$) evaluates at index
$r + m - (j + 1)$ and the cross-asset lag-$1$ term evaluates at index $r + m - 1$. -/
@[expose]
noncomputable def rssObjective {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) (φ : Fin (m + 1) → ℝ) : ℝ :=
  ∑ r : Fin (l - m),
    (yResp ⟨r.val + m, by omega⟩ - φ 0 -
      (∑ j : Fin m, φ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) -
      (∑ ℓ : Fin n, γ ℓ * xBin ℓ ⟨r.val + m - 1, by omega⟩)) ^ 2

/-- Unfolding equality for `rssObjective`. -/
theorem rssObjective_def {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) (φ : Fin (m + 1) → ℝ) :
    rssObjective xBin yResp γ i φ =
      ∑ r : Fin (l - m),
        (yResp ⟨r.val + m, by omega⟩ - φ 0 -
          (∑ j : Fin m, φ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) -
          (∑ ℓ : Fin n, γ ℓ * xBin ℓ ⟨r.val + m - 1, by omega⟩)) ^ 2 :=
  rfl

@[simp, grind =]
theorem rssObjective_apply {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) (φ : Fin (m + 1) → ℝ) :
    rssObjective xBin yResp γ i φ =
      ∑ r : Fin (l - m),
        (yResp ⟨r.val + m, by omega⟩ - φ 0 -
          (∑ j : Fin m, φ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) -
          (∑ ℓ : Fin n, γ ℓ * xBin ℓ ⟨r.val + m - 1, by omega⟩)) ^ 2 :=
  rfl

/-- Row-wise conditional upward return probability expression
$\varphi_0 + \sum_{j=0}^{m-1} \varphi_{j+1} h_{i,j} + \sum_{\ell=0}^{n-1} \gamma_\ell h_{\ell,0}$
evaluated on a lag-$m$ history $h : \mathrm{Fin}\, n \to \mathrm{Fin}\, m \to \mathbb{R}$. -/
@[expose]
noncomputable def rowCondProb {n m : ℕ} [NeZero m] (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ)
    (h : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  φ 0 + ∑ j : Fin m, φ j.succ * h i j + ∑ ℓ : Fin n, γ ℓ * h ℓ 0

/-- Unfolding equality for `rowCondProb`. -/
theorem rowCondProb_def {n m : ℕ} [NeZero m] (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ)
    (h : Fin n → Fin m → ℝ) (i : Fin n) :
    rowCondProb φ γ h i =
      φ 0 + ∑ j : Fin m, φ j.succ * h i j + ∑ ℓ : Fin n, γ ℓ * h ℓ 0 :=
  rfl

@[simp, grind =]
theorem rowCondProb_apply {n m : ℕ} [NeZero m] (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ)
    (h : Fin n → Fin m → ℝ) (i : Fin n) :
    rowCondProb φ γ h i =
      φ 0 + ∑ j : Fin m, φ j.succ * h i j + ∑ ℓ : Fin n, γ ℓ * h ℓ 0 :=
  rfl

/-- Compatibility between `condUpProb` on a `LatticeConfig` and `rowCondProb` on its $i$-th
rows. -/
theorem condUpProb_eq_rowCondProb {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    (h : Fin n → Fin m → ℝ) (i : Fin n) :
    condUpProb cfg h i = rowCondProb (cfg.Φ i) (cfg.Γ i) h i :=
  condUpProb_def cfg h i

/-- Polyhedral norm bound functional
$|\varphi_0 - \frac{1}{2} + \frac{u_i + d_i}{2} \sum_{j=0}^{m-1} \varphi_{j+1} +
\sum_{\ell=0}^{n-1} \frac{u_\ell + d_\ell}{2} \gamma_\ell| +
\frac{u_i - d_i}{2} \sum_{j=0}^{m-1} |\varphi_{j+1}| +
\sum_{\ell=0}^{n-1} \frac{u_\ell - d_\ell}{2} |\gamma_\ell|$. -/
@[expose]
noncomputable def polyhedronBound {n m : ℕ} (u d : Fin n → ℝ) (φ : Fin (m + 1) → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) : ℝ :=
  |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
      ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ| +
    ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
    ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|

/-- Unfolding equality for `polyhedronBound`. -/
theorem polyhedronBound_def {n m : ℕ} (u d : Fin n → ℝ) (φ : Fin (m + 1) → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) :
    polyhedronBound u d φ γ i =
      |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
          ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ| +
        ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| :=
  rfl

@[simp, grind =]
theorem polyhedronBound_apply {n m : ℕ} (u d : Fin n → ℝ) (φ : Fin (m + 1) → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) :
    polyhedronBound u d φ γ i =
      |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
          ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ| +
        ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| :=
  rfl

private noncomputable def rowCenter {n m : ℕ} (u d : Fin n → ℝ) (φ : Fin (m + 1) → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) : ℝ :=
  φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
    ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ

private noncomputable def rowRadiusGen {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((u i - d i) / 2) * |φ (0 : Fin m).succ + γ i| +
    ((u i - d i) / 2) * ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| +
    ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ|

private lemma rowCenter_abs_add_rowRadiusGen_le_polyhedronBound {n m : ℕ} [NeZero m]
    (u d : Fin n → ℝ) (hd_lt_u : ∀ r, d r < u r) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ)
    (i : Fin n) :
    |rowCenter u d φ γ i| + rowRadiusGen u d φ γ i ≤ polyhedronBound u d φ γ i := by
  have hi : 0 ≤ (u i - d i) / 2 := by linarith [hd_lt_u i]
  have hsum_j : ∑ j : Fin m, |φ j.succ| =
      |φ (0 : Fin m).succ| + ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))).symm
  have hsum_l : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| =
      ((u i - d i) / 2) * |γ i| + ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have htri : |φ (0 : Fin m).succ + γ i| ≤ |φ (0 : Fin m).succ| + |γ i| :=
    abs_add_le _ _
  have hmul : ((u i - d i) / 2) * |φ (0 : Fin m).succ + γ i| ≤
      ((u i - d i) / 2) * (|φ (0 : Fin m).succ| + |γ i|) :=
    mul_le_mul_of_nonneg_left htri hi
  rw [polyhedronBound_apply]
  change |rowCenter u d φ γ i| + rowRadiusGen u d φ γ i ≤
    |rowCenter u d φ γ i| + ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
      ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|
  rw [hsum_j, hsum_l]
  unfold rowRadiusGen
  linarith

private lemma rowCenter_abs_add_rowRadiusGen_eq_of_diag_zero {n m : ℕ} [NeZero m]
    (u d : Fin n → ℝ) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) (hγ : γ i = 0) :
    |rowCenter u d φ γ i| + rowRadiusGen u d φ γ i = polyhedronBound u d φ γ i := by
  have hsum_j : ∑ j : Fin m, |φ j.succ| =
      |φ (0 : Fin m).succ| + ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))).symm
  have hsum_l : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| =
      ((u i - d i) / 2) * |γ i| + ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ| :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [polyhedronBound_apply]
  change |rowCenter u d φ γ i| + rowRadiusGen u d φ γ i =
    |rowCenter u d φ γ i| + ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
      ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|
  rw [hsum_j, hsum_l]
  unfold rowRadiusGen
  rw [hγ, add_zero, abs_zero, mul_zero, zero_add]
  ring

private lemma rowCondProb_sub_half_decomp {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (h : Fin n → Fin m → ℝ) (i : Fin n) :
    rowCondProb φ γ h i - 1 / 2 =
      rowCenter u d φ γ i +
        ((φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2) +
          (∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)) +
          (∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2))) := by
  have hj_split : ∀ j : Fin m, φ j.succ * h i j =
      ((u i + d i) / 2) * φ j.succ + φ j.succ * (h i j - (u i + d i) / 2) := by
    intro j; ring
  have hl_split : ∀ ℓ : Fin n, γ ℓ * h ℓ 0 =
      ((u ℓ + d ℓ) / 2) * γ ℓ + γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2) := by
    intro ℓ; ring
  have hsum_j : ∑ j : Fin m, φ j.succ * h i j =
      ((u i + d i) / 2) * (∑ j : Fin m, φ j.succ) +
        (φ (0 : Fin m).succ * (h i 0 - (u i + d i) / 2) +
          ∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)) := by
    calc ∑ j : Fin m, φ j.succ * h i j
        = ∑ j : Fin m, (((u i + d i) / 2) * φ j.succ + φ j.succ * (h i j - (u i + d i) / 2)) :=
          Finset.sum_congr rfl fun j _ ↦ hj_split j
      _ = ((u i + d i) / 2) * (∑ j : Fin m, φ j.succ) +
            ∑ j : Fin m, φ j.succ * (h i j - (u i + d i) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
          congr 1
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin m))).symm
  have hsum_l : ∑ ℓ : Fin n, γ ℓ * h ℓ 0 =
      (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) +
        (γ i * (h i 0 - (u i + d i) / 2) +
          ∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)) := by
    calc ∑ ℓ : Fin n, γ ℓ * h ℓ 0
        = ∑ ℓ : Fin n, (((u ℓ + d ℓ) / 2) * γ ℓ + γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)) :=
          Finset.sum_congr rfl fun ℓ _ ↦ hl_split ℓ
      _ = (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) +
            ∑ ℓ : Fin n, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2) :=
          Finset.sum_add_distrib
      _ = _ := by
          congr 1
          exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [rowCondProb_apply, hsum_j, hsum_l]
  unfold rowCenter
  ring

private noncomputable def extremeHistoryPos {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) (r : Fin n) (s : Fin m) : ℝ :=
  if r = i then
    if s = (0 : Fin m) then
      if 0 ≤ φ (0 : Fin m).succ + γ i then u i else d i
    else
      if 0 ≤ φ s.succ then u i else d i
  else
    if s = (0 : Fin m) then
      if 0 ≤ γ r then u r else d r
    else
      u r

private noncomputable def extremeHistoryNeg {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) (r : Fin n) (s : Fin m) : ℝ :=
  if r = i then
    if s = (0 : Fin m) then
      if 0 ≤ φ (0 : Fin m).succ + γ i then d i else u i
    else
      if 0 ≤ φ s.succ then d i else u i
  else
    if s = (0 : Fin m) then
      if 0 ≤ γ r then d r else u r
    else
      u r

private lemma extremeHistoryPos_binary {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) (r : Fin n) (s : Fin m) :
    extremeHistoryPos u d φ γ i r s = u r ∨ extremeHistoryPos u d φ γ i r s = d r := by
  by_cases hri : r = i
  · subst hri
    by_cases hs0 : s = (0 : Fin m) <;> simp only [extremeHistoryPos, ↓reduceIte, hs0]
    · split_ifs <;> simp
    · split_ifs <;> simp
  · by_cases hs0 : s = (0 : Fin m) <;> simp only [extremeHistoryPos, hri, ↓reduceIte, hs0]
    · split_ifs <;> simp
    · simp

private lemma extremeHistoryNeg_binary {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) (r : Fin n) (s : Fin m) :
    extremeHistoryNeg u d φ γ i r s = u r ∨ extremeHistoryNeg u d φ γ i r s = d r := by
  by_cases hri : r = i
  · subst hri
    by_cases hs0 : s = (0 : Fin m) <;> simp only [extremeHistoryNeg, ↓reduceIte, hs0]
    · split_ifs <;> simp
    · split_ifs <;> simp
  · by_cases hs0 : s = (0 : Fin m) <;> simp only [extremeHistoryNeg, hri, ↓reduceIte, hs0]
    · split_ifs <;> simp
    · simp

private lemma mul_pos_sign_choice (a u d : ℝ) :
    a * ((if 0 ≤ a then u else d) - (u + d) / 2) = ((u - d) / 2) * |a| := by
  split_ifs with ha
  · rw [abs_of_nonneg ha]; ring
  · rw [abs_of_neg (not_le.mp ha)]; ring

private lemma mul_neg_sign_choice (a u d : ℝ) :
    a * ((if 0 ≤ a then d else u) - (u + d) / 2) = -(((u - d) / 2) * |a|) := by
  split_ifs with ha
  · rw [abs_of_nonneg ha]; ring
  · rw [abs_of_neg (not_le.mp ha)]; ring

private lemma rowCondProb_extremeHistoryPos {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) :
    rowCondProb φ γ (extremeHistoryPos u d φ γ i) i - 1 / 2 =
      rowCenter u d φ γ i + rowRadiusGen u d φ γ i := by
  rw [rowCondProb_sub_half_decomp u d]
  have h0 : extremeHistoryPos u d φ γ i i 0 =
      if 0 ≤ φ (0 : Fin m).succ + γ i then u i else d i := by
    simp [extremeHistoryPos]
  have hj : ∀ j ∈ Finset.univ.erase (0 : Fin m),
      φ j.succ * (extremeHistoryPos u d φ γ i i j - (u i + d i) / 2) =
        ((u i - d i) / 2) * |φ j.succ| := by
    intro j hj
    have hj0 : j ≠ (0 : Fin m) := (Finset.mem_erase.mp hj).1
    have hval : extremeHistoryPos u d φ γ i i j = if 0 ≤ φ j.succ then u i else d i := by
      simp [extremeHistoryPos, hj0]
    rw [hval, mul_pos_sign_choice]
  have hl : ∀ ℓ ∈ Finset.univ.erase i,
      γ ℓ * (extremeHistoryPos u d φ γ i ℓ 0 - (u ℓ + d ℓ) / 2) =
        ((u ℓ - d ℓ) / 2) * |γ ℓ| := by
    intro ℓ hℓ
    have hℓi : ℓ ≠ i := (Finset.mem_erase.mp hℓ).1
    have hval : extremeHistoryPos u d φ γ i ℓ 0 = if 0 ≤ γ ℓ then u ℓ else d ℓ := by
      simp [extremeHistoryPos, hℓi]
    rw [hval, mul_pos_sign_choice]
  rw [h0, mul_pos_sign_choice, Finset.sum_congr rfl hj, Finset.sum_congr rfl hl,
    ← Finset.mul_sum]
  rfl

private lemma rowCondProb_extremeHistoryNeg {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) :
    rowCondProb φ γ (extremeHistoryNeg u d φ γ i) i - 1 / 2 =
      rowCenter u d φ γ i - rowRadiusGen u d φ γ i := by
  rw [rowCondProb_sub_half_decomp u d]
  have h0 : extremeHistoryNeg u d φ γ i i 0 =
      if 0 ≤ φ (0 : Fin m).succ + γ i then d i else u i := by
    simp [extremeHistoryNeg]
  have hj : ∀ j ∈ Finset.univ.erase (0 : Fin m),
      φ j.succ * (extremeHistoryNeg u d φ γ i i j - (u i + d i) / 2) =
        -(((u i - d i) / 2) * |φ j.succ|) := by
    intro j hj
    have hj0 : j ≠ (0 : Fin m) := (Finset.mem_erase.mp hj).1
    have hval : extremeHistoryNeg u d φ γ i i j = if 0 ≤ φ j.succ then d i else u i := by
      simp [extremeHistoryNeg, hj0]
    rw [hval, mul_neg_sign_choice]
  have hl : ∀ ℓ ∈ Finset.univ.erase i,
      γ ℓ * (extremeHistoryNeg u d φ γ i ℓ 0 - (u ℓ + d ℓ) / 2) =
        -(((u ℓ - d ℓ) / 2) * |γ ℓ|) := by
    intro ℓ hℓ
    have hℓi : ℓ ≠ i := (Finset.mem_erase.mp hℓ).1
    have hval : extremeHistoryNeg u d φ γ i ℓ 0 = if 0 ≤ γ ℓ then d ℓ else u ℓ := by
      simp [extremeHistoryNeg, hℓi]
    rw [hval, mul_neg_sign_choice]
  rw [h0, mul_neg_sign_choice, Finset.sum_congr rfl hj, Finset.sum_congr rfl hl,
    Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  unfold rowRadiusGen
  ring

private lemma rowCondProb_mem_Icc_iff_center_radius {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) :
    (∀ h : Fin n → Fin m → ℝ, (∀ r s, h r s = u r ∨ h r s = d r) →
      rowCondProb φ γ h i ∈ Set.Icc 0 1) ↔
      |rowCenter u d φ γ i| + rowRadiusGen u d φ γ i ≤ 1 / 2 := by
  constructor
  · intro hall
    have hpos_mem := hall (extremeHistoryPos u d φ γ i) (extremeHistoryPos_binary u d φ γ i)
    have hneg_mem := hall (extremeHistoryNeg u d φ γ i) (extremeHistoryNeg_binary u d φ γ i)
    have hpos_eq := rowCondProb_extremeHistoryPos u d φ γ i
    have hneg_eq := rowCondProb_extremeHistoryNeg u d φ γ i
    have hupper : rowCenter u d φ γ i + rowRadiusGen u d φ γ i ≤ 1 / 2 := by
      linarith [hpos_mem.2]
    have hlower : -rowCenter u d φ γ i + rowRadiusGen u d φ γ i ≤ 1 / 2 := by
      linarith [hneg_mem.1]
    rcases abs_cases (rowCenter u d φ γ i) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
  · intro hle h hh
    have habs_delta : ∀ r s, |h r s - (u r + d r) / 2| = (u r - d r) / 2 := by
      intro r s
      have hr : 0 ≤ (u r - d r) / 2 := by linarith [hd_lt_u r]
      rcases hh r s with hu | hd
      · rw [hu]
        have heq : u r - (u r + d r) / 2 = (u r - d r) / 2 := by ring
        rw [heq, abs_of_nonneg hr]
      · rw [hd]
        have heq : d r - (u r + d r) / 2 = -((u r - d r) / 2) := by ring
        rw [heq, abs_neg, abs_of_nonneg hr]
    have hfluct :
        |(φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2) +
            (∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)) +
            (∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2))| ≤
          rowRadiusGen u d φ γ i := by
      have ht1 : |(φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2)| =
          ((u i - d i) / 2) * |φ (0 : Fin m).succ + γ i| := by
        rw [abs_mul, habs_delta i 0, mul_comm]
      have ht2 : |∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)| ≤
          ((u i - d i) / 2) * ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| := by
        calc |∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)|
            ≤ ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ * (h i j - (u i + d i) / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase (0 : Fin m), ((u i - d i) / 2) * |φ j.succ| := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [abs_mul, habs_delta i j, mul_comm]
          _ = ((u i - d i) / 2) * ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| :=
              (Finset.mul_sum _ _ _).symm
      have ht3 : |∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)| ≤
          ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ| := by
        calc |∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)|
            ≤ ∑ ℓ ∈ Finset.univ.erase i, |γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ| := by
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [abs_mul, habs_delta ℓ 0, mul_comm]
      have htri1 := abs_add_le
        ((φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2) +
          ∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2))
        (∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2))
      have htri2 := abs_add_le
        ((φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2))
        (∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2))
      unfold rowRadiusGen
      linarith
    have hdiff : |rowCondProb φ γ h i - 1 / 2| ≤ 1 / 2 := by
      rw [rowCondProb_sub_half_decomp u d]
      have htri := abs_add_le (rowCenter u d φ γ i)
        ((φ (0 : Fin m).succ + γ i) * (h i 0 - (u i + d i) / 2) +
          (∑ j ∈ Finset.univ.erase (0 : Fin m), φ j.succ * (h i j - (u i + d i) / 2)) +
          (∑ ℓ ∈ Finset.univ.erase i, γ ℓ * (h ℓ 0 - (u ℓ + d ℓ) / 2)))
      linarith
    rw [abs_le] at hdiff
    exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩

/-- Sufficiency of the polyhedral norm bound for conditional upward return probabilities to lie
in $[0, 1]$ on all binary histories, valid for arbitrary cross-asset coefficients $\gamma$ (even
without $\gamma_i = 0$). -/
theorem polyhedronBound_le_half_imp {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n)
    (hbound : polyhedronBound u d φ γ i ≤ 1 / 2) :
    ∀ h : Fin n → Fin m → ℝ, (∀ r s, h r s = u r ∨ h r s = d r) →
      rowCondProb φ γ h i ∈ Set.Icc 0 1 := by
  rw [rowCondProb_mem_Icc_iff_center_radius u d hd_lt_u φ γ i]
  exact (rowCenter_abs_add_rowRadiusGen_le_polyhedronBound u d hd_lt_u φ γ i).trans hbound

/-- Equivalence between binary-history conditional probability admissibility and the polyhedral
norm bound under the zero-diagonal convention $\gamma_i = 0$. -/
theorem lemma_markov_polyhedron_equiv_of_diag_zero {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n)
    (hγ : γ i = 0) :
    (∀ h : Fin n → Fin m → ℝ, (∀ r s, h r s = u r ∨ h r s = d r) →
      rowCondProb φ γ h i ∈ Set.Icc 0 1) ↔
      polyhedronBound u d φ γ i ≤ 1 / 2 := by
  rw [rowCondProb_mem_Icc_iff_center_radius u d hd_lt_u φ γ i,
    rowCenter_abs_add_rowRadiusGen_eq_of_diag_zero u d φ γ i hγ]

/-- Exact equivalence between binary-history conditional probability admissibility and the
combined polyhedral norm bound for general cross-asset coefficients $\gamma$ (without assuming
$\gamma_i = 0$), merging the overlapping lag-$1$ self-coefficient $\varphi_1 + \gamma_i$. -/
theorem lemma_markov_polyhedron_equiv_general {n m : ℕ} [NeZero m] (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (φ : Fin (m + 1) → ℝ) (γ : Fin n → ℝ) (i : Fin n) :
    (∀ h : Fin n → Fin m → ℝ, (∀ r s, h r s = u r ∨ h r s = d r) →
      rowCondProb φ γ h i ∈ Set.Icc 0 1) ↔
      |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
          ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ| +
        ((u i - d i) / 2) * |φ (0 : Fin m).succ + γ i| +
        ((u i - d i) / 2) * ∑ j ∈ Finset.univ.erase (0 : Fin m), |φ j.succ| +
        ∑ ℓ ∈ Finset.univ.erase i, ((u ℓ - d ℓ) / 2) * |γ ℓ| ≤ 1 / 2 := by
  rw [rowCondProb_mem_Icc_iff_center_radius u d hd_lt_u φ γ i]
  dsimp [rowCenter, rowRadiusGen]
  simp only [add_assoc]

/-- Characterization of `HasBoundedCondProb` for a `LatticeConfig` with zero diagonal $\Gamma$
via the polyhedral norm bound on each row. -/
theorem hasBoundedCondProb_iff_polyhedronBound_of_diag_zero {n m : ℕ} [NeZero m]
    (cfg : LatticeConfig n m) (hbounds : InMovementBounds cfg)
    (hdiag : ∀ i, cfg.Γ i i = 0) :
    HasBoundedCondProb cfg ↔
      ∀ i, polyhedronBound cfg.u cfg.d (cfg.Φ i) (cfg.Γ i) i ≤ 1 / 2 := by
  rw [hasBoundedCondProb_iff]
  constructor
  · intro hprob i
    rw [← lemma_markov_polyhedron_equiv_of_diag_zero cfg.u cfg.d hbounds.d_lt_u
      (cfg.Φ i) (cfg.Γ i) i (hdiag i)]
    intro h hh
    rw [← condUpProb_eq_rowCondProb]
    exact hprob h ((isBinaryHistory_iff cfg h).mpr hh) i
  · intro hpoly h hh i
    rw [condUpProb_eq_rowCondProb]
    exact polyhedronBound_le_half_imp cfg.u cfg.d hbounds.d_lt_u (cfg.Φ i) (cfg.Γ i) i
      (hpoly i) h ((isBinaryHistory_iff cfg h).mp hh)

/-- Joint convex polyhedron of Markov and cross-asset coefficients $(\varphi, \gamma) \in
\mathbb{R}^{m+1} \times \mathbb{R}^n$ for asset $i$. -/
@[expose]
noncomputable def markovPolyhedronJoint {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (i : Fin n) :
    Set ((Fin (m + 1) → ℝ) × (Fin n → ℝ)) :=
  {p | polyhedronBound u d p.1 p.2 i ≤ 1 / 2}

/-- Unfolding equality for `markovPolyhedronJoint`. -/
theorem markovPolyhedronJoint_def {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (i : Fin n) :
    markovPolyhedronJoint m u d i = {p | polyhedronBound u d p.1 p.2 i ≤ 1 / 2} :=
  rfl

@[simp]
theorem mem_markovPolyhedronJoint_iff {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (i : Fin n)
    (p : (Fin (m + 1) → ℝ) × (Fin n → ℝ)) :
    p ∈ markovPolyhedronJoint m u d i ↔ polyhedronBound u d p.1 p.2 i ≤ 1 / 2 :=
  Iff.rfl

/-- Fixed-$\gamma$ slice of the Markov coefficient polyhedron in $\mathbb{R}^{m+1}$ for
asset $i$. -/
@[expose]
noncomputable def markovPolyhedronSlice {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (γ : Fin n → ℝ)
    (i : Fin n) : Set (Fin (m + 1) → ℝ) :=
  {φ | polyhedronBound u d φ γ i ≤ 1 / 2}

/-- Unfolding equality for `markovPolyhedronSlice`. -/
theorem markovPolyhedronSlice_def {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (γ : Fin n → ℝ) (i : Fin n) :
    markovPolyhedronSlice m u d γ i = {φ | polyhedronBound u d φ γ i ≤ 1 / 2} :=
  rfl

@[simp]
theorem mem_markovPolyhedronSlice_iff {n : ℕ} (m : ℕ) (u d : Fin n → ℝ) (γ : Fin n → ℝ)
    (i : Fin n) (φ : Fin (m + 1) → ℝ) :
    φ ∈ markovPolyhedronSlice m u d γ i ↔ polyhedronBound u d φ γ i ≤ 1 / 2 :=
  Iff.rfl

private lemma polyhedronBound_convex_comb {n m : ℕ} (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (φ₁ φ₂ : Fin (m + 1) → ℝ) (γ₁ γ₂ : Fin n → ℝ)
    (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    polyhedronBound u d (a • φ₁ + b • φ₂) (a • γ₁ + b • γ₂) i ≤
      a * polyhedronBound u d φ₁ γ₁ i + b * polyhedronBound u d φ₂ γ₂ i := by
  have hcenter : rowCenter u d (a • φ₁ + b • φ₂) (a • γ₁ + b • γ₂) i =
      a * rowCenter u d φ₁ γ₁ i + b * rowCenter u d φ₂ γ₂ i := by
    unfold rowCenter
    have hsφ : ∑ j : Fin m, (a • φ₁ + b • φ₂) j.succ =
        a * (∑ j : Fin m, φ₁ j.succ) + b * (∑ j : Fin m, φ₂ j.succ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    have hsγ : ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * (a • γ₁ + b • γ₂) ℓ =
        a * (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₁ ℓ) +
          b * (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₂ ℓ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
        (Finset.sum_congr rfl fun ℓ _ ↦ by ring)
    rw [hsφ, hsγ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * φ₁ 0 + b * φ₂ 0 - 1 / 2 +
          ((u i + d i) / 2) * (a * (∑ j : Fin m, φ₁ j.succ) + b * (∑ j : Fin m, φ₂ j.succ)) +
          (a * (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₁ ℓ) +
            b * (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₂ ℓ))
        = a * (φ₁ 0 - 1 / 2 + ((u i + d i) / 2) * (∑ j : Fin m, φ₁ j.succ) +
            ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₁ ℓ) +
          b * (φ₂ 0 - 1 / 2 + ((u i + d i) / 2) * (∑ j : Fin m, φ₂ j.succ) +
            ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ₂ ℓ) +
          (a + b - 1) * (1 / 2) := by ring
      _ = _ := by rw [hab]; ring
  have hc_abs : |rowCenter u d (a • φ₁ + b • φ₂) (a • γ₁ + b • γ₂) i| ≤
      a * |rowCenter u d φ₁ γ₁ i| + b * |rowCenter u d φ₂ γ₂ i| := by
    rw [hcenter]
    calc |a * rowCenter u d φ₁ γ₁ i + b * rowCenter u d φ₂ γ₂ i|
        ≤ |a * rowCenter u d φ₁ γ₁ i| + |b * rowCenter u d φ₂ γ₂ i| := abs_add_le _ _
      _ = a * |rowCenter u d φ₁ γ₁ i| + b * |rowCenter u d φ₂ γ₂ i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hφ_sum : ∑ j : Fin m, |(a • φ₁ + b • φ₂) j.succ| ≤
      a * (∑ j : Fin m, |φ₁ j.succ|) + b * (∑ j : Fin m, |φ₂ j.succ|) := by
    calc ∑ j : Fin m, |(a • φ₁ + b • φ₂) j.succ|
        ≤ ∑ j : Fin m, (a * |φ₁ j.succ| + b * |φ₂ j.succ|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc |a * φ₁ j.succ + b * φ₂ j.succ|
              ≤ |a * φ₁ j.succ| + |b * φ₂ j.succ| := abs_add_le _ _
            _ = a * |φ₁ j.succ| + b * |φ₂ j.succ| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ j : Fin m, |φ₁ j.succ|) + b * (∑ j : Fin m, |φ₂ j.succ|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hγ_sum : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |(a • γ₁ + b • γ₂) ℓ| ≤
      a * (∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₁ ℓ|) +
        b * (∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₂ ℓ|) := by
    calc ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |(a • γ₁ + b • γ₂) ℓ|
        ≤ ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * (a * |γ₁ ℓ| + b * |γ₂ ℓ|) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hℓ : 0 ≤ (u ℓ - d ℓ) / 2 := by linarith [hd_lt_u ℓ]
          refine mul_le_mul_of_nonneg_left ?_ hℓ
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc |a * γ₁ ℓ + b * γ₂ ℓ|
              ≤ |a * γ₁ ℓ| + |b * γ₂ ℓ| := abs_add_le _ _
            _ = a * |γ₁ ℓ| + b * |γ₂ ℓ| := by
                rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a * (∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₁ ℓ|) +
            b * (∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₂ ℓ|) := by
          have hs1 : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * (a * |γ₁ ℓ|) =
              a * ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₁ ℓ| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
          have hs2 : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * (b * |γ₂ ℓ|) =
              b * ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₂ ℓ| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
          simp_rw [mul_add, Finset.sum_add_distrib, hs1, hs2]
  have hi : 0 ≤ (u i - d i) / 2 := by linarith [hd_lt_u i]
  have hmul_φ := mul_le_mul_of_nonneg_left hφ_sum hi
  rw [polyhedronBound_apply, polyhedronBound_apply, polyhedronBound_apply]
  change |rowCenter u d (a • φ₁ + b • φ₂) (a • γ₁ + b • γ₂) i| +
      ((u i - d i) / 2) * ∑ j : Fin m, |(a • φ₁ + b • φ₂) j.succ| +
      ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |(a • γ₁ + b • γ₂) ℓ| ≤
    a * (|rowCenter u d φ₁ γ₁ i| + ((u i - d i) / 2) * ∑ j : Fin m, |φ₁ j.succ| +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₁ ℓ|) +
      b * (|rowCenter u d φ₂ γ₂ i| + ((u i - d i) / 2) * ∑ j : Fin m, |φ₂ j.succ| +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ₂ ℓ|)
  linarith

/-- Joint convexity of the Markov and cross-asset constraint polyhedron in
$(\mathrm{Fin}\, (m + 1) \to \mathbb{R}) \times (\mathrm{Fin}\, n \to \mathbb{R})$. -/
theorem convex_markovPolyhedronJoint {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (i : Fin n) :
    Convex ℝ (markovPolyhedronJoint m u d i) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_markovPolyhedronJoint_iff] at hp₁ hp₂ ⊢
  have hcomb : a • p₁ + b • p₂ = (a • p₁.1 + b • p₂.1, a • p₁.2 + b • p₂.2) := rfl
  rw [hcomb]
  calc polyhedronBound u d (a • p₁.1 + b • p₂.1) (a • p₁.2 + b • p₂.2) i
      ≤ a * polyhedronBound u d p₁.1 p₁.2 i + b * polyhedronBound u d p₂.1 p₂.2 i :=
        polyhedronBound_convex_comb u d hd_lt_u p₁.1 p₂.1 p₁.2 p₂.2 i ha hb hab
    _ ≤ a * (1 / 2) + b * (1 / 2) := by nlinarith
    _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab

/-- Convexity of the fixed-$\gamma$ Markov coefficient slice in $\mathrm{Fin}\, (m + 1) \to
\mathbb{R}$. -/
theorem convex_markovPolyhedronSlice {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (γ : Fin n → ℝ) (i : Fin n) :
    Convex ℝ (markovPolyhedronSlice m u d γ i) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  rw [mem_markovPolyhedronSlice_iff] at hφ₁ hφ₂ ⊢
  have hγ : a • γ + b • γ = γ := by
    rw [← add_smul, hab, one_smul]
  calc polyhedronBound u d (a • φ₁ + b • φ₂) γ i
      = polyhedronBound u d (a • φ₁ + b • φ₂) (a • γ + b • γ) i := by rw [hγ]
    _ ≤ a * polyhedronBound u d φ₁ γ i + b * polyhedronBound u d φ₂ γ i :=
        polyhedronBound_convex_comb u d hd_lt_u φ₁ φ₂ γ γ i ha hb hab
    _ ≤ a * (1 / 2) + b * (1 / 2) := by nlinarith
    _ = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab

private lemma continuous_polyhedronBound {n m : ℕ} (u d : Fin n → ℝ) (γ : Fin n → ℝ)
    (i : Fin n) :
    Continuous (fun φ : Fin (m + 1) → ℝ ↦ polyhedronBound u d φ γ i) := by
  unfold polyhedronBound
  fun_prop

/-- Closedness of the fixed-$\gamma$ Markov coefficient slice in $\mathrm{Fin}\, (m + 1) \to
\mathbb{R}$. -/
theorem isClosed_markovPolyhedronSlice {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) :
    IsClosed (markovPolyhedronSlice m u d γ i) :=
  isClosed_le (continuous_polyhedronBound u d γ i) continuous_const

/-- Compactness of the fixed-$\gamma$ Markov coefficient slice in
$\mathrm{Fin}\, (m + 1) \to \mathbb{R}$ when $d_r < u_r$ for all assets $r$. -/
theorem isCompact_markovPolyhedronSlice {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (γ : Fin n → ℝ) (i : Fin n) :
    IsCompact (markovPolyhedronSlice m u d γ i) := by
  let δ : ℝ := (u i - d i) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [hd_lt_u i]
  let C : ℝ := ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|
  let D : ℝ := ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ
  let B₁ : ℝ := max ((1 / 2 - C) / δ) 0
  let B₀ : ℝ := max (1 / 2 - C + 1 / 2 + |(u i + d i) / 2| * (m * B₁) + |D|) 0
  let R : ℝ := max B₀ B₁
  have hR_nonneg : 0 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsub : markovPolyhedronSlice m u d γ i ⊆ Metric.closedBall 0 R := by
    intro φ hφ
    rw [mem_markovPolyhedronSlice_iff, polyhedronBound_apply] at hφ
    have h1 : |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
        δ * ∑ j : Fin m, |φ j.succ| ≤ 1 / 2 - C := by
      dsimp [δ, C, D]
      linarith
    have hsum_nonneg : 0 ≤ ∑ j : Fin m, |φ j.succ| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hδ_sum : δ * ∑ j : Fin m, |φ j.succ| ≤ 1 / 2 - C := by
      linarith [abs_nonneg (φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D)]
    have hφj_le : ∀ j : Fin m, |φ j.succ| ≤ B₁ := by
      intro j
      have hsingle : |φ j.succ| ≤ ∑ j' : Fin m, |φ j'.succ| :=
        Finset.single_le_sum (f := fun j' : Fin m ↦ |φ j'.succ|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      have hmul : δ * |φ j.succ| ≤ 1 / 2 - C :=
        (mul_le_mul_of_nonneg_left hsingle hδ.le).trans hδ_sum
      exact ((le_div_iff₀' hδ).mpr hmul).trans (le_max_left _ _)
    have hsum_le : ∑ j : Fin m, |φ j.succ| ≤ m * B₁ := by
      calc ∑ j : Fin m, |φ j.succ|
          ≤ ∑ _j : Fin m, B₁ := Finset.sum_le_sum fun j _ ↦ hφj_le j
        _ = m * B₁ := by simp
    have hφ0_abs : |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| ≤ 1 / 2 - C := by
      linarith [mul_nonneg hδ.le hsum_nonneg]
    have hφ0_le : |φ 0| ≤ B₀ := by
      have htri : |φ 0| ≤ |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
          1 / 2 + |(u i + d i) / 2| * |∑ j : Fin m, φ j.succ| + |D| := by
        calc |φ 0| = |(φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D) +
              (1 / 2 + (-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + (-D)))| := by
                congr 1; ring
          _ ≤ |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
              |1 / 2 + (-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + (-D))| := abs_add_le _ _
          _ ≤ |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
              (|(1 / 2 : ℝ)| + |-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + (-D)|) := by
                have h12 := abs_add_le (1 / 2 : ℝ)
                  (-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + (-D))
                linarith
          _ ≤ |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
              1 / 2 + (|-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ| + |-D|) := by
                have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
                linarith [abs_add_le (-((u i + d i) / 2) * ∑ j : Fin m, φ j.succ) (-D)]
          _ = |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ + D| +
              1 / 2 + |(u i + d i) / 2| * |∑ j : Fin m, φ j.succ| + |D| := by
                rw [abs_neg, abs_mul, abs_neg]
                ring
      have hsum_abs : |(u i + d i) / 2| * |∑ j : Fin m, φ j.succ| ≤
          |(u i + d i) / 2| * (m * B₁) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) (abs_nonneg _)
      exact (by linarith : |φ 0| ≤ 1 / 2 - C + 1 / 2 + |(u i + d i) / 2| * (m * B₁) + |D|).trans
        (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
    intro k
    rw [Real.norm_eq_abs]
    refine Fin.cases ?_ ?_ k
    · exact hφ0_le.trans (le_max_left _ _)
    · intro j
      exact (hφj_le j).trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_markovPolyhedronSlice m u d γ i)
    (Metric.isBounded_closedBall.subset hsub)

/-- Normal vector $w_s \in \mathrm{EuclideanSpace}\, \mathbb{R}\, (\mathrm{Fin}\, (m + 1))$ of
the $s$-th defining closed half-space ($s : \mathrm{Fin}\, (m + 1) \to \mathrm{Bool}$) of the
Markov coefficient polyhedron slice. -/
noncomputable def polyhedronHalfspaceNormal {n m : ℕ} (u d : Fin n → ℝ) (i : Fin n)
    (s : Fin (m + 1) → Bool) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases
    (-(if s 0 then (1 : ℝ) else -1))
    (fun j : Fin m ↦
      -((if s 0 then (1 : ℝ) else -1) * ((u i + d i) / 2) +
        (if s j.succ then (1 : ℝ) else -1) * ((u i - d i) / 2))))

/-- Lower threshold $a_s \in \mathbb{R}$ of the $s$-th defining closed half-space
$\{\varphi \mid a_s \le \langle w_s, \varphi \rangle\}$ of the Markov coefficient polyhedron
slice. -/
noncomputable def polyhedronHalfspaceOffset {n m : ℕ} (u d : Fin n → ℝ) (γ : Fin n → ℝ)
    (s : Fin (m + 1) → Bool) : ℝ :=
  (if s 0 then (1 : ℝ) else -1) *
    (-1 / 2 + ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) -
    1 / 2 + ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|

/-- Closedness of each half-space $\{\varphi \mid a \le \langle w, \varphi \rangle\}$ in
$\mathrm{Fin}\, (m + 1) \to \mathbb{R}$. -/
theorem isClosed_polyhedronHalfspace {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) (a : ℝ) :
    IsClosed {φ : Fin (m + 1) → ℝ | a ≤ inner ℝ w (WithLp.toLp 2 φ)} := by
  have hcont : Continuous (fun φ : Fin (m + 1) → ℝ ↦ inner ℝ w (WithLp.toLp 2 φ)) := by
    have heq : (fun φ : Fin (m + 1) → ℝ ↦ inner ℝ w (WithLp.toLp 2 φ)) =
        fun φ ↦ ∑ k : Fin (m + 1), φ k * w.ofLp k := by
      ext φ
      simp [PiLp.inner_apply, RCLike.inner_apply]
    rw [heq]
    fun_prop
  exact isClosed_le continuous_const hcont

/-- Convexity of each half-space $\{\varphi \mid a \le \langle w, \varphi \rangle\}$ in
$\mathrm{Fin}\, (m + 1) \to \mathbb{R}$. -/
theorem convex_polyhedronHalfspace {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) (a : ℝ) :
    Convex ℝ {φ : Fin (m + 1) → ℝ | a ≤ inner ℝ w (WithLp.toLp 2 φ)} := by
  intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ hsum
  simp only [Set.mem_ofPred_eq] at hφ₁ hφ₂ ⊢
  have hinner : inner ℝ w (WithLp.toLp 2 (c₁ • φ₁ + c₂ • φ₂)) =
      c₁ * inner ℝ w (WithLp.toLp 2 φ₁) + c₂ * inner ℝ w (WithLp.toLp 2 φ₂) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinner]
  calc a = (c₁ + c₂) * a := by rw [hsum, one_mul]
    _ = c₁ * a + c₂ * a := add_mul c₁ c₂ a
    _ ≤ c₁ * inner ℝ w (WithLp.toLp 2 φ₁) + c₂ * inner ℝ w (WithLp.toLp 2 φ₂) :=
        add_le_add (mul_le_mul_of_nonneg_left hφ₁ hc₁) (mul_le_mul_of_nonneg_left hφ₂ hc₂)

private lemma polyhedronHalfspace_iff {n m : ℕ} (u d : Fin n → ℝ) (γ : Fin n → ℝ)
    (i : Fin n) (s : Fin (m + 1) → Bool) (φ : Fin (m + 1) → ℝ) :
    polyhedronHalfspaceOffset u d γ s ≤
        inner ℝ (polyhedronHalfspaceNormal u d i s) (WithLp.toLp 2 φ) ↔
      (if s 0 then (1 : ℝ) else -1) * rowCenter u d φ γ i +
        ((u i - d i) / 2) * ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| ≤ 1 / 2 := by
  have hinner : inner ℝ (polyhedronHalfspaceNormal u d i s) (WithLp.toLp 2 φ) =
      -((if s 0 then (1 : ℝ) else -1) * φ 0 +
        ∑ j : Fin m,
          ((if s 0 then (1 : ℝ) else -1) * ((u i + d i) / 2) +
            (if s j.succ then (1 : ℝ) else -1) * ((u i - d i) / 2)) * φ j.succ) := by
    simp only [polyhedronHalfspaceNormal, PiLp.inner_apply, RCLike.inner_apply,
      starRingEnd_apply, star_trivial, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
    rw [neg_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hinner, polyhedronHalfspaceOffset]
  have hid :
      (if s 0 then (1 : ℝ) else -1) * rowCenter u d φ γ i +
        ((u i - d i) / 2) * ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| =
      (if s 0 then (1 : ℝ) else -1) * φ 0 +
        (∑ j : Fin m,
          ((if s 0 then (1 : ℝ) else -1) * ((u i + d i) / 2) +
            (if s j.succ then (1 : ℝ) else -1) * ((u i - d i) / 2)) * φ j.succ) +
        (if s 0 then (1 : ℝ) else -1) * (-1 / 2 + ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| := by
    unfold rowCenter
    have hsum : (if s 0 then (1 : ℝ) else -1) * (((u i + d i) / 2) * ∑ j : Fin m, φ j.succ) +
        ((u i - d i) / 2) * ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ =
        ∑ j : Fin m,
          ((if s 0 then (1 : ℝ) else -1) * ((u i + d i) / 2) +
            (if s j.succ then (1 : ℝ) else -1) * ((u i - d i) / 2)) * φ j.succ := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc (if s 0 then (1 : ℝ) else -1) *
          (φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
            ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) +
          ((u i - d i) / 2) * ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ +
          ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ|
        = (if s 0 then (1 : ℝ) else -1) * φ 0 +
            ((if s 0 then (1 : ℝ) else -1) * (((u i + d i) / 2) * ∑ j : Fin m, φ j.succ) +
              ((u i - d i) / 2) * ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ) +
            (if s 0 then (1 : ℝ) else -1) * (-1 / 2 + ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) +
            ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| := by ring
      _ = _ := by rw [hsum]
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Finite half-space intersection representation of `markovPolyhedronSlice`: for $d_r < u_r$,
the slice equals the intersection over all $2^{m+1}$ sign vectors $s : \mathrm{Fin}\, (m + 1) \to
\mathrm{Bool}$ of the closed half-spaces $\{\varphi \mid a_s \le \langle w_s, \varphi \rangle\}$. -/
theorem markovPolyhedronSlice_eq_iInter_halfspaces {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (γ : Fin n → ℝ) (i : Fin n) :
    markovPolyhedronSlice m u d γ i =
      ⋂ s : Fin (m + 1) → Bool,
        {φ : Fin (m + 1) → ℝ |
          polyhedronHalfspaceOffset u d γ s ≤
            inner ℝ (polyhedronHalfspaceNormal u d i s) (WithLp.toLp 2 φ)} := by
  ext φ
  simp only [mem_markovPolyhedronSlice_iff, Set.mem_iInter, Set.mem_ofPred_eq,
    polyhedronHalfspace_iff]
  constructor
  · intro hpoly s
    have hi : 0 ≤ (u i - d i) / 2 := by linarith [hd_lt_u i]
    have hc : (if s 0 then (1 : ℝ) else -1) * rowCenter u d φ γ i ≤ |rowCenter u d φ γ i| := by
      split_ifs
      · simpa using le_abs_self (rowCenter u d φ γ i)
      · simpa using neg_le_abs (rowCenter u d φ γ i)
    have hsum : ∑ j : Fin m, (if s j.succ then (1 : ℝ) else -1) * φ j.succ ≤
        ∑ j : Fin m, |φ j.succ| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · simpa using le_abs_self (φ j.succ)
      · simpa using neg_le_abs (φ j.succ)
    have hmul := mul_le_mul_of_nonneg_left hsum hi
    rw [polyhedronBound_apply] at hpoly
    change |rowCenter u d φ γ i| + ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| +
        ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| ≤ 1 / 2 at hpoly
    linarith
  · intro hall
    let sStar : Fin (m + 1) → Bool := Fin.cases
      (decide (0 ≤ rowCenter u d φ γ i))
      (fun j : Fin m ↦ decide (0 ≤ φ j.succ))
    have hsStar := hall sStar
    have hsign_abs : ∀ x : ℝ, (if decide (0 ≤ x) then (1 : ℝ) else -1) * x = |x| := by
      intro x
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · simp [hx, abs_of_neg (not_le.mp hx)]
    have hs0 : (if sStar 0 then (1 : ℝ) else -1) * rowCenter u d φ γ i =
        |rowCenter u d φ γ i| := by
      simpa [sStar] using hsign_abs (rowCenter u d φ γ i)
    have hsj : ∀ j : Fin m, (if sStar j.succ then (1 : ℝ) else -1) * φ j.succ = |φ j.succ| := by
      intro j
      simpa [sStar] using hsign_abs (φ j.succ)
    rw [hs0, Finset.sum_congr rfl fun j _ ↦ hsj j] at hsStar
    rw [polyhedronBound_apply]
    exact hsStar

end ResponseAndMarkovPolyhedron

section ConstrainedLeastSquares

private noncomputable def rssResidual {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) (r : Fin (l - m)) (φ : Fin (m + 1) → ℝ) : ℝ :=
  yResp ⟨r.val + m, by omega⟩ - φ 0 -
    (∑ j : Fin m, φ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) -
    (∑ ℓ : Fin n, γ ℓ * xBin ℓ ⟨r.val + m - 1, by omega⟩)

private lemma rssResidual_affine_comb {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) (r : Fin (l - m)) (φ₁ φ₂ : Fin (m + 1) → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    rssResidual xBin yResp γ i r (a • φ₁ + b • φ₂) =
      a * rssResidual xBin yResp γ i r φ₁ + b * rssResidual xBin yResp γ i r φ₂ := by
  unfold rssResidual
  have hsum : ∑ j : Fin m, (a • φ₁ + b • φ₂) j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩ =
      a * (∑ j : Fin m, φ₁ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) +
        b * (∑ j : Fin m, φ₂ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
      (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hsum]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set y : ℝ := yResp ⟨r.val + m, by omega⟩
  set g : ℝ := ∑ ℓ : Fin n, γ ℓ * xBin ℓ ⟨r.val + m - 1, by omega⟩
  set s₁ : ℝ := ∑ j : Fin m, φ₁ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩
  set s₂ : ℝ := ∑ j : Fin m, φ₂ j.succ * xBin i ⟨r.val + m - (j.val + 1), by omega⟩
  calc y - (a * φ₁ 0 + b * φ₂ 0) - (a * s₁ + b * s₂) - g
      = a * (y - φ₁ 0 - s₁ - g) + b * (y - φ₂ 0 - s₂ - g) + (1 - (a + b)) * (y - g) := by
        ring
    _ = a * (y - φ₁ 0 - s₁ - g) + b * (y - φ₂ 0 - s₂ - g) := by
        rw [hab]; ring

/-- Convexity of the residual sum of squares objective `rssObjective xBin yResp γ i` on
$\mathrm{Fin}\, (m + 1) \to \mathbb{R}$. -/
theorem convexOn_rssObjective {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) :
    ConvexOn ℝ Set.univ (rssObjective (m := m) xBin yResp γ i) := by
  refine ⟨convex_univ, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [rssObjective_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  change (rssResidual xBin yResp γ i r (a • φ₁ + b • φ₂)) ^ 2 ≤
    a * (rssResidual xBin yResp γ i r φ₁) ^ 2 + b * (rssResidual xBin yResp γ i r φ₂) ^ 2
  rw [rssResidual_affine_comb xBin yResp γ i r φ₁ φ₂ hab]
  set t₁ : ℝ := rssResidual xBin yResp γ i r φ₁
  set t₂ : ℝ := rssResidual xBin yResp γ i r φ₂
  have hnonneg : 0 ≤ a * b * (t₁ - t₂) ^ 2 := by positivity
  have hid : a * t₁ ^ 2 + b * t₂ ^ 2 - (a * t₁ + b * t₂) ^ 2 =
      a * b * (t₁ - t₂) ^ 2 + (1 - (a + b)) * (a * t₁ ^ 2 + b * t₂ ^ 2) := by
    ring
  rw [hab, sub_self, zero_mul, add_zero] at hid
  linarith

/-- Continuity of the residual sum of squares objective `rssObjective xBin yResp γ i` on
$\mathrm{Fin}\, (m + 1) \to \mathbb{R}$. -/
theorem continuous_rssObjective {n m l : ℕ} (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n) :
    Continuous (rssObjective (m := m) xBin yResp γ i) := by
  unfold rssObjective
  fun_prop

/-- Necessary and sufficient condition for nonemptiness of `markovPolyhedronSlice m u d γ i`
when $d_r < u_r$: the cross-asset half-width sum satisfies
$\sum_{\ell=0}^{n-1} \frac{u_\ell - d_\ell}{2} |\gamma_\ell| \le \frac{1}{2}$. -/
theorem nonempty_markovPolyhedronSlice_iff {n : ℕ} (m : ℕ) (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (γ : Fin n → ℝ) (i : Fin n) :
    (markovPolyhedronSlice m u d γ i).Nonempty ↔
      ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| ≤ 1 / 2 := by
  constructor
  · rintro ⟨φ, hφ⟩
    rw [mem_markovPolyhedronSlice_iff, polyhedronBound_apply] at hφ
    have hi : 0 ≤ (u i - d i) / 2 := by linarith [hd_lt_u i]
    have h1 : 0 ≤ |φ 0 - 1 / 2 + ((u i + d i) / 2) * ∑ j : Fin m, φ j.succ +
        ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ| := abs_nonneg _
    have h2 : 0 ≤ ((u i - d i) / 2) * ∑ j : Fin m, |φ j.succ| :=
      mul_nonneg hi (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  · intro hγ
    let φ₀ : Fin (m + 1) → ℝ :=
      Fin.cases (1 / 2 - ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) (fun _ : Fin m ↦ 0)
    refine ⟨φ₀, ?_⟩
    rw [mem_markovPolyhedronSlice_iff, polyhedronBound_apply]
    have h0 : φ₀ 0 = 1 / 2 - ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ := rfl
    have hj : ∀ j : Fin m, φ₀ j.succ = 0 := fun _ ↦ rfl
    simp only [h0, hj, abs_zero, Finset.sum_const, nsmul_zero, mul_zero, add_zero]
    have hcancel : 1 / 2 - (∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ) - 1 / 2 +
        ∑ ℓ : Fin n, ((u ℓ + d ℓ) / 2) * γ ℓ = 0 := by
      ring
    rw [hcancel, abs_zero, zero_add]
    exact hγ

/-- Existence of a global minimizer $\widehat{\Phi}_i$ for the constrained least-squares problem
over any nonempty Markov coefficient polyhedron slice. -/
theorem exists_minimizer_constrained_rss {n m l : ℕ} (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n)
    (hne : (markovPolyhedronSlice m u d γ i).Nonempty) :
    ∃ φHat ∈ markovPolyhedronSlice m u d γ i,
      ∀ φ ∈ markovPolyhedronSlice m u d γ i,
        rssObjective xBin yResp γ i φHat ≤ rssObjective xBin yResp γ i φ := by
  obtain ⟨φHat, hmem, hmin⟩ := (isCompact_markovPolyhedronSlice m u d hd_lt_u γ i).exists_isMinOn
    hne (continuous_rssObjective (m := m) xBin yResp γ i).continuousOn
  exact ⟨φHat, hmem, fun φ hφ ↦ hmin hφ⟩

/-- Existence of a global minimizer $\widehat{\Phi}_i$ for the constrained least-squares problem
whenever the cross-asset coefficients satisfy
$\sum_{\ell=0}^{n-1} \frac{u_\ell - d_\ell}{2} |\gamma_\ell| \le \frac{1}{2}$. -/
theorem exists_minimizer_constrained_rss_of_gamma_bound {n m l : ℕ} (u d : Fin n → ℝ)
    (hd_lt_u : ∀ r, d r < u r) (xBin : Fin n → Fin l → ℝ) (yResp : Fin l → ℝ)
    (γ : Fin n → ℝ) (i : Fin n)
    (hγ : ∑ ℓ : Fin n, ((u ℓ - d ℓ) / 2) * |γ ℓ| ≤ 1 / 2) :
    ∃ φHat ∈ markovPolyhedronSlice m u d γ i,
      ∀ φ ∈ markovPolyhedronSlice m u d γ i,
        rssObjective xBin yResp γ i φHat ≤ rssObjective xBin yResp γ i φ :=
  exists_minimizer_constrained_rss u d hd_lt_u xBin yResp γ i
    ((nonempty_markovPolyhedronSlice_iff m u d hd_lt_u γ i).mpr hγ)

/-- Benchmark instantiation: existence of a constrained least-squares minimizer for the 2-asset,
2-lag configuration `nontrivialTwoAssetConfig` on any historical sample series. -/
theorem exists_minimizer_nontrivialTwoAssetConfig {l : ℕ}
    (xBin : Fin 2 → Fin l → ℝ) (yResp : Fin l → ℝ) (i : Fin 2) :
    ∃ φHat ∈ markovPolyhedronSlice 2 nontrivialTwoAssetConfig.u nontrivialTwoAssetConfig.d
        (nontrivialTwoAssetConfig.Γ i) i,
      ∀ φ ∈ markovPolyhedronSlice 2 nontrivialTwoAssetConfig.u nontrivialTwoAssetConfig.d
          (nontrivialTwoAssetConfig.Γ i) i,
        rssObjective xBin yResp (nontrivialTwoAssetConfig.Γ i) i φHat ≤
          rssObjective xBin yResp (nontrivialTwoAssetConfig.Γ i) i φ := by
  obtain ⟨hbounds, _, hprob⟩ :=
    (isAdmissibleLatticeConfig_iff nontrivialTwoAssetConfig).mp nontrivialTwoAssetConfig_admissible
  have hdiag : ∀ r : Fin 2, nontrivialTwoAssetConfig.Γ r r = 0 := by
    intro r
    fin_cases r <;> rfl
  have hpoly : polyhedronBound nontrivialTwoAssetConfig.u nontrivialTwoAssetConfig.d
      (nontrivialTwoAssetConfig.Φ i) (nontrivialTwoAssetConfig.Γ i) i ≤ 1 / 2 :=
    (hasBoundedCondProb_iff_polyhedronBound_of_diag_zero nontrivialTwoAssetConfig
      hbounds hdiag).mp hprob i
  exact exists_minimizer_constrained_rss nontrivialTwoAssetConfig.u nontrivialTwoAssetConfig.d
    hbounds.d_lt_u xBin yResp (nontrivialTwoAssetConfig.Γ i) i ⟨nontrivialTwoAssetConfig.Φ i, hpoly⟩

end ConstrainedLeastSquares

end Papers.arxiv_2310_11023
