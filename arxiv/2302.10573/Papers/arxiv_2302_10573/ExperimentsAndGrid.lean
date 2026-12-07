module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2302_10573.HessianAndCalculus
public import Papers.arxiv_2302_10573.MvskModel

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Empirical Estimators, Simplex Grid, Rescaling, and Signomial Reformulation

Formalization of Sections 1.4, 4.2,
4.3, and 5 of Andries Steenkamp, *Convex
scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1` (`MVSK.tex:252-262,877-975,1243-1266`).

## Main declarations

- **Empirical moments & bounds (`MVSK.tex:880-901`)**: `empMean`, `empCentered`,
  `empCovLiteral`, `empSkewLiteral`, `empKurtLiteral`, `empCov`, `empSkew`, `empKurt`,
  `unifFinMeasure`, `empCov_eq_smul_covMatrix`, `empSkew_eq_skewMatrix`,
  `empKurt_eq_kurtMatrix`, `empCov_posSemidef`, `empKurt_posSemidef`,
  `inner_empReturnVec_mem_Icc_simplex`, `inner_empReturnVec_mem_Icc_cube`,
  `exists_mem_portfolioSimplex_inner_eq_empSimplexMax`,
  `exists_mem_portfolioSimplex_inner_eq_empSimplexMin`,
  `exists_mem_portfolioCube_inner_eq_empCubeMax`,
  `exists_mem_portfolioCube_inner_eq_empCubeMin`.
- **Simplex grid & cardinality (`MVSK.tex:914-926`)**: `compGrid4`, `simplexGrid4`,
  `hatDeltaGrid`, `simplexGrid4EquivHatDeltaGrid`, `card_simplexGrid4`, `card_hatDeltaGrid`,
  `gridPosMinimizer_paretoOptimal`.
- **Objective rescaling (`MVSK.tex:939-965`)**: `mvskRawObj`, `objMax`, `objMin`,
  `scaledObj`, `aggScore`, `maxAggScore`, `etaSuperiorSet`, `etaSuperiorScores`,
  `scaledObj_mem_Icc`, `aggScore_mem_Icc`, `mem_etaSuperiorScores_bounds`.
- **Minkowski & signomial (`MVSK.tex:259,1255-1266`)**: `minkowskiScalarization`,
  `minkowskiScalarization_isNeat_of_pos`, `posPortfolioSimplex`, `logPortfolioSet`,
  `expPortfolioEquiv`, `mvskRawIdealLiteral`, `signomial_literal_ideal_infeasible_counterexample`,
  `mvskIdeal`, `mvskRawIdeal`, `signomial_rhs_nonneg_of_mem_portfolioSimplex`,
  `signomial_minkowski_identity_of_eq`, `signomial_minkowski_identity`,
  `signomial_minkowski_identity_mvsk`, `signomial_minkowski_mvsk_witness`,
  `minkowskiScalarization_mvsk_isNeat_of_pos`.

## Source correspondence

- `MVSK.tex:252-262,1266`: `minkowskiScalarization`,
  `minkowskiScalarization_isNeat_of_pos`, `minkowskiScalarization_mvsk_isNeat_of_pos`.
- `MVSK.tex:880-901`: `empMean`, `empCov`, `empSkew`, `empKurt`,
  `inner_empReturnVec_mem_Icc_simplex`, `inner_empReturnVec_mem_Icc_cube`.
- `MVSK.tex:914-926`: `simplexGrid4EquivHatDeltaGrid`,
  `card_simplexGrid4`, `card_hatDeltaGrid`, `gridPosMinimizer_paretoOptimal`.
- `MVSK.tex:939-965`: `scaledObj_mem_Icc`, `aggScore_mem_Icc`, `mem_etaSuperiorScores_bounds`.
- `MVSK.tex:1255-1261`: `expPortfolioEquiv`, `mvskRawIdeal`,
  `signomial_minkowski_identity_mvsk`, `signomial_minkowski_mvsk_witness`.

## Formalization Notes

- **Erratum 4 (Eq. (31), `MVSK.tex:889-891`)**: literal multi-sum empirical
  moment formulas vanish identically (`empCovLiteral_eq_zero`, `empSkewLiteral_eq_zero`,
  `empKurtLiteral_eq_zero`, `exists_nonconstant_empCovLiteral_eq_zero_and_empCov_ne_zero`);
  repaired via diagonal single-sum estimators `empCov`, `empSkew`, `empKurt`.
- **Erratum 5 (Section 4.3, `MVSK.tex:919`)**: grid cardinality at `s = 40` is
  `C(43, 3) = 12341`, not `11480 = C(42, 3)` (`card_hatDeltaGrid_40`,
  `card_hatDeltaGrid_40_ne_11480`, `card_hatDeltaGrid_39`).
- **Erratum 6 (`MVSK.tex:1255,1260`)**: literal `f_k^* := min_{w ∈ Δ} (-1)^k f_k(w)` omits
  outer `(-1)^k`, making `MVSK.tex:1260` infeasible
  (`signomial_literal_ideal_infeasible_counterexample`); repaired via `mvskRawIdeal` with
  nonnegativity and witness `signomial_minkowski_mvsk_witness`.
-/

public section

namespace Papers.arxiv_2302_10573

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

/-! ### 1. Empirical Moments, Erratum 4, Repaired Estimators, and Empirical Bounds -/

section EmpiricalMoments

section EmpiricalDefs
variable {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ)

/-- Empirical mean return vector `M_i = (1 / m) ∑ p, Ttilde i p` (`MVSK.tex:880`). -/
@[expose] noncomputable def empMean : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (1 / (m : ℝ)) * ∑ p : Fin m, Ttilde i p
/-- Coordinate evaluation of `empMean`. -/
@[simp] theorem empMean_apply (i : Fin n) :
    empMean Ttilde i = (1 / (m : ℝ)) * ∑ p : Fin m, Ttilde i p := rfl
/-- Empirical centralized return entry `T_{i,p} := Ttilde_{i,p} - M_i` (`MVSK.tex:884`). -/
@[expose] noncomputable def empCentered (i : Fin n) (p : Fin m) : ℝ :=
  Ttilde i p - empMean Ttilde i
/-- Evaluation of `empCentered` in terms of `Ttilde`. -/
@[simp] theorem empCentered_eq (i : Fin n) (p : Fin m) :
    empCentered Ttilde i p = Ttilde i p - (1 / (m : ℝ)) * ∑ q : Fin m, Ttilde i q := rfl

/-- Literal empirical covariance matrix (`MVSK.tex:889`) using `∑ p, ∑ q, T_{i,p} T_{j,q}`. -/
@[expose] noncomputable def empCovLiteral : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
  (1 / ((m : ℝ) - 1)) * ∑ p : Fin m, ∑ q : Fin m, empCentered Ttilde i p * empCentered Ttilde j q
/-- Entry evaluation for `empCovLiteral`. -/
@[simp] theorem empCovLiteral_apply (i j : Fin n) : empCovLiteral Ttilde i j =
    (1 / ((m : ℝ) - 1)) * ∑ p : Fin m, ∑ q : Fin m,
      empCentered Ttilde i p * empCentered Ttilde j q := rfl
/-- Literal empirical skewness tensor (`MVSK.tex:890`) using `∑ p, ∑ q, ∑ r`. -/
@[expose] noncomputable def empSkewLiteral : Matrix (Fin n × Fin n) (Fin n) ℝ :=
  Matrix.of fun ij k ↦ (1 / (m : ℝ)) * ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m,
    empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 q * empCentered Ttilde k r
/-- Entry evaluation for `empSkewLiteral`. -/
@[simp] theorem empSkewLiteral_apply (ij : Fin n × Fin n) (k : Fin n) :
    empSkewLiteral Ttilde ij k = (1 / (m : ℝ)) * ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m,
      empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 q * empCentered Ttilde k r := rfl
/-- Literal empirical kurtosis tensor (`MVSK.tex:891`) using `∑ p, ∑ q, ∑ r, ∑ s`. -/
@[expose] noncomputable def empKurtLiteral : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun ij kl ↦ (1 / (m : ℝ)) * ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, ∑ s : Fin m,
    empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 q *
      empCentered Ttilde kl.1 r * empCentered Ttilde kl.2 s
/-- Entry evaluation for `empKurtLiteral`. -/
@[simp] theorem empKurtLiteral_apply (ij kl : Fin n × Fin n) : empKurtLiteral Ttilde ij kl =
    (1 / (m : ℝ)) * ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, ∑ s : Fin m,
      empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 q *
        empCentered Ttilde kl.1 r * empCentered Ttilde kl.2 s := rfl

/-- Repaired unbiased empirical covariance matrix `(1 / (m - 1)) ∑ p, T_{i,p} T_{j,p}`. -/
@[expose] noncomputable def empCov : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
  (1 / ((m : ℝ) - 1)) * ∑ p : Fin m, empCentered Ttilde i p * empCentered Ttilde j p
/-- Entry evaluation for `empCov`. -/
@[simp] theorem empCov_apply (i j : Fin n) : empCov Ttilde i j =
    (1 / ((m : ℝ) - 1)) * ∑ p : Fin m, empCentered Ttilde i p * empCentered Ttilde j p := rfl
/-- Repaired empirical skewness tensor `(1 / m) ∑ p, T_{i,p} T_{j,p} T_{k,p}`. -/
@[expose] noncomputable def empSkew : Matrix (Fin n × Fin n) (Fin n) ℝ :=
  Matrix.of fun ij k ↦ (1 / (m : ℝ)) * ∑ p : Fin m,
    empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 p * empCentered Ttilde k p
/-- Entry evaluation for `empSkew`. -/
@[simp] theorem empSkew_apply (ij : Fin n × Fin n) (k : Fin n) : empSkew Ttilde ij k =
    (1 / (m : ℝ)) * ∑ p : Fin m,
      empCentered Ttilde ij.1 p * empCentered Ttilde ij.2 p * empCentered Ttilde k p := rfl
/-- Repaired empirical kurtosis tensor `(1 / m) ∑ p, T_{i,p} T_{j,p} T_{k,p} T_{ℓ,p}`. -/
@[expose] noncomputable def empKurt : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun ij kl ↦ (1 / (m : ℝ)) * ∑ p : Fin m, empCentered Ttilde ij.1 p *
    empCentered Ttilde ij.2 p * empCentered Ttilde kl.1 p * empCentered Ttilde kl.2 p
/-- Entry evaluation for `empKurt`. -/
@[simp] theorem empKurt_apply (ij kl : Fin n × Fin n) : empKurt Ttilde ij kl =
    (1 / (m : ℝ)) * ∑ p : Fin m, empCentered Ttilde ij.1 p *
      empCentered Ttilde ij.2 p * empCentered Ttilde kl.1 p * empCentered Ttilde kl.2 p := rfl

/-- Raw empirical return vector `p ↦ (Ttilde_{i,p})_{i ∈ [n]}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def empRawReturnVec (p : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ Ttilde i p
/-- Coordinate evaluation of `empRawReturnVec`. -/
@[simp] theorem empRawReturnVec_apply (p : Fin m) (i : Fin n) :
    empRawReturnVec Ttilde p i = Ttilde i p := rfl
/-- Centralized empirical return vector `p ↦ (T_{i,p})_{i ∈ [n]}` (`MVSK.tex:884`). -/
@[expose] noncomputable def empReturnVec (p : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ empCentered Ttilde i p
/-- Coordinate evaluation of `empReturnVec`. -/
@[simp] theorem empReturnVec_apply (p : Fin m) (i : Fin n) :
    empReturnVec Ttilde p i = empCentered Ttilde i p := rfl
/-- Empirical simplex upper bound `max_{i, p} T_{i,p}` (`MVSK.tex:899`), `0` if `n = 0 ∨ m = 0`. -/
@[expose] noncomputable def empSimplexMax : ℝ :=
  if h : 0 < n ∧ 0 < m then Finset.univ.sup' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
    (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2) else 0
/-- Empirical simplex lower bound `min_{i, p} T_{i,p}` (`MVSK.tex:899`), `0` if `n = 0 ∨ m = 0`. -/
@[expose] noncomputable def empSimplexMin : ℝ :=
  if h : 0 < n ∧ 0 < m then Finset.univ.inf' ⟨(⟨0, h.1⟩, ⟨0, h.2⟩), Finset.mem_univ _⟩
    (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2) else 0
/-- Empirical cube upper bound `max_p ∑ i, |T_{i,p}|` (`MVSK.tex:901`), `0` if `m = 0`. -/
@[expose] noncomputable def empCubeMax : ℝ :=
  if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun p : Fin m ↦ ∑ i : Fin n, |empCentered Ttilde i p|) else 0
/-- Empirical cube lower bound `-empCubeMax Ttilde` (`MVSK.tex:901`). -/
@[expose] noncomputable def empCubeMin : ℝ := -empCubeMax Ttilde
end EmpiricalDefs

/-- Centralized empirical returns sum to zero over outcomes when `0 < m`. -/
theorem sum_empCentered_eq_zero {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) (i : Fin n) :
    ∑ p : Fin m, empCentered Ttilde i p = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [empCentered_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  field_simp [hm0]; ring

/-- **Erratum 4 (`MVSK.tex:889`)**: `empCovLiteral Ttilde = 0` for every `Ttilde` (`0 < m`). -/
theorem empCovLiteral_eq_zero {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    empCovLiteral Ttilde = 0 := by
  ext i j; simp only [empCovLiteral_apply, Matrix.zero_apply]
  simp_rw [← Finset.mul_sum, sum_empCentered_eq_zero hm, mul_zero, Finset.sum_const_zero]
  rw [mul_zero]
/-- **Erratum 4 (`MVSK.tex:890`)**: `empSkewLiteral Ttilde = 0` for every `Ttilde` (`0 < m`). -/
theorem empSkewLiteral_eq_zero {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    empSkewLiteral Ttilde = 0 := by
  ext ij k; simp only [empSkewLiteral_apply, Matrix.zero_apply]
  simp_rw [← Finset.mul_sum, sum_empCentered_eq_zero hm, mul_zero, Finset.sum_const_zero]
  rw [mul_zero]
/-- **Erratum 4 (`MVSK.tex:891`)**: `empKurtLiteral Ttilde = 0` for every `Ttilde` (`0 < m`). -/
theorem empKurtLiteral_eq_zero {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    empKurtLiteral Ttilde = 0 := by
  ext ij kl; simp only [empKurtLiteral_apply, Matrix.zero_apply]
  simp_rw [← Finset.mul_sum, sum_empCentered_eq_zero hm, mul_zero, Finset.sum_const_zero]
  rw [mul_zero]

/-- Erratum 4 witness: on `![ ![1, -1] ]` (`n = 1, m = 2`), `empCovLiteral = 0` while
`empCov 0 0 = 2`. -/
theorem exists_nonconstant_empCovLiteral_eq_zero_and_empCov_ne_zero :
    ∃ Ttilde : Fin 1 → Fin 2 → ℝ, Ttilde 0 0 ≠ Ttilde 0 1 ∧
      empCovLiteral Ttilde = 0 ∧ empCov Ttilde 0 0 = 2 ∧ empCov Ttilde ≠ 0 := by
  let Ttilde : Fin 1 → Fin 2 → ℝ := ![ ![1, -1] ]
  refine ⟨Ttilde, by norm_num [Ttilde], empCovLiteral_eq_zero (by decide) Ttilde,
    by simp [empCov_apply, empCentered_eq, Fin.sum_univ_two, Ttilde]; norm_num, fun h0 ↦ ?_⟩
  have h00 : empCov Ttilde 0 0 = 0 := by rw [h0]; rfl
  simp only [empCov_apply, empCentered_eq, Fin.sum_univ_two, Ttilde] at h00; norm_num at h00

/-- Uniform empirical measure `((m : ℝ≥0∞)⁻¹) • Measure.count` on `Fin m`. -/
noncomputable def unifFinMeasure (m : ℕ) : Measure (Fin m) := ((m : ℝ≥0∞)⁻¹) • Measure.count
/-- Singleton mass under `unifFinMeasure`. -/
@[simp] theorem unifFinMeasure_apply_singleton {m : ℕ} (p : Fin m) :
    unifFinMeasure m {p} = (m : ℝ≥0∞)⁻¹ := by simp [unifFinMeasure]
/-- When `0 < m`, `unifFinMeasure m` is a probability measure on `Fin m`. -/
theorem isProbabilityMeasure_unifFinMeasure {m : ℕ} (hm : 0 < m) :
    IsProbabilityMeasure (unifFinMeasure m) :=
  ⟨by simp [unifFinMeasure, Measure.count_univ, ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)]⟩
/-- Bochner integral over `unifFinMeasure m` equals `(m : ℝ)⁻¹ • ∑ p, f p`. -/
theorem integral_unifFinMeasure {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Fin m → E) :
    ∫ p, f p ∂unifFinMeasure m = (m : ℝ)⁻¹ • ∑ p : Fin m, f p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : IsEmpty (Fin 0) := Fin.isEmpty; simp [integral_of_isEmpty]
  · rw [unifFinMeasure, integral_smul_measure, integral_count f,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Bridge: `empMean Ttilde = expectedReturn (unifFinMeasure m) (empRawReturnVec Ttilde)`. -/
theorem empMean_eq_expectedReturn {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ) :
    empMean Ttilde = expectedReturn (unifFinMeasure m) (empRawReturnVec Ttilde) := by
  ext i; simp [empMean_apply, expectedReturn_apply, integral_unifFinMeasure, one_div]
/-- Bridge: `empReturnVec Ttilde p = centralizedReturn (unifFinMeasure m) ... p`. -/
theorem empReturnVec_eq_centralizedReturn {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ) (p : Fin m) :
    empReturnVec Ttilde p = centralizedReturn (unifFinMeasure m) (empRawReturnVec Ttilde) p := by
  ext i; rw [empReturnVec_apply, empCentered, empMean_eq_expectedReturn Ttilde,
    centralizedReturn_apply, expectedReturn_apply]; rfl

private lemma memLp_empReturnVec {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ)
    (q : ℝ≥0∞) : MemLp (empReturnVec Ttilde) q (unifFinMeasure m) := by
  have : IsProbabilityMeasure (unifFinMeasure m) := isProbabilityMeasure_unifFinMeasure hm
  have hsm : StronglyMeasurable (empReturnVec Ttilde) := by
    rw [show empReturnVec Ttilde =
        fun r ↦ ∑ p : Fin m, Set.indicator {p} (fun _ ↦ empReturnVec Ttilde p) r by
      ext r i; simp [Set.indicator_apply]]
    exact Finset.stronglyMeasurable_fun_sum _ fun p _ ↦
      stronglyMeasurable_const.indicator (measurableSet_singleton p)
  exact MemLp.of_bound hsm.aestronglyMeasurable (∑ p : Fin m, ‖empReturnVec Ttilde p‖)
    (ae_of_all _ fun p ↦ Finset.single_le_sum (fun r _ ↦ norm_nonneg _) (Finset.mem_univ p))

/-- Bridge (`2 ≤ m`): `empCov Ttilde = (m / (m - 1)) • covMatrix (empReturnVec Ttilde) ...`. -/
theorem empCov_eq_smul_covMatrix {n m : ℕ} (hm : 2 ≤ m) (Ttilde : Fin n → Fin m → ℝ) :
    empCov Ttilde =
      ((m : ℝ) / ((m : ℝ) - 1)) • covMatrix (empReturnVec Ttilde) (unifFinMeasure m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j; simp only [empCov_apply, Matrix.smul_apply, covMatrix_apply, empReturnVec_apply,
    integral_unifFinMeasure, smul_eq_mul]
  rw [← mul_assoc]; congr 1; field_simp [hm0]
/-- Bridge: `empSkew Ttilde = skewMatrix (empReturnVec Ttilde) (unifFinMeasure m)`. -/
theorem empSkew_eq_skewMatrix {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ) :
    empSkew Ttilde = skewMatrix (empReturnVec Ttilde) (unifFinMeasure m) := by
  ext ij k; simp [empSkew_apply, skewMatrix_apply, integral_unifFinMeasure, one_div]
/-- Bridge: `empKurt Ttilde = kurtMatrix (empReturnVec Ttilde) (unifFinMeasure m)`. -/
theorem empKurt_eq_kurtMatrix {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ) :
    empKurt Ttilde = kurtMatrix (empReturnVec Ttilde) (unifFinMeasure m) := by
  ext ij kl; simp [empKurt_apply, kurtMatrix_apply, integral_unifFinMeasure, one_div]

/-- Positive semidefiniteness of `empCov Ttilde` for `2 ≤ m`. -/
theorem empCov_posSemidef {n m : ℕ} (hm : 2 ≤ m) (Ttilde : Fin n → Fin m → ℝ) :
    (empCov Ttilde).PosSemidef := by
  have hcov := covMatrix_posSemidef (memLp_empReturnVec (by omega) Ttilde 2)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, empCov_apply]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  · rw [empCov_eq_smul_covMatrix hm Ttilde]
    simpa [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_nonneg (div_nonneg (by positivity) (by linarith)) (hcov.dotProduct_mulVec_nonneg x)
/-- Positive semidefiniteness of `empKurt Ttilde` for `0 < m`. -/
theorem empKurt_posSemidef {n m : ℕ} (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    (empKurt Ttilde).PosSemidef :=
  empKurt_eq_kurtMatrix Ttilde ▸ kurtMatrix_posSemidef (memLp_empReturnVec hm Ttilde 4)

private lemma inner_empReturnVec_eq_sum {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ)
    (p : Fin m) (w : EuclideanSpace ℝ (Fin n)) :
    ⟪empReturnVec Ttilde p, w⟫ = ∑ i : Fin n, empCentered Ttilde i p * w i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, empReturnVec_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Empirical simplex bounds (`MVSK.tex:899`): for `w ∈ portfolioSimplex n` and `p : Fin m`,
`⟪empReturnVec Ttilde p, w⟫ ∈ [empSimplexMin Ttilde, empSimplexMax Ttilde]`. -/
theorem inner_empReturnVec_mem_Icc_simplex {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ portfolioSimplex n) (p : Fin m) :
    ⟪empReturnVec Ttilde p, w⟫ ∈ Set.Icc (empSimplexMin Ttilde) (empSimplexMax Ttilde) := by
  rw [inner_empReturnVec_eq_sum]
  have hle : ∀ i : Fin n, empSimplexMin Ttilde ≤ empCentered Ttilde i p ∧
      empCentered Ttilde i p ≤ empSimplexMax Ttilde := fun i ↦ by
    have hnm : 0 < n ∧ 0 < m := ⟨i.isLt.trans_le' (Nat.zero_le _), p.isLt.trans_le' (Nat.zero_le _)⟩
    simp only [empSimplexMin, empSimplexMax, hnm, and_self, ↓reduceDIte]
    exact ⟨Finset.inf'_le (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2)
      (Finset.mem_univ (i, p)), Finset.le_sup'
      (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2) (Finset.mem_univ (i, p))⟩
  exact ⟨by simpa [← Finset.mul_sum, hw.2] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_right (hle i).1 (hw.1 i), by
    simpa [← Finset.mul_sum, hw.2] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_right (hle i).2 (hw.1 i)⟩

private lemma mem_portfolioSimplex_single {n : ℕ} (i : Fin n) :
    (WithLp.toLp 2 (Pi.single i (1 : ℝ))) ∈ portfolioSimplex n :=
  ⟨fun j ↦ by by_cases hj : j = i <;> simp [hj], by simp⟩
private lemma inner_empReturnVec_single {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ)
    (p : Fin m) (i : Fin n) :
    ⟪empReturnVec Ttilde p, WithLp.toLp 2 (Pi.single i (1 : ℝ))⟫ = empCentered Ttilde i p := by
  rw [inner_empReturnVec_eq_sum]; simp [Pi.single_apply]

/-- Attainment of `empSimplexMax` at a simplex vertex `e_i` when `0 < n` and `0 < m`. -/
theorem exists_mem_portfolioSimplex_inner_eq_empSimplexMax {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    ∃ (p : Fin m) (i : Fin n),
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      w ∈ portfolioSimplex n ∧ ⟪empReturnVec Ttilde p, w⟫ = empSimplexMax Ttilde := by
  obtain ⟨⟨i, p⟩, -, hip⟩ := Finset.exists_mem_eq_sup' ⟨(⟨0, hn⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2)
  refine ⟨p, i, mem_portfolioSimplex_single i, ?_⟩
  rw [inner_empReturnVec_single]; simp only [empSimplexMax, hn, hm, and_self, ↓reduceDIte]
  exact hip.symm

/-- Attainment of `empSimplexMin` at a simplex vertex `e_i` when `0 < n` and `0 < m`. -/
theorem exists_mem_portfolioSimplex_inner_eq_empSimplexMin {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    ∃ (p : Fin m) (i : Fin n),
      let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      w ∈ portfolioSimplex n ∧ ⟪empReturnVec Ttilde p, w⟫ = empSimplexMin Ttilde := by
  obtain ⟨⟨i, p⟩, -, hip⟩ := Finset.exists_mem_eq_inf' ⟨(⟨0, hn⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
    (fun ip : Fin n × Fin m ↦ empCentered Ttilde ip.1 ip.2)
  refine ⟨p, i, mem_portfolioSimplex_single i, ?_⟩
  rw [inner_empReturnVec_single]; simp only [empSimplexMin, hn, hm, and_self, ↓reduceDIte]
  exact hip.symm

/-- Empirical cube bounds (`MVSK.tex:901`): for `w ∈ portfolioCube n` and `p : Fin m`,
`⟪empReturnVec Ttilde p, w⟫ ∈ [empCubeMin Ttilde, empCubeMax Ttilde]`. -/
theorem inner_empReturnVec_mem_Icc_cube {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ portfolioCube n) (p : Fin m) :
    ⟪empReturnVec Ttilde p, w⟫ ∈ Set.Icc (empCubeMin Ttilde) (empCubeMax Ttilde) := by
  have hm : 0 < m := p.isLt.trans_le' (Nat.zero_le _)
  refine abs_le.mp ?_
  rw [inner_empReturnVec_eq_sum]; simp only [empCubeMax, hm, ↓reduceDIte]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.le_sup' (fun q : Fin m ↦ ∑ i : Fin n, |empCentered Ttilde i q|) (Finset.mem_univ p)))
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mem_portfolioCube_iff_abs.mp hw i)

private lemma mem_portfolioCube_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {a b : ℝ} (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) :
    (WithLp.toLp 2 fun i ↦ if P i then a else b) ∈ portfolioCube n := fun i ↦ by
  change (if P i then a else b) ∈ Set.Icc (-1) 1; split_ifs <;> assumption

private lemma inner_empReturnVec_sign {n m : ℕ} (Ttilde : Fin n → Fin m → ℝ) (p : Fin m)
    (s : ℝ) : ⟪empReturnVec Ttilde p,
      WithLp.toLp 2 fun i ↦ if 0 ≤ empCentered Ttilde i p then s else -s⟫ =
      s * ∑ i : Fin n, |empCentered Ttilde i p| := by
  rw [inner_empReturnVec_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change empCentered Ttilde i p * (if 0 ≤ empCentered Ttilde i p then s else -s) =
    s * |empCentered Ttilde i p|
  split_ifs with h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg (lt_of_not_ge h)]] <;> ring

/-- Attainment of `empCubeMax` at `w_i = sign(T_{i,p})` when `0 < m`. -/
theorem exists_mem_portfolioCube_inner_eq_empCubeMax {n m : ℕ}
    (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    ∃ p : Fin m,
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if 0 ≤ empCentered Ttilde i p then 1 else -1
      w ∈ portfolioCube n ∧ ⟪empReturnVec Ttilde p, w⟫ = empCubeMax Ttilde := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun q : Fin m ↦ ∑ i : Fin n, |empCentered Ttilde i q|)
  refine ⟨p, mem_portfolioCube_ite _ (by norm_num) (by norm_num), ?_⟩
  rw [inner_empReturnVec_sign, one_mul]; simp only [empCubeMax, hm, ↓reduceDIte]; exact hp.symm

/-- Attainment of `empCubeMin` at `w_i = -sign(T_{i,p})` when `0 < m`. -/
theorem exists_mem_portfolioCube_inner_eq_empCubeMin {n m : ℕ}
    (hm : 0 < m) (Ttilde : Fin n → Fin m → ℝ) :
    ∃ p : Fin m,
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦ if 0 ≤ empCentered Ttilde i p then -1 else 1
      w ∈ portfolioCube n ∧ ⟪empReturnVec Ttilde p, w⟫ = empCubeMin Ttilde := by
  obtain ⟨p, _, hp⟩ := exists_mem_portfolioCube_inner_eq_empCubeMax (n := n) hm Ttilde
  refine ⟨p, mem_portfolioCube_ite _ (by norm_num) (by norm_num), ?_⟩
  have hneg : (WithLp.toLp 2 fun i ↦ if 0 ≤ empCentered Ttilde i p then (-1 : ℝ) else 1) =
      WithLp.toLp 2 fun i ↦ if 0 ≤ empCentered Ttilde i p then (-1 : ℝ) else -(-1 : ℝ) := by simp
  rw [hneg, inner_empReturnVec_sign, empCubeMin, ← hp, inner_empReturnVec_sign]; ring

end EmpiricalMoments

/-! ### 2. Uniform Simplex Grid, Bijection, Cardinality, and Erratum 5 -/

section SimplexGrid

/-- Weak 4-compositions of `s` in `ℕ^4`. -/
@[expose] def compGrid4 (s : ℕ) : Finset (Fin 4 → ℕ) :=
  (Fintype.piFinset fun _ : Fin 4 ↦ Finset.range (s + 1)).filter fun c ↦ ∑ i : Fin 4, c i = s

private lemma mem_compGrid4_iff {s : ℕ} {c : Fin 4 → ℕ} :
    c ∈ compGrid4 s ↔ ∑ i : Fin 4, c i = s := by
  simp only [compGrid4, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h i; have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i); omega

/-- Uniform grid `Δ^4_{[s]} = {λ ∈ {0, 1/s, ..., 1}^4 ∩ Δ^4}` (`MVSK.tex:914`). -/
@[expose] noncomputable def simplexGrid4 (s : ℕ) : Finset (Fin 4 → ℝ) :=
  (compGrid4 s).image fun (c : Fin 4 → ℕ) (i : Fin 4) ↦ (c i : ℝ) / (s : ℝ)
/-- Membership characterization for `simplexGrid4`. -/
theorem mem_simplexGrid4_iff {s : ℕ} {lam : Fin 4 → ℝ} : lam ∈ simplexGrid4 s ↔
    ∃ c : Fin 4 → ℕ, (∀ i, c i ≤ s) ∧ (∑ i : Fin 4, c i = s) ∧
      lam = fun i ↦ (c i : ℝ) / (s : ℝ) := by
  simp only [simplexGrid4, Finset.mem_image, mem_compGrid4_iff]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, fun i ↦ ?_, hc, h.symm⟩, fun ⟨c, _, hc, h⟩ ↦ ⟨c, hc, h.symm⟩⟩
  have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c j)) (Finset.mem_univ i); omega

/-- Every point of `simplexGrid4 s` (`0 < s`) lies in `Multiobjective.stdSimplexSet 4`. -/
theorem simplexGrid4_subset_stdSimplexSet {s : ℕ} (hs : 0 < s) {lam : Fin 4 → ℝ}
    (hlam : lam ∈ simplexGrid4 s) : lam ∈ Multiobjective.stdSimplexSet 4 := by
  obtain ⟨c, -, hsum, rfl⟩ := mem_simplexGrid4_iff.mp hlam
  refine ⟨fun i ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum]; exact div_self (Nat.cast_ne_zero.mpr hs.ne')

/-- Reduced 3D uniform grid `\hat{Δ}_{[s]} ⊆ ℝ^3` (`MVSK.tex:915`). -/
@[expose] noncomputable def hatDeltaGrid (s : ℕ) : Finset (Fin 3 → ℝ) :=
  (simplexGrid4 s).image fun (lam : Fin 4 → ℝ) (i : Fin 3) ↦ lam i.succ

private lemma mem_simplexGrid4_zero {lam : Fin 4 → ℝ} (h : lam ∈ simplexGrid4 0) : lam = 0 := by
  obtain ⟨c, hle, -, rfl⟩ := mem_simplexGrid4_iff.mp h; ext i; simp [Nat.le_zero.mp (hle i)]

private lemma simplexGrid4_head {s : ℕ} (hs : 0 < s) {lam : Fin 4 → ℝ}
    (h : lam ∈ simplexGrid4 s) : lam 0 = 1 - ∑ i : Fin 3, lam i.succ := by
  have hsum := (simplexGrid4_subset_stdSimplexSet hs h).2; rw [Fin.sum_univ_succ] at hsum; linarith

private lemma projSucc_injOn_simplexGrid4 (s : ℕ) :
    Set.InjOn (fun (lam : Fin 4 → ℝ) (i : Fin 3) ↦ lam i.succ)
      (simplexGrid4 s : Set (Fin 4 → ℝ)) := by
  intro lam₁ h₁ lam₂ h₂ heq
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [mem_simplexGrid4_zero h₁, mem_simplexGrid4_zero h₂]
  · have hsucc : ∀ i : Fin 3, lam₁ i.succ = lam₂ i.succ := fun i ↦ congr_fun heq i
    have h0 : lam₁ 0 = lam₂ 0 := by
      rw [simplexGrid4_head hs h₁, simplexGrid4_head hs h₂]; simp_rw [hsucc]
    exact funext (Fin.cases h0 hsucc)

/-- Explicit bijection `simplexGrid4 s ≃ hatDeltaGrid s` (`MVSK.tex:918`). -/
@[expose] noncomputable def simplexGrid4EquivHatDeltaGrid (s : ℕ) :
    simplexGrid4 s ≃ hatDeltaGrid s where
  toFun lam := ⟨fun i ↦ lam.1 i.succ, Finset.mem_image_of_mem _ lam.2⟩
  invFun mu :=
    let lam : Fin 4 → ℝ := if s = 0 then 0 else Fin.cons (1 - ∑ i : Fin 3, mu.1 i) mu.1
    ⟨lam, by
      obtain ⟨lam₀, hlam₀, hmu⟩ := Finset.mem_image.mp mu.2
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simpa [lam, mem_simplexGrid4_zero hlam₀] using hlam₀
      · rwa [show lam = lam₀ from by
          simp only [lam, hs.ne', ↓reduceIte]
          exact funext (Fin.cases (by simp [simplexGrid4_head hs hlam₀, ← hmu])
            fun j ↦ by simp [← hmu])]⟩
  left_inv lam := Subtype.ext <| by
    dsimp only; rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [↓reduceIte, mem_simplexGrid4_zero lam.2]
    · simp only [hs.ne', ↓reduceIte]
      exact funext (Fin.cases (by simp [simplexGrid4_head hs lam.2]) fun _ ↦ rfl)
  right_inv mu := Subtype.ext <| by
    dsimp only; rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain ⟨lam₀, hlam₀, hmu⟩ := Finset.mem_image.mp mu.2
      simp only [↓reduceIte, ← hmu, mem_simplexGrid4_zero hlam₀]
    · simp only [hs.ne', ↓reduceIte]; rfl
/-- Evaluation of `simplexGrid4EquivHatDeltaGrid`. -/
@[simp] theorem simplexGrid4EquivHatDeltaGrid_apply (s : ℕ) (lam : simplexGrid4 s) (i : Fin 3) :
    (simplexGrid4EquivHatDeltaGrid s lam).1 i = lam.1 i.succ := rfl

private lemma eq_of_triple_eq {a b c a' b' c' : ℕ} (hab : a < b) (hbc : b < c)
    (hab' : a' < b') (hbc' : b' < c') (h : ({a, b, c} : Finset ℕ) = {a', b', c'}) :
    a = a' ∧ b = b' ∧ c = c' := by
  have ha : a ∈ ({a', b', c'} : Finset ℕ) := h ▸ by simp
  have hb : b ∈ ({a', b', c'} : Finset ℕ) := h ▸ by simp
  have hc : c ∈ ({a', b', c'} : Finset ℕ) := h ▸ by simp
  have ha' : a' ∈ ({a, b, c} : Finset ℕ) := h.symm ▸ by simp
  have hc' : c' ∈ ({a, b, c} : Finset ℕ) := h.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc ha' hc'; omega
private lemma card_compGrid4 (s : ℕ) : (compGrid4 s).card = (s + 3).choose 3 := by
  rw [← Finset.card_range (s + 3), ← Finset.card_powersetCard 3 (Finset.range (s + 3))]
  refine Finset.card_bij
    (fun c _ ↦ ({c 0, c 0 + c 1 + 1, c 0 + c 1 + c 2 + 2} : Finset ℕ)) ?_ ?_ ?_
  · intro c hc; rw [mem_compGrid4_iff, Fin.sum_univ_four] at hc; rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; rcases hx with rfl | rfl | rfl <;> omega
  · intro c₁ hc₁ c₂ hc₂ heq; rw [mem_compGrid4_iff, Fin.sum_univ_four] at hc₁ hc₂
    obtain ⟨h0, h1, h2⟩ := eq_of_triple_eq (by omega) (by omega) (by omega) (by omega) heq
    have hc1 : c₁ 1 = c₂ 1 := by omega
    have hc2 : c₁ 2 = c₂ 2 := by omega
    have hc3 : c₁ 3 = c₂ 3 := by omega
    ext i; fin_cases i <;> assumption
  · intro A hA; rw [Finset.mem_powersetCard] at hA; obtain ⟨hA_sub, hA_card⟩ := hA
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA_card
    let a₀ := min x (min y z); let a₂ := max x (max y z); let a₁ := x + y + z - a₀ - a₂
    have ha₂_lt : a₂ < s + 3 := Finset.mem_range.mp (hA_sub (by
      simp only [a₂, Finset.mem_insert, Finset.mem_singleton]; omega))
    let c : Fin 4 → ℕ := ![a₀, a₁ - a₀ - 1, a₂ - a₁ - 1, s + 2 - a₂]
    refine ⟨c, mem_compGrid4_iff.mpr (by rw [Fin.sum_univ_four]; simp [c]; omega), ?_⟩
    ext t; simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton]; omega

/-- Exact cardinality of `simplexGrid4 s` for `0 < s`: `|(simplexGrid4 s)| = C(s + 3, 3)`. -/
theorem card_simplexGrid4 {s : ℕ} (hs : 0 < s) : (simplexGrid4 s).card = (s + 3).choose 3 := by
  have hinj : Function.Injective (fun (c : Fin 4 → ℕ) (i : Fin 4) ↦ (c i : ℝ) / (s : ℝ)) := by
    intro c₁ c₂ h; ext i
    exact Nat.cast_injective ((div_left_inj₀ (Nat.cast_ne_zero.mpr hs.ne')).mp (congr_fun h i))
  rw [simplexGrid4, Finset.card_image_of_injective _ hinj, card_compGrid4]
/-- Exact cardinality of `hatDeltaGrid s` for `0 < s`: `|(hatDeltaGrid s)| = C(s + 3, 3)`. -/
theorem card_hatDeltaGrid {s : ℕ} (hs : 0 < s) : (hatDeltaGrid s).card = (s + 3).choose 3 := by
  rw [hatDeltaGrid, Finset.card_image_of_injOn (projSucc_injOn_simplexGrid4 s),
    card_simplexGrid4 hs]

/-- **Erratum 5 (`MVSK.tex:919`)**: at `s = 40`, `|(hatDeltaGrid 40)| = C(43, 3) = 12341`. -/
theorem card_hatDeltaGrid_40 : (hatDeltaGrid 40).card = 12341 := by
  rw [card_hatDeltaGrid (by decide)]; decide
/-- **Erratum 5 (`MVSK.tex:919`)**: `|(hatDeltaGrid 40)| ≠ 11480`. -/
theorem card_hatDeltaGrid_40_ne_11480 : (hatDeltaGrid 40).card ≠ 11480 := by
  rw [card_hatDeltaGrid_40]; decide
/-- **Erratum 5 (`MVSK.tex:919`)**: `11480 = C(42, 3)` is the cardinality for `s = 39`. -/
theorem card_hatDeltaGrid_39 : (hatDeltaGrid 39).card = 11480 := by
  rw [card_hatDeltaGrid (by decide)]; decide

/-- Strictly positive grid weights `lam ∈ simplexGrid4 s` (`∀ i, 0 < lam i`) lie in
`stdSimplexSet 4` and yield Pareto-optimal minimizers on `portfolioSimplex n` (`MVSK.tex:926`). -/
theorem gridPosMinimizer_paretoOptimal {Ω : Type*} [MeasurableSpace Ω] {n s : ℕ}
    {M : EuclideanSpace ℝ (Fin n)} {R : Ω → EuclideanSpace ℝ (Fin n)} {μ : Measure Ω}
    {lam : Fin 4 → ℝ} {wStar : EuclideanSpace ℝ (Fin n)}
    (hgrid : lam ∈ simplexGrid4 s) (hpos : ∀ i, 0 < lam i) (hwStar : wStar ∈ portfolioSimplex n)
    (hmin : IsMinOn (scalarizedMvsk M R μ lam) (portfolioSimplex n) wStar) :
    lam ∈ Multiobjective.stdSimplexSet 4 ∧ MvskParetoOptimal (portfolioSimplex n) M R μ wStar := by
  have hs : 0 < s := by
    by_contra h0; have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0; subst hs0
    obtain ⟨c, -, -, rfl⟩ := mem_simplexGrid4_iff.mp hgrid; have := hpos 0; simp at this
  exact ⟨simplexGrid4_subset_stdSimplexSet hs hgrid,
    scalarizedMvsk_neat_of_pos (portfolioSimplex n) M R μ hpos wStar hwStar hmin⟩

end SimplexGrid

/-! ### 3. Objective Rescaling, Aggregate Score, and η-Superior Trade-Offs -/

section ObjectiveRescaling

section RawObj
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (M : EuclideanSpace ℝ (Fin n))
  (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) (w : EuclideanSpace ℝ (Fin n))

/-- Unoriented raw MVSK objective vector `(f_1, f_2, f_3, f_4)` (`MVSK.tex:939-952`). -/
@[expose] noncomputable def mvskRawObj : Fin 4 → ℝ :=
  ![meanObj M w, momentObj R μ 2 w, momentObj R μ 3 w, momentObj R μ 4 w]
/-- Coordinate `0` of `mvskRawObj` equals `meanObj M w`. -/
@[simp] theorem mvskRawObj_zero : mvskRawObj M R μ w 0 = meanObj M w := rfl
/-- Coordinate `1` of `mvskRawObj` equals `momentObj R μ 2 w`. -/
@[simp] theorem mvskRawObj_one : mvskRawObj M R μ w 1 = momentObj R μ 2 w := rfl
/-- Coordinate `2` of `mvskRawObj` equals `momentObj R μ 3 w`. -/
@[simp] theorem mvskRawObj_two : mvskRawObj M R μ w 2 = momentObj R μ 3 w := rfl
/-- Coordinate `3` of `mvskRawObj` equals `momentObj R μ 4 w`. -/
@[simp] theorem mvskRawObj_three : mvskRawObj M R μ w 3 = momentObj R μ 4 w := rfl
end RawObj

/-- Maximum value `f_i^{max}` over finite `W` (`MVSK.tex:949`), `0` if `W = ∅`. -/
@[expose] noncomputable def objMax {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if hW : W.Nonempty then W.sup' hW (fun w ↦ f w i) else 0
/-- Minimum value `f_i^{min}` over finite `W` (`MVSK.tex:949`), `0` if `W = ∅`. -/
@[expose] noncomputable def objMin {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if hW : W.Nonempty then W.inf' hW (fun w ↦ f w i) else 0

/-- Any `w ∈ W` satisfies `objMin W f i ≤ f w i ≤ objMax W f i`. -/
theorem f_mem_Icc_objMin_objMax {U : Type*} {W : Finset U} (f : U → Fin 4 → ℝ)
    (i : Fin 4) {w : U} (hw : w ∈ W) : f w i ∈ Set.Icc (objMin W f i) (objMax W f i) := by
  have hW : W.Nonempty := ⟨w, hw⟩; simp only [Set.mem_Icc, objMin, objMax, hW, ↓reduceDIte]
  exact ⟨Finset.inf'_le (fun u ↦ f u i) hw, Finset.le_sup' (fun u ↦ f u i) hw⟩

/-- Linearly rescaled objective score in `[0, 1]` (`MVSK.tex:939-946`), mapping larger `f_1, f_3`
(`i ∈ {0, 2}`) and smaller `f_2, f_4` (`i ∈ {1, 3}`) closer to `1`. -/
@[expose] noncomputable def scaledObj {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ)
    (i : Fin 4) (w : U) : ℝ :=
  let m := objMin W f i; let M := objMax W f i
  if i = 0 ∨ i = 2 then (f w i - m) / (M - m) else 1 - (f w i - m) / (M - m)
/-- Aggregate portfolio score `∑ i : Fin 4, scaledObj W f i w` (`MVSK.tex:957`). -/
@[expose] noncomputable def aggScore {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) (w : U) : ℝ :=
  ∑ i : Fin 4, scaledObj W f i w
/-- Maximum aggregate score `max_{w ∈ W} aggScore W f w` (`MVSK.tex:961`), `0` if `W = ∅`. -/
@[expose] noncomputable def maxAggScore {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) : ℝ :=
  if hW : W.Nonempty then W.sup' hW (aggScore W f) else 0

/-- Set `W^{η}` of portfolios with `η`-superior trade-off (`MVSK.tex:961`). -/
noncomputable def etaSuperiorSet {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) (η : ℝ) :
    Finset U := by
  classical exact W.filter fun w ↦ (1 - η) * maxAggScore W f ≤ aggScore W f w
/-- Membership characterization for `etaSuperiorSet`. -/
@[simp] theorem mem_etaSuperiorSet_iff {U : Type*} {W : Finset U} {f : U → Fin 4 → ℝ}
    {η : ℝ} {w : U} :
    w ∈ etaSuperiorSet W f η ↔ w ∈ W ∧ (1 - η) * maxAggScore W f ≤ aggScore W f w := by
  classical simp [etaSuperiorSet]
/-- Set `F^{η}` of aggregate scores of `η`-superior portfolios (`MVSK.tex:965`). -/
noncomputable def etaSuperiorScores {U : Type*} (W : Finset U) (f : U → Fin 4 → ℝ) (η : ℝ) :
    Finset ℝ := by
  classical exact (etaSuperiorSet W f η).image (aggScore W f)
/-- Membership characterization for `etaSuperiorScores`. -/
@[simp] theorem mem_etaSuperiorScores_iff {U : Type*} {W : Finset U} {f : U → Fin 4 → ℝ}
    {η s : ℝ} : s ∈ etaSuperiorScores W f η ↔
      ∃ w ∈ W, (1 - η) * maxAggScore W f ≤ aggScore W f w ∧ aggScore W f w = s := by
  classical simp [etaSuperiorScores, and_assoc]

/-- When `w ∈ W` and `objMin W f i < objMax W f i`, `scaledObj W f i w ∈ [0, 1]` (`MVSK.tex:951`).
-/
theorem scaledObj_mem_Icc {U : Type*} {W : Finset U} {f : U → Fin 4 → ℝ} {i : Fin 4} {w : U}
    (hw : w ∈ W) (hlt : objMin W f i < objMax W f i) :
    scaledObj W f i w ∈ Set.Icc (0 : ℝ) 1 := by
  have ⟨hmin, hmax⟩ := f_mem_Icc_objMin_objMax f i hw
  have hden : 0 < objMax W f i - objMin W f i := sub_pos.mpr hlt
  have hq0 := div_nonneg (sub_nonneg.mpr hmin) hden.le
  have hq1 := (div_le_one hden).mpr (sub_le_sub_right hmax (objMin W f i))
  dsimp only [scaledObj]; split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- When `w ∈ W` and `∀ i, objMin W f i < objMax W f i`, `aggScore W f w ∈ [0, 4]`
(`MVSK.tex:957`). -/
theorem aggScore_mem_Icc {U : Type*} {W : Finset U} {f : U → Fin 4 → ℝ} {w : U}
    (hw : w ∈ W) (hlt : ∀ i, objMin W f i < objMax W f i) :
    aggScore W f w ∈ Set.Icc (0 : ℝ) 4 := by
  have hc : ∀ i : Fin 4, scaledObj W f i w ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ scaledObj_mem_Icc hw (hlt i)
  exact ⟨Finset.sum_nonneg fun i _ ↦ (hc i).1,
    (Finset.sum_le_sum fun i _ ↦ (hc i).2).trans_eq (by norm_num)⟩

/-- Any `s ∈ etaSuperiorScores W f η` lies in `[(1 - η) * maxAggScore W f, maxAggScore W f]` and
`[0, 4]` (`MVSK.tex:957,965`). -/
theorem mem_etaSuperiorScores_bounds {U : Type*} {W : Finset U} {f : U → Fin 4 → ℝ} {η s : ℝ}
    (hlt : ∀ i, objMin W f i < objMax W f i) (hs : s ∈ etaSuperiorScores W f η) :
    s ∈ Set.Icc ((1 - η) * maxAggScore W f) (maxAggScore W f) ∧ s ∈ Set.Icc (0 : ℝ) 4 := by
  obtain ⟨w, hw, hlow, rfl⟩ := mem_etaSuperiorScores_iff.mp hs; have hW : W.Nonempty := ⟨w, hw⟩
  have hmax : aggScore W f w ≤ maxAggScore W f := by
    simp only [maxAggScore, hW, ↓reduceDIte]; exact Finset.le_sup' (aggScore W f) hw
  exact ⟨⟨hlow, hmax⟩, aggScore_mem_Icc hw hlt⟩

end ObjectiveRescaling

/-! ### 4. Minkowski Scalarization and Positive-Interior Signomial Reformulation -/

section MinkowskiAndSignomial

/-- Minkowski distance scalarization `∑ i, |f x i - fStar i| ^ lam i` (Eq. (6),
`MVSK.tex:259`). -/
@[expose] noncomputable def minkowskiScalarization {U ι : Type*} [Fintype ι] (f : U → ι → ℝ)
    (fStar lam : ι → ℝ) (x : U) : ℝ := ∑ i : ι, |f x i - fStar i| ^ lam i
/-- Evaluation of `minkowskiScalarization`. -/
@[simp] theorem minkowskiScalarization_apply {U ι : Type*} [Fintype ι] (f : U → ι → ℝ)
    (fStar lam : ι → ℝ) (x : U) :
    minkowskiScalarization f fStar lam x = ∑ i : ι, |f x i - fStar i| ^ lam i := rfl

/-- Neatness of Minkowski distance scalarization (`MVSK.tex:1266`): when `∀ i, 0 < lam i` and
`fStar` lower-bounds `f` on `S`, any minimizer on `S` is `Multiobjective.IsEfficient S f`. -/
theorem minkowskiScalarization_isNeat_of_pos {U ι : Type*} [Fintype ι] {S : Set U}
    {f : U → ι → ℝ} {fStar lam : ι → ℝ} {xStar : U} (hxStar : xStar ∈ S)
    (hlam : ∀ i, 0 < lam i) (hbound : ∀ x ∈ S, ∀ i, fStar i ≤ f x i)
    (hmin : IsMinOn (minkowskiScalarization f fStar lam) S xStar) :
    Multiobjective.IsEfficient S f xStar := by
  refine ⟨hxStar, fun y hy hlt ↦ ?_⟩; obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  refine not_lt_of_ge (hmin hy) (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
  · have hnn := sub_nonneg.mpr (hbound y hy i)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (hbound xStar hxStar i))]
    exact Real.rpow_le_rpow hnn (sub_le_sub_right (hle i) _) (hlam i).le
  · have hnn := sub_nonneg.mpr (hbound y hy i₀)
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr (hbound xStar hxStar i₀))]
    exact Real.rpow_lt_rpow hnn (sub_lt_sub_right hi₀ _) (hlam i₀)

/-- Strictly positive interior `{w ∈ portfolioSimplex n | ∀ i, 0 < w i}` (`MVSK.tex:1255`). -/
@[expose] def posPortfolioSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}
/-- Membership characterization for `posPortfolioSimplex`. -/
@[simp] theorem mem_posPortfolioSimplex_iff {n : ℕ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ posPortfolioSimplex n ↔ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 := Iff.rfl
/-- Inclusion `posPortfolioSimplex n ⊆ portfolioSimplex n`. -/
theorem posPortfolioSimplex_subset_portfolioSimplex (n : ℕ) :
    posPortfolioSimplex n ⊆ portfolioSimplex n := fun _ hw ↦ ⟨fun i ↦ (hw.1 i).le, hw.2⟩
/-- `posPortfolioSimplex n` is nonempty if and only if `0 < n`. -/
theorem posPortfolioSimplex_nonempty_iff {n : ℕ} : (posPortfolioSimplex n).Nonempty ↔ 0 < n := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hn ↦ ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / (n : ℝ)),
    fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr hn), by simp [Nat.cast_ne_zero.mpr hn.ne']⟩⟩
  by_contra h0; have hs := hw.2; simp [Nat.eq_zero_of_not_pos h0] at hs

/-- Log-coordinate portfolio manifold `{u | ∑ i, exp (u i) = 1}` (`MVSK.tex:1259`). -/
@[expose] noncomputable def logPortfolioSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∑ i, Real.exp (u i) = 1}
/-- Membership characterization for `logPortfolioSet`. -/
@[simp] theorem mem_logPortfolioSet_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ logPortfolioSet n ↔ ∑ i, Real.exp (u i) = 1 := Iff.rfl

/-- Exponential-logarithm bijection `logPortfolioSet n ≃ posPortfolioSimplex n`
(`MVSK.tex:1255-1259`). -/
@[expose] noncomputable def expPortfolioEquiv (n : ℕ) :
    logPortfolioSet n ≃ posPortfolioSimplex n where
  toFun u := ⟨WithLp.toLp 2 (fun i ↦ Real.exp (u.1 i)), fun i ↦ Real.exp_pos (u.1 i), u.2⟩
  invFun w := ⟨WithLp.toLp 2 (fun i ↦ Real.log (w.1 i)), by
    simpa using (Finset.sum_congr rfl fun i _ ↦ Real.exp_log (w.2.1 i)).trans w.2.2⟩
  left_inv u := by apply Subtype.ext; ext i; simp [Real.log_exp]
  right_inv w := by apply Subtype.ext; ext i; simp [Real.exp_log (w.2.1 i)]
/-- Coordinate evaluation of `expPortfolioEquiv`. -/
@[simp] theorem expPortfolioEquiv_apply_coord (n : ℕ) (u : logPortfolioSet n) (i : Fin n) :
    (expPortfolioEquiv n u).1 i = Real.exp (u.1 i) := rfl
/-- Coordinate evaluation of `(expPortfolioEquiv n).symm`. -/
@[simp] theorem expPortfolioEquiv_symm_apply_coord (n : ℕ) (w : posPortfolioSimplex n) (i : Fin n) :
    ((expPortfolioEquiv n).symm w).1 i = Real.log (w.1 i) := rfl

private lemma abs_sub_eq_of_signed {k : ℕ} {a b e : ℝ} (he : 0 < e)
    (h : e = (-1 : ℝ) ^ (k + 1) * a + (-1 : ℝ) ^ k * b) : |a - b| = e := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, pow_succ, hk.neg_one_pow] at h
    rw [← abs_neg, neg_sub, show b - a = e by linarith, abs_of_pos he]
  · rw [hk.neg_one_pow, pow_succ, hk.neg_one_pow] at h
    rw [show a - b = e by linarith, abs_of_pos he]

/-- General signomial-Minkowski objective identity (`MVSK.tex:1255-1261`). -/
theorem signomial_minkowski_identity_of_eq {n : ℕ} {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ (Fin n) → ι → ℝ) (fStar lam v : ι → ℝ) (u : logPortfolioSet n)
    (hv : ∀ k, Real.exp (v k) = f (expPortfolioEquiv n u).1 k - fStar k) :
    ∑ k : ι, Real.exp (lam k * v k) =
      minkowskiScalarization f fStar lam (expPortfolioEquiv n u).1 := by
  rw [minkowskiScalarization_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : 0 < f (expPortfolioEquiv n u).1 k - fStar k := by rw [← hv k]; exact Real.exp_pos _
  rw [abs_of_pos hpos, ← hv k, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]

/-- Signomial reformulation identity for the MVSK Minkowski scalarization (`MVSK.tex:1255-1261`):
under `w = exp(u) ∈ posPortfolioSimplex n` and `exp(v_k) = (-1)^{k+1} f_{raw,k}(w) + (-1)^k f_k^*`,
`∑ k, exp(λ_k v_k)` equals `minkowskiScalarization (mvskRawObj M R μ) rawStar lam w`. -/
theorem signomial_minkowski_identity {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (rawStar lam v : Fin 4 → ℝ) (u : logPortfolioSet n)
    (hv : ∀ k : Fin 4, Real.exp (v k) =
      (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ (expPortfolioEquiv n u).1 k +
        (-1 : ℝ) ^ k.1 * rawStar k) :
    ∑ k : Fin 4, Real.exp (lam k * v k) =
      minkowskiScalarization (mvskRawObj M R μ) rawStar lam (expPortfolioEquiv n u).1 := by
  rw [minkowskiScalarization_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : 0 < Real.exp (v k) := Real.exp_pos (v k)
  rw [abs_sub_eq_of_signed hpos (hv k), Real.rpow_def_of_pos hpos, Real.log_exp, mul_comm]

/-- Relating oriented minimization objectives `mvskMinObj` to raw objectives `mvskRawObj`:
`mvskMinObj M R μ w k = (-1)^(k+1) * mvskRawObj M R μ w k`. -/
theorem mvskMinObj_apply_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (w : EuclideanSpace ℝ (Fin n)) (k : Fin 4) :
    mvskMinObj M R μ w k = (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ w k := by
  fin_cases k <;> simp [mvskRawObj] <;> norm_num

/-- Literal utopia value `f_k^* := inf_{w ∈ S} (-1)^k f_k(w)` (`MVSK.tex:1255`, 1-based),
missing the outer `(-1)^k` factor for maximized objectives `k ∈ {0, 2}`. -/
@[expose] noncomputable def mvskRawIdealLiteral {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (k : Fin 4) : ℝ :=
  sInf ((fun w ↦ (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ w k) '' S)

/-- **Erratum 6 (`MVSK.tex:1255,1260`)**: under the literal definition `mvskRawIdealLiteral`
(omitting outer `(-1)^k`), on `n = 2`, `M = (1, 1)`, `R = 0`, `μ = (1/2) • Measure.count` on
`Fin 2`, we have `mvskRawIdealLiteral M R μ (portfolioSimplex 2) 0 = -1` and the literal
`MVSK.tex:1260` right-hand side equals `-2 < 0` on every `w ∈ portfolioSimplex 2`, making the
literal signomial equality infeasible. -/
theorem signomial_literal_ideal_infeasible_counterexample :
    let M : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let R : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    mvskRawIdealLiteral M R μ (portfolioSimplex 2) 0 = -1 ∧
      (∀ w ∈ portfolioSimplex 2,
        (-1 : ℝ) ^ ((0 : Fin 4).1 + 1) * mvskRawObj M R μ w 0 +
          (-1 : ℝ) ^ (0 : Fin 4).1 * mvskRawIdealLiteral M R μ (portfolioSimplex 2) 0 = -2) ∧
      ¬ ∃ (u : logPortfolioSet 2) (v : Fin 4 → ℝ),
        ∀ k : Fin 4, Real.exp (v k) =
          (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ (expPortfolioEquiv 2 u).1 k +
            (-1 : ℝ) ^ k.1 * mvskRawIdealLiteral M R μ (portfolioSimplex 2) k := by
  intro M R μ
  have hmean : ∀ w ∈ portfolioSimplex 2, mvskRawObj M R μ w 0 = 1 := fun w hw ↦ by
    rw [mvskRawObj_zero, meanObj_eq_sum, Fin.sum_univ_two]
    have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw.2
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact hsum
  have himg : ((fun w ↦ (-1 : ℝ) ^ ((0 : Fin 4).1 + 1) * mvskRawObj M R μ w 0) ''
      portfolioSimplex 2) = {-1} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      simp only [Set.mem_singleton_iff, hmean w hw]
      norm_num
    · rintro rfl
      let wh : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
      have hwh : wh ∈ portfolioSimplex 2 :=
        ⟨fun i ↦ by fin_cases i <;> norm_num [wh], by simp [Fin.sum_univ_two, wh]; norm_num⟩
      refine ⟨wh, hwh, ?_⟩
      dsimp only
      rw [hmean wh hwh]
      norm_num
  have hid : mvskRawIdealLiteral M R μ (portfolioSimplex 2) 0 = -1 := by
    rw [mvskRawIdealLiteral, himg, csInf_singleton]
  refine ⟨hid, fun w hw ↦ ?_, ?_⟩
  · rw [hid, hmean w hw]
    norm_num
  · rintro ⟨u, v, hv⟩
    have hw : (expPortfolioEquiv 2 u).1 ∈ portfolioSimplex 2 :=
      posPortfolioSimplex_subset_portfolioSimplex 2 (expPortfolioEquiv 2 u).2
    have h0 := hv 0
    rw [hid, hmean _ hw] at h0
    have hpos : (0 : ℝ) < Real.exp (v 0) := Real.exp_pos _
    norm_num at h0
    linarith

/-- Oriented ideal (utopia) value `inf_{w ∈ S} mvskMinObj M R μ w k` for minimization. -/
@[expose] noncomputable def mvskIdeal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (k : Fin 4) : ℝ :=
  sInf ((fun w ↦ mvskMinObj M R μ w k) '' S)

/-- Repaired raw utopia value `(-1)^k * inf_{w ∈ S} (-1)^k f_k(w)` (`MVSK.tex:1255`, 1-based). -/
@[expose] noncomputable def mvskRawIdeal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (k : Fin 4) : ℝ :=
  (-1 : ℝ) ^ (k.1 + 1) * mvskIdeal M R μ S k

/-- Algebraic bridge between the `MVSK.tex:1260` signomial RHS with `mvskRawIdeal` and
`mvskMinObj - mvskIdeal`. -/
theorem signomial_rhs_eq_sub_mvskIdeal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) (k : Fin 4) :
    (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ w k +
        (-1 : ℝ) ^ k.1 * mvskRawIdeal M R μ S k =
      mvskMinObj M R μ w k - mvskIdeal M R μ S k := by
  rw [mvskMinObj_apply_eq, mvskRawIdeal]
  fin_cases k <;> norm_num <;> ring

/-- Continuity of `mvskMinObj M R μ` under `MemLp R 2/3/4 μ`. -/
theorem continuous_mvskMinObj {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ) (hR3 : MemLp R 3 μ)
    (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n)) :
    Continuous (mvskMinObj M R μ) :=
  continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun w ↦
    (differentiableAt_mvskMinObj hR2 hR3 hR4 M w k).continuousAt

/-- Compactness implies boundedness below of each `mvskMinObj` coordinate image on `S`. -/
theorem bddBelow_mvskMinObj_image_of_isCompact {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) (k : Fin 4) :
    BddBelow ((fun w ↦ mvskMinObj M R μ w k) '' S) :=
  (hS.image ((continuous_apply k).comp (continuous_mvskMinObj hR2 hR3 hR4 M))).bddBelow

/-- Nonnegativity of the repaired `MVSK.tex:1260` signomial RHS on `portfolioSimplex n`. -/
theorem signomial_rhs_nonneg_of_mem_portfolioSimplex {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ portfolioSimplex n) (k : Fin 4) :
    0 ≤ (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ w k +
      (-1 : ℝ) ^ k.1 * mvskRawIdeal M R μ (portfolioSimplex n) k := by
  rw [signomial_rhs_eq_sub_mvskIdeal, sub_nonneg]
  exact csInf_le (bddBelow_mvskMinObj_image_of_isCompact hR2 hR3 hR4 M
    (isCompact_portfolioSimplex n) k) ⟨w, hw, rfl⟩

/-- Equality between Minkowski scalarizations in raw (`mvskRawObj`, `mvskRawIdeal`) and
minimization-oriented (`mvskMinObj`, `mvskIdeal`) coordinates. -/
theorem minkowskiScalarization_mvskRaw_eq_mvskMin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (lam : Fin 4 → ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    minkowskiScalarization (mvskRawObj M R μ) (mvskRawIdeal M R μ S) lam w =
      minkowskiScalarization (mvskMinObj M R μ) (mvskIdeal M R μ S) lam w := by
  simp only [minkowskiScalarization_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : mvskRawObj M R μ w k - mvskRawIdeal M R μ S k =
      (-1 : ℝ) ^ (k.1 + 1) * (mvskMinObj M R μ w k - mvskIdeal M R μ S k) := by
    rw [mvskMinObj_apply_eq, mvskRawIdeal]
    fin_cases k <;> norm_num <;> ring
  rw [hk, abs_mul]
  congr 1
  fin_cases k <;> norm_num

/-- Specialization of `signomial_minkowski_identity` to the repaired utopia vector
`mvskRawIdeal M R μ S` (`MVSK.tex:1255-1261`). -/
theorem signomial_minkowski_identity_mvsk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n)) (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin n))) (lam v : Fin 4 → ℝ) (u : logPortfolioSet n)
    (hv : ∀ k : Fin 4, Real.exp (v k) =
      (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ (expPortfolioEquiv n u).1 k +
        (-1 : ℝ) ^ k.1 * mvskRawIdeal M R μ S k) :
    ∑ k : Fin 4, Real.exp (lam k * v k) =
      minkowskiScalarization (mvskRawObj M R μ) (mvskRawIdeal M R μ S) lam
        (expPortfolioEquiv n u).1 :=
  signomial_minkowski_identity M R μ (mvskRawIdeal M R μ S) lam v u hv

/-- Neatness of MVSK Minkowski scalarization under boundedness below of `mvskMinObj` coordinates
(`MVSK.tex:1266`). -/
theorem minkowskiScalarization_mvsk_isNeat_of_pos_of_bddBelow {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (M : EuclideanSpace ℝ (Fin n))
    (R : Ω → EuclideanSpace ℝ (Fin n)) (μ : Measure Ω) {lam : Fin 4 → ℝ}
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ S) (hlam : ∀ k, 0 < lam k)
    (hbdd : ∀ k : Fin 4, BddBelow ((fun w ↦ mvskMinObj M R μ w k) '' S))
    (hmin : IsMinOn (minkowskiScalarization (mvskRawObj M R μ) (mvskRawIdeal M R μ S) lam)
      S wStar) :
    MvskParetoOptimal S M R μ wStar := by
  have hmin' : IsMinOn (minkowskiScalarization (mvskMinObj M R μ) (mvskIdeal M R μ S) lam)
      S wStar := fun y hy ↦ by
    simpa only [minkowskiScalarization_mvskRaw_eq_mvskMin] using hmin hy
  exact minkowskiScalarization_isNeat_of_pos hwStar hlam
    (fun w hw k ↦ csInf_le (hbdd k) ⟨w, hw, rfl⟩) hmin'

/-- Neatness of MVSK Minkowski scalarization on any compact feasible set `S` under `MemLp R 2/3/4`
(`MVSK.tex:1266`). -/
theorem minkowskiScalarization_mvsk_isNeat_of_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {R : Ω → EuclideanSpace ℝ (Fin n)} (hR2 : MemLp R 2 μ)
    (hR3 : MemLp R 3 μ) (hR4 : MemLp R 4 μ) (M : EuclideanSpace ℝ (Fin n))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompact S) {lam : Fin 4 → ℝ}
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ S) (hlam : ∀ k, 0 < lam k)
    (hmin : IsMinOn (minkowskiScalarization (mvskRawObj M R μ) (mvskRawIdeal M R μ S) lam)
      S wStar) :
    MvskParetoOptimal S M R μ wStar :=
  minkowskiScalarization_mvsk_isNeat_of_pos_of_bddBelow M R μ hwStar hlam
    (fun k ↦ bddBelow_mvskMinObj_image_of_isCompact hR2 hR3 hR4 M hS k) hmin

/-- Joint non-vacuity and strict-positivity witness for the repaired signomial reformulation
(`MVSK.tex:1255-1266`): on `n = 2`, `M = (1, -1)`, `R = const (1, -1)` over the uniform 2-point
space `(Fin 2, (1/2) • Measure.count)`, and `w = (3/4, 1/4) ∈ posPortfolioSimplex 2`, the repaired
ideal is `mvskRawIdeal = ![1, 0, 1, 0]`, every exponential slack `(1/2, 1/4, 7/8, 1/16)` is
strictly positive so `(u, v)` inhabits `hv` and `signomial_minkowski_identity_mvsk`, and
`minkowskiScalarization_mvsk_isNeat_of_pos` is inhabited by a Pareto-optimal minimizer on
`portfolioSimplex 2`. -/
theorem signomial_minkowski_mvsk_witness :
    let M : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let R : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ M
    let μ : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • Measure.count
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
    ∃ (hw : w ∈ posPortfolioSimplex 2) (v : Fin 4 → ℝ),
      MemLp R 2 μ ∧ MemLp R 3 μ ∧ MemLp R 4 μ ∧
        mvskRawIdeal M R μ (portfolioSimplex 2) = ![1, 0, 1, 0] ∧
        (∀ k : Fin 4, Real.exp (v k) =
          (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ (expPortfolioEquiv 2
            ((expPortfolioEquiv 2).symm ⟨w, hw⟩)).1 k +
            (-1 : ℝ) ^ k.1 * mvskRawIdeal M R μ (portfolioSimplex 2) k) ∧
        (∀ lam : Fin 4 → ℝ,
          ∑ k : Fin 4, Real.exp (lam k * v k) =
            minkowskiScalarization (mvskRawObj M R μ)
              (mvskRawIdeal M R μ (portfolioSimplex 2)) lam w) ∧
        (∃ wStar ∈ portfolioSimplex 2,
          IsMinOn (minkowskiScalarization (mvskRawObj M R μ)
            (mvskRawIdeal M R μ (portfolioSimplex 2)) ![1, 1, 1, 1])
            (portfolioSimplex 2) wStar ∧
          MvskParetoOptimal (portfolioSimplex 2) M R μ wStar) := by
  intro M R μ w
  have hw : w ∈ posPortfolioSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by simp [Fin.sum_univ_two, w]; norm_num⟩
  let u : logPortfolioSet 2 := (expPortfolioEquiv 2).symm ⟨w, hw⟩
  have hu : (expPortfolioEquiv 2 u).1 = w := by simp [u]
  let v : Fin 4 → ℝ :=
    ![Real.log (1 / 2), Real.log (1 / 4), Real.log (7 / 8), Real.log (1 / 16)]
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.mul_lt_top]⟩
  have hmean : ∀ y : EuclideanSpace ℝ (Fin 2), meanObj M y = y 0 - y 1 := fun y ↦ by
    rw [meanObj_eq_sum, Fin.sum_univ_two]
    simp [M]; ring
  have hmom : ∀ (m : ℕ) (y : EuclideanSpace ℝ (Fin 2)),
      momentObj R μ m y = (y 0 - y 1) ^ m := fun m y ↦ by
    rw [momentObj_eq_integral, integral_smul_measure, integral_count]
    have hin : ⟪M, y⟫ = y 0 - y 1 := by simpa [meanObj_apply] using hmean y
    simp only [R, hin, Fin.sum_univ_two, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
    ring
  have hdiff_mem : ∀ y ∈ portfolioSimplex 2, -1 ≤ y 0 - y 1 ∧ y 0 - y 1 ≤ 1 := fun y hy ↦ by
    have h0 := hy.1 0
    have h1 := hy.1 1
    have hs : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    exact ⟨by linarith, by linarith⟩
  have he0 : WithLp.toLp 2 ![1, 0] ∈ portfolioSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩
  have hm0 : WithLp.toLp 2 ![1 / 2, 1 / 2] ∈ portfolioSimplex 2 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
  have hid0 : mvskIdeal M R μ (portfolioSimplex 2) 0 = -1 := by
    refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 ![1, 0], he0, ?_⟩, ?_⟩
    · dsimp only; rw [mvskMinObj_zero, hmean]; norm_num
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [mvskMinObj_zero, hmean y]
      linarith [(hdiff_mem y hy).2]
  have hid1 : mvskIdeal M R μ (portfolioSimplex 2) 1 = 0 := by
    refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 ![1 / 2, 1 / 2], hm0, ?_⟩, ?_⟩
    · dsimp only; rw [mvskMinObj_one, hmom]; norm_num
    · rintro _ ⟨y, _, rfl⟩
      dsimp only; rw [mvskMinObj_one, hmom]
      positivity
  have hid2 : mvskIdeal M R μ (portfolioSimplex 2) 2 = -1 := by
    refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 ![1, 0], he0, ?_⟩, ?_⟩
    · dsimp only; rw [mvskMinObj_two, hmom]; norm_num
    · rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [mvskMinObj_two, hmom]
      have hle := (hdiff_mem y hy).2
      have hge := (hdiff_mem y hy).1
      nlinarith [sq_nonneg (y 0 - y 1)]
  have hid3 : mvskIdeal M R μ (portfolioSimplex 2) 3 = 0 := by
    refine IsLeast.csInf_eq ⟨⟨WithLp.toLp 2 ![1 / 2, 1 / 2], hm0, ?_⟩, ?_⟩
    · dsimp only; rw [mvskMinObj_three, hmom]; norm_num
    · rintro _ ⟨y, _, rfl⟩
      dsimp only; rw [mvskMinObj_three, hmom]
      have hsq : (y 0 - y 1) ^ 4 = ((y 0 - y 1) ^ 2) ^ 2 := by ring
      rw [hsq]; positivity
  have hraw : mvskRawIdeal M R μ (portfolioSimplex 2) = ![1, 0, 1, 0] := by
    ext k; fin_cases k <;> simp [mvskRawIdeal, hid0, hid1, hid2, hid3]; norm_num
  have hv : ∀ k : Fin 4, Real.exp (v k) =
      (-1 : ℝ) ^ (k.1 + 1) * mvskRawObj M R μ (expPortfolioEquiv 2 u).1 k +
        (-1 : ℝ) ^ k.1 * mvskRawIdeal M R μ (portfolioSimplex 2) k := fun k ↦ by
    rw [hu, hraw]
    fin_cases k
    · change Real.exp (v 0) = (-1 : ℝ) ^ ((0 : Fin 4).1 + 1) * mvskRawObj M R μ w 0 +
        (-1 : ℝ) ^ (0 : Fin 4).1 * (![1, 0, 1, 0] : Fin 4 → ℝ) 0
      rw [mvskRawObj_zero, hmean]; simp [v, w, Real.exp_neg, Real.exp_log]; norm_num
    · change Real.exp (v 1) = (-1 : ℝ) ^ ((1 : Fin 4).1 + 1) * mvskRawObj M R μ w 1 +
        (-1 : ℝ) ^ (1 : Fin 4).1 * (![1, 0, 1, 0] : Fin 4 → ℝ) 1
      rw [mvskRawObj_one, hmom]; simp [v, w, Real.exp_neg, Real.exp_log]; norm_num
    · change Real.exp (v 2) = (-1 : ℝ) ^ ((2 : Fin 4).1 + 1) * mvskRawObj M R μ w 2 +
        (-1 : ℝ) ^ (2 : Fin 4).1 * (![1, 0, 1, 0] : Fin 4 → ℝ) 2
      rw [mvskRawObj_two, hmom]; simp [v, w, Real.exp_log]; norm_num
    · change Real.exp (v 3) = (-1 : ℝ) ^ ((3 : Fin 4).1 + 1) * mvskRawObj M R μ w 3 +
        (-1 : ℝ) ^ (3 : Fin 4).1 * (![1, 0, 1, 0] : Fin 4 → ℝ) 3
      rw [mvskRawObj_three, hmom]; simp [v, w, Real.exp_neg, Real.exp_log]; norm_num
  have hR2 : MemLp R 2 μ := memLp_const _
  have hR3 : MemLp R 3 μ := memLp_const _
  have hR4 : MemLp R 4 μ := memLp_const _
  have hcont_k : ∀ k : Fin 4, Continuous (fun y ↦
      |mvskRawObj M R μ y k - mvskRawIdeal M R μ (portfolioSimplex 2) k| ^
        (![(1 : ℝ), 1, 1, 1] k)) :=
    fun k ↦ by
      have hk : Continuous (fun y ↦ mvskRawObj M R μ y k) := by
        have heq : (fun y ↦ mvskRawObj M R μ y k) =
            fun y ↦ (-1 : ℝ) ^ (k.1 + 1) * mvskMinObj M R μ y k := by
          ext y; rw [mvskMinObj_apply_eq]; fin_cases k <;> norm_num
        rw [heq]
        exact continuous_const.mul ((continuous_apply k).comp (continuous_mvskMinObj hR2 hR3 hR4 M))
      exact (hk.sub continuous_const).abs.rpow_const (p := ![(1 : ℝ), 1, 1, 1] k)
        fun _ ↦ Or.inr (by fin_cases k <;> norm_num)
  have hcont : Continuous (minkowskiScalarization (mvskRawObj M R μ)
      (mvskRawIdeal M R μ (portfolioSimplex 2)) ![1, 1, 1, 1]) := by
    have heq : minkowskiScalarization (mvskRawObj M R μ)
        (mvskRawIdeal M R μ (portfolioSimplex 2)) ![1, 1, 1, 1] =
        fun y ↦ ∑ k : Fin 4,
          |mvskRawObj M R μ y k - mvskRawIdeal M R μ (portfolioSimplex 2) k| ^
            (![(1 : ℝ), 1, 1, 1] k) :=
      funext fun y ↦ minkowskiScalarization_apply _ _ _ y
    simp_rw [heq, Fin.sum_univ_four]
    exact (((hcont_k 0).add (hcont_k 1)).add (hcont_k 2)).add (hcont_k 3)
  obtain ⟨wStar, hwStar, hmin⟩ := (isCompact_portfolioSimplex 2).exists_isMinOn
    (portfolioSimplex_nonempty_iff.mpr (by decide)) hcont.continuousOn
  refine ⟨hw, v, hR2, hR3, hR4, hraw, hv, fun lam ↦ ?_,
    wStar, hwStar, hmin, minkowskiScalarization_mvsk_isNeat_of_pos hR2 hR3 hR4 M
      (isCompact_portfolioSimplex 2) hwStar (fun k ↦ by fin_cases k <;> norm_num) hmin⟩
  simpa only [hu] using signomial_minkowski_identity_mvsk M R μ (portfolioSimplex 2) lam v u hv

end MinkowskiAndSignomial

end Papers.arxiv_2302_10573

end
