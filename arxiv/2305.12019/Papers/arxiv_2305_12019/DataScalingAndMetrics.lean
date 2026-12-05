module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space (HDLSS) Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12019.SgsAdmmAlgorithm
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized DWD: Data Scaling, KKT Stopping Residuals, and Evaluation Metrics

This module formalizes Section 4 (`\label{eq-gen-scale}`, §§4.2, 4.3, 4.5) of Amruth and Lam
(`arXiv:2305.12019`):

1. **Data Scaling (§4.2, `\eqref{eq-gen-scale}`, lines 1107–1131)**: squared Frobenius norm
   `‖X‖_F²`, scaling factor `Z_scale = √‖X‖_F`, scaled matrix `\widetilde{Z} = Z_scale⁻¹ Z`,
   feasible set `IsScaledPrimalFeasible` of `\eqref{eq-gen-scale}`, exact feasibility and global
   optimality equivalences with `\eqref{eq-primal}` and the three-block reformulation
   `\eqref{eq-gen}`, and specialization to `Z_scale = dataScaleFactor X` for `X ≠ 0`.
2. **KKT Stopping Criteria and Relative Duality Gap (§4.3, lines 1137–1168)**: relative residuals
   `η_{C₁}, η_{C₂}, η_{C₃}, η_{P₁}, η_{P₂}, η_{P₃}, η_{D₁}, η_{D₂}`, combined residuals
   `η_C, η_P, η_D`, scaled dual objective, relative duality gap `η_{gap}`, nonnegativity, exact
   dual feasibility characterization `η_D = 0`, and vanishing of all stopping criteria at exact
   KKT points (`IsDwdKKT`) for `C > 0`, `q > 0`, `Z_scale > 0`.
3. **Class-Imbalance Weights and Classification Error Rate (§4.5, lines 1183–1306)**: class counts
   `n_+, n_-`, normalizing factor `K = n / log n`, inverse class-proportion weights `τ_i`
   (positivity, upper bound `τ_i ≤ 1`, unit weights for balanced data) and weighted primal
   objective, misclassified index set `S` and percentage error rate `(|S| / n) × 100`, plus a joint
   non-vacuity sanity check on separable `Fin 2` data.

## Main declarations

* **Data scaling**: `frobeniusNormSq`, `frobeniusNormSq_eq_frobeniusNorm_sq`,
  `frobeniusNormSq_eq_norm_sq`, `frobeniusNormSq_pos`, `dataScaleFactor`,
  `dataScaleFactor_nonneg`, `dataScaleFactor_pos`, `scaledDataMatrix`, `IsScaledPrimalFeasible`,
  `scaled_primal_equiv_unscaled`, `scaled_feasible_iff_reformulated`,
  `scaled_optimal_equiv_reformulated_optimal`, `scaled_optimal_equiv_primal_optimal`,
  `dataScaleFactor_optimal_of_scaled`.
* **Stopping criteria**: `relResidualC1`, `relResidualC2`, `relResidualC3`, `relResidualP1`,
  `relResidualP2`, `relResidualP3`, `relResidualD1`, `relResidualD2`, `relResidualC`,
  `relResidualP`, `relResidualD`, `scaledDualObj`, `relDualityGap`, `relResidualC_nonneg`,
  `relResidualP_nonneg`, `relResidualD_nonneg`, `relResidualD_eq_zero_iff`,
  `relativeResiduals_eq_zero_of_isDwdKKT`.
* **Weights & error rate**: `classPosCount`, `classNegCount`, `imbalanceNormFactor`,
  `imbalanceTauPos`, `imbalanceTauNeg`, `imbalanceWeight`, `weightedPrimalObj`,
  `imbalanceWeight_pos`, `imbalanceWeight_le_one`, `imbalanceWeight_eq_one_of_balanced`,
  `misclassifiedSet`, `classificationErrorRate`, `classificationErrorRate_nonneg`,
  `classificationErrorRate_le_hundred`, `classificationErrorRate_eq_zero_of_strict_margin`,
  `exists_scaled_kkt_metrics_witness_fin2`.

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019`, Section 4):
* Section 4.2 (`\label{eq-gen-scale}`, lines 1107–1131): `frobeniusNormSq`, `dataScaleFactor`,
  `scaledDataMatrix`, `IsScaledPrimalFeasible`, `scaled_primal_equiv_unscaled`,
  `scaled_feasible_iff_reformulated`, `scaled_optimal_equiv_reformulated_optimal`,
  `scaled_optimal_equiv_primal_optimal`, `dataScaleFactor_optimal_of_scaled`.
* Section 4.3 (`\label{subsec-stopping}`, lines 1137–1168): `relResidualC1`–`relResidualD2`,
  `relResidualC`, `relResidualP`, `relResidualD`, `scaledDualObj`, `relDualityGap`,
  `relResidualD_eq_zero_iff`, `relativeResiduals_eq_zero_of_isDwdKKT`.
* Section 4.5 (lines 1183–1306): `classPosCount`, `classNegCount`, `imbalanceNormFactor`,
  `imbalanceTauPos`, `imbalanceTauNeg`, `imbalanceWeight`, `weightedPrimalObj`,
  `imbalanceWeight_pos`, `imbalanceWeight_le_one`, `imbalanceWeight_eq_one_of_balanced`,
  `misclassifiedSet`, `classificationErrorRate`, `classificationErrorRate_nonneg`,
  `classificationErrorRate_le_hundred`, `classificationErrorRate_eq_zero_of_strict_margin`.

In Sections 4.2–4.5, the positivity hypotheses `0 < C`, `0 < q`, `0 < n`, `1 < n`, `X ≠ 0`, and
nonempty binary classes `∃ i, y i = 1` and `∃ j, y j = -1` are made explicit.
-/

public section

namespace Papers.arxiv_2305_12019

open Finset Matrix Real
open scoped BigOperators

noncomputable section

/-! ### 1. Data scaling (`Section 4.2`, `\eqref{eq-gen-scale}`) -/

/-- Squared Frobenius norm `‖X‖_F² = ∑_{j, i} X_{j, i}²` (line 1114). -/
@[expose] def frobeniusNormSq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin d, ∑ i : Fin n, X j i ^ 2

theorem frobeniusNormSq_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNormSq X = ∑ j : Fin d, ∑ i : Fin n, X j i ^ 2 :=
  rfl

theorem frobeniusNormSq_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius norm `frobeniusNormSq X` agrees with the square of Mathlib's Frobenius norm
`‖X‖` (`Matrix.frobeniusSeminormedAddCommGroup` and `Matrix.frobenius_norm_def`). -/
theorem frobeniusNormSq_eq_norm_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    let _ := Matrix.frobeniusSeminormedAddCommGroup (m := Fin d) (n := Fin n) (α := ℝ)
    frobeniusNormSq X = ‖X‖ ^ 2 := by
  intro _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
  rw [← frobeniusNormSq_def, Real.sq_sqrt (frobeniusNormSq_nonneg X)]

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm `frobeniusNormSq X` equals `frobeniusNorm X ^ 2`. -/
theorem frobeniusNormSq_eq_frobeniusNorm_sq {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    frobeniusNormSq X = frobeniusNorm X ^ 2 := by
  rw [frobeniusNorm_eq_norm]
  exact frobeniusNormSq_eq_norm_sq X

/-- Strict positivity of `frobeniusNormSq X` whenever `X ≠ 0`. -/
theorem frobeniusNormSq_pos {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ} (hX : X ≠ 0) :
    0 < frobeniusNormSq X := by
  refine lt_of_le_of_ne (frobeniusNormSq_nonneg X) fun heq ↦ hX ?_
  have houter := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (X j i)).mp heq.symm
  ext j i
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (X j k)).mp
    (houter j (Finset.mem_univ j))
  exact sq_eq_zero_iff.mp (hinner i (Finset.mem_univ i))

/-- Data scaling factor `Z_scale = √‖X‖_F = √(√(‖X‖_F²))` (line 1114). -/
@[expose] def dataScaleFactor {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (frobeniusNormSq X))

theorem dataScaleFactor_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    dataScaleFactor X = Real.sqrt (Real.sqrt (frobeniusNormSq X)) :=
  rfl

theorem dataScaleFactor_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    0 ≤ dataScaleFactor X :=
  Real.sqrt_nonneg _

/-- Strict positivity of `dataScaleFactor X` whenever `X ≠ 0` (line 1114). -/
theorem dataScaleFactor_pos {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℝ} (hX : X ≠ 0) :
    0 < dataScaleFactor X :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (frobeniusNormSq_pos hX))

/-- Scaled signed data matrix `\widetilde{Z} = Z_scale⁻¹ Z` (line 1126). -/
@[expose] def scaledDataMatrix {d n : ℕ} (zScale : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  zScale⁻¹ • Z

theorem scaledDataMatrix_def {d n : ℕ} (zScale : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) :
    scaledDataMatrix zScale Z = zScale⁻¹ • Z :=
  rfl

@[simp, grind =]
theorem scaledDataMatrix_apply {d n : ℕ} (zScale : ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (j : Fin d) (i : Fin n) :
    scaledDataMatrix zScale Z j i = zScale⁻¹ * Z j i :=
  rfl

/-- Primal feasibility predicate for the scaled reformulation `\eqref{eq-gen-scale}`
(lines 1116–1128), with `D(\tilde{w} - \tilde{u}) = 0` represented by `\tilde{w} = \tilde{u}`
and `\tilde{u} ∈ \widetilde{B} = {\tilde{w} | ‖\tilde{w}‖ ≤ Z_scale}`. -/
@[expose] def IsScaledPrimalFeasible {d n : ℕ} (zScale : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (y r ξ : Fin n → ℝ) (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Prop :=
  (∀ i : Fin n, (Ztildeᵀ *ᵥ wtilde.ofLp) i + β * y i + ξ i - r i = 0) ∧
    ‖utilde‖ ≤ zScale ∧
    wtilde = utilde ∧
    (∀ i : Fin n, 0 ≤ ξ i) ∧
    (∀ i : Fin n, 0 < r i)

theorem isScaledPrimalFeasible_def {d n : ℕ} (zScale : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (y r ξ : Fin n → ℝ) (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsScaledPrimalFeasible zScale Ztilde y r ξ wtilde utilde β ↔
      (∀ i : Fin n, (Ztildeᵀ *ᵥ wtilde.ofLp) i + β * y i + ξ i - r i = 0) ∧
        ‖utilde‖ ≤ zScale ∧
        wtilde = utilde ∧
        (∀ i : Fin n, 0 ≤ ξ i) ∧
        (∀ i : Fin n, 0 < r i) :=
  Iff.rfl

/-- Feasibility equivalence between the scaled problem `\eqref{eq-gen-scale}` and the original
Generalized DWD problem `\eqref{eq-primal}` under
`(w, u) = (Z_scale⁻¹ \tilde{w}, Z_scale⁻¹ \tilde{u})` for `0 < Z_scale` (lines 1126–1131). -/
theorem scaled_primal_equiv_unscaled {d n : ℕ} {zScale : ℝ} (hz : 0 < zScale)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r ξ wtilde utilde β ↔
      IsPrimalFeasible Z y r ξ (zScale⁻¹ • wtilde) β ∧ wtilde = utilde := by
  have hlin : ∀ i : Fin n,
      ((scaledDataMatrix zScale Z)ᵀ *ᵥ wtilde.ofLp) i =
        (Zᵀ *ᵥ (zScale⁻¹ • wtilde).ofLp) i := by
    intro i
    simp [scaledDataMatrix_def, Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hnorm : ‖wtilde‖ ≤ zScale ↔ ‖zScale⁻¹ • wtilde‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_le_iff₀ hz, mul_one]
  rw [isScaledPrimalFeasible_def, isPrimalFeasible_def]
  constructor
  · rintro ⟨h1, h2, rfl, h4, h5⟩
    refine ⟨⟨fun i ↦ ?_, hnorm.mp h2, h4, h5⟩, rfl⟩
    rw [← hlin i]
    exact h1 i
  · rintro ⟨⟨h1, h2, h4, h5⟩, rfl⟩
    refine ⟨fun i ↦ ?_, hnorm.mpr h2, rfl, h4, h5⟩
    rw [hlin i]
    exact h1 i

/-- Feasibility equivalence between the scaled problem `\eqref{eq-gen-scale}` and the three-block
reformulated problem `\eqref{eq-gen}` with `D = μ I_d` (`μ ≠ 0`, `0 < Z_scale`). -/
theorem scaled_feasible_iff_reformulated {d n : ℕ} {zScale μ : ℝ} (hz : 0 < zScale)
    (hμ : μ ≠ 0) (Z : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r ξ wtilde utilde β ↔
      IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ
        (zScale⁻¹ • wtilde) (zScale⁻¹ • utilde) β := by
  rw [scaled_primal_equiv_unscaled hz, isReformulatedFeasible_iff_isPrimalFeasible hμ,
    smul_right_inj (inv_ne_zero hz.ne')]
  exact and_comm

/-- Global optimality equivalence between the scaled problem `\eqref{eq-gen-scale}` and the
three-block reformulation `\eqref{eq-gen}` with `D = μ I_d` (`μ ≠ 0`, `0 < Z_scale`,
lines 1128–1131). -/
theorem scaled_optimal_equiv_reformulated_optimal {d n : ℕ} {q C zScale μ : ℝ}
    (hz : 0 < zScale) (hμ : μ ≠ 0) (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ)
    (y r ξ : Fin n → ℝ) (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    (IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r ξ wtilde utilde β ∧
      ∀ r' ξ' wtilde' utilde' β',
        IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r' ξ' wtilde' utilde' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ') ↔
    (IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ
        (zScale⁻¹ • wtilde) (zScale⁻¹ • utilde) β ∧
      ∀ r' ξ' w' u' β',
        IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r' ξ' w' u' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ') := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(scaled_feasible_iff_reformulated hz hμ Z y r ξ wtilde utilde β).mp hfeas,
      fun r' ξ' w' u' β' hf' ↦ ?_⟩
    have hs' : IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r' ξ'
        (zScale • w') (zScale • u') β' := by
      refine (scaled_feasible_iff_reformulated hz hμ Z y r' ξ'
        (zScale • w') (zScale • u') β').mpr ?_
      simpa [inv_smul_smul₀ hz.ne'] using hf'
    exact hmin r' ξ' (zScale • w') (zScale • u') β' hs'
  · rintro ⟨hfeas, hmin⟩
    refine ⟨(scaled_feasible_iff_reformulated hz hμ Z y r ξ wtilde utilde β).mpr hfeas,
      fun r' ξ' wtilde' utilde' β' hs' ↦ ?_⟩
    exact hmin r' ξ' (zScale⁻¹ • wtilde') (zScale⁻¹ • utilde') β'
      ((scaled_feasible_iff_reformulated hz hμ Z y r' ξ' wtilde' utilde' β').mp hs')

/-- Global optimality equivalence between the scaled problem `\eqref{eq-gen-scale}` and the
original Generalized DWD primal problem `\eqref{eq-primal}` (`0 < Z_scale`, lines 1128–1131). -/
theorem scaled_optimal_equiv_primal_optimal {d n : ℕ} {q C zScale : ℝ} (hz : 0 < zScale)
    (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    (IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r ξ wtilde utilde β ∧
      ∀ r' ξ' wtilde' utilde' β',
        IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r' ξ' wtilde' utilde' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ') ↔
    ((IsPrimalFeasible Z y r ξ (zScale⁻¹ • wtilde) β ∧
      ∀ r' ξ' w' β', IsPrimalFeasible Z y r' ξ' w' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ') ∧ wtilde = utilde) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hp, hwu⟩ := (scaled_primal_equiv_unscaled hz Z y r ξ wtilde utilde β).mp hfeas
    refine ⟨⟨hp, fun r' ξ' w' β' hp' ↦ ?_⟩, hwu⟩
    have hs' : IsScaledPrimalFeasible zScale (scaledDataMatrix zScale Z) y r' ξ'
        (zScale • w') (zScale • w') β' := by
      refine (scaled_primal_equiv_unscaled hz Z y r' ξ' (zScale • w') (zScale • w') β').mpr ?_
      rw [inv_smul_smul₀ hz.ne']
      exact ⟨hp', rfl⟩
    exact hmin r' ξ' (zScale • w') (zScale • w') β' hs'
  · rintro ⟨⟨hp, hmin⟩, hwu⟩
    refine ⟨(scaled_primal_equiv_unscaled hz Z y r ξ wtilde utilde β).mpr ⟨hp, hwu⟩,
      fun r' ξ' wtilde' utilde' β' hs' ↦ ?_⟩
    obtain ⟨hp', _⟩ := (scaled_primal_equiv_unscaled hz Z y r' ξ' wtilde' utilde' β').mp hs'
    exact hmin r' ξ' (zScale⁻¹ • wtilde') β' hp'

/-- Specialization of `scaled_optimal_equiv_reformulated_optimal` to the paper's data scaling
factor `Z_scale = dataScaleFactor X = √‖X‖_F` whenever `X ≠ 0` (`μ ≠ 0`, lines 1114–1131). -/
theorem dataScaleFactor_optimal_of_scaled {d n : ℕ} {q C μ : ℝ}
    {X : Matrix (Fin d) (Fin n) ℝ} (hX : X ≠ 0) (hμ : μ ≠ 0)
    (e : Fin n → ℝ) (Z : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (hopt : IsScaledPrimalFeasible (dataScaleFactor X)
        (scaledDataMatrix (dataScaleFactor X) Z) y r ξ wtilde utilde β ∧
      ∀ r' ξ' wtilde' utilde' β',
        IsScaledPrimalFeasible (dataScaleFactor X)
          (scaledDataMatrix (dataScaleFactor X) Z) y r' ξ' wtilde' utilde' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ') :
    IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r ξ
        ((dataScaleFactor X)⁻¹ • wtilde) ((dataScaleFactor X)⁻¹ • utilde) β ∧
      ∀ r' ξ' w' u' β',
        IsReformulatedFeasible Z (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) y r' ξ' w' u' β' →
        primalObj q C e r ξ ≤ primalObj q C e r' ξ' :=
  (scaled_optimal_equiv_reformulated_optimal (dataScaleFactor_pos hX) hμ e Z y r ξ wtilde
    utilde β).mp hopt

/-! ### 2. KKT stopping residuals and relative duality gap (`Section 4.3`) -/

/-- KKT relative residual `η_{C_1} = |yᵀ α| / (1 + C)` (line 1144). -/
def relResidualC1 {n : ℕ} (C : ℝ) (y α : Fin n → ℝ) : ℝ :=
  |∑ i : Fin n, y i * α i| / (1 + C)

theorem relResidualC1_def {n : ℕ} (C : ℝ) (y α : Fin n → ℝ) :
    relResidualC1 C y α = |∑ i : Fin n, y i * α i| / (1 + C) := by
  rfl

/-- KKT relative residual `η_{C_2} = |ξᵀ (C e - α)| / (1 + C)` (line 1144). -/
def relResidualC2 {n : ℕ} (C : ℝ) (e ξ α : Fin n → ℝ) : ℝ :=
  |∑ i : Fin n, ξ i * (C * e i - α i)| / (1 + C)

theorem relResidualC2_def {n : ℕ} (C : ℝ) (e ξ α : Fin n → ℝ) :
    relResidualC2 C e ξ α = |∑ i : Fin n, ξ i * (C * e i - α i)| / (1 + C) := by
  rfl

/-- KKT relative residual `η_{C_3} = ‖α - s‖² / (1 + C)` with `s_i = q / r_i^(q + 1)`
(line 1144). -/
def relResidualC3 {n : ℕ} (q C : ℝ) (r α : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ α i - q / (r i) ^ (q + 1)) : EuclideanSpace ℝ (Fin n))‖ ^ 2 / (1 + C)

theorem relResidualC3_def {n : ℕ} (q C : ℝ) (r α : Fin n → ℝ) :
    relResidualC3 q C r α =
      ‖(WithLp.toLp 2 (fun i ↦ α i - q / (r i) ^ (q + 1)) :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 / (1 + C) := by
  rfl

/-- KKT relative residual `η_{P_1} = ‖\widetilde{Z}ᵀ \tilde{w} + β y + ξ - r‖ / (1 + C)`
(line 1145). -/
def relResidualP1 {d n : ℕ} (C : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (y r ξ : Fin n → ℝ) (wtilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ (Ztildeᵀ *ᵥ wtilde.ofLp) i + β * y i + ξ i - r i) :
    EuclideanSpace ℝ (Fin n))‖ / (1 + C)

theorem relResidualP1_def {d n : ℕ} (C : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (y r ξ : Fin n → ℝ) (wtilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    relResidualP1 C Ztilde y r ξ wtilde β =
      ‖(WithLp.toLp 2 (fun i ↦ (Ztildeᵀ *ᵥ wtilde.ofLp) i + β * y i + ξ i - r i) :
        EuclideanSpace ℝ (Fin n))‖ / (1 + C) := by
  rfl

/-- KKT relative residual `η_{P_2} = ‖D (\tilde{w} - \tilde{u})‖ / (1 + C)` (line 1146). -/
def relResidualP2 {d : ℕ} (C : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(WithLp.toLp 2 (D *ᵥ (wtilde.ofLp - utilde.ofLp)) : EuclideanSpace ℝ (Fin d))‖ / (1 + C)

theorem relResidualP2_def {d : ℕ} (C : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) :
    relResidualP2 C D wtilde utilde =
      ‖(WithLp.toLp 2 (D *ᵥ (wtilde.ofLp - utilde.ofLp)) :
        EuclideanSpace ℝ (Fin d))‖ / (1 + C) := by
  rfl

/-- KKT relative residual `η_{P_3} = max{‖\tilde{w}‖ - Z_scale, 0} / (1 + C)` (line 1146). -/
def relResidualP3 {d : ℕ} (C zScale : ℝ) (wtilde : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (‖wtilde‖ - zScale) 0 / (1 + C)

theorem relResidualP3_def {d : ℕ} (C zScale : ℝ) (wtilde : EuclideanSpace ℝ (Fin d)) :
    relResidualP3 C zScale wtilde = max (‖wtilde‖ - zScale) 0 / (1 + C) := by
  rfl

/-- KKT relative residual `η_{D_1} = ‖min{0, α}‖ / (1 + C)` (line 1148). -/
def relResidualD1 {n : ℕ} (C : ℝ) (α : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ min 0 (α i)) : EuclideanSpace ℝ (Fin n))‖ / (1 + C)

theorem relResidualD1_def {n : ℕ} (C : ℝ) (α : Fin n → ℝ) :
    relResidualD1 C α =
      ‖(WithLp.toLp 2 (fun i ↦ min 0 (α i)) : EuclideanSpace ℝ (Fin n))‖ / (1 + C) := by
  rfl

/-- KKT relative residual `η_{D_2} = ‖max{0, α - C e}‖ / (1 + C)` (line 1148). -/
def relResidualD2 {n : ℕ} (C : ℝ) (e α : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i ↦ max 0 (α i - C * e i)) : EuclideanSpace ℝ (Fin n))‖ / (1 + C)

theorem relResidualD2_def {n : ℕ} (C : ℝ) (e α : Fin n → ℝ) :
    relResidualD2 C e α =
      ‖(WithLp.toLp 2 (fun i ↦ max 0 (α i - C * e i)) : EuclideanSpace ℝ (Fin n))‖ / (1 + C) := by
  rfl

/-- Combined complementarity residual `η_C = max{η_{C_1}, η_{C_2}, η_{C_3}}` (line 1166). -/
def relResidualC {n : ℕ} (q C : ℝ) (e y r ξ α : Fin n → ℝ) : ℝ :=
  max (relResidualC1 C y α) (max (relResidualC2 C e ξ α) (relResidualC3 q C r α))

theorem relResidualC_def {n : ℕ} (q C : ℝ) (e y r ξ α : Fin n → ℝ) :
    relResidualC q C e y r ξ α =
      max (relResidualC1 C y α) (max (relResidualC2 C e ξ α) (relResidualC3 q C r α)) := by
  rfl

/-- Combined primal feasibility residual `η_P = max{η_{P_1}, η_{P_2}, η_{P_3}}` (line 1166). -/
def relResidualP {d n : ℕ} (C zScale : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (Ztilde : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  max (relResidualP1 C Ztilde y r ξ wtilde β)
    (max (relResidualP2 C D wtilde utilde) (relResidualP3 C zScale wtilde))

theorem relResidualP_def {d n : ℕ} (C zScale : ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (Ztilde : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    relResidualP C zScale D Ztilde y r ξ wtilde utilde β =
      max (relResidualP1 C Ztilde y r ξ wtilde β)
        (max (relResidualP2 C D wtilde utilde) (relResidualP3 C zScale wtilde)) := by
  rfl

/-- Combined dual feasibility residual `η_D = max{η_{D_1}, η_{D_2}}` (line 1166). -/
def relResidualD {n : ℕ} (C : ℝ) (e α : Fin n → ℝ) : ℝ :=
  max (relResidualD1 C α) (relResidualD2 C e α)

theorem relResidualD_def {n : ℕ} (C : ℝ) (e α : Fin n → ℝ) :
    relResidualD C e α = max (relResidualD1 C α) (relResidualD2 C e α) := by
  rfl

/-- Scaled dual objective `obj_dual = κ ∑_i α_i^(q / (q + 1)) - Z_scale ‖\widetilde{Z} α‖`
(line 1158). -/
def scaledDualObj {d n : ℕ} (q zScale : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (α : Fin n → ℝ) : ℝ :=
  dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) -
    zScale * ‖(WithLp.toLp 2 (Ztilde *ᵥ α) : EuclideanSpace ℝ (Fin d))‖

theorem scaledDualObj_def {d n : ℕ} (q zScale : ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ)
    (α : Fin n → ℝ) :
    scaledDualObj q zScale Ztilde α =
      dualKappa q * (∑ i : Fin n, (α i) ^ (q / (q + 1))) -
        zScale * ‖(WithLp.toLp 2 (Ztilde *ᵥ α) : EuclideanSpace ℝ (Fin d))‖ := by
  rfl

/-- Relative duality gap `η_{gap} = |obj_primal - obj_dual| / (1 + |obj_primal| + |obj_dual|)`
(line 1154). -/
def relDualityGap {d n : ℕ} (q C zScale : ℝ) (e : Fin n → ℝ)
    (Ztilde : Matrix (Fin d) (Fin n) ℝ) (r ξ α : Fin n → ℝ) : ℝ :=
  let pobj := primalObj q C e r ξ
  let dobj := scaledDualObj q zScale Ztilde α
  |pobj - dobj| / (1 + |pobj| + |dobj|)

theorem relDualityGap_def {d n : ℕ} (q C zScale : ℝ) (e : Fin n → ℝ)
    (Ztilde : Matrix (Fin d) (Fin n) ℝ) (r ξ α : Fin n → ℝ) :
    relDualityGap q C zScale e Ztilde r ξ α =
      |primalObj q C e r ξ - scaledDualObj q zScale Ztilde α| /
        (1 + |primalObj q C e r ξ| + |scaledDualObj q zScale Ztilde α|) := by
  rfl

theorem relResidualC_nonneg {n : ℕ} {q C : ℝ} (hC : 0 ≤ C) (e y r ξ α : Fin n → ℝ) :
    0 ≤ relResidualC q C e y r ξ α := by
  have h1 : 0 ≤ relResidualC1 C y α := by
    rw [relResidualC1_def]
    exact div_nonneg (abs_nonneg _) (by linarith)
  rw [relResidualC_def]
  exact le_max_of_le_left h1

theorem relResidualP_nonneg {d n : ℕ} {C : ℝ} (hC : 0 ≤ C) (zScale : ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (Ztilde : Matrix (Fin d) (Fin n) ℝ) (y r ξ : Fin n → ℝ)
    (wtilde utilde : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    0 ≤ relResidualP C zScale D Ztilde y r ξ wtilde utilde β := by
  have h1 : 0 ≤ relResidualP1 C Ztilde y r ξ wtilde β := by
    rw [relResidualP1_def]
    exact div_nonneg (norm_nonneg _) (by linarith)
  rw [relResidualP_def]
  exact le_max_of_le_left h1

theorem relResidualD_nonneg {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (e α : Fin n → ℝ) :
    0 ≤ relResidualD C e α := by
  have h1 : 0 ≤ relResidualD1 C α := by
    rw [relResidualD1_def]
    exact div_nonneg (norm_nonneg _) (by linarith)
  rw [relResidualD_def]
  exact le_max_of_le_left h1

theorem relDualityGap_nonneg {d n : ℕ} (q C zScale : ℝ) (e : Fin n → ℝ)
    (Ztilde : Matrix (Fin d) (Fin n) ℝ) (r ξ α : Fin n → ℝ) :
    0 ≤ relDualityGap q C zScale e Ztilde r ξ α := by
  rw [relDualityGap_def]
  positivity

/-- For `C > 0`, the dual residual `η_D` vanishes if and only if `0 ≤ α_i ≤ C e_i` for every
`i` (lines 1148 and 1166). -/
theorem relResidualD_eq_zero_iff {n : ℕ} {C : ℝ} (hC : 0 < C) (e α : Fin n → ℝ) :
    relResidualD C e α = 0 ↔ ∀ i : Fin n, 0 ≤ α i ∧ α i ≤ C * e i := by
  have hC1 : 0 < 1 + C := by linarith
  have hnn : 0 ≤ relResidualD C e α := relResidualD_nonneg hC.le e α
  rw [le_antisymm_iff, and_iff_left hnn, relResidualD_def, max_le_iff,
    relResidualD1_def, relResidualD2_def, div_le_iff₀ hC1, div_le_iff₀ hC1, zero_mul]
  have hnorm_iff : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 0 ↔ v = 0 := fun v ↦
    ⟨fun h ↦ norm_eq_zero.mp (le_antisymm h (norm_nonneg v)), fun h ↦ by simp [h]⟩
  have hD1 : ‖(WithLp.toLp 2 (fun i ↦ min 0 (α i)) : EuclideanSpace ℝ (Fin n))‖ ≤ 0 ↔
      ∀ i : Fin n, 0 ≤ α i := by
    rw [hnorm_iff]
    constructor
    · intro h i
      have hi : (WithLp.toLp 2 (fun j ↦ min 0 (α j)) : EuclideanSpace ℝ (Fin n)).ofLp i = 0 := by
        rw [h]; rfl
      simpa [min_eq_left_iff] using hi
    · intro h
      apply WithLp.ofLp_injective 2
      ext i
      simpa [min_eq_left_iff] using h i
  have hD2 : ‖(WithLp.toLp 2 (fun i ↦ max 0 (α i - C * e i)) : EuclideanSpace ℝ (Fin n))‖ ≤ 0 ↔
      ∀ i : Fin n, α i ≤ C * e i := by
    rw [hnorm_iff]
    constructor
    · intro h i
      have hi : (WithLp.toLp 2 (fun j ↦ max 0 (α j - C * e j)) :
          EuclideanSpace ℝ (Fin n)).ofLp i = 0 := by
        rw [h]; rfl
      simpa [max_eq_left_iff, sub_nonpos] using hi
    · intro h
      apply WithLp.ofLp_injective 2
      ext i
      simpa [max_eq_left_iff, sub_nonpos] using h i
  rw [hD1, hD2, forall_and]

/-- Exact KKT solutions (`IsDwdKKT`) with `q > 0`, `C > 0`, `Z_scale > 0` achieve zero relative
residuals (`η_C = η_P = η_D = 0`) and zero relative duality gap (`η_{gap} = 0`) under scaling
(Section 4.3). -/
theorem relativeResiduals_eq_zero_of_isDwdKKT {d n : ℕ} {q C zScale : ℝ} (hq : 0 < q)
    (hC : 0 < C) (hz : 0 < zScale) {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ}
    (D : Matrix (Fin d) (Fin d) ℝ) {y r : Fin n → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    {β : ℝ} {ξ α : Fin n → ℝ} (hkkt : IsDwdKKT q C e Z y r w β ξ α) :
    relResidualC q C e y r ξ α = 0 ∧
      relResidualP C zScale D (scaledDataMatrix zScale Z) y r ξ (zScale • w) (zScale • w) β = 0 ∧
      relResidualD C e α = 0 ∧
      relDualityGap q C zScale e (scaledDataMatrix zScale Z) r ξ α = 0 := by
  have hC1_pos : 0 < 1 + C := by linarith
  have hC1 : relResidualC1 C y α = 0 := by
    rw [relResidualC1_def, div_eq_iff hC1_pos.ne', zero_mul, abs_eq_zero]
    exact hkkt.2.1
  have hC2 : relResidualC2 C e ξ α = 0 := by
    have hsum : ∑ i : Fin n, ξ i * (C * e i - α i) = 0 := by
      simpa only [mul_comm] using hkkt.2.2.2.2.2.2.1
    rw [relResidualC2_def, div_eq_iff hC1_pos.ne', zero_mul, abs_eq_zero]
    exact hsum
  have hC3 : relResidualC3 q C r α = 0 := by
    have hvec : (WithLp.toLp 2 (fun i ↦ α i - q / (r i) ^ (q + 1)) :
        EuclideanSpace ℝ (Fin n)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      simp [hkkt.2.2.2.2.2.2.2.1 i]
    rw [relResidualC3_def, div_eq_iff hC1_pos.ne', zero_mul, hvec, norm_zero, sq, zero_mul]
  have hP1 : relResidualP1 C (scaledDataMatrix zScale Z) y r ξ (zScale • w) β = 0 := by
    have hlin : ∀ i : Fin n,
        ((scaledDataMatrix zScale Z)ᵀ *ᵥ (zScale • w.ofLp)) i = (Zᵀ *ᵥ w.ofLp) i := by
      intro i
      simp only [scaledDataMatrix_def, Matrix.transpose_smul, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      calc zScale * (zScale⁻¹ * (Zᵀ *ᵥ w.ofLp) i)
          = (zScale * zScale⁻¹) * (Zᵀ *ᵥ w.ofLp) i := by ring
        _ = (Zᵀ *ᵥ w.ofLp) i := by rw [mul_inv_cancel₀ hz.ne', one_mul]
    have hvec : (WithLp.toLp 2 (fun i ↦
        ((scaledDataMatrix zScale Z)ᵀ *ᵥ (zScale • w).ofLp) i + β * y i + ξ i - r i) :
        EuclideanSpace ℝ (Fin n)) = 0 := by
      apply WithLp.ofLp_injective 2
      ext i
      have hi := hlin i
      simp only [WithLp.ofLp_smul]
      rw [hi]
      exact hkkt.1 i
    rw [relResidualP1_def, div_eq_iff hC1_pos.ne', zero_mul, hvec, norm_zero]
  have hP2 : relResidualP2 C D (zScale • w) (zScale • w) = 0 := by
    rw [relResidualP2_def, div_eq_iff hC1_pos.ne', zero_mul, sub_self, Matrix.mulVec_zero]
    simp
  have hP3 : relResidualP3 C zScale (zScale • w) = 0 := by
    have hw_le : ‖w‖ ≤ 1 := hkkt.primalFeasible.2.1
    have hnorm_le : ‖zScale • w‖ ≤ zScale := by
      rw [norm_smul, Real.norm_of_nonneg hz.le]
      nlinarith
    rw [relResidualP3_def, div_eq_iff hC1_pos.ne', zero_mul, max_eq_right (sub_nonpos.mpr hnorm_le)]
  have hD : relResidualD C e α = 0 :=
    (relResidualD_eq_zero_iff hC e α).mpr fun i ↦ ⟨(hkkt.2.2.2.1 i).le, hkkt.2.2.2.2.1 i⟩
  have hgap : relDualityGap q C zScale e (scaledDataMatrix zScale Z) r ξ α = 0 := by
    have hnorm_eq : zScale * ‖(WithLp.toLp 2 (scaledDataMatrix zScale Z *ᵥ α) :
        EuclideanSpace ℝ (Fin d))‖ =
        ‖(WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d))‖ := by
      have hvec : (WithLp.toLp 2 (scaledDataMatrix zScale Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) =
          zScale⁻¹ • (WithLp.toLp 2 (Z *ᵥ α) : EuclideanSpace ℝ (Fin d)) := by
        apply WithLp.ofLp_injective 2
        ext i
        simp [scaledDataMatrix_def, Matrix.smul_mulVec]
      rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), ← mul_assoc,
        mul_inv_cancel₀ hz.ne', one_mul]
    have hdobj : scaledDualObj q zScale (scaledDataMatrix zScale Z) α = -dualPsi q Z α := by
      rw [scaledDualObj_def, dualPsi_def, hnorm_eq]
      ring
    rw [relDualityGap_def, hdobj, hkkt.duality_gap_zero hq, sub_self, abs_zero, zero_div]
  refine ⟨?_, ?_, hD, hgap⟩
  · rw [relResidualC_def, hC1, hC2, hC3, max_self, max_self]
  · rw [relResidualP_def, hP1, hP2, hP3, max_self, max_self]

/-! ### 3. Class-imbalance weights and classification error rate (`Section 4.5`) -/

/-- Number `n_+` of positive-class samples (`y_i = +1`) (line 1198). -/
def classPosCount {n : ℕ} (y : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ y i = 1).card

theorem classPosCount_def {n : ℕ} (y : Fin n → ℝ) :
    classPosCount y = (Finset.univ.filter fun i ↦ y i = 1).card := by
  rfl

/-- Number `n_-` of negative-class samples (`y_i = -1`) (line 1198). -/
def classNegCount {n : ℕ} (y : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ y i = -1).card

theorem classNegCount_def {n : ℕ} (y : Fin n → ℝ) :
    classNegCount y = (Finset.univ.filter fun i ↦ y i = -1).card := by
  rfl

/-- Class-imbalance normalizing factor `K = n / log(n)` (line 1198). -/
def imbalanceNormFactor (n : ℕ) : ℝ :=
  (n : ℝ) / Real.log (n : ℝ)

theorem imbalanceNormFactor_def (n : ℕ) :
    imbalanceNormFactor n = (n : ℝ) / Real.log (n : ℝ) := by
  rfl

/-- Positive-class scale `τ_+ = (n_+ K⁻¹)^(1 / (1 + q))` (line 1197). -/
def imbalanceTauPos {n : ℕ} (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ((classPosCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^ ((1 : ℝ) / (1 + q))

theorem imbalanceTauPos_def {n : ℕ} (q : ℝ) (y : Fin n → ℝ) :
    imbalanceTauPos q y =
      ((classPosCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^ ((1 : ℝ) / (1 + q)) := by
  rfl

/-- Negative-class scale `τ_- = (n_- K⁻¹)^(1 / (1 + q))` (line 1197). -/
def imbalanceTauNeg {n : ℕ} (q : ℝ) (y : Fin n → ℝ) : ℝ :=
  ((classNegCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^ ((1 : ℝ) / (1 + q))

theorem imbalanceTauNeg_def {n : ℕ} (q : ℝ) (y : Fin n → ℝ) :
    imbalanceTauNeg q y =
      ((classNegCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^ ((1 : ℝ) / (1 + q)) := by
  rfl

/-- Inverse class-proportion weight `τ_i` for unbalanced datasets (lines 1191–1194). -/
def imbalanceWeight {n : ℕ} (q : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  let tp := imbalanceTauPos q y
  let tm := imbalanceTauNeg q y
  if y i = 1 then tm / max tp tm else tp / max tp tm

theorem imbalanceWeight_def {n : ℕ} (q : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    imbalanceWeight q y i =
      if y i = 1 then imbalanceTauNeg q y / max (imbalanceTauPos q y) (imbalanceTauNeg q y)
      else imbalanceTauPos q y / max (imbalanceTauPos q y) (imbalanceTauNeg q y) := by
  rfl

/-- Weighted Generalized DWD primal objective `∑_i τ_i^q / r_i^q + C ⟨1, ξ⟩` for unbalanced
binary datasets (lines 1187–1189). -/
def weightedPrimalObj {n : ℕ} (q C : ℝ) (y r ξ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (imbalanceWeight q y i) ^ q / (r i) ^ q) + C * ∑ i : Fin n, ξ i

theorem weightedPrimalObj_def {n : ℕ} (q C : ℝ) (y r ξ : Fin n → ℝ) :
    weightedPrimalObj q C y r ξ =
      (∑ i : Fin n, (imbalanceWeight q y i) ^ q / (r i) ^ q) + C * ∑ i : Fin n, ξ i := by
  rfl

private lemma imbalanceNormFactor_pos {n : ℕ} (hn : 1 < n) : 0 < imbalanceNormFactor n := by
  rw [imbalanceNormFactor_def]
  have hn1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  exact div_pos (by linarith) (Real.log_pos hn1)

private lemma imbalanceTauPos_pos {n : ℕ} (hn : 1 < n) {q : ℝ} (hq : 0 < q)
    {y : Fin n → ℝ} (hpos : ∃ i : Fin n, y i = 1) : 0 < imbalanceTauPos q y := by
  have hK : 0 < (imbalanceNormFactor n)⁻¹ := inv_pos.mpr (imbalanceNormFactor_pos hn)
  obtain ⟨k, hk⟩ := hpos
  have hc : 0 < (classPosCount y : ℝ) := by
    rw [classPosCount_def]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
  have ha : 0 < (classPosCount y : ℝ) * (imbalanceNormFactor n)⁻¹ := mul_pos hc hK
  have hq1 : 0 < 1 + q := by linarith
  rw [imbalanceTauPos_def]
  refine lt_of_le_of_ne (Real.rpow_nonneg ha.le _) fun h0 ↦ ha.ne ?_
  have hpow : (((classPosCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^
      ((1 : ℝ) / (1 + q))) ^ (1 + q) =
      (classPosCount y : ℝ) * (imbalanceNormFactor n)⁻¹ := by
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  rw [← h0, Real.zero_rpow hq1.ne'] at hpow
  exact hpow

private lemma imbalanceTauNeg_pos {n : ℕ} (hn : 1 < n) {q : ℝ} (hq : 0 < q)
    {y : Fin n → ℝ} (hneg : ∃ j : Fin n, y j = -1) : 0 < imbalanceTauNeg q y := by
  have hK : 0 < (imbalanceNormFactor n)⁻¹ := inv_pos.mpr (imbalanceNormFactor_pos hn)
  obtain ⟨k, hk⟩ := hneg
  have hc : 0 < (classNegCount y : ℝ) := by
    rw [classNegCount_def]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
  have ha : 0 < (classNegCount y : ℝ) * (imbalanceNormFactor n)⁻¹ := mul_pos hc hK
  have hq1 : 0 < 1 + q := by linarith
  rw [imbalanceTauNeg_def]
  refine lt_of_le_of_ne (Real.rpow_nonneg ha.le _) fun h0 ↦ ha.ne ?_
  have hpow : (((classNegCount y : ℝ) * (imbalanceNormFactor n)⁻¹) ^
      ((1 : ℝ) / (1 + q))) ^ (1 + q) =
      (classNegCount y : ℝ) * (imbalanceNormFactor n)⁻¹ := by
    rw [← Real.rpow_mul ha.le, one_div_mul_cancel hq1.ne', Real.rpow_one]
  rw [← h0, Real.zero_rpow hq1.ne'] at hpow
  exact hpow

/-- Positivity of `imbalanceWeight q y i` when `1 < n`, `0 < q`, and both binary classes are
nonempty (lines 1191–1198). -/
theorem imbalanceWeight_pos {n : ℕ} (hn : 1 < n) {q : ℝ} (hq : 0 < q) {y : Fin n → ℝ}
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1) (i : Fin n) :
    0 < imbalanceWeight q y i := by
  have htp : 0 < imbalanceTauPos q y := imbalanceTauPos_pos hn hq hpos
  have htm : 0 < imbalanceTauNeg q y := imbalanceTauNeg_pos hn hq hneg
  have hmax : 0 < max (imbalanceTauPos q y) (imbalanceTauNeg q y) := lt_max_of_lt_left htp
  rw [imbalanceWeight_def]
  split_ifs
  · exact div_pos htm hmax
  · exact div_pos htp hmax

/-- Upper bound `τ_i ≤ 1` when `1 < n`, `0 < q`, and both binary classes are nonempty
(lines 1191–1198). -/
theorem imbalanceWeight_le_one {n : ℕ} (hn : 1 < n) {q : ℝ} (hq : 0 < q) {y : Fin n → ℝ}
    (hpos : ∃ i : Fin n, y i = 1) (hneg : ∃ j : Fin n, y j = -1) (i : Fin n) :
    imbalanceWeight q y i ≤ 1 := by
  have htp : 0 < imbalanceTauPos q y := imbalanceTauPos_pos hn hq hpos
  have htm : 0 < imbalanceTauNeg q y := imbalanceTauNeg_pos hn hq hneg
  have hmax : 0 < max (imbalanceTauPos q y) (imbalanceTauNeg q y) := lt_max_of_lt_left htp
  have hmax' : 0 < max (imbalanceTauPos q y) (imbalanceTauNeg q y) := lt_max_of_lt_right htm
  rw [imbalanceWeight_def]
  split_ifs
  · exact (div_le_one hmax').mpr (le_max_right _ _)
  · exact (div_le_one hmax).mpr (le_max_left _ _)

/-- For balanced binary classes (`n_+ = n_- > 0`) with `1 < n` and `0 < q`, every class-imbalance
weight equals `1` (`τ_i = 1`). -/
theorem imbalanceWeight_eq_one_of_balanced {n : ℕ} (hn : 1 < n) {q : ℝ} (hq : 0 < q)
    {y : Fin n → ℝ} (hpos : ∃ i : Fin n, y i = 1)
    (hbal : classPosCount y = classNegCount y) (i : Fin n) :
    imbalanceWeight q y i = 1 := by
  have htp : 0 < imbalanceTauPos q y := imbalanceTauPos_pos hn hq hpos
  have heq : imbalanceTauNeg q y = imbalanceTauPos q y := by
    rw [imbalanceTauNeg_def, imbalanceTauPos_def, hbal]
  rw [imbalanceWeight_def, heq, max_self, div_self htp.ne', ite_self]

/-- On balanced binary data (`n_+ = n_- > 0`) with `1 < n`, `0 < q`, and `r > 0`, the weighted
objective `weightedPrimalObj` reduces to the unweighted objective `primalObj q C 1 r ξ`. -/
theorem weightedPrimalObj_eq_primalObj_of_balanced {n : ℕ} (hn : 1 < n) {q C : ℝ} (hq : 0 < q)
    {y r ξ : Fin n → ℝ} (hr : ∀ i : Fin n, 0 < r i) (hpos : ∃ i : Fin n, y i = 1)
    (hbal : classPosCount y = classNegCount y) :
    weightedPrimalObj q C y r ξ = primalObj q C (fun _ ↦ 1) r ξ := by
  rw [weightedPrimalObj_def, primalObj_def]
  have hsum1 : ∑ i : Fin n, (imbalanceWeight q y i) ^ q / (r i) ^ q =
      ∑ i : Fin n, (r i) ^ (-q) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [imbalanceWeight_eq_one_of_balanced hn hq hpos hbal i, Real.one_rpow, one_div,
      Real.rpow_neg (hr i).le]
  have hsum2 : ∑ i : Fin n, (1 : ℝ) * ξ i = ∑ i : Fin n, ξ i := by simp
  rw [hsum1, hsum2]

/-- Index set `S = {i | y_i sgn(β + x_iᵀ w) ≤ 0}` of misclassified training/testing points
(line 1306). -/
def misclassifiedSet {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i * Real.sign (β + (Xᵀ *ᵥ w.ofLp) i) ≤ 0

theorem misclassifiedSet_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    misclassifiedSet X y w β =
      Finset.univ.filter fun i ↦ y i * Real.sign (β + (Xᵀ *ᵥ w.ofLp) i) ≤ 0 := by
  rfl

@[simp, grind =]
theorem mem_misclassifiedSet_iff {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (i : Fin n) :
    i ∈ misclassifiedSet X y w β ↔ y i * Real.sign (β + (Xᵀ *ᵥ w.ofLp) i) ≤ 0 := by
  simp [misclassifiedSet_def]

/-- Percentage classification error rate `(|S| / n) × 100` (line 1306). -/
def classificationErrorRate {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) : ℝ :=
  ((misclassifiedSet X y w β).card : ℝ) / (n : ℝ) * 100

theorem classificationErrorRate_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    classificationErrorRate X y w β =
      ((misclassifiedSet X y w β).card : ℝ) / (n : ℝ) * 100 := by
  rfl

theorem classificationErrorRate_nonneg {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    0 ≤ classificationErrorRate X y w β := by
  rw [classificationErrorRate_def]
  positivity

/-- Upper bound `classificationErrorRate ≤ 100` for nonempty sample sets (`0 < n`)
(line 1306). -/
theorem classificationErrorRate_le_hundred {d n : ℕ} (hn : 0 < n) (X : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin d)) (β : ℝ) :
    classificationErrorRate X y w β ≤ 100 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : ((misclassifiedSet X y w β).card : ℝ) ≤ (n : ℝ) := by
    have h1 : (misclassifiedSet X y w β).card ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (misclassifiedSet X y w β)
    exact Nat.cast_le.mpr h1
  have hdiv : ((misclassifiedSet X y w β).card : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr hcard
  rw [classificationErrorRate_def]
  linarith

/-- Zero classification error on nonempty binary-labeled samples (`0 < n`) when every sample has
strictly positive signed margin `y_i (β + x_iᵀ w) > 0` (line 1306). -/
theorem classificationErrorRate_eq_zero_of_strict_margin {d n : ℕ} (hn : 0 < n)
    (X : Matrix (Fin d) (Fin n) ℝ) {y : Fin n → ℝ} (hy : IsBinaryLabels y)
    (w : EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (hmargin : ∀ i : Fin n, 0 < y i * (β + (Xᵀ *ᵥ w.ofLp) i)) :
    classificationErrorRate X y w β = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hempty : misclassifiedSet X y w β = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hle : y i * Real.sign (β + (Xᵀ *ᵥ w.ofLp) i) ≤ 0 :=
      (mem_misclassifiedSet_iff X y w β i).mp hi
    have hm := hmargin i
    rcases hy i with hy1 | hym1
    · rw [hy1, one_mul] at hm hle
      rw [Real.sign_of_pos hm] at hle
      linarith
    · rw [hym1] at hm hle
      have hneg : β + (Xᵀ *ᵥ w.ofLp) i < 0 := by linarith
      rw [Real.sign_of_neg hneg] at hle
      linarith
  rw [classificationErrorRate_def, hempty, Finset.card_empty, CharP.cast_eq_zero]
  rw [mul_eq_zero]
  left
  rw [div_eq_iff hn_pos.ne', zero_mul]

/-- Joint non-vacuity sanity check on separable `Fin 2` data (`d = 2, n = 2, q = 1, C = 2, e = 1`):
`x₀ = (1, 0), y₀ = +1`, `x₁ = (-1, 0), y₁ = -1`, `w* = (1, 0)`, `β* = 0`, `r* = (1, 1)`,
`ξ* = (0, 0)`, `α* = (1, 1)` simultaneously satisfy `X ≠ 0`, `0 < dataScaleFactor X`, scaled
primal feasibility and optimality, zero relative KKT residuals and duality gap for every `D`, unit
imbalance weights `τ_i = 1`, and zero classification error rate. -/
theorem exists_scaled_kkt_metrics_witness_fin2 :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (y r ξ α : Fin 2 → ℝ) (w : EuclideanSpace ℝ (Fin 2))
      (β : ℝ),
      X ≠ 0 ∧
      0 < dataScaleFactor X ∧
      IsBinaryLabels y ∧
      (∃ i : Fin 2, y i = 1) ∧
      (∃ j : Fin 2, y j = -1) ∧
      IsScaledPrimalFeasible (dataScaleFactor X)
        (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r ξ
        (dataScaleFactor X • w) (dataScaleFactor X • w) β ∧
      (∀ r' ξ' wtilde' utilde' β',
        IsScaledPrimalFeasible (dataScaleFactor X)
          (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r' ξ'
          wtilde' utilde' β' →
        primalObj 1 2 (fun _ ↦ 1) r ξ ≤ primalObj 1 2 (fun _ ↦ 1) r' ξ') ∧
      relResidualC 1 2 (fun _ ↦ 1) y r ξ α = 0 ∧
      (∀ D : Matrix (Fin 2) (Fin 2) ℝ,
        relResidualP 2 (dataScaleFactor X) D
          (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r ξ
          (dataScaleFactor X • w) (dataScaleFactor X • w) β = 0) ∧
      relResidualD 2 (fun _ ↦ 1) α = 0 ∧
      relDualityGap 1 2 (dataScaleFactor X) (fun _ ↦ 1)
        (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) r ξ α = 0 ∧
      (∀ i : Fin 2, imbalanceWeight 1 y i = 1) ∧
      classificationErrorRate X y w β = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 0]]
  let y : Fin 2 → ℝ := ![1, -1]
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let ξ : Fin 2 → ℝ := fun _ ↦ 0
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let β : ℝ := 0
  have hX : X ≠ 0 := by
    intro h0
    have h := congr_fun (congr_fun h0 0) 0
    simp [X] at h
  have hz : 0 < dataScaleFactor X := dataScaleFactor_pos hX
  have hy : IsBinaryLabels y := by
    intro i; fin_cases i <;> simp [y]
  have hpos : ∃ i : Fin 2, y i = 1 := ⟨0, by simp [y]⟩
  have hneg : ∃ j : Fin 2, y j = -1 := ⟨1, by simp [y]⟩
  have hkkt : IsDwdKKT 1 2 (fun _ ↦ 1) (signedDataMatrix X y) y r w β ξ α := by
    refine ⟨?_, ?_, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
      fun _ ↦ le_rfl, by simp [ξ], fun _ ↦ by norm_num, Or.inl ⟨?_, ?_⟩⟩
    · intro i
      fin_cases i <;>
        simp [X, y, w, r, ξ, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [y, α, Fin.sum_univ_two]
    · intro h0
      have h := congr_fun h0 0
      simp [X, y, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    · have hw_norm : ‖w‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [w, Fin.sum_univ_two]
      have hZa_eq : (WithLp.toLp 2 (signedDataMatrix X y *ᵥ α) :
          EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • w := by
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i
        · simp [X, y, w, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          norm_num
        · simp [X, y, w, α, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hZa_eq, norm_smul, Real.norm_of_nonneg (by norm_num), hw_norm, smul_smul]
      norm_num
  have hopt :
      IsScaledPrimalFeasible (dataScaleFactor X)
          (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r ξ
          (dataScaleFactor X • w) (dataScaleFactor X • w) β ∧
        ∀ r' ξ' wtilde' utilde' β',
          IsScaledPrimalFeasible (dataScaleFactor X)
            (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r' ξ'
            wtilde' utilde' β' →
          primalObj 1 2 (fun _ ↦ 1) r ξ ≤ primalObj 1 2 (fun _ ↦ 1) r' ξ' := by
    refine (scaled_optimal_equiv_primal_optimal hz (fun _ ↦ 1) (signedDataMatrix X y)
      y r ξ (dataScaleFactor X • w) (dataScaleFactor X • w) β).mpr ⟨⟨?_, ?_⟩, rfl⟩
    · simpa [inv_smul_smul₀ hz.ne'] using hkkt.primalFeasible
    · intro r' ξ' w' β' hp'
      exact hkkt.primal_optimal zero_lt_one hp'
  have hres : ∀ D : Matrix (Fin 2) (Fin 2) ℝ,
      relResidualC 1 2 (fun _ ↦ 1) y r ξ α = 0 ∧
      relResidualP 2 (dataScaleFactor X) D
        (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) y r ξ
        (dataScaleFactor X • w) (dataScaleFactor X • w) β = 0 ∧
      relResidualD 2 (fun _ ↦ 1) α = 0 ∧
      relDualityGap 1 2 (dataScaleFactor X) (fun _ ↦ 1)
        (scaledDataMatrix (dataScaleFactor X) (signedDataMatrix X y)) r ξ α = 0 :=
    fun D ↦ relativeResiduals_eq_zero_of_isDwdKKT zero_lt_one (by norm_num) hz D hkkt
  have hbal : classPosCount y = classNegCount y := by
    rw [classPosCount_def, classNegCount_def]
    have hp1 : (Finset.univ.filter fun i : Fin 2 ↦ y i = 1) = {0} := by
      ext i; fin_cases i <;> simp [y]; norm_num
    have hn1 : (Finset.univ.filter fun i : Fin 2 ↦ y i = -1) = {1} := by
      ext i; fin_cases i <;> simp [y]; norm_num
    rw [hp1, hn1, Finset.card_singleton, Finset.card_singleton]
  have hmargin : ∀ i : Fin 2, 0 < y i * (β + (Xᵀ *ᵥ w.ofLp) i) := by
    intro i
    fin_cases i <;>
      simp [X, y, w, β, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨X, y, r, ξ, α, w, β, hX, hz, hy, hpos, hneg, hopt.1, hopt.2,
    (hres 0).1, fun D ↦ (hres D).2.1, (hres 0).2.2.1, (hres 0).2.2.2,
    fun i ↦ imbalanceWeight_eq_one_of_balanced (by decide) zero_lt_one hpos hbal i,
    classificationErrorRate_eq_zero_of_strict_margin (by decide) X hy w β hmargin⟩

end

end Papers.arxiv_2305_12019
