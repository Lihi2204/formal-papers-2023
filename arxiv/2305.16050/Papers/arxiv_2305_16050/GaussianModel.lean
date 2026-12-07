module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Legendre
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Phi4Integral

import PaperLib.Order.Partition.Pairing
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Exact Gaussian Model and Smooth Coupling Extension for $\Phi^4$ Theory

Exact closed-form evaluation of the non-interacting (`V₄ = 0`) $\Phi^4$ partition function,
free energy, connected Green's functions (`G₁`–`G₄`), Isserlis–Wick moments, and second
Legendre transform (`\hat{\Lambda}₂` and `\Lambda₂^{int}`), together with a `C^k`-smooth
coupling extension `phi4CoupledPartition` / `phi4CoupledFreeEnergy` via `taylorExpCut` agreeing
with the repulsive $\Phi^4$ model for all `ε ≥ 0` while remaining `C^k` in an open neighborhood
of `{0} ×ˢ posDefNegDomain p`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Exact Gaussian integral and moments: `integral_exp_phi4Action_zero`, `phi4Partition_gaussian`,
  `phi4FreeEnergy_gaussian`, `phi4Expect_zero_eq_integral_multivariateGaussian`,
  `phi4Expect_gaussian_zero_mul`, `phi4Expect_gaussian_zero_mul_four`.
* Exact Gaussian cumulants and second Legendre transform: `partial1_phi4FreeEnergy_gaussian`,
  `partial1_partial1_phi4FreeEnergy_gaussian`, `paramG3_phi4FreeEnergy_gaussian`,
  `paramG4_phi4FreeEnergy_gaussian`, `paramHatGrad_gaussian_surj`, `hatLambda2_gaussian`,
  `Lambda2Int_gaussian`, `partial1_partial1_hatLambda2_gaussian`, `effMass2_gaussian`.
* Smooth coupling cutoff and extension: `taylorExpCut`, `contDiff_taylorExpCut`,
  `phi4CoupledPartition`, `phi4CoupledFreeEnergy`, `coupledPosDomain`,
  `contDiffOn_phi4CoupledPartition`, `contDiffOn_phi4CoupledFreeEnergy`,
  `deriv_coupling_phi4CoupledFreeEnergy_zero`.

## Source correspondence

Supports the perturbative verification in Appendix C (`sec:appendix_concreteExample`) and the
non-vacuity and source-discrepancy counterexamples for `Paper.tex`
(arXiv:2305.16050v2).

## Formalization Notes

See `README.md#formalization-notes`. None in this module.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Exact Gaussian Integral, Free Energy, and Multivariate Gaussian Bridge -/

section GaussianIntegral

variable {p : ℕ}

private lemma matrix_posDef_inv_inv {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin p) (Fin p) ℝ) (v : FieldSpace p) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toEuclideanLin_one_apply (v : FieldSpace p) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  ext i
  simp only [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma toEuclideanLin_inv_cancel {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (v : FieldSpace p) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), toEuclideanLin_one_apply]

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian)
    (x y : FieldSpace p) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪A.toEuclideanLin x, y⟫ := by
  have hadj : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]
  rw [← LinearMap.adjoint_inner_left, hadj]

private lemma inner_toEuclideanLin_eq_neg_two_phi4Quadratic (V₂ : SymMat p) (x : FieldSpace p) :
    ⟪x, (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x⟫ = -2 * phi4Quadratic V₂ x := by
  rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply, phi4Quadratic_def]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
    Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  have hsum : (∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x b * x a) =
      ∑ a : Fin p, ∑ b : Fin p, (V₂ : Matrix (Fin p) (Fin p) ℝ) a b * x a * x b :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]; ring

private lemma exp_phi4Action_zero_eq_const_mul_gaussianPDFReal
    {V₁ : FieldSpace p} {V₂ : SymMat p} (hz : (V₁, V₂) ∈ posDefNegDomain p) (x : FieldSpace p) :
    Real.exp (phi4Action V₁ V₂ 0 x) =
      ((2 * Real.pi) ^ ((p : ℝ) / 2) *
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).det ^ (-(1 / 2 : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * ⟪V₁, (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin V₁⟫)) *
        TauCeti.Probability.multivariateGaussianPDFReal
          ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin V₁)
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ x := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(V₂ : Matrix (Fin p) (Fin p) ℝ)
  have hA : A.PosDef := (mem_posDefNegDomain_iff (V₁, V₂)).mp hz
  have hdetA : 0 < A.det := hA.det_pos
  let S : Matrix (Fin p) (Fin p) ℝ := A⁻¹
  let m : FieldSpace p := S.toEuclideanLin V₁
  have hS_inv : S⁻¹ = A := matrix_posDef_inv_inv hA
  have hAm : A.toEuclideanLin m = V₁ := toEuclideanLin_inv_cancel hA V₁
  have hquad : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ =
      -2 * phi4Quadratic V₂ x - 2 * ⟪V₁, x⟫ + ⟪V₁, S.toEuclideanLin V₁⟫ := by
    rw [hS_inv, map_sub, hAm, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_symm hA.isHermitian m x, hAm,
      inner_toEuclideanLin_eq_neg_two_phi4Quadratic V₂ x, real_inner_comm m V₁,
      real_inner_comm x V₁]
    ring
  have hact : phi4Action V₁ V₂ 0 x =
      -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2 + (1 / 2 : ℝ) * ⟪V₁, S.toEuclideanLin V₁⟫ := by
    rw [phi4Action_def, phi4Quartic_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hquad]; ring
  have hpi : (2 * Real.pi) ^ ((p : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card (Fin p) : ℝ) / 2) = 1 := by
    rw [Fintype.card_fin, ← Real.rpow_add (by positivity),
      show (p : ℝ) / 2 + -(p : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hdet_mul : A.det ^ (-(1 / 2 : ℝ)) * S.det ^ (-(1 : ℝ) / 2) = 1 := by
    have hSdet : S.det = A.det ^ (-1 : ℝ) := by
      simp [S, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.rpow_neg_one]
    rw [hSdet, ← Real.rpow_mul hdetA.le, ← Real.rpow_add hdetA]; norm_num
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, hact, Real.exp_add]
  calc Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) *
        Real.exp ((1 / 2 : ℝ) * ⟪V₁, S.toEuclideanLin V₁⟫)
      = ((2 * Real.pi) ^ ((p : ℝ) / 2) * (2 * Real.pi) ^ (-(Fintype.card (Fin p) : ℝ) / 2)) *
          (A.det ^ (-(1 / 2 : ℝ)) * S.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) *
            Real.exp ((1 / 2 : ℝ) * ⟪V₁, S.toEuclideanLin V₁⟫)) := by
          rw [hpi, hdet_mul, one_mul, one_mul]
    _ = _ := by ring

private lemma integral_mul_exp_phi4Action_zero {V₁ : FieldSpace p} {V₂ : SymMat p}
    (hz : (V₁, V₂) ∈ posDefNegDomain p) (P : FieldSpace p → ℝ) :
    ∫ x : FieldSpace p, P x * Real.exp (phi4Action V₁ V₂ 0 x) =
      ((2 * Real.pi) ^ ((p : ℝ) / 2) *
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).det ^ (-(1 / 2 : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * ⟪V₁, (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin V₁⟫)) *
        ∫ x : FieldSpace p, P x ∂(ProbabilityTheory.multivariateGaussian
          ((-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin V₁)
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹) := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(V₂ : Matrix (Fin p) (Fin p) ℝ)
  have hS : A⁻¹.PosDef := ((mem_posDefNegDomain_iff (V₁, V₂)).mp hz).inv
  let m : FieldSpace p := A⁻¹.toEuclideanLin V₁
  let Z₀ : ℝ := (2 * Real.pi) ^ ((p : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
    Real.exp ((1 / 2 : ℝ) * ⟪V₁, m⟫)
  have heq : (fun x : FieldSpace p ↦ P x * Real.exp (phi4Action V₁ V₂ 0 x)) =
      fun x ↦ Z₀ * (TauCeti.Probability.multivariateGaussianPDFReal m A⁻¹ x * P x) := by
    ext x; rw [exp_phi4Action_zero_eq_const_mul_gaussianPDFReal hz x]; ring
  rw [heq, MeasureTheory.integral_const_mul,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  simp only [TauCeti.Probability.multivariateGaussianPDF_def]
  rw [TauCeti.Probability.integral_withDensity_ofReal (μ := (volume : Measure (FieldSpace p)))
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m A⁻¹).aemeasurable
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m A⁻¹)) P]
  simp [smul_eq_mul, Z₀, A, m]

/-- Exact closed-form evaluation of the Gaussian (`V₄ = 0`) path integral on `FieldSpace p`. -/
theorem integral_exp_phi4Action_zero {V₁ : FieldSpace p} {V₂ : SymMat p}
    (hz : (V₁, V₂) ∈ posDefNegDomain p) :
    ∫ x : FieldSpace p, Real.exp (phi4Action V₁ V₂ 0 x) =
      (2 * Real.pi) ^ ((p : ℝ) / 2) * (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).det ^ (-(1 / 2 : ℝ)) *
        Real.exp ((1 / 2 : ℝ) *
          ⟪V₁, (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin V₁⟫) := by
  simpa using integral_mul_exp_phi4Action_zero hz (fun _ ↦ (1 : ℝ))

/-- Exact Gaussian (`V₄ = 0`) partition function `Z` on `posDefNegDomain p`. -/
theorem phi4Partition_gaussian (N : ℝ) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    phi4Partition N 0 z =
      N * ((2 * Real.pi) ^ ((p : ℝ) / 2) *
        (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).det ^ (-(1 / 2 : ℝ)) *
        Real.exp ((1 / 2 : ℝ) *
          ⟪z.1, (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1⟫)) := by
  rw [phi4Partition_def, integral_exp_phi4Action_zero hz]

/-- Exact Gaussian (`V₄ = 0`) free energy `W = Real.log Z` on `posDefNegDomain p`. -/
theorem phi4FreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) :
    phi4FreeEnergy N 0 z =
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) -
        (1 / 2 : ℝ) * Real.log (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).det +
        (1 / 2 : ℝ) * ⟪z.1, (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1⟫ := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(z.2 : Matrix (Fin p) (Fin p) ℝ)
  have hdet : 0 < A.det := ((mem_posDefNegDomain_iff z).mp hz).det_pos
  have hmul : phi4Partition N 0 z =
      ((N * (2 * Real.pi) ^ ((p : ℝ) / 2)) * A.det ^ (-(1 / 2 : ℝ))) *
        Real.exp ((1 / 2 : ℝ) * ⟪z.1, A⁻¹.toEuclideanLin z.1⟫) := by
    rw [phi4Partition_gaussian N hz]; ring
  rw [phi4FreeEnergy_def, hmul, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hdet]
  ring

/-- General Gaussian expectation identity expressing `phi4Expect 0 z P` as integration against
`ProbabilityTheory.multivariateGaussian (A⁻¹.toEuclideanLin z.1) A⁻¹`. -/
theorem phi4Expect_gaussian_eq_integral_multivariateGaussian {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (P : FieldSpace p → ℝ) :
    phi4Expect 0 z P =
      ∫ x : FieldSpace p, P x ∂(ProbabilityTheory.multivariateGaussian
        ((-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1)
        (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹) := by
  have hdet : 0 < (-(z.2 : Matrix (Fin p) (Fin p) ℝ)).det :=
    ((mem_posDefNegDomain_iff z).mp hz).det_pos
  rw [phi4Expect_def, integral_mul_exp_phi4Action_zero hz P, integral_exp_phi4Action_zero hz]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Centered Gaussian (`V₁ = 0, V₄ = 0`) expectation bridge to
`ProbabilityTheory.multivariateGaussian 0 (-(V₂ : Matrix))⁻¹`. -/
theorem phi4Expect_zero_eq_integral_multivariateGaussian {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (P : FieldSpace p → ℝ) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂) P =
      ∫ x : FieldSpace p, P x ∂(ProbabilityTheory.multivariateGaussian 0
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹) := by
  simpa using phi4Expect_gaussian_eq_integral_multivariateGaussian hV₂ P

/-- Arbitrary `n`-point centered Gaussian moment via Isserlis–Wick pair partitions. -/
theorem phi4Expect_gaussian_zero_prod {α : Type*} [DecidableEq α] {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (s : Finset α) (idx : α → Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ ∏ u ∈ s, x (idx u)) =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition s ↦ P.IsPairing),
        ∏ B ∈ P.parts, ProbabilityTheory.pairBlockWeight
          (fun u v ↦ (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ (idx u) (idx v)) B := by
  have hA : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef := (mem_posDefNegDomain_iff (0, V₂)).mp hV₂
  rw [phi4Expect_zero_eq_integral_multivariateGaussian hV₂]
  exact ProbabilityTheory.integral_prod_eval_multivariateGaussian_zero hA.inv.posSemidef s idx

/-- Odd-order field moments vanish in the centered Gaussian (`V₁ = 0, V₄ = 0`) theory. -/
theorem phi4Expect_gaussian_zero_odd {α : Type*} {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) {s : Finset α} (hs : Odd s.card)
    (idx : α → Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ ∏ u ∈ s, x (idx u)) = 0 := by
  have hA : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef := (mem_posDefNegDomain_iff (0, V₂)).mp hV₂
  rw [phi4Expect_zero_eq_integral_multivariateGaussian hV₂]
  exact ProbabilityTheory.integral_prod_eval_multivariateGaussian_zero_of_odd
    hA.inv.posSemidef hs idx

private lemma sum_filter_isPairing_two {α : Type*} [DecidableEq α] (g : Finset α → ℝ)
    {u v : α} (huv : u ≠ v) :
    (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition ({u, v} : Finset α) ↦ Q.IsPairing),
        ∏ B ∈ Q.parts, g B) = g {u, v} := by
  have hbot : (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition (∅ : Finset α) ↦ Q.IsPairing),
      ∏ B ∈ Q.parts, g B) = 1 := by
    have huniq :
        Finset.univ.filter (fun Q : Finpartition (∅ : Finset α) ↦ Q.IsPairing) = {⊥} := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext B
        simp only [Finpartition.parts_bot, Finset.map_empty, Finset.notMem_empty, iff_false]
        exact fun hB ↦ absurd (Finset.subset_empty.mp (Q.le hB)) (Q.ne_bot hB)
      · rintro rfl; rw [Finpartition.isPairing_iff]; intro B hB; simp at hB
    rw [huniq, Finset.sum_singleton]; simp
  rw [Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_insert_self u {v}) g,
    Finset.erase_insert (Finset.notMem_singleton.mpr huv), Finset.sum_singleton,
    Finset.erase_singleton, hbot, mul_one]

/-- Exact Gaussian 2-point moment `⟨x_a x_b⟩₀ = (-V₂)⁻¹_{ab}` at `V₁ = 0`. -/
theorem phi4Expect_gaussian_zero_mul {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b : Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂) (fun x ↦ x a * x b) =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a b := by
  have hsymm : (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂).inv.isHermitian
  let idx : Fin 2 → Fin p := ![a, b]
  have hprod : (fun x : FieldSpace p ↦ x a * x b) = fun x ↦ ∏ u : Fin 2, x (idx u) := by
    ext x; simp [Fin.prod_univ_two, idx]
  rw [hprod, phi4Expect_gaussian_zero_prod hV₂ Finset.univ idx,
    show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    sum_filter_isPairing_two _ (by decide)]
  exact ProbabilityTheory.pairBlockWeight_pair (by decide) (by simp [idx, hsymm.apply])

/-- Exact Gaussian 4-point Isserlis–Wick moment at `V₁ = 0`. -/
theorem phi4Expect_gaussian_zero_mul_four {V₂ : SymMat p}
    (hV₂ : ((0 : FieldSpace p), V₂) ∈ posDefNegDomain p) (a b c d : Fin p) :
    phi4Expect (0 : Fin p → Fin p → Fin p → Fin p → ℝ) (0, V₂)
        (fun x ↦ x a * x b * x c * x d) =
      (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a b *
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ c d +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a c *
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ b d +
        (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ a d *
          (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ b c := by
  have hsymm : (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp ((mem_posDefNegDomain_iff (0, V₂)).mp hV₂).inv.isHermitian
  let idx : Fin 4 → Fin p := ![a, b, c, d]
  have hi0 : idx 0 = a := rfl; have hi1 : idx 1 = b := rfl
  have hi2 : idx 2 = c := rfl; have hi3 : idx 3 = d := rfl
  let K : Fin 4 → Fin 4 → ℝ := fun u v ↦ (-(V₂ : Matrix (Fin p) (Fin p) ℝ))⁻¹ (idx u) (idx v)
  have hK (u v : Fin 4) : K u v = K v u := hsymm.apply (idx v) (idx u)
  have hprod : (fun x : FieldSpace p ↦ x a * x b * x c * x d) =
      fun x ↦ ∏ u : Fin 4, x (idx u) := by
    ext x; simp [Fin.prod_univ_four, idx]
  rw [hprod, phi4Expect_gaussian_zero_prod hV₂ Finset.univ idx,
    Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (0 : Fin 4))
      (ProbabilityTheory.pairBlockWeight K),
    show (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    show ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} by decide,
    show ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} by decide,
    sum_filter_isPairing_two _ (by decide), sum_filter_isPairing_two _ (by decide),
    sum_filter_isPairing_two _ (by decide),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 0 1),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 2 3),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 0 2),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 1 3),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 0 3),
    ProbabilityTheory.pairBlockWeight_pair (by decide) (hK 1 2)]
  simp only [K, hi0, hi1, hi2, hi3]
  ring

end GaussianIntegral

/-! ### 2. Exact Gaussian Derivatives and Second Legendre Transform -/

section GaussianLegendre

variable {p : ℕ}

private lemma partial1_eq_slice_fderiv {F : ParamSpace p → ℝ} {z : ParamSpace p}
    (hF : DifferentiableAt ℝ F z) {L : FieldSpace p →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun w₁ : FieldSpace p ↦ F (w₁, z.2)) L z.1) (a : Fin p) :
    partial1 F a z = L (eVec a) := by
  have hι : HasFDerivAt (fun w₁ : FieldSpace p ↦ (w₁, z.2))
      (ContinuousLinearMap.inl ℝ (FieldSpace p) (SymMat p)) z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hf := (hF.hasFDerivAt.comp z.1 hι).unique hL
  simpa [partial1_def] using DFunLike.congr_fun hf (eVec a)

/-- Exact connected 1-point Green's function `G₁ = (-V₂)⁻¹ V₁` for the Gaussian theory. -/
theorem partial1_phi4FreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a : Fin p) :
    partial1 (phi4FreeEnergy N 0) a z =
      ((-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹.toEuclideanLin z.1) a := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(z.2 : Matrix (Fin p) (Fin p) ℝ)
  have hA : A.PosDef := (mem_posDefNegDomain_iff z).mp hz
  let L : FieldSpace p →L[ℝ] FieldSpace p := Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹
  let C : ℝ := Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) - (1 / 2 : ℝ) * Real.log A.det
  have hinner : HasFDerivAt (fun w₁ : FieldSpace p ↦ ⟪w₁, L w₁⟫)
      ((2 : ℝ) • innerSL ℝ (L z.1)) z.1 := by
    refine ((hasFDerivAt_id z.1).inner ℝ (L.hasFDerivAt (x := z.1))).congr_fderiv
      (ContinuousLinearMap.ext fun h ↦ ?_)
    have hL_symm : ⟪z.1, L h⟫ = ⟪L z.1, h⟫ := by
      simpa [L, Matrix.toEuclideanCLM_apply] using
        inner_toEuclideanLin_symm hA.inv.isHermitian z.1 h
    simp [fderivInnerCLM_apply, hL_symm, real_inner_comm]; ring
  have hquad : HasFDerivAt (fun w₁ : FieldSpace p ↦ C + (1 / 2 : ℝ) * ⟪w₁, L w₁⟫)
      (innerSL ℝ (L z.1)) z.1 := by
    have hhalf := (hinner.const_mul (1 / 2 : ℝ)).const_add C
    rwa [show (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ (L z.1)) = innerSL ℝ (L z.1) by
      ext h; simp] at hhalf
  have hW_diff : DifferentiableAt ℝ (phi4FreeEnergy N 0) z :=
    ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hz)).differentiableAt (by simp)
  have hslice : HasFDerivAt (fun w₁ : FieldSpace p ↦ phi4FreeEnergy N 0 (w₁, z.2))
      (innerSL ℝ (L z.1)) z.1 := by
    refine hquad.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w₁ ↦ ?_)
    dsimp only; rw [phi4FreeEnergy_gaussian hN ((mem_posDefNegDomain_iff (w₁, z.2)).mpr hA)]
    simp [C, L, Matrix.toEuclideanCLM_apply, A]
  simpa [L, Matrix.toEuclideanCLM_apply] using partial1_eq_slice_fderiv hW_diff hslice a

/-- Exact connected 2-point Green's function `G₂ = (-V₂)⁻¹` for the Gaussian theory. -/
theorem partial1_partial1_phi4FreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b : Fin p) :
    partial1 (partial1 (phi4FreeEnergy N 0) a) b z =
      (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ a b := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(z.2 : Matrix (Fin p) (Fin p) ℝ)
  have hA : A.PosDef := (mem_posDefNegDomain_iff z).mp hz
  let L : FieldSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
  have hp1_diff : DifferentiableAt ℝ (partial1 (phi4FreeEnergy N 0) a) z :=
    ((contDiffOn_partial1 (isOpen_posDefNegDomain p) (m := 1)
      ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp)) a).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hz)).differentiableAt one_ne_zero
  have hslice : HasFDerivAt (fun w₁ : FieldSpace p ↦ partial1 (phi4FreeEnergy N 0) a (w₁, z.2))
      L z.1 := by
    refine L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w₁ ↦ ?_)
    dsimp only
    rw [partial1_phi4FreeEnergy_gaussian hN ((mem_posDefNegDomain_iff (w₁, z.2)).mpr hA) a]
    simp [L, Matrix.toEuclideanCLM_apply, A]
  rw [partial1_eq_slice_fderiv hp1_diff hslice b]
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹) (eVec b)) a = A⁻¹ a b
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp_rw [eVec_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

/-- Vanishing connected 3-point Green's function `G₃ = 0` for the Gaussian theory. -/
theorem paramG3_phi4FreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b c : Fin p) :
    paramG3 (phi4FreeEnergy N 0) z a b c = 0 := by
  let A : Matrix (Fin p) (Fin p) ℝ := -(z.2 : Matrix (Fin p) (Fin p) ℝ)
  have hA : A.PosDef := (mem_posDefNegDomain_iff z).mp hz
  have hp2_diff : DifferentiableAt ℝ (fun w ↦ paramG2 (phi4FreeEnergy N 0) w a b) z :=
    ((contDiffOn_paramG2 (isOpen_posDefNegDomain p) (m := 1)
      ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp)) a b).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hz)).differentiableAt one_ne_zero
  have hslice : HasFDerivAt (fun w₁ : FieldSpace p ↦ paramG2 (phi4FreeEnergy N 0) (w₁, z.2) a b)
      (0 : FieldSpace p →L[ℝ] ℝ) z.1 := by
    refine (hasFDerivAt_const (A⁻¹ a b) z.1).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun w₁ ↦ ?_)
    dsimp only
    rw [paramG2_def, partial1_partial1_phi4FreeEnergy_gaussian hN
      ((mem_posDefNegDomain_iff (w₁, z.2)).mpr hA) a b]
  simpa [paramG3_def] using partial1_eq_slice_fderiv hp2_diff hslice c

/-- Vanishing connected 4-point Green's function `G₄ = 0` for the Gaussian theory. -/
theorem paramG4_phi4FreeEnergy_gaussian {N : ℝ} (hN : 0 < N) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) (a b c d : Fin p) :
    paramG4 (phi4FreeEnergy N 0) z a b c d = 0 := by
  have hev : (fun w ↦ paramG3 (phi4FreeEnergy N 0) w a b c) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_posDefNegDomain p).mem_nhds hz] with w hw
    exact paramG3_phi4FreeEnergy_gaussian hN hw a b c
  rw [paramG4_def, partial1_congr_of_eventuallyEq hev, partial1_const]

/-- Any repulsive $\Phi^4$ free energy satisfies `HasSchwinger2Rel` on `posDefNegDomain p`. -/
theorem hasSchwinger2Rel_phi4FreeEnergy {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) :
    HasSchwinger2Rel (phi4FreeEnergy N V₄) (posDefNegDomain p) :=
  (HasSchwinger2Rel_iff _ _).mpr fun z hz a b ↦ by
    simp_rw [paramG2_def, paramG1_def]
    exact partial2_phi4FreeEnergy_eq hN hV₄ hz a b

/-- Every `(G₁, G₂)` with `G₂.PosDef` lies in the image of `paramHatGrad (phi4FreeEnergy N 0)`,
with explicit inverse `(G₂⁻¹ V₁, -TauCeti.symmetricInv G₂)`. -/
theorem paramHatGrad_gaussian_surj {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p) (G₂ : SymMat p)
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    (G₁, G₂) ∈ paramHatGrad (phi4FreeEnergy N 0) '' posDefNegDomain p ∧
      invHatGrad (phi4FreeEnergy N 0) (posDefNegDomain p) (G₁, G₂) =
        (WithLp.toLp 2 ((G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ G₁.ofLp),
          -TauCeti.symmetricInv G₂) := by
  let z : ParamSpace p :=
    (WithLp.toLp 2 ((G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ G₁.ofLp), -TauCeti.symmetricInv G₂)
  have hz : z ∈ posDefNegDomain p := by
    simpa [mem_posDefNegDomain_iff, z, TauCeti.coe_symmetricInv] using hG₂.inv
  have hA_inv : (-(z.2 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = (G₂ : Matrix (Fin p) (Fin p) ℝ) := by
    simp [z, TauCeti.coe_symmetricInv, matrix_posDef_inv_inv hG₂]
  have hW_cd : ContDiffAt ℝ 2 (phi4FreeEnergy N 0) z :=
    ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp)).contDiffAt
      ((isOpen_posDefNegDomain p).mem_nhds hz)
  have hhat : paramHatGrad (phi4FreeEnergy N 0) z = (G₁, G₂) := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext a
      rw [paramHatGrad_fst_apply, paramG1_def, partial1_phi4FreeEnergy_gaussian hN hz a, hA_inv]
      have hmul : (G₂ : Matrix (Fin p) (Fin p) ℝ) * (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG₂.det_pos.ne')
      change ((G₂ : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin
        ((G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin G₁)) a = G₁ a
      rw [← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
    · ext a b
      rw [paramHatGrad_snd_apply hW_cd a b, paramG2_def,
        partial1_partial1_phi4FreeEnergy_gaussian hN hz a b, hA_inv]
  have hdiffeo := paramHatGrad_diffeo (isOpen_posDefNegDomain p) (convex_posDefNegDomain p)
    (n := 2) (by norm_num)
    ((contDiffOn_phi4FreeEnergy hN isRepulsive4Tensor_zero).of_le (by simp))
    (fun w hw _ hh ↦ fderiv_snd_phi4FreeEnergy_pos hN isRepulsive4Tensor_zero hw hh)
    (hasSchwinger2Rel_phi4FreeEnergy hN isRepulsive4Tensor_zero)
  exact ⟨⟨z, hz, hhat⟩, by rw [← hhat, hdiffeo.2.2.2.2.1 z hz]⟩

/-- Exact Gaussian substituted second Legendre transform `\hat{\Lambda}₂(G₁, G₂)`: explicitly
independent of `G₁`. -/
theorem hatLambda2_gaussian {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p) (G₂ : SymMat p)
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    hatLambda2 (phi4FreeEnergy N 0) (posDefNegDomain p) (G₁, G₂) =
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2 +
        (1 / 2 : ℝ) * Real.log (G₂ : Matrix (Fin p) (Fin p) ℝ).det := by
  let z : ParamSpace p :=
    (WithLp.toLp 2 ((G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ G₁.ofLp), -TauCeti.symmetricInv G₂)
  have hz : z ∈ posDefNegDomain p := by
    simpa [mem_posDefNegDomain_iff, z, TauCeti.coe_symmetricInv] using hG₂.inv
  have hmul : (G₂ : Matrix (Fin p) (Fin p) ℝ) * (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG₂.det_pos.ne')
  have hz1 : z.1 = (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin G₁ := rfl
  have hW_z : phi4FreeEnergy N 0 z =
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) +
        (1 / 2 : ℝ) * Real.log (G₂ : Matrix (Fin p) (Fin p) ℝ).det +
        (1 / 2 : ℝ) * ⟪G₁, (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin G₁⟫ := by
    have hA : -(z.2 : Matrix (Fin p) (Fin p) ℝ) = (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ := by
      simp [z, TauCeti.coe_symmetricInv]
    have hG2z : (G₂ : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z.1 = G₁ := by
      rw [hz1, ← toEuclideanLin_mul_apply, hmul, toEuclideanLin_one_apply]
    rw [phi4FreeEnergy_gaussian hN hz, hA, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Real.log_inv, matrix_posDef_inv_inv hG₂, hG2z, hz1, real_inner_comm]
    ring
  have htr_outer : (((outerSym G₁ : SymMat p) : Matrix (Fin p) (Fin p) ℝ) *
      (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹).trace =
      ⟪G₁, (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin G₁⟫ := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerSym_apply]
    rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hpair : paramInnerCLM p z (alphaOfBeta (G₁, G₂)) =
      -(p : ℝ) / 2 + (1 / 2 : ℝ) * ⟪G₁, (G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin G₁⟫ := by
    rw [paramInnerCLM_apply, alphaOfBeta_def, inner_smul_right, inner_add_right,
      show z.2 = -TauCeti.symmetricInv G₂ from rfl, inner_neg_left, inner_neg_left,
      selfAdjoint.inner_eq_trace_mul, selfAdjoint.inner_eq_trace_mul]
    change ⟪z.1, G₁⟫ + (1 / 2 : ℝ) * (-((G₂ : Matrix (Fin p) (Fin p) ℝ) *
        (TauCeti.symmetricInv G₂ : Matrix (Fin p) (Fin p) ℝ)).trace +
      -(((outerSym G₁ : SymMat p) : Matrix (Fin p) (Fin p) ℝ) *
        (TauCeti.symmetricInv G₂ : Matrix (Fin p) (Fin p) ℝ)).trace) = _
    rw [TauCeti.coe_symmetricInv, hmul, Matrix.trace_one, Fintype.card_fin, htr_outer, ← hz1,
      real_inner_comm z.1 G₁]
    ring
  rw [hatLambda2_def, Lambda2_def, ← invHatGrad_apply,
    (paramHatGrad_gaussian_surj hN G₁ G₂ hG₂).2, hW_z, hpair]
  ring

/-- Exact Gaussian Luttinger–Ward functional `\Lambda₂^{int}(G₁, G₂)`, constant on the
positive-definite cone. -/
theorem Lambda2Int_gaussian {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p) (G₂ : SymMat p)
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    Lambda2Int (phi4FreeEnergy N 0) (posDefNegDomain p) (G₁, G₂) =
      Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2 := by
  rw [Lambda2Int_def, hatLambda2_gaussian hN G₁ G₂ hG₂, halfLogDet_def]; ring

/-- First `(G₁)`-derivative of `\hat{\Lambda}₂` vanishes identically in the Gaussian model. -/
theorem partial1_hatLambda2_gaussian {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p) (G₂ : SymMat p)
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (c : Fin p) :
    partial1 (hatLambda2 (phi4FreeEnergy N 0) (posDefNegDomain p)) c (G₁, G₂) = 0 := by
  let C : ℝ := Real.log (N * (2 * Real.pi) ^ ((p : ℝ) / 2)) + (p : ℝ) / 2
  have hev : hatLambda2 (phi4FreeEnergy N 0) (posDefNegDomain p) =ᶠ[𝓝 (G₁, G₂)]
      fun y ↦ C + halfLogDet y := by
    filter_upwards [((TauCeti.isOpen_posDefMatrix p).preimage continuous_snd).mem_nhds hG₂]
      with y hy
    rw [hatLambda2_gaussian hN y.1 y.2 hy, halfLogDet_def]
  rw [partial1_congr_of_eventuallyEq hev, partial1_add (differentiableAt_const C)
    ((contDiffAt_halfLogDet (r := 1) hG₂).differentiableAt one_ne_zero),
    partial1_const, partial1_halfLogDet hG₂, add_zero]

/-- Second `(G₁, G₁)`-derivative of `\hat{\Lambda}₂` vanishes identically in the Gaussian
model. -/
theorem partial1_partial1_hatLambda2_gaussian {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p)
    (G₂ : SymMat p) (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (e c : Fin p) :
    partial1 (partial1 (hatLambda2 (phi4FreeEnergy N 0) (posDefNegDomain p)) c) e (G₁, G₂) =
      0 := by
  have hev : partial1 (hatLambda2 (phi4FreeEnergy N 0) (posDefNegDomain p)) c =ᶠ[𝓝 (G₁, G₂)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [((TauCeti.isOpen_posDefMatrix p).preimage continuous_snd).mem_nhds hG₂]
      with y hy
    exact partial1_hatLambda2_gaussian hN y.1 y.2 hy c
  rw [partial1_congr_of_eventuallyEq hev, partial1_const]

/-- Exact Gaussian effective mass matrix entry `effMass2 = -G₂⁻¹` in the `(G₁, G₂)` variables. -/
theorem effMass2_gaussian {N : ℝ} (hN : 0 < N) (G₁ : FieldSpace p) (G₂ : SymMat p)
    (hG₂ : (G₂ : Matrix (Fin p) (Fin p) ℝ).PosDef) (e c : Fin p) :
    effMass2 (phi4FreeEnergy N 0) (posDefNegDomain p) (G₁, G₂) e c =
      -(G₂ : Matrix (Fin p) (Fin p) ℝ)⁻¹ e c := by
  rw [effMass2_def, partial1_partial1_hatLambda2_gaussian hN G₁ G₂ hG₂ e c,
    (paramHatGrad_gaussian_surj hN G₁ G₂ hG₂).2, zero_add]
  simp [TauCeti.coe_symmetricInv]

end GaussianLegendre

/-! ### 3. Smooth Piecewise Exponential/Taylor Cutoff `taylorExpCut` -/

section TaylorExpCut

private def expTaylorPoly (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)

private lemma expTaylorPoly_zero (k : ℕ) : expTaylorPoly k 0 = 1 := by
  simp only [expTaylorPoly]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0

private lemma continuous_expTaylorPoly (k : ℕ) : Continuous (expTaylorPoly k) := by
  change Continuous (fun t ↦ ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ))
  fun_prop

private lemma hasDerivAt_expTaylorPoly (k : ℕ) (t : ℝ) :
    HasDerivAt (expTaylorPoly (k + 1)) (expTaylorPoly k t) t := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j + 1).factorial : ℝ))
        (t ^ j / (j.factorial : ℝ)) t := fun j _ ↦ by
    have hp := (hasDerivAt_pow (j + 1) t).div_const (((j + 1).factorial : ℝ))
    convert hp using 1
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj]
  have hcomb := (hasDerivAt_const t (1 : ℝ)).add (HasDerivAt.fun_sum hterm)
  simp only [zero_add] at hcomb
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [expTaylorPoly, Finset.sum_range_succ']
  simp [add_comm]

/-- `C^k`-smooth piecewise exponential / degree-`k` Taylor-polynomial cutoff agreeing with
`Real.exp t` on `t ≤ 0` and polynomially bounded on `t > 0`. -/
def taylorExpCut (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then Real.exp t else ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ)

theorem taylorExpCut_def (k : ℕ) (t : ℝ) :
    taylorExpCut k t =
      if t ≤ 0 then Real.exp t else ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ) := by
  rfl

theorem taylorExpCut_of_nonpos (k : ℕ) {t : ℝ} (ht : t ≤ 0) :
    taylorExpCut k t = Real.exp t := by
  simp [taylorExpCut_def, ht]

theorem taylorExpCut_of_pos (k : ℕ) {t : ℝ} (ht : 0 < t) :
    taylorExpCut k t = ∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ) := by
  simp [taylorExpCut_def, not_le.mpr ht]

@[simp]
theorem taylorExpCut_zero (k : ℕ) : taylorExpCut k 0 = 1 := by
  simp [taylorExpCut_def]

theorem taylorExpCut_pos (k : ℕ) (t : ℝ) : 0 < taylorExpCut k t := by
  by_cases ht : t ≤ 0
  · rw [taylorExpCut_of_nonpos k ht]; exact Real.exp_pos t
  · have ht0 : 0 ≤ t := (not_le.mp ht).le
    rw [taylorExpCut_of_pos k (not_le.mp ht)]
    have h0 : (0 : ℝ) < t ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
    refine lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j : ℕ ↦ t ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos k)))

@[fun_prop]
theorem continuous_taylorExpCut (k : ℕ) : Continuous (taylorExpCut k) := by
  have heq : taylorExpCut k =
      fun t ↦ if t ≤ 0 then Real.exp t else expTaylorPoly k t :=
    funext (taylorExpCut_def k)
  rw [heq]
  exact continuous_if_le continuous_id continuous_const Real.continuous_exp.continuousOn
    (continuous_expTaylorPoly k).continuousOn fun t ht ↦ by simp [ht, expTaylorPoly_zero]

/-- Exact derivative identity `HasDerivAt (taylorExpCut (k + 1)) (taylorExpCut k t) t`
holding identically on `ℝ`. -/
theorem hasDerivAt_taylorExpCut (k : ℕ) (t : ℝ) :
    HasDerivAt (taylorExpCut (k + 1)) (taylorExpCut k t) t := by
  have h_le : Set.EqOn (taylorExpCut (k + 1)) Real.exp (Iic 0) := fun s hs ↦
    taylorExpCut_of_nonpos (k + 1) hs
  have h_ge : Set.EqOn (taylorExpCut (k + 1)) (expTaylorPoly (k + 1)) (Ici 0) := fun s hs ↦ by
    rcases eq_or_lt_of_le (hs : (0 : ℝ) ≤ s) with rfl | hpos
    · simp [expTaylorPoly_zero]
    · exact taylorExpCut_of_pos (k + 1) hpos
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [taylorExpCut_of_nonpos k ht.le]
    exact (Real.hasDerivAt_exp t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iic_mem_nhds ht) fun s hs ↦ h_le hs)
  · have hd1 : HasDerivWithinAt (taylorExpCut (k + 1)) (1 : ℝ) (Iic 0) 0 :=
      ((Real.hasDerivAt_exp 0).hasDerivWithinAt.congr (fun s hs ↦ h_le hs)
        (by simp)).congr_deriv Real.exp_zero
    have hd2 : HasDerivWithinAt (taylorExpCut (k + 1)) (1 : ℝ) (Ici 0) 0 :=
      (((hasDerivAt_expTaylorPoly k 0).hasDerivWithinAt).congr (fun s hs ↦ h_ge hs)
        (by simp [expTaylorPoly_zero])).congr_deriv (expTaylorPoly_zero k)
    have hunion := hd1.union hd2
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa using hunion
  · rw [taylorExpCut_of_pos k ht]
    exact (hasDerivAt_expTaylorPoly k t).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ici_mem_nhds ht) fun s hs ↦ h_ge hs)

@[simp]
theorem deriv_taylorExpCut (k : ℕ) (t : ℝ) :
    deriv (taylorExpCut (k + 1)) t = taylorExpCut k t :=
  (hasDerivAt_taylorExpCut k t).deriv

theorem deriv_taylorExpCut_zero (k : ℕ) :
    deriv (taylorExpCut (k + 1)) 0 = 1 := by
  simp

theorem contDiff_taylorExpCut (k : ℕ) : ContDiff ℝ (k : ℕ) (taylorExpCut k) := by
  induction k with
  | zero => exact contDiff_zero.mpr (continuous_taylorExpCut 0)
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_taylorExpCut k t).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have heq : deriv (taylorExpCut (k + 1)) = taylorExpCut k := funext (deriv_taylorExpCut k)
    rwa [heq]

theorem abs_taylorExpCut_le (k : ℕ) (t : ℝ) :
    |taylorExpCut k t| ≤ (k + 1 : ℝ) * (1 + |t|) ^ k := by
  rw [abs_of_pos (taylorExpCut_pos k t)]
  by_cases ht : t ≤ 0
  · rw [taylorExpCut_of_nonpos k ht]
    have hexp : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht
    have h1 : (1 : ℝ) ≤ (1 + |t|) ^ k := one_le_pow₀ (by linarith [abs_nonneg t])
    have hk : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  · have ht0 : 0 < t := not_le.mp ht
    rw [taylorExpCut_of_pos k ht0, abs_of_pos ht0]
    calc (∑ j ∈ Finset.range (k + 1), t ^ j / (j.factorial : ℝ))
        ≤ ∑ _j ∈ Finset.range (k + 1), (1 + t) ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hfac : (1 : ℝ) ≤ (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
          have hpow : t ^ j ≤ (1 + t) ^ j := pow_le_pow_left₀ ht0.le (by linarith) j
          have hpow2 : (1 + t) ^ j ≤ (1 + t) ^ k := pow_le_pow_right₀ (by linarith) hjk
          exact (div_le_self (by positivity) hfac).trans (hpow.trans hpow2)
      _ = (k + 1 : ℝ) * (1 + t) ^ k := by simp

theorem norm_taylorExpCut_le (k : ℕ) (t : ℝ) :
    ‖taylorExpCut k t‖ ≤ (k + 1 : ℝ) * (1 + |t|) ^ k := by
  simpa [Real.norm_eq_abs] using abs_taylorExpCut_le k t

theorem norm_deriv_taylorExpCut_le (k : ℕ) (t : ℝ) :
    ‖deriv (taylorExpCut (k + 1)) t‖ ≤ (k + 1 : ℝ) * (1 + |t|) ^ k := by
  rw [deriv_taylorExpCut]
  exact norm_taylorExpCut_le k t

end TaylorExpCut

/-! ### 4. Smooth Coupling Extension of Partition Function and Free Energy -/

section CoupledPhi4

variable {p : ℕ}

/-- Coupled `C^k`-regularized partition function `Z_k(ε, V₁, V₂)` agreeing with
`phi4Partition N (ε • V₄) z` for all `ε ≥ 0` and repulsive `V₄`. -/
def phi4CoupledPartition (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) : ℝ :=
  N * ∫ x : FieldSpace p,
    Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) * taylorExpCut k (u.1 * phi4Quartic V₄ x)

theorem phi4CoupledPartition_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) :
    phi4CoupledPartition k N V₄ u =
      N * ∫ x : FieldSpace p,
        Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) *
          taylorExpCut k (u.1 * phi4Quartic V₄ x) := by rfl

/-- Coupled `C^k`-regularized free energy `W_k(ε, V₁, V₂) = Real.log (Z_k(ε, V₁, V₂))`. -/
def phi4CoupledFreeEnergy (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) : ℝ :=
  Real.log (phi4CoupledPartition k N V₄ u)

theorem phi4CoupledFreeEnergy_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) :
    phi4CoupledFreeEnergy k N V₄ u = Real.log (phi4CoupledPartition k N V₄ u) := by rfl

/-- Open domain in `ℝ × ParamSpace p` where `-V₂` is positive definite and
`phi4CoupledPartition k N V₄ u > 0`. -/
def coupledPosDomain (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    Set (ℝ × ParamSpace p) :=
  {u : ℝ × ParamSpace p | u.2 ∈ posDefNegDomain p ∧ 0 < phi4CoupledPartition k N V₄ u}

theorem coupledPosDomain_def (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    coupledPosDomain k N V₄ =
      {u : ℝ × ParamSpace p | u.2 ∈ posDefNegDomain p ∧ 0 < phi4CoupledPartition k N V₄ u} := by
  rfl

@[simp]
theorem mem_coupledPosDomain_iff (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (u : ℝ × ParamSpace p) :
    u ∈ coupledPosDomain k N V₄ ↔
      u.2 ∈ posDefNegDomain p ∧ 0 < phi4CoupledPartition k N V₄ u := by exact Iff.rfl

private lemma phi4Quartic_smul (ε : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (x : FieldSpace p) :
    phi4Quartic (fun a b c d ↦ ε * V₄ a b c d) x = ε * phi4Quartic V₄ x := by
  simp only [phi4Quartic_def, mul_assoc, ← Finset.mul_sum]; ring

theorem phi4CoupledPartition_eq_of_nonneg (k : ℕ) (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {ε : ℝ} (hε : 0 ≤ ε) (z : ParamSpace p) :
    phi4CoupledPartition k N V₄ (ε, z) =
      phi4Partition N (fun a b c d ↦ ε * V₄ a b c d) z := by
  rw [phi4CoupledPartition_def, phi4Partition_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hq : ε * phi4Quartic V₄ x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hε (hV₄.phi4Quartic_nonpos x)
  rw [taylorExpCut_of_nonpos k hq, ← Real.exp_add, phi4Action_def, phi4Quartic_smul]

theorem phi4CoupledPartition_zero_coupling (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p) :
    phi4CoupledPartition k N V₄ (0, z) = phi4Partition N 0 z := by
  rw [phi4CoupledPartition_def, phi4Partition_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [phi4Action_def, phi4Quartic_def]

theorem phi4CoupledFreeEnergy_eq_of_nonneg (k : ℕ) (N : ℝ)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄)
    {ε : ℝ} (hε : 0 ≤ ε) (z : ParamSpace p) :
    phi4CoupledFreeEnergy k N V₄ (ε, z) =
      phi4FreeEnergy N (fun a b c d ↦ ε * V₄ a b c d) z := by
  rw [phi4CoupledFreeEnergy_def,
    phi4CoupledPartition_eq_of_nonneg k N hV₄ hε z, phi4FreeEnergy_def]

theorem phi4CoupledFreeEnergy_zero_coupling (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (z : ParamSpace p) :
    phi4CoupledFreeEnergy k N V₄ (0, z) = phi4FreeEnergy N 0 z := by
  rw [phi4CoupledFreeEnergy_def, phi4CoupledPartition_zero_coupling, phi4FreeEnergy_def]

private def symQuadMat (x : FieldSpace p) : SymMat p :=
  ∑ a : Fin p, ∑ b : Fin p, ((1 / 2 : ℝ) * (x a * x b)) • symBasisMat a b

private def cActionLin (x : FieldSpace p) : ParamSpace p →L[ℝ] ℝ :=
  paramInnerCLM p (x, symQuadMat x)

private lemma cActionLin_apply (x : FieldSpace p) (h : ParamSpace p) :
    cActionLin x h = ⟪h.1, x⟫ + phi4Quadratic h.2 x := by
  rw [cActionLin, paramInnerCLM_apply]
  dsimp only
  rw [real_inner_comm h.1 x, real_inner_comm h.2 (symQuadMat x), phi4Quadratic_def]
  simp only [symQuadMat, inner_sum, inner_smul_right, inner_symBasisMat_right, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma continuous_cActionLin : Continuous (fun x : FieldSpace p ↦ cActionLin x) := by
  have hsym : Continuous (fun x : FieldSpace p ↦ symQuadMat x) := by
    change Continuous (fun x : FieldSpace p ↦
      ∑ a : Fin p, ∑ b : Fin p, ((1 / 2 : ℝ) * (x a * x b)) • symBasisMat a b)
    fun_prop
  exact (paramInnerCLM p).continuous.comp (continuous_id.prodMk hsym)

private lemma norm_cActionLin_le :
    ∃ C₀ ≥ 0, ∀ x : FieldSpace p, ‖cActionLin x‖ ≤ C₀ * (1 + ‖x‖) ^ 2 := by
  let M : ℝ := ∑ a : Fin p, ∑ b : Fin p, ‖symBasisMat a b‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 + M / 2, by positivity, fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun h ↦ ?_⟩
  have hs : ‖symQuadMat x‖ ≤ (M / 2) * (1 + ‖x‖) ^ 2 := by
    calc ‖symQuadMat x‖
        ≤ ∑ a : Fin p, ∑ b : Fin p, ‖((1 / 2 : ℝ) * (x a * x b)) • symBasisMat a b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
      _ ≤ ∑ a : Fin p, ∑ b : Fin p, ((1 / 2 : ℝ) * (1 + ‖x‖) ^ 2) * ‖symBasisMat a b‖ := by
          gcongr with a _ b _
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num), abs_mul]
          have hx (i : Fin p) : |x i| ≤ 1 + ‖x‖ :=
            (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
          have hab : |x a| * |x b| ≤ (1 + ‖x‖) ^ 2 := by
            nlinarith [hx a, hx b, abs_nonneg (x a), abs_nonneg (x b)]
          gcongr
      _ = (M / 2) * (1 + ‖x‖) ^ 2 := by simp only [M, ← Finset.mul_sum]; ring
  have h1 : |⟪x, h.1⟫| ≤ (1 + ‖x‖) ^ 2 * ‖h‖ :=
    (abs_real_inner_le_norm x h.1).trans
      (mul_le_mul (by nlinarith [norm_nonneg x]) (norm_fst_le h) (norm_nonneg _) (by positivity))
  have h2 : |⟪symQuadMat x, h.2⟫| ≤ (M / 2) * (1 + ‖x‖) ^ 2 * ‖h‖ :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hs (norm_snd_le h) (norm_nonneg _) (by positivity)).trans_eq (by ring))
  rw [Real.norm_eq_abs, cActionLin, paramInnerCLM_apply]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_phi4Quartic_le (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ∃ C₄ ≥ 0, ∀ x : FieldSpace p, |phi4Quartic V₄ x| ≤ C₄ * (1 + ‖x‖) ^ 4 := by
  let C₄ : ℝ := (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p, |V₄ a b c d|
  refine ⟨C₄, by positivity, fun x ↦ ?_⟩
  rw [phi4Quartic_def, abs_mul, abs_of_nonneg (by norm_num)]
  have hx (i : Fin p) : |x i| ≤ 1 + ‖x‖ :=
    (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
  calc (1 / 24 : ℝ) * |∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          V₄ a b c d * x a * x b * x c * x d|
      ≤ (1 / 24 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
          |V₄ a b c d| * (1 + ‖x‖) ^ 4 := by
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_))))
        simp only [abs_mul]
        have ha := hx a; have hb := hx b; have hc := hx c; have hd := hx d
        exact (by gcongr : |V₄ a b c d| * |x a| * |x b| * |x c| * |x d| ≤
          |V₄ a b c d| * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖) * (1 + ‖x‖)).trans_eq (by ring)
    _ = C₄ * (1 + ‖x‖) ^ 4 := by simp only [C₄, ← Finset.sum_mul]; ring

private lemma abs_taylorExpCut_mul_phi4Quartic_le (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    (j : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K ≥ 0, ∀ ε : ℝ, |ε| ≤ R → ∀ x : FieldSpace p,
      |taylorExpCut j (ε * phi4Quartic V₄ x)| ≤ K * (1 + ‖x‖) ^ (4 * j) := by
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  refine ⟨(j + 1 : ℝ) * (1 + R * C₄) ^ j, by positivity, fun ε hε x ↦ ?_⟩
  have ht : |ε * phi4Quartic V₄ x| ≤ R * C₄ * (1 + ‖x‖) ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hε (hq x) (abs_nonneg _) hR).trans_eq (by ring)
  have h1x : (1 : ℝ) ≤ (1 + ‖x‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg x])
  have hpow : (1 + |ε * phi4Quartic V₄ x|) ^ j ≤ ((1 + R * C₄) * (1 + ‖x‖) ^ 4) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  rw [mul_pow, ← pow_mul] at hpow
  exact (abs_taylorExpCut_le j _).trans
    ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))

private lemma phi4Action_zero_eq_inner_add_quad (z : ParamSpace p) (x : FieldSpace p) :
    phi4Action z.1 z.2 0 x = ⟪z.1, x⟫ + phi4Quadratic z.2 x := by
  rw [phi4Action_def, phi4Quartic_def]; simp

private lemma exists_pos_quad_coercivity (V₂ : SymMat p)
    (hV₂ : (-(V₂ : Matrix (Fin p) (Fin p) ℝ)).PosDef) :
    ∃ μ > 0, ∀ x : FieldSpace p, μ * ‖x‖ ^ 2 ≤ -2 * phi4Quadratic V₂ x := by
  by_cases hp : p = 0
  · subst hp; exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let q : FieldSpace p → ℝ := fun x ↦ -2 * phi4Quadratic V₂ x
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := (isCompact_sphere (0 : FieldSpace p) 1).exists_isMinOn
      ⟨eVec ⟨0, hp_pos⟩, by simp [eVec_def, PiLp.norm_single]⟩
      (continuous_const.mul (continuous_phi4Quadratic V₂)).continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hn : ‖x₀‖ = 1 := by simpa using hx₀_mem
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hq_pos : 0 < q x₀ := by
      have hdot := hV₂.dotProduct_mulVec_pos fun h0 ↦ hx₀_ne (WithLp.ofLp_injective 2 h0)
      have heq : q x₀ = star x₀.ofLp ⬝ᵥ ((-(V₂ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ x₀.ofLp) := by
        dsimp only [q]
        rw [← inner_toEuclideanLin_eq_neg_two_phi4Quadratic V₂ x₀,
          ← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
          star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      simpa [heq] using hdot
    refine ⟨q x₀, hq_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx, q]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmin : q x₀ ≤ q ((‖x‖⁻¹) • x) :=
        hx₀_min (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
      have hqu : q ((‖x‖⁻¹) • x) = (‖x‖⁻¹) ^ 2 * q x := by
        simp only [q, phi4Quadratic_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hqu] at hmin
      calc q x₀ * ‖x‖ ^ 2 ≤ (‖x‖⁻¹) ^ 2 * q x * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
        _ = q x := by field_simp [pow_ne_zero 2 hnx.ne']

private lemma exists_bound_pow_mul_exp_sub_sq (R c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ N * Real.exp (R * r - c * r ^ 2) ≤ C * Real.exp (-r) := by
  let α : ℝ := c / (2 * (N + 1 : ℝ))
  have hα : 0 < α := by positivity
  let M : ℝ := max 1 α⁻¹
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMα : 1 ≤ M * α := by
    rw [← inv_mul_cancel₀ hα.ne']; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hα.le
  refine ⟨(2 * M) ^ N * Real.exp ((R + 1) ^ 2 / (2 * c)), by positivity, fun r hr ↦ ?_⟩
  have hexp_N : (1 + α * r ^ 2) ^ N ≤ Real.exp ((c / 2) * r ^ 2) := by
    calc (1 + α * r ^ 2) ^ N ≤ (Real.exp (α * r ^ 2)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (α * r ^ 2)]) N
      _ = Real.exp ((N : ℝ) * α * r ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((c / 2) * r ^ 2) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r))
          rw [show (N : ℝ) * α = ((N : ℝ) / (N + 1 : ℝ)) * (c / 2) by simp [α]; field_simp]
          exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith))
            (by positivity)).trans_eq (one_mul _)
  have hpow : (1 + r) ^ N ≤ (2 * M) ^ N * Real.exp ((c / 2) * r ^ 2) := by
    have h1 : 1 + r ≤ 2 * M * (1 + α * r ^ 2) := by
      nlinarith [sq_nonneg (r - 1 / 2), sq_nonneg r]
    exact ((pow_le_pow_left₀ (by linarith) h1 N).trans_eq (mul_pow _ _ _)).trans
      (mul_le_mul_of_nonneg_left hexp_N (by positivity))
  have hsq : (R + 1) * r - (c / 2) * r ^ 2 ≤ (R + 1) ^ 2 / (2 * c) := by
    have hnn : 0 ≤ (c / 2) * (r - (R + 1) / c) ^ 2 := by positivity
    linarith [show (c / 2) * (r - (R + 1) / c) ^ 2 =
      (c / 2) * r ^ 2 - (R + 1) * r + (R + 1) ^ 2 / (2 * c) by field_simp; ring]
  have hexp2 : Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2) ≤
      Real.exp ((R + 1) ^ 2 / (2 * c)) * Real.exp (-r) := by
    rw [← Real.exp_add, show (c / 2) * r ^ 2 + (R * r - c * r ^ 2) =
      ((R + 1) * r - (c / 2) * r ^ 2) + (-r) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le
  calc (1 + r) ^ N * Real.exp (R * r - c * r ^ 2)
      ≤ ((2 * M) ^ N * Real.exp ((c / 2) * r ^ 2)) * Real.exp (R * r - c * r ^ 2) := by gcongr
    _ = (2 * M) ^ N * (Real.exp ((c / 2) * r ^ 2) * Real.exp (R * r - c * r ^ 2)) := by ring
    _ ≤ ((2 * M) ^ N * Real.exp ((R + 1) ^ 2 / (2 * c))) * Real.exp (-r) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hexp2 (by positivity)

private lemma exists_local_domination_coupled
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {u₀ : ℝ × ParamSpace p}
    (hu₀ : u₀.2 ∈ posDefNegDomain p) (m j : ℕ) :
    ∃ s ∈ 𝓝 u₀, ∃ C > 0,
      (∀ u ∈ s, u.2 ∈ posDefNegDomain p) ∧
      ∀ u ∈ s, ∀ x : FieldSpace p,
        (1 + ‖x‖) ^ m *
          (|taylorExpCut j (u.1 * phi4Quartic V₄ x)| *
            Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x)) ≤
          C * Real.exp (-‖x‖) := by
  obtain ⟨K, _, hKbound⟩ :=
    abs_taylorExpCut_mul_phi4Quartic_le V₄ j (show 0 ≤ |u₀.1| + 1 by positivity)
  obtain ⟨μ, hμ, hco⟩ := exists_pos_quad_coercivity u₀.2.2 ((mem_posDefNegDomain_iff u₀.2).mp hu₀)
  obtain ⟨C₀, _, hlin⟩ := norm_cActionLin_le (p := p)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_posDefNegDomain p) u₀.2 hu₀
  let δ₁ : ℝ := (μ / 4) / (2 * C₀ + 1)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min (by positivity) hδ₂
  obtain ⟨C_e, _, hbound⟩ :=
    exists_bound_pow_mul_exp_sub_sq ‖u₀.2.1‖ (μ / 4) (by positivity) (m + 4 * j)
  let s : Set (ℝ × ParamSpace p) := Metric.ball u₀.1 1 ×ˢ Metric.ball u₀.2 δ
  have hs_nhds : s ∈ 𝓝 u₀ := mem_nhds_prod_iff.mpr
    ⟨Metric.ball u₀.1 1, Metric.ball_mem_nhds u₀.1 one_pos,
      Metric.ball u₀.2 δ, Metric.ball_mem_nhds u₀.2 hδ, Subset.rfl⟩
  refine ⟨s, hs_nhds, (K + 1) * (Real.exp (μ / 4) * C_e), by positivity,
    fun u hu ↦ hball₂ (Metric.ball_subset_ball (min_le_right _ _) hu.2), fun u hu x ↦ ?_⟩
  have hε : |u.1| ≤ |u₀.1| + 1 := by
    have hd : |u.1 - u₀.1| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hu.1
    linarith [abs_sub_abs_le_abs_sub u.1 u₀.1]
  have hdist : ‖u.2 - u₀.2‖ < δ₁ :=
    (by simpa [dist_eq_norm] using Metric.mem_ball.mp hu.2 : ‖u.2 - u₀.2‖ < δ).trans_le
      (min_le_left _ _)
  have hdiff_act : ⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x -
      (⟪u₀.2.1, x⟫ + phi4Quadratic u₀.2.2 x) ≤ (μ / 4) * (1 + ‖x‖ ^ 2) := by
    have hsub : ⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x -
        (⟪u₀.2.1, x⟫ + phi4Quadratic u₀.2.2 x) = cActionLin x (u.2 - u₀.2) := by
      rw [← cActionLin_apply x u.2, ← cActionLin_apply x u₀.2, map_sub]
    have hnorm_sub : cActionLin x (u.2 - u₀.2) ≤ C₀ * (1 + ‖x‖) ^ 2 * ‖u.2 - u₀.2‖ :=
      (le_abs_self _).trans (((cActionLin x).le_opNorm (u.2 - u₀.2)).trans
        (mul_le_mul_of_nonneg_right (hlin x) (norm_nonneg _)))
    have hCδ : 2 * C₀ * ‖u.2 - u₀.2‖ ≤ μ / 4 := by
      have h2 : 2 * C₀ * δ₁ ≤ μ / 4 := by
        simp only [δ₁]; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      exact (mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans h2
    calc ⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x - (⟪u₀.2.1, x⟫ + phi4Quadratic u₀.2.2 x)
        ≤ C₀ * (2 * (1 + ‖x‖ ^ 2)) * ‖u.2 - u₀.2‖ := by
          rw [hsub]; exact hnorm_sub.trans (by gcongr; nlinarith [sq_nonneg (‖x‖ - 1)])
      _ = (2 * C₀ * ‖u.2 - u₀.2‖) * (1 + ‖x‖ ^ 2) := by ring
      _ ≤ (μ / 4) * (1 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hCδ (by positivity)
  have hact : ⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x ≤
      (μ / 4) + (‖u₀.2.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2) := by
    linarith [real_inner_le_norm u₀.2.1 x, hco x]
  have hexp_le : (1 + ‖x‖) ^ (m + 4 * j) * Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) ≤
      (Real.exp (μ / 4) * C_e) * Real.exp (-‖x‖) := by
    have hexp_a : Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) ≤
        Real.exp (μ / 4) * Real.exp (‖u₀.2.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hact
    calc (1 + ‖x‖) ^ (m + 4 * j) * Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x)
        ≤ (1 + ‖x‖) ^ (m + 4 * j) *
            (Real.exp (μ / 4) * Real.exp (‖u₀.2.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2)) := by gcongr
      _ = Real.exp (μ / 4) *
            ((1 + ‖x‖) ^ (m + 4 * j) * Real.exp (‖u₀.2.1‖ * ‖x‖ - (μ / 4) * ‖x‖ ^ 2)) := by ring
      _ ≤ (Real.exp (μ / 4) * C_e) * Real.exp (-‖x‖) :=
          (mul_le_mul_of_nonneg_left (hbound ‖x‖ (norm_nonneg x))
            (Real.exp_pos (μ / 4)).le).trans_eq (by ring)
  have hKt := hKbound u.1 hε x
  calc (1 + ‖x‖) ^ m * (|taylorExpCut j (u.1 * phi4Quartic V₄ x)| *
          Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x))
      ≤ (1 + ‖x‖) ^ m * ((K * (1 + ‖x‖) ^ (4 * j)) *
          Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x)) := by gcongr
    _ = K * ((1 + ‖x‖) ^ (m + 4 * j) * Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x)) := by
        rw [pow_add]; ring
    _ ≤ ((K + 1) * (Real.exp (μ / 4) * C_e)) * Real.exp (-‖x‖) :=
        (mul_le_mul (show K ≤ K + 1 by linarith) hexp_le
          (by positivity) (by positivity)).trans_eq (by ring)

private noncomputable def coupledIntegrand (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : FieldSpace p → F) (u : ℝ × ParamSpace p) (x : FieldSpace p) : F :=
  Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) •
    (taylorExpCut j (u.1 * phi4Quartic V₄ x) • P x)

private lemma continuous_coupledIntegrand_x (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP : Continuous P) (u : ℝ × ParamSpace p) :
    Continuous (fun x : FieldSpace p ↦ coupledIntegrand V₄ j P u x) :=
  (Real.continuous_exp.comp ((continuous_const.inner continuous_id).add
    (continuous_phi4Quadratic u.2.2))).smul
    (((continuous_taylorExpCut j).comp
      (continuous_const.mul (continuous_phi4Quartic V₄))).smul hP)

private lemma continuous_coupledIntegrand_u (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : FieldSpace p → F) (x : FieldSpace p) :
    Continuous (fun u : ℝ × ParamSpace p ↦ coupledIntegrand V₄ j P u x) := by
  have heq : (fun u : ℝ × ParamSpace p ↦ coupledIntegrand V₄ j P u x) =
      fun u ↦ Real.exp (cActionLin x u.2) • (taylorExpCut j (u.1 * phi4Quartic V₄ x) • P x) := by
    ext u; simp [coupledIntegrand, cActionLin_apply]
  rw [heq]
  exact (Real.continuous_exp.comp ((cActionLin x).continuous.comp continuous_snd)).smul
    (((continuous_taylorExpCut j).comp (continuous_fst.mul continuous_const)).smul
      continuous_const)

private lemma norm_coupledIntegrand_le (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : FieldSpace p → F} {C : ℝ} {M : ℕ}
    (hP : ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M)
    (u : ℝ × ParamSpace p) (x : FieldSpace p) :
    ‖coupledIntegrand V₄ j P u x‖ ≤ |C| * ((1 + ‖x‖) ^ M *
      (|taylorExpCut j (u.1 * phi4Quartic V₄ x)| *
        Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x))) := by
  rw [coupledIntegrand, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs]
  have hPx : ‖P x‖ ≤ |C| * (1 + ‖x‖) ^ M :=
    (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPx (abs_nonneg _))
    (Real.exp_pos _).le).trans_eq (by ring)

private lemma integrable_coupledIntegrand (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ × ParamSpace p} (hu : u.2 ∈ posDefNegDomain p)
    (P : FieldSpace p → F) (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    Integrable (fun x : FieldSpace p ↦ coupledIntegrand V₄ j P u x) volume := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨s, hs, C_b, _, _, hdom⟩ := exists_local_domination_coupled V₄ hu M j
  have h_exp : Integrable (fun x : FieldSpace p ↦ (|C| * C_b) * Real.exp (-‖x‖)) volume := by
    simpa [one_mul] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul
        (|C| * C_b)
  refine h_exp.mono' (continuous_coupledIntegrand_x V₄ j hP_cont u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (norm_coupledIntegrand_le V₄ j hP u x).trans
    ((mul_le_mul_of_nonneg_left (hdom u (mem_of_mem_nhds hs) x)
      (abs_nonneg C)).trans_eq (by ring))

private noncomputable def coupledDerivP1 (p : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : FieldSpace p → F) :
    FieldSpace p → (ℝ × ParamSpace p) →L[ℝ] F :=
  fun y ↦ ((cActionLin y).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))).smulRight (P y)

private noncomputable def coupledDerivP2 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (P : FieldSpace p → F) :
    FieldSpace p → (ℝ × ParamSpace p) →L[ℝ] F :=
  fun y ↦ (phi4Quartic V₄ y • ContinuousLinearMap.fst ℝ ℝ (ParamSpace p)).smulRight (P y)

private lemma continuous_coupledDerivP1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP_cont : Continuous P) :
    Continuous (coupledDerivP1 p P) := by
  change Continuous (fun y : FieldSpace p ↦
    ((cActionLin y).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))).smulRight (P y))
  have h1 : Continuous (fun y : FieldSpace p ↦
      (cActionLin y).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))) :=
    continuous_cActionLin.clm_comp continuous_const
  exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℝ × ParamSpace p)
    (F := F)).continuous.comp₂ h1 hP_cont

private lemma poly_coupledDerivP1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ∃ C₁ M₁, ∀ x : FieldSpace p, ‖coupledDerivP1 p P x‖ ≤ C₁ * (1 + ‖x‖) ^ M₁ := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨C₀, _, hlin⟩ := norm_cActionLin_le (p := p)
  refine ⟨|C| * C₀, M + 2, fun x ↦ ?_⟩
  rw [coupledDerivP1, ContinuousLinearMap.norm_smulRight_apply]
  have hcomp : ‖(cActionLin x).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))‖ ≤
      C₀ * (1 + ‖x‖) ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
      ((cActionLin x).le_opNorm h.2).trans
        (mul_le_mul (hlin x) (norm_snd_le h) (norm_nonneg _) (by positivity))
  have hPx := (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  exact (mul_le_mul hcomp hPx (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

private lemma continuous_coupledDerivP2 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP_cont : Continuous P) :
    Continuous (coupledDerivP2 V₄ P) := by
  change Continuous (fun y : FieldSpace p ↦
    (phi4Quartic V₄ y • ContinuousLinearMap.fst ℝ ℝ (ParamSpace p)).smulRight (P y))
  exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := ℝ × ParamSpace p)
    (F := F)).continuous.comp₂ ((continuous_phi4Quartic V₄).smul continuous_const) hP_cont

private lemma poly_coupledDerivP2 (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : FieldSpace p → F} (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ∃ C₂ M₂, ∀ x : FieldSpace p, ‖coupledDerivP2 V₄ P x‖ ≤ C₂ * (1 + ‖x‖) ^ M₂ := by
  obtain ⟨C, M, hP⟩ := hP_poly
  obtain ⟨C₄, _, hq⟩ := abs_phi4Quartic_le V₄
  refine ⟨|C| * C₄, M + 4, fun x ↦ ?_⟩
  rw [coupledDerivP2, ContinuousLinearMap.norm_smulRight_apply]
  have hfst : ‖phi4Quartic V₄ x • ContinuousLinearMap.fst ℝ ℝ (ParamSpace p)‖ ≤
      C₄ * (1 + ‖x‖) ^ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hq x) (by simpa [Real.norm_eq_abs] using norm_fst_le h)
      (abs_nonneg _) (by positivity)
  have hPx := (hP x).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  exact (mul_le_mul hfst hPx (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

private lemma hasFDerivAt_integral_coupledIntegrand
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (j : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u₀ : ℝ × ParamSpace p} (hu₀ : u₀.2 ∈ posDefNegDomain p)
    {P : FieldSpace p → F} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    HasFDerivAt
      (fun u : ℝ × ParamSpace p ↦ ∫ x : FieldSpace p, coupledIntegrand V₄ (j + 1) P u x)
      ((∫ x : FieldSpace p, coupledIntegrand V₄ (j + 1) (coupledDerivP1 p P) u₀ x) +
        (∫ x : FieldSpace p, coupledIntegrand V₄ j (coupledDerivP2 V₄ P) u₀ x))
      u₀ := by
  have hP₁_cont := continuous_coupledDerivP1 (p := p) hP_cont
  have hP₂_cont := continuous_coupledDerivP2 V₄ hP_cont
  obtain ⟨C₁, M₁, hP₁⟩ := poly_coupledDerivP1 (p := p) hP_poly
  obtain ⟨C₂, M₂, hP₂⟩ := poly_coupledDerivP2 V₄ hP_poly
  obtain ⟨s₁, hs₁, C_b₁, _, _, hdom₁⟩ := exists_local_domination_coupled V₄ hu₀ M₁ (j + 1)
  obtain ⟨s₂, hs₂, C_b₂, _, _, hdom₂⟩ := exists_local_domination_coupled V₄ hu₀ M₂ j
  let bound : FieldSpace p → ℝ := fun x ↦ (|C₁| * C_b₁ + |C₂| * C_b₂) * Real.exp (-‖x‖)
  have hbound_int : Integrable bound volume := by
    simpa [one_mul, bound] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul
        (|C₁| * C_b₁ + |C₂| * C_b₂)
  have hF_int₁ := integrable_coupledIntegrand V₄ (j + 1) hu₀ (coupledDerivP1 p P) hP₁_cont
    ⟨C₁, M₁, hP₁⟩
  have hF_int₂ := integrable_coupledIntegrand V₄ j hu₀
    (coupledDerivP2 V₄ P) hP₂_cont ⟨C₂, M₂, hP₂⟩
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := F)
    (H := ℝ × ParamSpace p) (F := coupledIntegrand V₄ (j + 1) P)
    (F' := fun u x ↦ coupledIntegrand V₄ (j + 1) (coupledDerivP1 p P) u x +
      coupledIntegrand V₄ j (coupledDerivP2 V₄ P) u x)
    (Filter.inter_mem hs₁ hs₂)
    (Filter.Eventually.of_forall fun u ↦
      (continuous_coupledIntegrand_x V₄ (j + 1) hP_cont u).aestronglyMeasurable)
    (integrable_coupledIntegrand V₄ (j + 1) hu₀ P hP_cont hP_poly)
    ((continuous_coupledIntegrand_x V₄ (j + 1) hP₁_cont u₀).add
      (continuous_coupledIntegrand_x V₄ j hP₂_cont u₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x u hu ↦ by
      have h1 := (norm_coupledIntegrand_le V₄ (j + 1) (P := coupledDerivP1 p P) hP₁ u x).trans
        (mul_le_mul_of_nonneg_left (hdom₁ u hu.1 x) (abs_nonneg C₁))
      have h2 := (norm_coupledIntegrand_le V₄ j (P := coupledDerivP2 V₄ P) hP₂ u x).trans
        (mul_le_mul_of_nonneg_left (hdom₂ u hu.2 x) (abs_nonneg C₂))
      exact (norm_add_le _ _).trans
        ((add_le_add h1 h2).trans_eq (by simp only [bound]; ring)))
    hbound_int
    (Filter.Eventually.of_forall fun x u _ ↦ by
      have hexp : HasFDerivAt
          (fun v : ℝ × ParamSpace p ↦ Real.exp (⟪v.2.1, x⟫ + phi4Quadratic v.2.2 x))
          (Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) •
            ((cActionLin x).comp (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p)))) u := by
        rw [show (fun v : ℝ × ParamSpace p ↦ Real.exp (⟪v.2.1, x⟫ + phi4Quadratic v.2.2 x)) =
            fun v ↦ Real.exp (((cActionLin x).comp
              (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))) v) from
            funext fun v ↦ congrArg Real.exp (cActionLin_apply x v.2).symm,
          ← cActionLin_apply x u.2]
        exact (((cActionLin x).comp
          (ContinuousLinearMap.snd ℝ ℝ (ParamSpace p))).hasFDerivAt (x := u)).exp
      have hcut := (hasDerivAt_taylorExpCut j (u.1 * phi4Quartic V₄ x)).comp_hasFDerivAt
        (f := fun v : ℝ × ParamSpace p ↦ v.1 * phi4Quartic V₄ x) u (by
          simpa [smul_eq_mul] using
            ((ContinuousLinearMap.fst ℝ ℝ (ParamSpace p)).hasFDerivAt (x := u)).mul_const
              (phi4Quartic V₄ x))
      refine (hexp.smul (hcut.smul_const (P x))).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [coupledIntegrand, coupledDerivP1, coupledDerivP2, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_smul, add_comm]
      congr 1 <;> (congr 1; simp only [Function.comp_apply, smul_eq_mul]; ring))
  rwa [MeasureTheory.integral_add hF_int₁ hF_int₂] at hderiv

private lemma contDiffOn_nat_integral_coupledIntegrand
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (n : ℕ) :
    ∀ (j : ℕ), n ≤ j → ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (P : FieldSpace p → F), Continuous P →
      (∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) →
      ContDiffOn ℝ (n : ℕ)
        (fun u : ℝ × ParamSpace p ↦ ∫ x : FieldSpace p, coupledIntegrand V₄ j P u x)
        ((Set.univ : Set ℝ) ×ˢ posDefNegDomain p) := by
  induction n with
  | zero =>
    intro j _ F _ _ P hP_cont hP_poly
    rw [Nat.cast_zero, contDiffOn_zero]
    intro u₀ hu₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨C, M, hP⟩ := hP_poly
    obtain ⟨s, hs, C_b, _, _, hdom⟩ := exists_local_domination_coupled V₄ hu₀.2 M j
    let bound : FieldSpace p → ℝ := fun x ↦ (|C| * C_b) * Real.exp (-‖x‖)
    have hbound_int : Integrable bound volume := by
      simpa [one_mul, bound] using
        (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (FieldSpace p)) one_pos).const_mul
          (|C| * C_b)
    refine MeasureTheory.continuousAt_of_dominated (bound := bound)
      (Filter.Eventually.of_forall fun u ↦
        (continuous_coupledIntegrand_x V₄ j hP_cont u).aestronglyMeasurable)
      (Filter.eventually_of_mem hs fun u hu ↦ Filter.Eventually.of_forall fun x ↦
        (norm_coupledIntegrand_le V₄ j hP u x).trans
          ((mul_le_mul_of_nonneg_left (hdom u hu x) (abs_nonneg C)).trans_eq
            (by simp only [bound]; ring)))
      hbound_int
      (Filter.Eventually.of_forall fun x ↦ (continuous_coupledIntegrand_u V₄ j P x).continuousAt)
  | succ n ih =>
    intro j hj F _ _ P hP_cont hP_poly
    cases j with
    | zero => exact absurd hj (Nat.not_succ_le_zero n)
    | succ j' =>
      have hnj' : n ≤ j' := Nat.succ_le_succ_iff.mp hj
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen
        (isOpen_univ.prod (isOpen_posDefNegDomain p))]
      refine ⟨fun u hu ↦ (hasFDerivAt_integral_coupledIntegrand V₄ j' hu.2 hP_cont
        hP_poly).differentiableAt.differentiableWithinAt, fun h ↦ False.elim (by simp at h), ?_⟩
      have hs1 := ih (j' + 1) (Nat.le_succ_of_le hnj') (coupledDerivP1 p P)
        (continuous_coupledDerivP1 (p := p) hP_cont) (poly_coupledDerivP1 (p := p) hP_poly)
      have hs2 := ih j' hnj' (coupledDerivP2 V₄ P)
        (continuous_coupledDerivP2 V₄ hP_cont) (poly_coupledDerivP2 V₄ hP_poly)
      exact (hs1.add hs2).congr fun u hu ↦
        (hasFDerivAt_integral_coupledIntegrand V₄ j' hu.2 hP_cont hP_poly).fderiv

/-- `C^k` smoothness of coupled polynomial moments on `Set.univ ×ˢ posDefNegDomain p`. -/
theorem contDiffOn_integral_mul_exp_taylorExpCut (k : ℕ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {P : FieldSpace p → ℝ} (hP_cont : Continuous P)
    (hP_poly : ∃ C M, ∀ x : FieldSpace p, ‖P x‖ ≤ C * (1 + ‖x‖) ^ M) :
    ContDiffOn ℝ (k : ℕ)
      (fun u : ℝ × ParamSpace p ↦ ∫ x : FieldSpace p,
        P x * Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) *
          taylorExpCut k (u.1 * phi4Quartic V₄ x))
      (Set.univ ×ˢ posDefNegDomain p) := by
  refine (contDiffOn_nat_integral_coupledIntegrand V₄ k k le_rfl P hP_cont hP_poly).congr
    fun u _ ↦ MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [coupledIntegrand, smul_eq_mul]; ring

/-- The coupled partition function `phi4CoupledPartition k N V₄` is `C^k` on
`Set.univ ×ˢ posDefNegDomain p`. -/
theorem contDiffOn_phi4CoupledPartition (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ContDiffOn ℝ (k : ℕ) (phi4CoupledPartition k N V₄) (Set.univ ×ˢ posDefNegDomain p) := by
  rw [show phi4CoupledPartition k N V₄ = fun u : ℝ × ParamSpace p ↦ N * ∫ x : FieldSpace p,
      (1 : ℝ) * Real.exp (⟪u.2.1, x⟫ + phi4Quadratic u.2.2 x) *
        taylorExpCut k (u.1 * phi4Quartic V₄ x) by ext u; simp [phi4CoupledPartition_def]]
  exact contDiffOn_const.mul
    (contDiffOn_integral_mul_exp_taylorExpCut k V₄ continuous_const ⟨1, 0, fun x ↦ by simp⟩)

theorem isOpen_coupledPosDomain (k : ℕ) (N : ℝ) (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    IsOpen (coupledPosDomain k N V₄) := by
  rw [show coupledPosDomain k N V₄ =
      (Set.univ ×ˢ posDefNegDomain p) ∩ phi4CoupledPartition k N V₄ ⁻¹' Ioi 0 by
    ext u; simp [coupledPosDomain_def]]
  exact (contDiffOn_phi4CoupledPartition k N V₄).continuousOn.isOpen_inter_preimage
    (isOpen_univ.prod (isOpen_posDefNegDomain p)) isOpen_Ioi

theorem zero_prod_subset_coupledPosDomain (k : ℕ) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ({(0 : ℝ)} ×ˢ posDefNegDomain p) ⊆ coupledPosDomain k N V₄ := by
  rintro ⟨ε, z⟩ ⟨hε, hz⟩
  rw [Set.mem_singleton_iff] at hε; subst hε
  refine ⟨hz, ?_⟩
  rw [phi4CoupledPartition_zero_coupling]
  exact phi4Partition_pos hN isRepulsive4Tensor_zero hz

theorem nonneg_prod_subset_coupledPosDomain (k : ℕ) {N : ℝ} (hN : 0 < N)
    {V₄ : Fin p → Fin p → Fin p → Fin p → ℝ} (hV₄ : IsRepulsive4Tensor V₄) :
    (Ici (0 : ℝ) ×ˢ posDefNegDomain p) ⊆ coupledPosDomain k N V₄ := by
  rintro ⟨ε, z⟩ ⟨hε, hz⟩
  refine ⟨hz, ?_⟩
  rw [phi4CoupledPartition_eq_of_nonneg k N hV₄ hε z]
  exact phi4Partition_pos hN ((isRepulsive4Tensor_iff_phi4Quartic_nonpos _).mpr fun x ↦ by
    rw [phi4Quartic_smul]; exact mul_nonpos_of_nonneg_of_nonpos hε (hV₄.phi4Quartic_nonpos x)) hz

/-- Around every `z ∈ posDefNegDomain p`, `phi4CoupledPartition k N V₄ (ε, z)` remains strictly
positive on an open two-sided neighborhood `(-δ, δ)` of `ε = 0`. -/
theorem phi4CoupledPartition_pos_near_zero (k : ℕ) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    ∃ δ > 0, ∀ ε ∈ Ioo (-δ) δ, 0 < phi4CoupledPartition k N V₄ (ε, z) := by
  have hmem : ((0 : ℝ), z) ∈ coupledPosDomain k N V₄ :=
    zero_prod_subset_coupledPosDomain k hN V₄ ⟨rfl, hz⟩
  have hop : IsOpen ((fun ε : ℝ ↦ (ε, z)) ⁻¹' coupledPosDomain k N V₄) :=
    (isOpen_coupledPosDomain k N V₄).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hop 0 hmem
  exact ⟨δ, hδ, fun ε hε ↦
    (hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hε)).2⟩

/-- The coupled free energy `phi4CoupledFreeEnergy k N V₄` is `C^k` on `coupledPosDomain k N V₄`,
an open neighborhood of `{0} ×ˢ posDefNegDomain p`. -/
theorem contDiffOn_phi4CoupledFreeEnergy (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) :
    ContDiffOn ℝ (k : ℕ) (phi4CoupledFreeEnergy k N V₄) (coupledPosDomain k N V₄) := by
  rw [show phi4CoupledFreeEnergy k N V₄ = fun u ↦ Real.log (phi4CoupledPartition k N V₄ u) from
    funext (phi4CoupledFreeEnergy_def k N V₄)]
  exact ((contDiffOn_phi4CoupledPartition k N V₄).mono fun u hu ↦
    ⟨Set.mem_univ _, ((mem_coupledPosDomain_iff k N V₄ u).mp hu).1⟩).log
      fun u hu ↦ ((mem_coupledPosDomain_iff k N V₄ u).mp hu).2.ne'

/-- First-order coupling derivative of `phi4CoupledPartition (k + 1) N V₄` at any `(ε, z)`. -/
theorem hasDerivAt_coupling_phi4CoupledPartition (k : ℕ) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) (ε : ℝ) {z : ParamSpace p}
    (hz : z ∈ posDefNegDomain p) :
    HasDerivAt (fun t : ℝ ↦ phi4CoupledPartition (k + 1) N V₄ (t, z))
      (N * ∫ x : FieldSpace p,
        phi4Quartic V₄ x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
          taylorExpCut k (ε * phi4Quartic V₄ x)) ε := by
  have hbase := hasFDerivAt_integral_coupledIntegrand V₄ k (u₀ := (ε, z)) hz
    (P := fun _ : FieldSpace p ↦ (1 : ℝ)) continuous_const ⟨1, 0, fun x ↦ by simp⟩
  have hcomp := (hbase.const_mul N).comp_hasDerivAt ε
    ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε z))
  change HasDerivAt (fun t : ℝ ↦ N * ∫ x : FieldSpace p,
    coupledIntegrand V₄ (k + 1) (fun _ ↦ (1 : ℝ)) (t, z) x) _ ε at hcomp
  rw [show (fun t : ℝ ↦ N * ∫ x : FieldSpace p,
      coupledIntegrand V₄ (k + 1) (fun _ ↦ (1 : ℝ)) (t, z) x) =
      fun t ↦ phi4CoupledPartition (k + 1) N V₄ (t, z) by
    ext t; simp [phi4CoupledPartition_def, coupledIntegrand, smul_eq_mul]] at hcomp
  refine hcomp.congr_deriv ?_
  have hP₁ : (∫ x : FieldSpace p, coupledIntegrand V₄ (k + 1)
      (coupledDerivP1 p (fun _ : FieldSpace p ↦ (1 : ℝ))) (ε, z) x)
      ((1 : ℝ), (0 : ParamSpace p)) = 0 := by
    rw [ContinuousLinearMap.integral_apply
      (integrable_coupledIntegrand V₄ (k + 1) (u := (ε, z)) hz
        (coupledDerivP1 p (fun _ ↦ (1 : ℝ))) (continuous_coupledDerivP1 (p := p) continuous_const)
        (poly_coupledDerivP1 (p := p) ⟨1, 0, fun _ ↦ by simp⟩))]
    simp [coupledIntegrand, coupledDerivP1]
  have hP₂ : (∫ x : FieldSpace p, coupledIntegrand V₄ k
      (coupledDerivP2 V₄ (fun _ : FieldSpace p ↦ (1 : ℝ))) (ε, z) x)
      ((1 : ℝ), (0 : ParamSpace p)) =
      ∫ x : FieldSpace p, phi4Quartic V₄ x * Real.exp (⟪z.1, x⟫ + phi4Quadratic z.2 x) *
        taylorExpCut k (ε * phi4Quartic V₄ x) := by
    rw [ContinuousLinearMap.integral_apply (integrable_coupledIntegrand V₄ k (u := (ε, z)) hz
      (coupledDerivP2 V₄ (fun _ ↦ (1 : ℝ))) (continuous_coupledDerivP2 V₄ continuous_const)
      (poly_coupledDerivP2 V₄ ⟨1, 0, fun _ ↦ by simp⟩))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [coupledIntegrand, coupledDerivP2, smul_eq_mul]; ring
  simp only [smul_apply, add_apply, smul_eq_mul, hP₁, hP₂, zero_add]

theorem deriv_coupling_phi4CoupledPartition_zero {k : ℕ} (hk : 1 ≤ k) (N : ℝ)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    deriv (fun ε : ℝ ↦ phi4CoupledPartition k N V₄ (ε, z)) 0 =
      N * ∫ x : FieldSpace p, phi4Quartic V₄ x * Real.exp (phi4Action z.1 z.2 0 x) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [(hasDerivAt_coupling_phi4CoupledPartition k' N V₄ 0 hz).deriv]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [phi4Action_zero_eq_inner_add_quad]

/-- Exact first-order coupling derivative of `phi4CoupledFreeEnergy k N V₄` at `ε = 0` for
`1 ≤ k`: `d/dε |_{ε=0} W_k(ε, V₁, V₂) = ⟨phi4Quartic V₄⟩₀`. -/
theorem deriv_coupling_phi4CoupledFreeEnergy_zero {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 0 < N)
    (V₄ : Fin p → Fin p → Fin p → Fin p → ℝ) {z : ParamSpace p} (hz : z ∈ posDefNegDomain p) :
    deriv (fun ε : ℝ ↦ phi4CoupledFreeEnergy k N V₄ (ε, z)) 0 =
      phi4Expect 0 z (phi4Quartic V₄) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hZ := hasDerivAt_coupling_phi4CoupledPartition k' N V₄ 0 hz
  have hZ_ne : phi4CoupledPartition (k' + 1) N V₄ (0, z) ≠ 0 := by
    rw [phi4CoupledPartition_zero_coupling]
    exact phi4Partition_ne_zero hN isRepulsive4Tensor_zero hz
  have hlog := hZ.log hZ_ne
  rw [show (fun ε : ℝ ↦ phi4CoupledFreeEnergy (k' + 1) N V₄ (ε, z)) =
      fun ε ↦ Real.log (phi4CoupledPartition (k' + 1) N V₄ (ε, z)) from
    funext fun ε ↦ phi4CoupledFreeEnergy_def (k' + 1) N V₄ (ε, z), hlog.deriv,
    phi4CoupledPartition_zero_coupling, phi4Expect_eq_div_phi4Partition hN.ne']
  simp only [zero_mul, taylorExpCut_zero, mul_one, phi4Action_zero_eq_inner_add_quad]

end CoupledPhi4

end Papers.arxiv_2305_16050
