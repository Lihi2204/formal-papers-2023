module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doseon Kim, Sungyoon Cho, Wonjae Shin,
   Jeonghun Park, Dong Ku Kim, "Distributed Precoding for Satellite-Terrestrial Integrated
   Networks Without Sharing CSIT: A Rate-Splitting Approach", arXiv:2309.06325 (v1),
   https://arxiv.org/abs/2309.06325. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2309_06325.HermitianCalculus
public import Papers.arxiv_2309_06325.LogSumExp

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Nonlinear Eigenvalue & KKT Stationarity Calculus (`arXiv:2309.06325v1`, Section IV-B)

First-order optimality conditions and generalized nonlinear eigenvalue reformulations for both
stages of the distributed STIN Rate-Splitting precoder optimization in Section IV-B (Lemma 1) of
`arXiv:2309.06325v1` under standard Lean axioms:

1. **BS Stage-2 sum-of-log-Rayleigh calculus** (`sumLogRayleigh`): exact Fréchet derivative,
   generalized nonlinear eigenvalue equivalence `C(v̄) v̄ = λ^{bs}(v̄) • D(v̄) v̄`, positive
   definiteness and invertibility of `D(v̄)`, fixed-point eigenvector form
   `D(v̄)⁻¹ C(v̄) v̄ = λ^{bs}(v̄) • v̄`, equivalence between unconstrained and unit-sphere KKT
   stationarity via degree-0 homogeneity, and Rayleigh-quotient / `2 ^ f_2(v̄)` eigenvalue
   identities.
2. **Leakage-penalized objectives & unit-sphere KKT vs. ray normalization** (`leakageObjective`):
   Euler radial derivative `-2 |t| / log 2`, nonvanishing of the unconstrained gradient whenever
   `t` is nonempty, ray-normalization shift `+ |t| log₂ ‖x‖²`, uniqueness of the unit-sphere KKT
   multiplier `ν = -|t| / log 2`, and exact equivalence between unit-sphere KKT stationarity and
   unconstrained stationarity of the ray-normalized objective `y ↦ F(rayNormalize y)`.
3. **STIN Satellite Stage-1 nonlinear eigenvalue calculus** (`stinSatObjective`): full decoupled
   satellite objective incorporating the scalar restoration offset `ε_hat`, LogSumExp common-stream
   term, private-stream sum, and terrestrial leakage penalty; positive definiteness of `B(f̄)`;
   exact equivalence between unit-sphere KKT stationarity and the generalized nonlinear eigenvalue
   problem `A(f̄) f̄ = λ^{sat}(f̄) • B(f̄) f̄` (and `B(f̄)⁻¹ A(f̄) f̄ = λ^{sat}(f̄) • f̄`) with
   `λ^{sat}(f̄) = 2 ^ f_1(f̄)`.
4. **Source statement discrepancy witnesses**: concrete finite-dimensional counterexamples for the
   split LogSumExp softmax denominators and the product-of-logarithms eigenvalue expression.

## Main declarations

- **Stage-2 calculus**: `sumLogRayleigh`, `sumLogRayleighEigNum`, `sumLogRayleighEigDen`,
  `sumLogRayleighEig`, `sumLogRayleighMatC`, `sumLogRayleighMatD`, `sumLogRayleighEig_eq_rpow`,
  `isHermitian_sumLogRayleighMatC`, `posSemidef_sumLogRayleighMatC`, `posDef_sumLogRayleighMatD`,
  `hasFDerivAt_sumLogRayleigh`, `fderiv_sumLogRayleigh_eq_zero_iff_genEig`,
  `fderiv_sumLogRayleigh_eq_zero_iff_invMulVec`, `fderiv_sumLogRayleigh_eq_zero_iff_sphereKKT`,
  `sumLogRayleigh_rayleigh_eq_eig`
- **Leakage & sphere-KKT calculus**: `leakageObjective`, `fderiv_leakageObjective_radial`,
  `fderiv_leakageObjective_ne_zero`, `leakageObjective_rayNormalize_eq`,
  `sphereKKT_multiplier_unique`, `sphereKKT_iff_rayNormalized_stationarity`
- **Stage-1 satellite calculus**: `stinSatHom`, `stinSatCommonWeight`, `stinSatObjective`,
  `stinSatRayObjective`, `stinSatEigNum`, `stinSatEigDen`, `stinSatEig`, `stinSatMatA`,
  `stinSatRayMatA`, `stinSatMatB`, `stinSatEig_eq_rpow_objective`, `isHermitian_stinSatMatA`,
  `posDef_stinSatMatB`, `hasFDerivAt_stinSatObjective`, `hasFDerivAt_stinSatRayObjective`,
  `fderiv_stinSatRayObjective_eq_zero_iff_genEig`, `sphereKKT_stinSatObjective_iff_genEig`,
  `sphereKKT_stinSatObjective_iff_invMulVec`, `stinSatRayleigh_eq_eig`
- **Discrepancy counterexamples**: `counterexample_lemma1_split_lse_weights`,
  `counterexample_lemma1_eigenvalue_prod_vs_rpow`

## Source correspondence

In `main.tex` (`arXiv:2309.06325v1`):
- Section III-B, line 613: unit-sphere normalization discussion for `P₂`.
- Section IV-B, Lemma 1 (`\label{lem:1}`, lines 666–735): Eqs. `\label{lag_func}`, and
  `\label{C_D}`.

## Formalization Notes

1. **Leakage scale dependence and unit-sphere KKT stationarity** (line 613; Lemma 1, Eqs.
   `\label{L1_deriv}`, lines 673–712): the leakage term
   `-∑_{j=1}^{K_t} log₂(f̄ᴴ (C_{p,j}^{bs} + ε_j I) f̄)` has radial derivative `-2 K_t / log 2 ≠ 0`
   for `K_t ≥ 1`, so unconstrained `∂f_1 / ∂f̄ = 0` has no solutions
   (`fderiv_leakageObjective_ne_zero`), and printed Eq. `\label{L1_deriv}` writes
   `L(f̄) / ∇_{f̄} L(f̄)` (dividing by a vector). Retaining the unit-sphere constraint `‖f̄‖² = 1`
   (equivalently ray-normalizing `f̄ ↦ f̄ / ‖f̄‖`) yields the well-typed `+ K_t I` term in `A(f̄)`
   and `+ ∑_j (f̄ᴴ L_j f̄)⁻¹ L_j` in `B(f̄)` (`sphereKKT_iff_rayNormalized_stationarity`,
   `sphereKKT_stinSatObjective_iff_genEig`).
2. **Unified vs. split LogSumExp softmax denominators** (Lemma 1, Eq. `\label{L1_deriv}` and Eqs.
   `\label{A}`–`\label{B}`, lines 677–678, 702–711): differentiating the single LogSumExp over
   `K^{sat}` produces unified softmax weights summing to `1`, whereas normalizing terrestrial and
   satellite sums separately produces weights summing to `2` and disagrees with the true derivative
   (`counterexample_lemma1_split_lse_weights`).
3. **Exponential `2 ^ f` vs. product-of-logarithms eigenvalues** (Lemma 1, Eqs. `\label{lambda_sat}`
   and `\label{lambda_bs}`, lines 698–700, 727–730): `λ₁ / λ₂` equals `2 ^ f_1(f̄)` (including the
   `2 ^ ε_hat` factor from Eq. `\label{er_R_p_u}`) and `2 ^ f_2(v̄)`, rather than a product over
   logarithmic rates `∏ Γ̄` (`sumLogRayleighEig_eq_rpow`, `stinSatEig_eq_rpow_objective`,
   `counterexample_lemma1_eigenvalue_prod_vs_rpow`).
-/

public section

namespace Papers.arxiv_2309_06325

open Filter Finset Matrix
open scoped ComplexOrder Topology

/-! ### 1. Matrix Helpers for Hermitian and Positive-Definite Sums -/

private lemma isHermitian_real_smul {ι : Type*} (r : ℝ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : (r • M).IsHermitian :=
  hM.smul (IsSelfAdjoint.all r)

private lemma isHermitian_sum {ι κ : Type*} (s : Finset κ) (M : κ → Matrix ι ι ℂ)
    (hM : ∀ j ∈ s, (M j).IsHermitian) : (∑ j ∈ s, M j).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))

private lemma posSemidef_real_smul {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : (r • M).PosSemidef := by
  have hrc : (0 : ℂ) ≤ (r : ℂ) := Complex.zero_le_real.mpr hr
  simpa [Complex.real_smul] using hM.smul hrc

private lemma posDef_real_smul {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosDef)
    {r : ℝ} (hr : 0 < r) : (r • M).PosDef := by
  have hrc : (0 : ℂ) < (r : ℂ) := Complex.zero_lt_real.mpr hr
  simpa [Complex.real_smul] using hM.smul hrc

private lemma posDef_sum_of_exists {ι κ : Type*} {s : Finset κ} {M : κ → Matrix ι ι ℂ}
    (hpsd : ∀ j ∈ s, (M j).PosSemidef) (hpd : ∃ j ∈ s, (M j).PosDef) :
    (∑ j ∈ s, M j).PosDef := by
  classical
  obtain ⟨j₀, hj₀, hM₀⟩ := hpd
  rw [← Finset.add_sum_erase s M hj₀]
  exact hM₀.add_posSemidef
    (Matrix.posSemidef_sum (s.erase j₀) fun j hj ↦ hpsd j (Finset.mem_of_mem_erase hj))

private lemma nonsing_inv_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : IsUnit M) (u v : ι → ℂ) (c : ℝ) :
    u = c • (M *ᵥ v) ↔ M⁻¹ *ᵥ u = c • v := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
  · calc u = 1 *ᵥ u := (Matrix.one_mulVec u).symm
      _ = (M * M⁻¹) *ᵥ u := by rw [Matrix.mul_nonsing_inv _ hdet]
      _ = M *ᵥ (M⁻¹ *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M *ᵥ (c • v) := by rw [h]
      _ = c • (M *ᵥ v) := Matrix.mulVec_smul _ _ _

/-! ### 2. BS Stage-2 Sum-of-Log-Rayleigh Nonlinear Eigenvalue Calculus -/

/-- Sum of base-2 logarithmic Rayleigh quotients `∑ j ∈ s, logRayleighQuotient (S j) (U j) x`. -/
noncomputable def sumLogRayleigh {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  ∑ j ∈ s, logRayleighQuotient (S j) (U j) x

/-- Definitional unfolding of `sumLogRayleigh`. -/
theorem sumLogRayleigh_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleigh s S U x = ∑ j ∈ s, logRayleighQuotient (S j) (U j) x := by rfl

/-- Degree-0 complex homogeneity of `sumLogRayleigh` under nonzero scalar multiplication. -/
theorem sumLogRayleigh_smul {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (x : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    sumLogRayleigh s S U (c • x) = sumLogRayleigh s S U x := by
  rw [sumLogRayleigh_def, sumLogRayleigh_def]
  exact Finset.sum_congr rfl fun j _ ↦ logRayleighQuotient_smul (S j) (U j) x hc

/-- Numerator scalar `λ₁(x) = ∏ j ∈ s, hermitianQuadForm (S j) x` for `sumLogRayleigh`. -/
noncomputable def sumLogRayleighEigNum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  ∏ j ∈ s, hermitianQuadForm (S j) x

/-- Definitional unfolding of `sumLogRayleighEigNum`. -/
theorem sumLogRayleighEigNum_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleighEigNum s S x = ∏ j ∈ s, hermitianQuadForm (S j) x := by rfl

/-- Denominator scalar `λ₂(x) = ∏ j ∈ s, hermitianQuadForm (U j) x` for `sumLogRayleigh`. -/
noncomputable def sumLogRayleighEigDen {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (U : κ → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  ∏ j ∈ s, hermitianQuadForm (U j) x

/-- Definitional unfolding of `sumLogRayleighEigDen`. -/
theorem sumLogRayleighEigDen_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (U : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleighEigDen s U x = ∏ j ∈ s, hermitianQuadForm (U j) x := by rfl

/-- Generalized nonlinear eigenvalue `λ(x) = λ₁(x) / λ₂(x)` for `sumLogRayleigh`. -/
noncomputable def sumLogRayleighEig {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  sumLogRayleighEigNum s S x / sumLogRayleighEigDen s U x

/-- Definitional unfolding of `sumLogRayleighEig`. -/
theorem sumLogRayleighEig_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleighEig s S U x = sumLogRayleighEigNum s S x / sumLogRayleighEigDen s U x := by rfl

/-- Left-hand matrix `C(x) = λ₁(x) • ∑ j ∈ s, (xᴴ Sⱼ x)⁻¹ • Sⱼ` for `sumLogRayleigh`. -/
noncomputable def sumLogRayleighMatC {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  sumLogRayleighEigNum s S x • ∑ j ∈ s, (hermitianQuadForm (S j) x)⁻¹ • S j

/-- Definitional unfolding of `sumLogRayleighMatC`. -/
theorem sumLogRayleighMatC_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleighMatC s S x =
      sumLogRayleighEigNum s S x • ∑ j ∈ s, (hermitianQuadForm (S j) x)⁻¹ • S j := by rfl

/-- Right-hand matrix `D(x) = λ₂(x) • ∑ j ∈ s, (xᴴ Uⱼ x)⁻¹ • Uⱼ` for `sumLogRayleigh`. -/
noncomputable def sumLogRayleighMatD {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (U : κ → Matrix ι ι ℂ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  sumLogRayleighEigDen s U x • ∑ j ∈ s, (hermitianQuadForm (U j) x)⁻¹ • U j

/-- Definitional unfolding of `sumLogRayleighMatD`. -/
theorem sumLogRayleighMatD_def {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (U : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    sumLogRayleighMatD s U x =
      sumLogRayleighEigDen s U x • ∑ j ∈ s, (hermitianQuadForm (U j) x)⁻¹ • U j := by rfl

/-- Exponential identity `sumLogRayleighEig s S U x = 2 ^ sumLogRayleigh s S U x` for positive
quadratic forms. -/
theorem sumLogRayleighEig_eq_rpow {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) {x : ι → ℂ} (hS : ∀ j ∈ s, 0 < hermitianQuadForm (S j) x)
    (hU : ∀ j ∈ s, 0 < hermitianQuadForm (U j) x) :
    sumLogRayleighEig s S U x = (2 : ℝ) ^ sumLogRayleigh s S U x := by
  rw [sumLogRayleigh_def, Real.rpow_sum_of_pos zero_lt_two]
  have hterm : ∀ j ∈ s, (2 : ℝ) ^ logRayleighQuotient (S j) (U j) x =
      hermitianQuadForm (S j) x / hermitianQuadForm (U j) x := fun j hj ↦ by
    rw [logRayleighQuotient_def, Real.rpow_logb zero_lt_two (by norm_num)
      (div_pos (hS j hj) (hU j hj))]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  rfl

/-- `sumLogRayleighMatC s S x` is Hermitian whenever every `S j` (`j ∈ s`) is Hermitian. -/
theorem isHermitian_sumLogRayleighMatC {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (hS : ∀ j ∈ s, (S j).IsHermitian) (x : ι → ℂ) :
    (sumLogRayleighMatC s S x).IsHermitian :=
  isHermitian_real_smul _ (isHermitian_sum s _ fun j hj ↦ isHermitian_real_smul _ (hS j hj))

/-- `sumLogRayleighMatC s S x` is positive semidefinite whenever every `S j` (`j ∈ s`) is positive
semidefinite. -/
theorem posSemidef_sumLogRayleighMatC {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S : κ → Matrix ι ι ℂ) (hS : ∀ j ∈ s, (S j).PosSemidef) (x : ι → ℂ) :
    (sumLogRayleighMatC s S x).PosSemidef := by
  have hq : ∀ j ∈ s, 0 ≤ hermitianQuadForm (S j) x := fun j hj ↦
    hermitianQuadForm_nonneg_of_posSemidef (hS j hj) x
  have hnum : 0 ≤ sumLogRayleighEigNum s S x := Finset.prod_nonneg hq
  exact posSemidef_real_smul
    (Matrix.posSemidef_sum s fun j hj ↦ posSemidef_real_smul (hS j hj) (inv_nonneg.mpr (hq j hj)))
    hnum

/-- `sumLogRayleighMatD s U x` is strictly positive definite whenever `s` is nonempty, every `U j`
(`j ∈ s`) is positive definite, and `x ≠ 0`. -/
theorem posDef_sumLogRayleighMatD {ι κ : Type*} [Fintype ι] {s : Finset κ} (hs : s.Nonempty)
    (U : κ → Matrix ι ι ℂ) (hU : ∀ j ∈ s, (U j).PosDef) {x : ι → ℂ} (hx : x ≠ 0) :
    (sumLogRayleighMatD s U x).PosDef := by
  have hq : ∀ j ∈ s, 0 < hermitianQuadForm (U j) x := fun j hj ↦
    hermitianQuadForm_pos_of_posDef (hU j hj) hx
  have hden : 0 < sumLogRayleighEigDen s U x := Finset.prod_pos hq
  exact posDef_real_smul
    (Matrix.posDef_sum hs fun j hj ↦ posDef_real_smul (hU j hj) (inv_pos.mpr (hq j hj)))
    hden

/-- Fréchet derivative of `sumLogRayleigh s S U` at `x`. -/
theorem hasFDerivAt_sumLogRayleigh {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (hS : ∀ j ∈ s, (S j).IsHermitian)
    (hU : ∀ j ∈ s, (U j).IsHermitian) {x : ι → ℂ}
    (hxS : ∀ j ∈ s, hermitianQuadForm (S j) x ≠ 0)
    (hxU : ∀ j ∈ s, hermitianQuadForm (U j) x ≠ 0) :
    HasFDerivAt (sumLogRayleigh s S U)
      (wirtingerFDeriv ((Real.log 2)⁻¹ •
        (∑ j ∈ s, (hermitianQuadForm (S j) x)⁻¹ • (S j *ᵥ x) -
         ∑ j ∈ s, (hermitianQuadForm (U j) x)⁻¹ • (U j *ᵥ x)))) x := by
  have hsum : HasFDerivAt (sumLogRayleigh s S U)
      (∑ j ∈ s, wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((hermitianQuadForm (S j) x)⁻¹ • (S j *ᵥ x) -
          (hermitianQuadForm (U j) x)⁻¹ • (U j *ᵥ x)))) x := by
    convert HasFDerivAt.sum fun j hj ↦
      hasFDerivAt_logRayleighQuotient (hS j hj) (hU j hj) (hxS j hj) (hxU j hj) using 1
    ext y
    simp [sumLogRayleigh_def]
  refine hsum.congr_fderiv ?_
  rw [← wirtingerFDeriv_sum]
  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- Unconstrained stationarity of `sumLogRayleigh s S U` is equivalent to the generalized
nonlinear eigenvalue equation `C(x) *ᵥ x = λ(x) • (D(x) *ᵥ x)`. -/
theorem fderiv_sumLogRayleigh_eq_zero_iff_genEig {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (hS : ∀ j ∈ s, (S j).IsHermitian)
    (hU : ∀ j ∈ s, (U j).IsHermitian) {x : ι → ℂ}
    (hxS : ∀ j ∈ s, hermitianQuadForm (S j) x ≠ 0)
    (hxU : ∀ j ∈ s, hermitianQuadForm (U j) x ≠ 0) :
    fderiv ℝ (sumLogRayleigh s S U) x = 0 ↔
      sumLogRayleighMatC s S x *ᵥ x =
        sumLogRayleighEig s S U x • (sumLogRayleighMatD s U x *ᵥ x) := by
  rw [(hasFDerivAt_sumLogRayleigh s S U hS hU hxS hxU).fderiv, wirtingerFDeriv_eq_zero_iff,
    smul_eq_zero, inv_eq_zero, or_iff_right (Real.log_pos one_lt_two).ne', sub_eq_zero]
  simp only [sumLogRayleighMatC_def, sumLogRayleighMatD_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    sumLogRayleighEig_def]
  have hnum : sumLogRayleighEigNum s S x ≠ 0 := Finset.prod_ne_zero_iff.mpr hxS
  have hden : sumLogRayleighEigDen s U x ≠ 0 := Finset.prod_ne_zero_iff.mpr hxU
  rw [smul_smul, div_mul_cancel₀ _ hden]
  exact (smul_right_inj hnum).symm

/-- Fixed-point nonlinear eigenvector equivalence `D(x)⁻¹ *ᵥ (C(x) *ᵥ x) = λ(x) • x` when `s` is
nonempty, every `U j` (`j ∈ s`) is positive definite, and `x ≠ 0`. -/
theorem fderiv_sumLogRayleigh_eq_zero_iff_invMulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset κ} (hs : s.Nonempty) (S U : κ → Matrix ι ι ℂ)
    (hS : ∀ j ∈ s, (S j).IsHermitian) (hU : ∀ j ∈ s, (U j).PosDef) {x : ι → ℂ} (hx : x ≠ 0)
    (hxS : ∀ j ∈ s, hermitianQuadForm (S j) x ≠ 0) :
    fderiv ℝ (sumLogRayleigh s S U) x = 0 ↔
      (sumLogRayleighMatD s U x)⁻¹ *ᵥ (sumLogRayleighMatC s S x *ᵥ x) =
        sumLogRayleighEig s S U x • x := by
  have hUh : ∀ j ∈ s, (U j).IsHermitian := fun j hj ↦ (hU j hj).isHermitian
  have hxU : ∀ j ∈ s, hermitianQuadForm (U j) x ≠ 0 := fun j hj ↦
    (hermitianQuadForm_pos_of_posDef (hU j hj) hx).ne'
  rw [fderiv_sumLogRayleigh_eq_zero_iff_genEig s S U hS hUh hxS hxU]
  exact nonsing_inv_mulVec_eq_iff (posDef_sumLogRayleighMatD hs U hU hx).isUnit _ _ _

/-- Equivalence between unconstrained stationarity and unit-sphere KKT stationarity for
`sumLogRayleigh` when `x ≠ 0`. -/
theorem fderiv_sumLogRayleigh_eq_zero_iff_sphereKKT {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (S U : κ → Matrix ι ι ℂ) (hS : ∀ j ∈ s, (S j).IsHermitian)
    (hU : ∀ j ∈ s, (U j).IsHermitian) {x : ι → ℂ} (hx : x ≠ 0)
    (hxS : ∀ j ∈ s, hermitianQuadForm (S j) x ≠ 0)
    (hxU : ∀ j ∈ s, hermitianQuadForm (U j) x ≠ 0) :
    fderiv ℝ (sumLogRayleigh s S U) x = 0 ↔
      ∃ ν : ℝ, ∀ h, fderiv ℝ (sumLogRayleigh s S U) x h = ν * fderiv ℝ normSqVec x h := by
  refine ⟨fun h0 ↦ ⟨0, fun h ↦ by simp [h0]⟩, fun ⟨ν, hν⟩ ↦ ?_⟩
  have hEuler : fderiv ℝ (sumLogRayleigh s S U) x x = 0 :=
    euler_radial_deriv_of_posHom
      (fun r hr ↦ sumLogRayleigh_smul s S U x (Complex.ofReal_ne_zero.mpr hr.ne'))
      (hasFDerivAt_sumLogRayleigh s S U hS hU hxS hxU).differentiableAt
  have hx_eq := hν x
  rw [hEuler, fderiv_normSqVec_self] at hx_eq
  have h2n : 2 * normSqVec x ≠ 0 := mul_ne_zero two_ne_zero (normSqVec_pos_of_ne_zero hx).ne'
  have hν0 : ν = 0 := (mul_eq_zero.mp hx_eq.symm).resolve_right h2n
  ext h
  simp [hν h, hν0]

/-- Rayleigh quotient identity `(xᴴ C(x) x) / (xᴴ D(x) x) = sumLogRayleighEig s S U x` for
nonempty `s` and nonvanishing quadratic forms. -/
theorem sumLogRayleigh_rayleigh_eq_eig {ι κ : Type*} [Fintype ι] {s : Finset κ} (hs : s.Nonempty)
    (S U : κ → Matrix ι ι ℂ) {x : ι → ℂ}
    (hxS : ∀ j ∈ s, hermitianQuadForm (S j) x ≠ 0)
    (hxU : ∀ j ∈ s, hermitianQuadForm (U j) x ≠ 0) :
    hermitianQuadForm (sumLogRayleighMatC s S x) x /
      hermitianQuadForm (sumLogRayleighMatD s U x) x =
      sumLogRayleighEig s S U x := by
  have hsum : ∀ (M : κ → Matrix ι ι ℂ), (∀ j ∈ s, hermitianQuadForm (M j) x ≠ 0) →
      hermitianQuadForm (∑ j ∈ s, (hermitianQuadForm (M j) x)⁻¹ • M j) x = (s.card : ℝ) := by
    intro M hxM
    rw [hermitianQuadForm_sum]
    have hterm : ∀ j ∈ s, hermitianQuadForm ((hermitianQuadForm (M j) x)⁻¹ • M j) x = 1 :=
      fun j hj ↦ by rw [hermitianQuadForm_real_smul, inv_mul_cancel₀ (hxM j hj)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  rw [sumLogRayleighMatC_def, sumLogRayleighMatD_def, hermitianQuadForm_real_smul,
    hermitianQuadForm_real_smul, hsum S hxS, hsum U hxU, mul_div_mul_right _ _ hcard,
    sumLogRayleighEig_def]

/-! ### 3. Leakage-Penalized Objectives & Sphere-KKT vs. Ray Normalization -/

/-- Objective consisting of a degree-0 homogeneous term `F_hom` minus a logarithmic leakage sum
`∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) x)`. -/
noncomputable def leakageObjective {ι κ : Type*} [Fintype ι] (F_hom : (ι → ℂ) → ℝ)
    (t : Finset κ) (L : κ → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  F_hom x - ∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) x)

/-- Definitional unfolding of `leakageObjective`. -/
theorem leakageObjective_def {ι κ : Type*} [Fintype ι] (F_hom : (ι → ℂ) → ℝ)
    (t : Finset κ) (L : κ → Matrix ι ι ℂ) (x : ι → ℂ) :
    leakageObjective F_hom t L x =
      F_hom x - ∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) x) := by rfl

private lemma hasFDerivAt_leakageSum {ι κ : Type*} [Fintype ι] (t : Finset κ)
    (L : κ → Matrix ι ι ℂ) (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0) :
    HasFDerivAt (fun y ↦ ∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) y))
      (wirtingerFDeriv ((Real.log 2)⁻¹ •
        ∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • (L j *ᵥ x))) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) y))
      (∑ j ∈ t, wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((hermitianQuadForm (L j) x)⁻¹ • (L j *ᵥ x)))) x := by
    convert HasFDerivAt.sum fun j hj ↦ hasFDerivAt_logb_hermitianQuadForm (hL j hj) (hxL j hj)
      using 1
    ext y
    simp
  refine hsum.congr_fderiv ?_
  rw [← wirtingerFDeriv_sum, ← Finset.smul_sum]

/-- Radial directional derivative of `leakageObjective`:
`fderiv ℝ (leakageObjective F_hom t L) x x = -2 * t.card / Real.log 2`. -/
theorem fderiv_leakageObjective_radial {ι κ : Type*} [Fintype ι] {F_hom : (ι → ℂ) → ℝ}
    (t : Finset κ) (L : κ → Matrix ι ι ℂ) (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hHom : ∀ r : ℝ, 0 < r → F_hom ((r : ℂ) • x) = F_hom x)
    (hDiff : DifferentiableAt ℝ F_hom x) (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0) :
    fderiv ℝ (leakageObjective F_hom t L) x x = -2 * (t.card : ℝ) / Real.log 2 := by
  have hF : HasFDerivAt (leakageObjective F_hom t L) _ x :=
    hDiff.hasFDerivAt.sub (hasFDerivAt_leakageSum t L hL hxL)
  rw [hF.fderiv, FunLike.coe_sub, Pi.sub_apply,
    euler_radial_deriv_of_posHom hHom hDiff, wirtingerFDeriv_smul, wirtingerFDeriv_sum,
    FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  have hterm : ∀ j ∈ t,
      wirtingerFDeriv ((hermitianQuadForm (L j) x)⁻¹ • (L j *ᵥ x)) x = 2 := fun j hj ↦ by
    rw [wirtingerFDeriv_smul, FunLike.coe_smul, Pi.smul_apply,
      wirtingerFDeriv_mulVec_self, smul_eq_mul]
    field_simp [hxL j hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Nonvanishing of the unconstrained Fréchet derivative of `leakageObjective` whenever `t` is
nonempty. -/
theorem fderiv_leakageObjective_ne_zero {ι κ : Type*} [Fintype ι] {F_hom : (ι → ℂ) → ℝ}
    {t : Finset κ} (ht : t.Nonempty) (L : κ → Matrix ι ι ℂ)
    (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hHom : ∀ r : ℝ, 0 < r → F_hom ((r : ℂ) • x) = F_hom x)
    (hDiff : DifferentiableAt ℝ F_hom x) (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0) :
    fderiv ℝ (leakageObjective F_hom t L) x ≠ 0 := by
  intro h0
  have hrad := fderiv_leakageObjective_radial t L hL hHom hDiff hxL
  rw [h0, FunLike.coe_zero, Pi.zero_apply] at hrad
  have hnum : -2 * (t.card : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr ht.card_ne_zero)
  exact (div_ne_zero hnum (Real.log_pos one_lt_two).ne') hrad.symm

/-- Ray-normalization identity for `leakageObjective`: evaluating at `rayNormalize x` adds
`t.card * Real.logb 2 (normSqVec x)`. -/
theorem leakageObjective_rayNormalize_eq {ι κ : Type*} [Fintype ι] {F_hom : (ι → ℂ) → ℝ}
    (t : Finset κ) (L : κ → Matrix ι ι ℂ) {x : ι → ℂ} (hx : x ≠ 0)
    (hHom : ∀ r : ℝ, 0 < r → F_hom ((r : ℂ) • x) = F_hom x)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    leakageObjective F_hom t L (rayNormalize x) =
      leakageObjective F_hom t L x + (t.card : ℝ) * Real.logb 2 (normSqVec x) := by
  have hn : 0 < normSqVec x := normSqVec_pos_of_ne_zero hx
  have hr : 0 < (Real.sqrt (normSqVec x))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  have hnsq : Complex.normSq ((Real.sqrt (normSqVec x))⁻¹ : ℂ) = (normSqVec x)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hn.le]
  rw [leakageObjective_def, leakageObjective_def, rayNormalize_def]
  have hhom_eq : F_hom (((Real.sqrt (normSqVec x))⁻¹ : ℂ) • x) = F_hom x := by
    simpa only [Complex.ofReal_inv] using hHom _ hr
  rw [hhom_eq]
  have hterm : ∀ j ∈ t,
      Real.logb 2 (hermitianQuadForm (L j) (((Real.sqrt (normSqVec x))⁻¹ : ℂ) • x)) =
      Real.logb 2 (hermitianQuadForm (L j) x) - Real.logb 2 (normSqVec x) := fun j hj ↦ by
    rw [hermitianQuadForm_smul, hnsq, inv_mul_eq_div, Real.logb_div (hxL j hj).ne' hn.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- On the unit sphere `normSqVec x = 1`, unit-sphere KKT stationarity uniquely determines the
Lagrange multiplier `ν = -t.card / Real.log 2`. -/
theorem sphereKKT_multiplier_unique {ι κ : Type*} [Fintype ι] {F_hom : (ι → ℂ) → ℝ}
    (t : Finset κ) (L : κ → Matrix ι ι ℂ) (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hx1 : normSqVec x = 1) (hHom : ∀ r : ℝ, 0 < r → F_hom ((r : ℂ) • x) = F_hom x)
    (hDiff : DifferentiableAt ℝ F_hom x) (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0)
    {ν : ℝ} (hν : ∀ h, fderiv ℝ (leakageObjective F_hom t L) x h = ν * fderiv ℝ normSqVec x h) :
    ν = -(t.card : ℝ) / Real.log 2 := by
  have hx := hν x
  rw [fderiv_leakageObjective_radial t L hL hHom hDiff hxL, fderiv_normSqVec_self, hx1, mul_one]
    at hx
  calc ν = (ν * 2) / 2 := (mul_div_cancel_right₀ ν two_ne_zero).symm
    _ = (-2 * (t.card : ℝ) / Real.log 2) / 2 := by rw [← hx]
    _ = -(t.card : ℝ) / Real.log 2 := by ring

private lemma eventually_leakageObjective_rayNormalize {ι κ : Type*} [Fintype ι]
    {F_hom : (ι → ℂ) → ℝ} (t : Finset κ) (L : κ → Matrix ι ι ℂ)
    (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ} (hx : x ≠ 0)
    (hHom : ∀ (y : ι → ℂ) (r : ℝ), 0 < r → F_hom ((r : ℂ) • y) = F_hom y)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    ∀ᶠ y in 𝓝 x, leakageObjective F_hom t L (rayNormalize y) =
      leakageObjective F_hom t L y + (t.card : ℝ) * Real.logb 2 (normSqVec y) := by
  have hcontL : ∀ j ∈ t, Continuous (hermitianQuadForm (L j)) := fun j hj ↦
    continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_hermitianQuadForm (hL j hj) y).continuousAt
  have hcontN : Continuous (normSqVec : (ι → ℂ) → ℝ) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_normSqVec y).continuousAt
  have hev_fin : ∀ᶠ y in 𝓝 x, ∀ j ∈ t, 0 < hermitianQuadForm (L j) y :=
    (eventually_all_finset t).mpr fun j hj ↦
      continuousAt_const.eventually_lt (hcontL j hj).continuousAt (hxL j hj)
  have hev_N : ∀ᶠ y in 𝓝 x, 0 < normSqVec y :=
    continuousAt_const.eventually_lt hcontN.continuousAt (normSqVec_pos_of_ne_zero hx)
  filter_upwards [hev_N, hev_fin] with y hyN hyL
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, normSqVec_zero] at hyN
    exact lt_irrefl 0 hyN
  exact leakageObjective_rayNormalize_eq t L hy_ne (hHom y) hyL

/-- On the unit sphere `normSqVec x = 1`, unit-sphere KKT stationarity of `leakageObjective` is
equivalent to unconstrained stationarity of `y ↦ leakageObjective F_hom t L (rayNormalize y)`. -/
theorem sphereKKT_iff_rayNormalized_stationarity {ι κ : Type*} [Fintype ι]
    {F_hom : (ι → ℂ) → ℝ} (t : Finset κ) (L : κ → Matrix ι ι ℂ)
    (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ} (hx1 : normSqVec x = 1)
    (hHom : ∀ (y : ι → ℂ) (r : ℝ), 0 < r → F_hom ((r : ℂ) • y) = F_hom y)
    (hDiff : DifferentiableAt ℝ F_hom x) (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    (∃ ν : ℝ, ∀ h, fderiv ℝ (leakageObjective F_hom t L) x h = ν * fderiv ℝ normSqVec x h) ↔
      fderiv ℝ (fun y ↦ leakageObjective F_hom t L (rayNormalize y)) x = 0 := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, normSqVec_zero] at hx1
    norm_num at hx1
  have hev_all := eventually_leakageObjective_rayNormalize t L hL hx_ne hHom hxL
  have hxL_ne : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0 := fun j hj ↦ (hxL j hj).ne'
  have h_fderiv_eq : fderiv ℝ (fun y ↦ leakageObjective F_hom t L (rayNormalize y)) x =
      fderiv ℝ (leakageObjective F_hom t L) x +
        ((t.card : ℝ) / Real.log 2) • fderiv ℝ normSqVec x := by
    have h1 : HasFDerivAt (leakageObjective F_hom t L) _ x :=
      hDiff.hasFDerivAt.sub (hasFDerivAt_leakageSum t L hL hxL_ne)
    have h2 : HasFDerivAt (fun y ↦ (t.card : ℝ) * Real.logb 2 (normSqVec y))
        (((t.card : ℝ) / Real.log 2) • fderiv ℝ normSqVec x) x := by
      have hlogN : HasFDerivAt (fun y ↦ Real.logb 2 (normSqVec y))
          ((Real.log 2)⁻¹ • ((normSqVec x)⁻¹ • fderiv ℝ normSqVec x)) x := by
        rw [(hasFDerivAt_normSqVec x).fderiv]
        convert ((Real.hasDerivAt_log (by linarith)).comp_hasFDerivAt x
          (hasFDerivAt_normSqVec x)).const_smul (Real.log 2)⁻¹ using 1
        ext y
        simp [Real.logb, div_eq_mul_inv, mul_comm]
      refine (hlogN.const_mul (t.card : ℝ)).congr_fderiv ?_
      ext h
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hx1, inv_one, one_mul]
      ring
    have h_res := ((h1.add h2).congr_of_eventuallyEq hev_all).fderiv
    rwa [← h1.fderiv] at h_res
  refine ⟨fun ⟨ν, hν⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hν_val := sphereKKT_multiplier_unique t L hL hx1 (hHom x) hDiff hxL_ne hν
    ext h
    rw [h_fderiv_eq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hν h, hν_val, FunLike.coe_zero, Pi.zero_apply]
    ring
  · refine ⟨-(t.card : ℝ) / Real.log 2, fun h ↦ ?_⟩
    have hzero := DFunLike.congr_fun h0 h
    rw [h_fderiv_eq, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at hzero
    rw [eq_neg_of_add_eq_zero_left hzero]
    ring

/-! ### 4. STIN Satellite Stage-1 Generalized Nonlinear Eigenvalue Calculus -/

/-- Degree-0 homogeneous component of the STIN satellite objective: LogSumExp smooth minimum over
common streams `s`, additive restoration scalar `ε_hat`, and private-stream sum over `p`. -/
noncomputable def stinSatHom {ι ιc ιp : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (x : ι → ℂ) : ℝ :=
  lseMin s μ (fun k ↦ logRayleighQuotient (X k) (Y k) x) + ε_hat + sumLogRayleigh p P Q x

/-- Definitional unfolding of `stinSatHom`. -/
theorem stinSatHom_def {ι ιc ιp : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (x : ι → ℂ) :
    stinSatHom s X Y μ ε_hat p P Q x =
      lseMin s μ (fun k ↦ logRayleighQuotient (X k) (Y k) x) + ε_hat +
        sumLogRayleigh p P Q x := by rfl

private theorem stinSatHom_smul {ι ιc ιp : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (x : ι → ℂ) {c : ℂ} (hc : c ≠ 0) :
    stinSatHom s X Y μ ε_hat p P Q (c • x) = stinSatHom s X Y μ ε_hat p P Q x := by
  rw [stinSatHom_def, stinSatHom_def, sumLogRayleigh_smul p P Q x hc]
  congr 2
  exact congrArg (lseMin s μ) (funext fun k ↦ logRayleighQuotient_smul (X k) (Y k) x hc)

/-- Unified LogSumExp softmax weight `wₖ(x)` for common stream `k ∈ s` in the STIN satellite
objective. -/
noncomputable def stinSatCommonWeight {ι ιc : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ : ℝ) (x : ι → ℂ) (k : ιc) : ℝ :=
  lseWeight s μ (fun j ↦ logRayleighQuotient (X j) (Y j) x) k

/-- Definitional unfolding of `stinSatCommonWeight`. -/
theorem stinSatCommonWeight_def {ι ιc : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ : ℝ) (x : ι → ℂ) (k : ιc) :
    stinSatCommonWeight s X Y μ x k =
      lseWeight s μ (fun j ↦ logRayleighQuotient (X j) (Y j) x) k := by rfl

/-- Full STIN satellite Stage-1 objective `f₁(x)` combining `stinSatHom` with the terrestrial
logarithmic leakage sum over `t`. -/
noncomputable def stinSatObjective {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  leakageObjective (stinSatHom s X Y μ ε_hat p P Q) t L x

/-- Definitional unfolding of `stinSatObjective`. -/
theorem stinSatObjective_def {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) :
    stinSatObjective s X Y μ ε_hat p P Q t L x =
      leakageObjective (stinSatHom s X Y μ ε_hat p P Q) t L x := by rfl

/-- Ray-normalized STIN satellite Stage-1 objective `x ↦ f₁(rayNormalize x)`. -/
noncomputable def stinSatRayObjective {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  stinSatObjective s X Y μ ε_hat p P Q t L (rayNormalize x)

/-- Definitional unfolding of `stinSatRayObjective`. -/
theorem stinSatRayObjective_def {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) :
    stinSatRayObjective s X Y μ ε_hat p P Q t L x =
      stinSatObjective s X Y μ ε_hat p P Q t L (rayNormalize x) := by rfl

/-- Numerator scalar `λ₁ˢᵃᵗ(x)` of the STIN satellite generalized eigenvalue, incorporating the
`2 ^ ε_hat` restoration factor, the LogSumExp partition power, and the private-stream numerator
product. -/
noncomputable def stinSatEigNum {ι ιc ιp : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (x : ι → ℂ) : ℝ :=
  (2 : ℝ) ^ ε_hat *
    ((∑ k ∈ s, Real.exp (-logRayleighQuotient (X k) (Y k) x / μ)) / (s.card : ℝ)) ^
      (-μ * Real.log 2) *
    ∏ u ∈ p, hermitianQuadForm (P u) x

/-- Definitional unfolding of `stinSatEigNum`. -/
theorem stinSatEigNum_def {ι ιc ιp : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (x : ι → ℂ) :
    stinSatEigNum s X Y μ ε_hat p P x =
      (2 : ℝ) ^ ε_hat *
        ((∑ k ∈ s, Real.exp (-logRayleighQuotient (X k) (Y k) x / μ)) / (s.card : ℝ)) ^
          (-μ * Real.log 2) *
        ∏ u ∈ p, hermitianQuadForm (P u) x := by rfl

/-- Denominator scalar `λ₂ˢᵃᵗ(x)` of the STIN satellite generalized eigenvalue. -/
noncomputable def stinSatEigDen {ι ιp ιt : Type*} [Fintype ι] (p : Finset ιp)
    (Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (∏ u ∈ p, hermitianQuadForm (Q u) x) * (∏ j ∈ t, hermitianQuadForm (L j) x)

/-- Definitional unfolding of `stinSatEigDen`. -/
theorem stinSatEigDen_def {ι ιp ιt : Type*} [Fintype ι] (p : Finset ιp)
    (Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) :
    stinSatEigDen p Q t L x =
      (∏ u ∈ p, hermitianQuadForm (Q u) x) * (∏ j ∈ t, hermitianQuadForm (L j) x) := by rfl

/-- Generalized nonlinear eigenvalue `λˢᵃᵗ(x) = λ₁ˢᵃᵗ(x) / λ₂ˢᵃᵗ(x)` for Stage 1. -/
noncomputable def stinSatEig {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  stinSatEigNum s X Y μ ε_hat p P x / stinSatEigDen p Q t L x

/-- Definitional unfolding of `stinSatEig`. -/
theorem stinSatEig_def {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) :
    stinSatEig s X Y μ ε_hat p P Q t L x =
      stinSatEigNum s X Y μ ε_hat p P x / stinSatEigDen p Q t L x := by rfl

/-- Left-hand matrix `A(x)` on the unit sphere for Stage 1, with unified LogSumExp weights and
the `+ tCard • 1` radial leakage KKT term. -/
noncomputable def stinSatMatA {ι ιc ιp : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (tCard : ℕ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  stinSatEigNum s X Y μ ε_hat p P x •
    (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) • X k +
     ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • P u +
     (tCard : ℝ) • (1 : Matrix ι ι ℂ))

/-- Definitional unfolding of `stinSatMatA`. -/
theorem stinSatMatA_def {ι ιc ιp : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (tCard : ℕ) (x : ι → ℂ) :
    stinSatMatA s X Y μ ε_hat p P tCard x =
      stinSatEigNum s X Y μ ε_hat p P x •
        (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) • X k +
         ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • P u +
         (tCard : ℝ) • (1 : Matrix ι ι ℂ)) := by rfl

/-- Ray-normalized left-hand matrix `A_ray(x)` for general `x ≠ 0`, carrying the scale-covariant
`+ (tCard / normSqVec x) • 1` term. -/
noncomputable def stinSatRayMatA {ι ιc ιp : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (tCard : ℕ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  stinSatEigNum s X Y μ ε_hat p P x •
    (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) • X k +
     ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • P u +
     ((tCard : ℝ) / normSqVec x) • (1 : Matrix ι ι ℂ))

/-- Definitional unfolding of `stinSatRayMatA`. -/
theorem stinSatRayMatA_def {ι ιc ιp : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (tCard : ℕ) (x : ι → ℂ) :
    stinSatRayMatA s X Y μ ε_hat p P tCard x =
      stinSatEigNum s X Y μ ε_hat p P x •
        (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) • X k +
         ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • P u +
         ((tCard : ℝ) / normSqVec x) • (1 : Matrix ι ι ℂ)) := by rfl

/-- Right-hand matrix `B(x)` for Stage 1, combining unified LogSumExp denominator weights,
private-stream denominators, and terrestrial leakage denominators. -/
noncomputable def stinSatMatB {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ : ℝ) (p : Finset ιp) (Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) : Matrix ι ι ℂ :=
  stinSatEigDen p Q t L x •
    (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) • Y k +
     ∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • Q u +
     ∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • L j)

/-- Definitional unfolding of `stinSatMatB`. -/
theorem stinSatMatB_def {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ : ℝ) (p : Finset ιp) (Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) (x : ι → ℂ) :
    stinSatMatB s X Y μ p Q t L x =
      stinSatEigDen p Q t L x •
        (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) • Y k +
         ∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • Q u +
         ∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • L j) := by rfl

/-- Exact exponential identity `stinSatEig = 2 ^ stinSatObjective` for nonempty `s` and positive
quadratic forms. -/
theorem stinSatEig_eq_rpow_objective {ι ιc ιp ιt : Type*} [Fintype ι] {s : Finset ιc}
    (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp)
    (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ) {x : ι → ℂ}
    (hP : ∀ u ∈ p, 0 < hermitianQuadForm (P u) x)
    (hQ : ∀ u ∈ p, 0 < hermitianQuadForm (Q u) x)
    (hL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    stinSatEig s X Y μ ε_hat p P Q t L x =
      (2 : ℝ) ^ stinSatObjective s X Y μ ε_hat p P Q t L x := by
  have hZ : 0 < (∑ k ∈ s, Real.exp (-logRayleighQuotient (X k) (Y k) x / μ)) / (s.card : ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs) (Nat.cast_pos.mpr hs.card_pos)
  have h_lse : ((∑ k ∈ s, Real.exp (-logRayleighQuotient (X k) (Y k) x / μ)) /
      (s.card : ℝ)) ^ (-μ * Real.log 2) =
      (2 : ℝ) ^ lseMin s μ (fun k ↦ logRayleighQuotient (X k) (Y k) x) := by
    rw [Real.rpow_def_of_pos hZ, Real.rpow_def_of_pos zero_lt_two, lseMin_def]
    congr 1
    ring
  have h_pri : sumLogRayleighEigNum p P x / sumLogRayleighEigDen p Q x =
      (2 : ℝ) ^ sumLogRayleigh p P Q x :=
    sumLogRayleighEig_eq_rpow p P Q hP hQ
  have h_leak : (2 : ℝ) ^ ∑ j ∈ t, Real.logb 2 (hermitianQuadForm (L j) x) =
      ∏ j ∈ t, hermitianQuadForm (L j) x := by
    rw [Real.rpow_sum_of_pos zero_lt_two]
    exact Finset.prod_congr rfl fun j hj ↦ Real.rpow_logb zero_lt_two (by norm_num) (hL j hj)
  rw [stinSatObjective_def, leakageObjective_def, stinSatHom_def, Real.rpow_sub zero_lt_two,
    Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, ← h_lse, ← h_pri, h_leak,
    stinSatEig_def, stinSatEigNum_def, stinSatEigDen_def, sumLogRayleighEigNum_def,
    sumLogRayleighEigDen_def]
  ring

/-- `stinSatMatA` is Hermitian whenever every `X k` (`k ∈ s`) and `P u` (`u ∈ p`) is Hermitian. -/
theorem isHermitian_stinSatMatA {ι ιc ιp : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ) (p : Finset ιp) (P : ιp → Matrix ι ι ℂ)
    (tCard : ℕ) (hX : ∀ k ∈ s, (X k).IsHermitian) (hP : ∀ u ∈ p, (P u).IsHermitian)
    (x : ι → ℂ) : (stinSatMatA s X Y μ ε_hat p P tCard x).IsHermitian :=
  isHermitian_real_smul _
    (((isHermitian_sum s _ fun k hk ↦ isHermitian_real_smul _ (hX k hk)).add
      (isHermitian_sum p _ fun u hu ↦ isHermitian_real_smul _ (hP u hu))).add
      (isHermitian_real_smul _ Matrix.isHermitian_one))

/-- `stinSatMatB` is strictly positive definite when all constituent matrices `Y k`, `Q u`, `L j`
are positive semidefinite with positive quadratic forms at `x`, and at least one summand in `s`,
`p`, or `t` is positive definite. -/
theorem posDef_stinSatMatB {ι ιc ιp ιt : Type*} [Fintype ι] (s : Finset ιc)
    (X Y : ιc → Matrix ι ι ℂ) (μ : ℝ) (p : Finset ιp) (Q : ιp → Matrix ι ι ℂ)
    (t : Finset ιt) (L : ιt → Matrix ι ι ℂ)
    (hY : ∀ k ∈ s, (Y k).PosSemidef) (hQ : ∀ u ∈ p, (Q u).PosSemidef)
    (hL : ∀ j ∈ t, (L j).PosSemidef)
    (hpd : (∃ k ∈ s, (Y k).PosDef) ∨ (∃ u ∈ p, (Q u).PosDef) ∨ (∃ j ∈ t, (L j).PosDef))
    {x : ι → ℂ} (hxY : ∀ k ∈ s, 0 < hermitianQuadForm (Y k) x)
    (hxQ : ∀ u ∈ p, 0 < hermitianQuadForm (Q u) x)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    (stinSatMatB s X Y μ p Q t L x).PosDef := by
  have hden : 0 < stinSatEigDen p Q t L x :=
    mul_pos (Finset.prod_pos hxQ) (Finset.prod_pos hxL)
  have hpsd_s : (∑ k ∈ s,
      (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) • Y k).PosSemidef :=
    Matrix.posSemidef_sum s fun k hk ↦ posSemidef_real_smul (hY k hk)
      (mul_nonneg (lseWeight_nonneg s μ _ k) (inv_nonneg.mpr (hxY k hk).le))
  have hpsd_p : (∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • Q u).PosSemidef :=
    Matrix.posSemidef_sum p fun u hu ↦ posSemidef_real_smul (hQ u hu) (inv_nonneg.mpr (hxQ u hu).le)
  have hpsd_t : (∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • L j).PosSemidef :=
    Matrix.posSemidef_sum t fun j hj ↦ posSemidef_real_smul (hL j hj) (inv_nonneg.mpr (hxL j hj).le)
  refine posDef_real_smul ?_ hden
  rcases hpd with ⟨k₀, hk₀, hYk₀⟩ | ⟨u₀, hu₀, hQu₀⟩ | ⟨j₀, hj₀, hLj₀⟩
  · have hpd_s : (∑ k ∈ s,
        (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) • Y k).PosDef :=
      posDef_sum_of_exists
        (fun k hk ↦ posSemidef_real_smul (hY k hk)
          (mul_nonneg (lseWeight_nonneg s μ _ k) (inv_nonneg.mpr (hxY k hk).le)))
        ⟨k₀, hk₀, posDef_real_smul hYk₀
          (mul_pos (lseWeight_pos ⟨k₀, hk₀⟩ μ _ k₀) (inv_pos.mpr (hxY k₀ hk₀)))⟩
    exact (hpd_s.add_posSemidef hpsd_p).add_posSemidef hpsd_t
  · have hpd_p : (∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • Q u).PosDef :=
      posDef_sum_of_exists
        (fun u hu ↦ posSemidef_real_smul (hQ u hu) (inv_nonneg.mpr (hxQ u hu).le))
        ⟨u₀, hu₀, posDef_real_smul hQu₀ (inv_pos.mpr (hxQ u₀ hu₀))⟩
    exact (Matrix.PosDef.posSemidef_add hpsd_s hpd_p).add_posSemidef hpsd_t
  · have hpd_t : (∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • L j).PosDef :=
      posDef_sum_of_exists
        (fun j hj ↦ posSemidef_real_smul (hL j hj) (inv_nonneg.mpr (hxL j hj).le))
        ⟨j₀, hj₀, posDef_real_smul hLj₀ (inv_pos.mpr (hxL j₀ hj₀))⟩
    exact Matrix.PosDef.posSemidef_add (hpsd_s.add hpsd_p) hpd_t

/-- Fréchet derivative of `stinSatObjective` at `x`. -/
theorem hasFDerivAt_stinSatObjective {ι ιc ιp ιt : Type*} [Fintype ι] {s : Finset ιc}
    (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) {μ : ℝ} (hμ : μ ≠ 0) (ε_hat : ℝ)
    (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ)
    (hX : ∀ k ∈ s, (X k).IsHermitian) (hY : ∀ k ∈ s, (Y k).IsHermitian)
    (hP : ∀ u ∈ p, (P u).IsHermitian) (hQ : ∀ u ∈ p, (Q u).IsHermitian)
    (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, hermitianQuadForm (Y k) x ≠ 0)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, hermitianQuadForm (Q u) x ≠ 0)
    (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0) :
    HasFDerivAt (stinSatObjective s X Y μ ε_hat p P Q t L)
      (wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) •
            (X k *ᵥ x) +
          ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • (P u *ᵥ x)) -
         (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) •
            (Y k *ᵥ x) +
          ∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • (Q u *ᵥ x) +
          ∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • (L j *ᵥ x))))) x := by
  have h_lse := hasFDerivAt_lseMin_comp hs hμ fun k hk ↦
    hasFDerivAt_logRayleighQuotient (hX k hk) (hY k hk) (hxX k hk) (hxY k hk)
  have h_pri := hasFDerivAt_sumLogRayleigh p P Q hP hQ hxP hxQ
  have h_leak := hasFDerivAt_leakageSum t L hL hxL
  have hall : HasFDerivAt (stinSatObjective s X Y μ ε_hat p P Q t L) _ x :=
    ((h_lse.add_const ε_hat).add h_pri).sub h_leak
  refine hall.congr_fderiv ?_
  simp only [wirtingerFDeriv_smul, wirtingerFDeriv_add, wirtingerFDeriv_sub, wirtingerFDeriv_sum,
    smul_add, smul_sub, Finset.smul_sum, smul_smul, ← mul_assoc, Finset.sum_sub_distrib,
    stinSatCommonWeight_def]
  have h_swap : ∀ (a b c : ℝ), a * b * c = b * a * c := fun a b c ↦ by ring
  simp_rw [h_swap (Real.log 2)⁻¹]
  abel

/-- Fréchet derivative of the ray-normalized objective `stinSatRayObjective` at `x ≠ 0`. -/
theorem hasFDerivAt_stinSatRayObjective {ι ιc ιp ιt : Type*} [Fintype ι] {s : Finset ιc}
    (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) {μ : ℝ} (hμ : μ ≠ 0) (ε_hat : ℝ)
    (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ)
    (hX : ∀ k ∈ s, (X k).IsHermitian) (hY : ∀ k ∈ s, (Y k).IsHermitian)
    (hP : ∀ u ∈ p, (P u).IsHermitian) (hQ : ∀ u ∈ p, (Q u).IsHermitian)
    (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ} (hx : x ≠ 0)
    (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, hermitianQuadForm (Y k) x ≠ 0)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, hermitianQuadForm (Q u) x ≠ 0)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    HasFDerivAt (stinSatRayObjective s X Y μ ε_hat p P Q t L)
      (wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (X k) x)⁻¹) •
            (X k *ᵥ x) +
          ∑ u ∈ p, (hermitianQuadForm (P u) x)⁻¹ • (P u *ᵥ x) +
          ((t.card : ℝ) / normSqVec x) • x) -
         (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Y k) x)⁻¹) •
            (Y k *ᵥ x) +
          ∑ u ∈ p, (hermitianQuadForm (Q u) x)⁻¹ • (Q u *ᵥ x) +
          ∑ j ∈ t, (hermitianQuadForm (L j) x)⁻¹ • (L j *ᵥ x))))) x := by
  have hev := eventually_leakageObjective_rayNormalize t L hL hx
    (fun y r hr ↦ stinSatHom_smul s X Y μ ε_hat p P Q y (Complex.ofReal_ne_zero.mpr hr.ne')) hxL
  have h1 := hasFDerivAt_stinSatObjective hs X Y hμ ε_hat p P Q t L hX hY hP hQ hL hxX hxY hxP hxQ
    (fun j hj ↦ (hxL j hj).ne')
  have hn1 : normSqVec x ≠ 0 := (normSqVec_pos_of_ne_zero hx).ne'
  have h2 : HasFDerivAt (fun y ↦ (t.card : ℝ) * Real.logb 2 (normSqVec y))
      (wirtingerFDeriv ((Real.log 2)⁻¹ • (((t.card : ℝ) / normSqVec x) • x))) x := by
    have hlogN : HasFDerivAt (fun y ↦ Real.logb 2 (normSqVec y))
        ((Real.log 2)⁻¹ • ((normSqVec x)⁻¹ • wirtingerFDeriv x)) x := by
      convert ((Real.hasDerivAt_log hn1).comp_hasFDerivAt x
        (hasFDerivAt_normSqVec x)).const_smul (Real.log 2)⁻¹ using 1
      ext y
      simp [Real.logb, div_eq_mul_inv, mul_comm]
    refine (hlogN.const_mul (t.card : ℝ)).congr_fderiv ?_
    rw [wirtingerFDeriv_smul, wirtingerFDeriv_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ((h1.add h2).congr_of_eventuallyEq hev).congr_fderiv ?_
  simp only [wirtingerFDeriv_smul, wirtingerFDeriv_add, wirtingerFDeriv_sub, wirtingerFDeriv_sum,
    smul_add, smul_sub, smul_smul]
  abel

/-- Stationarity of `stinSatRayObjective` at `x ≠ 0` is equivalent to the ray-normalized
generalized nonlinear eigenvalue equation `A_ray(x) *ᵥ x = λˢᵃᵗ(x) • (B(x) *ᵥ x)`. -/
theorem fderiv_stinSatRayObjective_eq_zero_iff_genEig {ι ιc ιp ιt : Type*} [Fintype ι]
    [DecidableEq ι] {s : Finset ιc} (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) {μ : ℝ}
    (hμ : μ ≠ 0) (ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt)
    (L : ιt → Matrix ι ι ℂ) (hX : ∀ k ∈ s, (X k).IsHermitian)
    (hY : ∀ k ∈ s, (Y k).IsHermitian) (hP : ∀ u ∈ p, (P u).IsHermitian)
    (hQ : ∀ u ∈ p, (Q u).IsHermitian) (hL : ∀ j ∈ t, (L j).IsHermitian) {x : ι → ℂ}
    (hx : x ≠ 0) (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, hermitianQuadForm (Y k) x ≠ 0)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, hermitianQuadForm (Q u) x ≠ 0)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    fderiv ℝ (stinSatRayObjective s X Y μ ε_hat p P Q t L) x = 0 ↔
      stinSatRayMatA s X Y μ ε_hat p P t.card x *ᵥ x =
        stinSatEig s X Y μ ε_hat p P Q t L x • (stinSatMatB s X Y μ p Q t L x *ᵥ x) := by
  rw [(hasFDerivAt_stinSatRayObjective hs X Y hμ ε_hat p P Q t L hX hY hP hQ hL hx hxX hxY hxP hxQ
    hxL).fderiv, wirtingerFDeriv_eq_zero_iff, smul_eq_zero, inv_eq_zero,
    or_iff_right (Real.log_pos one_lt_two).ne', sub_eq_zero]
  simp only [stinSatRayMatA_def, stinSatMatB_def, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.sum_mulVec, Matrix.one_mulVec, stinSatEig_def]
  have hZ : 0 < (∑ k ∈ s, Real.exp (-logRayleighQuotient (X k) (Y k) x / μ)) / (s.card : ℝ) :=
    div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs) (Nat.cast_pos.mpr hs.card_pos)
  have hnum : stinSatEigNum s X Y μ ε_hat p P x ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (Real.rpow_pos_of_pos zero_lt_two ε_hat).ne' (Real.rpow_pos_of_pos hZ _).ne')
      (Finset.prod_ne_zero_iff.mpr hxP)
  have hden : stinSatEigDen p Q t L x ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr hxQ)
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ (hxL j hj).ne')
  rw [smul_smul, div_mul_cancel₀ _ hden]
  exact (smul_right_inj hnum).symm

/-- On the unit sphere `normSqVec x = 1`, unit-sphere KKT stationarity of `stinSatObjective` is
equivalent to the generalized nonlinear eigenvalue equation `A(x) *ᵥ x = λˢᵃᵗ(x) • (B(x) *ᵥ x)`. -/
theorem sphereKKT_stinSatObjective_iff_genEig {ι ιc ιp ιt : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ιc} (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) {μ : ℝ} (hμ : μ ≠ 0)
    (ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt)
    (L : ιt → Matrix ι ι ℂ) (hX : ∀ k ∈ s, (X k).IsHermitian)
    (hY : ∀ k ∈ s, (Y k).IsHermitian) (hP : ∀ u ∈ p, (P u).IsHermitian)
    (hQ : ∀ u ∈ p, (Q u).IsHermitian) (hL : ∀ j ∈ t, (L j).IsHermitian)
    {x : ι → ℂ} (hx1 : normSqVec x = 1)
    (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, hermitianQuadForm (Y k) x ≠ 0)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, hermitianQuadForm (Q u) x ≠ 0)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    (∃ ν : ℝ, ∀ h,
      fderiv ℝ (stinSatObjective s X Y μ ε_hat p P Q t L) x h = ν * fderiv ℝ normSqVec x h) ↔
      stinSatMatA s X Y μ ε_hat p P t.card x *ᵥ x =
        stinSatEig s X Y μ ε_hat p P Q t L x • (stinSatMatB s X Y μ p Q t L x *ᵥ x) := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, normSqVec_zero] at hx1
    norm_num at hx1
  have hDiff : DifferentiableAt ℝ (stinSatHom s X Y μ ε_hat p P Q) x :=
    (((hasFDerivAt_lseMin_comp hs hμ fun k hk ↦
      hasFDerivAt_logRayleighQuotient (hX k hk) (hY k hk) (hxX k hk) (hxY k hk)).add_const
      ε_hat).add (hasFDerivAt_sumLogRayleigh p P Q hP hQ hxP hxQ)).differentiableAt
  have h_kkt : (∃ ν : ℝ, ∀ h,
      fderiv ℝ (stinSatObjective s X Y μ ε_hat p P Q t L) x h = ν * fderiv ℝ normSqVec x h) ↔
      fderiv ℝ (stinSatRayObjective s X Y μ ε_hat p P Q t L) x = 0 :=
    sphereKKT_iff_rayNormalized_stationarity t L hL hx1
      (fun y r hr ↦ stinSatHom_smul s X Y μ ε_hat p P Q y (Complex.ofReal_ne_zero.mpr hr.ne'))
      hDiff hxL
  rw [h_kkt, fderiv_stinSatRayObjective_eq_zero_iff_genEig hs X Y hμ ε_hat p P Q t L hX hY hP hQ
    hL hx_ne hxX hxY hxP hxQ hxL]
  simp [stinSatRayMatA_def, stinSatMatA_def, hx1]

/-- On the unit sphere `normSqVec x = 1`, unit-sphere KKT stationarity of `stinSatObjective` is
equivalent to the fixed-point nonlinear eigenvector equation
`B(x)⁻¹ *ᵥ (A(x) *ᵥ x) = λˢᵃᵗ(x) • x`. -/
theorem sphereKKT_stinSatObjective_iff_invMulVec {ι ιc ιp ιt : Type*} [Fintype ι]
    [DecidableEq ι] {s : Finset ιc} (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) {μ : ℝ}
    (hμ : μ ≠ 0) (ε_hat : ℝ) (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt)
    (L : ιt → Matrix ι ι ℂ) (hX : ∀ k ∈ s, (X k).IsHermitian)
    (hY : ∀ k ∈ s, (Y k).PosSemidef) (hP : ∀ u ∈ p, (P u).IsHermitian)
    (hQ : ∀ u ∈ p, (Q u).PosSemidef) (hL : ∀ j ∈ t, (L j).PosSemidef)
    (hpd : (∃ k ∈ s, (Y k).PosDef) ∨ (∃ u ∈ p, (Q u).PosDef) ∨ (∃ j ∈ t, (L j).PosDef))
    {x : ι → ℂ} (hx1 : normSqVec x = 1)
    (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, 0 < hermitianQuadForm (Y k) x)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, 0 < hermitianQuadForm (Q u) x)
    (hxL : ∀ j ∈ t, 0 < hermitianQuadForm (L j) x) :
    (∃ ν : ℝ, ∀ h,
      fderiv ℝ (stinSatObjective s X Y μ ε_hat p P Q t L) x h = ν * fderiv ℝ normSqVec x h) ↔
      (stinSatMatB s X Y μ p Q t L x)⁻¹ *ᵥ
          (stinSatMatA s X Y μ ε_hat p P t.card x *ᵥ x) =
        stinSatEig s X Y μ ε_hat p P Q t L x • x := by
  rw [sphereKKT_stinSatObjective_iff_genEig hs X Y hμ ε_hat p P Q t L hX
    (fun k hk ↦ (hY k hk).isHermitian) hP (fun u hu ↦ (hQ u hu).isHermitian)
    (fun j hj ↦ (hL j hj).isHermitian) hx1 hxX (fun k hk ↦ (hxY k hk).ne') hxP
    (fun u hu ↦ (hxQ u hu).ne') hxL]
  exact nonsing_inv_mulVec_eq_iff
    (posDef_stinSatMatB s X Y μ p Q t L hY hQ hL hpd hxY hxQ hxL).isUnit _ _ _

private lemma hermitianQuadForm_inv_sum {ι κ : Type*} [Fintype ι] (uSet : Finset κ)
    (M : κ → Matrix ι ι ℂ) {x : ι → ℂ} (hxM : ∀ u ∈ uSet, hermitianQuadForm (M u) x ≠ 0) :
    hermitianQuadForm (∑ u ∈ uSet, (hermitianQuadForm (M u) x)⁻¹ • M u) x =
      (uSet.card : ℝ) := by
  rw [hermitianQuadForm_sum]
  have hterm : ∀ u ∈ uSet,
      hermitianQuadForm ((hermitianQuadForm (M u) x)⁻¹ • M u) x = 1 := fun u hu ↦ by
    rw [hermitianQuadForm_real_smul, inv_mul_cancel₀ (hxM u hu)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- On the unit sphere `normSqVec x = 1`, the Rayleigh quotient `(xᴴ A(x) x) / (xᴴ B(x) x)` equals
`stinSatEig s X Y μ ε_hat p P Q t L x`. -/
theorem stinSatRayleigh_eq_eig {ι ιc ιp ιt : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ιc} (hs : s.Nonempty) (X Y : ιc → Matrix ι ι ℂ) (μ ε_hat : ℝ)
    (p : Finset ιp) (P Q : ιp → Matrix ι ι ℂ) (t : Finset ιt) (L : ιt → Matrix ι ι ℂ)
    {x : ι → ℂ} (hx1 : normSqVec x = 1)
    (hxX : ∀ k ∈ s, hermitianQuadForm (X k) x ≠ 0)
    (hxY : ∀ k ∈ s, hermitianQuadForm (Y k) x ≠ 0)
    (hxP : ∀ u ∈ p, hermitianQuadForm (P u) x ≠ 0)
    (hxQ : ∀ u ∈ p, hermitianQuadForm (Q u) x ≠ 0)
    (hxL : ∀ j ∈ t, hermitianQuadForm (L j) x ≠ 0) :
    hermitianQuadForm (stinSatMatA s X Y μ ε_hat p P t.card x) x /
      hermitianQuadForm (stinSatMatB s X Y μ p Q t L x) x =
      stinSatEig s X Y μ ε_hat p P Q t L x := by
  have h_lse_sum : ∀ (Z : ιc → Matrix ι ι ℂ), (∀ k ∈ s, hermitianQuadForm (Z k) x ≠ 0) →
      hermitianQuadForm
        (∑ k ∈ s, (stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Z k) x)⁻¹) • Z k) x =
        1 := fun Z hxZ ↦ by
    rw [hermitianQuadForm_sum]
    have hterm : ∀ k ∈ s, hermitianQuadForm
        ((stinSatCommonWeight s X Y μ x k * (hermitianQuadForm (Z k) x)⁻¹) • Z k) x =
        stinSatCommonWeight s X Y μ x k := fun k hk ↦ by
      rw [hermitianQuadForm_real_smul]
      field_simp [hxZ k hk]
    rw [Finset.sum_congr rfl hterm]
    exact sum_lseWeight_eq_one hs μ _
  have hA : hermitianQuadForm (stinSatMatA s X Y μ ε_hat p P t.card x) x =
      stinSatEigNum s X Y μ ε_hat p P x * (1 + (p.card : ℝ) + (t.card : ℝ)) := by
    rw [stinSatMatA_def, hermitianQuadForm_real_smul, hermitianQuadForm_add, hermitianQuadForm_add,
      hermitianQuadForm_real_smul, hermitianQuadForm_one, hx1, mul_one, h_lse_sum X hxX,
      hermitianQuadForm_inv_sum p P hxP]
  have hB : hermitianQuadForm (stinSatMatB s X Y μ p Q t L x) x =
      stinSatEigDen p Q t L x * (1 + (p.card : ℝ) + (t.card : ℝ)) := by
    rw [stinSatMatB_def, hermitianQuadForm_real_smul, hermitianQuadForm_add, hermitianQuadForm_add,
      h_lse_sum Y hxY, hermitianQuadForm_inv_sum p Q hxQ, hermitianQuadForm_inv_sum t L hxL]
  have hpos_cnt : (1 + (p.card : ℝ) + (t.card : ℝ)) ≠ 0 := by positivity
  rw [hA, hB, mul_div_mul_right _ _ hpos_cnt, stinSatEig_def]

/-! ### 5. Explicit Counterexamples for Source Optimality Statement Discrepancies -/

/-- Explicit witness on `ℂ²` (`Fin 2 → ℂ`) with one terrestrial common stream (`Fin 1`) and one
satellite common stream (`Fin 1`) at unit vector `x = ![3/5, 4/5]` (`μ = 1`) showing that
normalizing LogSumExp softmax denominators separately over terrestrial and satellite subsets yields
weights summing to `2` instead of `1` and strictly disagrees with the Fréchet derivative of the
unified LogSumExp objective. -/
theorem counterexample_lemma1_split_lse_weights :
    let sTu : Finset (Fin 1) := Finset.univ
    let sSu : Finset (Fin 1) := Finset.univ
    let sAll : Finset (Fin 1 ⊕ Fin 1) := Finset.univ
    let Xbs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![4, 1]
    let Xsat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Xall : Fin 1 ⊕ Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := Sum.elim (fun _ ↦ Xbs) (fun _ ↦ Xsat)
    let Yall : Fin 1 ⊕ Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Y
    let x : Fin 2 → ℂ := ![3 / 5, 4 / 5]
    normSqVec x = 1 ∧
      Xbs.PosDef ∧ Xsat.PosDef ∧ Y.PosDef ∧
      (∑ k ∈ sAll, stinSatCommonWeight sAll Xall Yall 1 x k = 1) ∧
      ((∑ j ∈ sTu, lseWeight sTu 1 (fun _ ↦ logRayleighQuotient Xbs Y x) j) +
        (∑ i ∈ sSu, lseWeight sSu 1 (fun _ ↦ logRayleighQuotient Xsat Y x) i) = 2) ∧
      fderiv ℝ (fun y ↦ lseMin sAll 1 (fun k ↦ logRayleighQuotient (Xall k) (Yall k) y)) x ≠
        (∑ j ∈ sTu, lseWeight sTu 1 (fun _ ↦ logRayleighQuotient Xbs Y x) j •
            fderiv ℝ (logRayleighQuotient Xbs Y) x) +
          (∑ i ∈ sSu, lseWeight sSu 1 (fun _ ↦ logRayleighQuotient Xsat Y x) i •
            fderiv ℝ (logRayleighQuotient Xsat Y) x) := by
  intro sTu sSu sAll Xbs Xsat Y Xall Yall x
  have hx1 : normSqVec x = 1 := by
    rw [normSqVec_def, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hXbs_pd : Xbs.PosDef := Matrix.PosDef.diagonal fun i : Fin 2 ↦ by
    fin_cases i
    · change (0 : ℂ) < (4 : ℝ)
      exact Complex.zero_lt_real.mpr (by norm_num)
    · change (0 : ℂ) < (1 : ℝ)
      exact Complex.zero_lt_real.mpr (by norm_num)
  have hXsat_pd : Xsat.PosDef := Matrix.PosDef.diagonal fun i : Fin 2 ↦ by
    fin_cases i
    · change (0 : ℂ) < (2 : ℝ)
      exact Complex.zero_lt_real.mpr (by norm_num)
    · change (0 : ℂ) < (1 : ℝ)
      exact Complex.zero_lt_real.mpr (by norm_num)
  have hY_pd : Y.PosDef := Matrix.PosDef.one
  have hsum_all : ∑ k ∈ sAll, stinSatCommonWeight sAll Xall Yall 1 x k = 1 :=
    sum_lseWeight_eq_one Finset.univ_nonempty 1 _
  have hsum_split :
      (∑ j ∈ sTu, lseWeight sTu 1 (fun _ ↦ logRayleighQuotient Xbs Y x) j) +
        (∑ i ∈ sSu, lseWeight sSu 1 (fun _ ↦ logRayleighQuotient Xsat Y x) i) = 2 := by
    rw [sum_lseWeight_eq_one Finset.univ_nonempty, sum_lseWeight_eq_one Finset.univ_nonempty]
    norm_num
  refine ⟨hx1, hXbs_pd, hXsat_pd, hY_pd, hsum_all, hsum_split, fun heq ↦ ?_⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, normSqVec_zero] at hx1
    norm_num at hx1
  have hXall_h : ∀ k ∈ sAll, (Xall k).IsHermitian := fun k _ ↦ by
    rcases k with _ | _
    · exact hXbs_pd.isHermitian
    · exact hXsat_pd.isHermitian
  have hXall_ne : ∀ k ∈ sAll, hermitianQuadForm (Xall k) x ≠ 0 := fun k _ ↦ by
    rcases k with _ | _
    · exact (hermitianQuadForm_pos_of_posDef hXbs_pd hx_ne).ne'
    · exact (hermitianQuadForm_pos_of_posDef hXsat_pd hx_ne).ne'
  have hY_ne : hermitianQuadForm Y x ≠ 0 := (hermitianQuadForm_pos_of_posDef hY_pd hx_ne).ne'
  have hf_all := fderiv_lseMin_comp (s := sAll) Finset.univ_nonempty one_ne_zero fun k hk ↦
    hasFDerivAt_logRayleighQuotient (hXall_h k hk) hY_pd.isHermitian (hXall_ne k hk) hY_ne
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have heval := DFunLike.congr_fun heq e₀
  rw [hf_all] at heval
  have hwTu : lseWeight sTu 1 (fun _ ↦ logRayleighQuotient Xbs Y x) 0 = 1 := by
    simp [sTu]
  have hwSu : lseWeight sSu 1 (fun _ ↦ logRayleighQuotient Xsat Y x) 0 = 1 := by
    simp [sSu]
  have hq_bs : hermitianQuadForm Xbs x = 52 / 25 := by
    rw [hermitianQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Xbs, x]
    norm_num
  have hq_sat : hermitianQuadForm Xsat x = 34 / 25 := by
    rw [hermitianQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Xsat, x]
    norm_num
  have hq_Y : hermitianQuadForm Y x = 1 := by
    rw [show Y = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, hermitianQuadForm_one, hx1]
  have hd_bs : fderiv ℝ (logRayleighQuotient Xbs Y) x =
      wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((hermitianQuadForm Xbs x)⁻¹ • (Xbs *ᵥ x) - (hermitianQuadForm Y x)⁻¹ • (Y *ᵥ x))) :=
    (hasFDerivAt_logRayleighQuotient hXbs_pd.isHermitian hY_pd.isHermitian
      (by rw [hq_bs]; norm_num) hY_ne).fderiv
  have hd_sat : fderiv ℝ (logRayleighQuotient Xsat Y) x =
      wirtingerFDeriv ((Real.log 2)⁻¹ •
        ((hermitianQuadForm Xsat x)⁻¹ • (Xsat *ᵥ x) - (hermitianQuadForm Y x)⁻¹ • (Y *ᵥ x))) :=
    (hasFDerivAt_logRayleighQuotient hXsat_pd.isHermitian hY_pd.isHermitian
      (by rw [hq_sat]; norm_num) hY_ne).fderiv
  have hv_bs : fderiv ℝ (logRayleighQuotient Xbs Y) x e₀ = (72 / 65) / Real.log 2 := by
    rw [fderiv_logRayleighQuotient_apply hXbs_pd.isHermitian hY_pd.isHermitian
      (by rw [hq_bs]; norm_num) hY_ne e₀, hq_bs, hq_Y, Fin.sum_univ_two]
    simp [e₀, Xbs, Y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hv_sat : fderiv ℝ (logRayleighQuotient Xsat Y) x e₀ = (48 / 85) / Real.log 2 := by
    rw [fderiv_logRayleighQuotient_apply hXsat_pd.isHermitian hY_pd.isHermitian
      (by rw [hq_sat]; norm_num) hY_ne e₀, hq_sat, hq_Y, Fin.sum_univ_two]
    simp [e₀, Xsat, Y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hsum_lhs : (∑ k ∈ sAll,
      lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x) k •
        wirtingerFDeriv ((Real.log 2)⁻¹ •
          ((hermitianQuadForm (Xall k) x)⁻¹ • (Xall k *ᵥ x) -
            (hermitianQuadForm (Yall k) x)⁻¹ • (Yall k *ᵥ x)))) e₀ =
      lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x) (Sum.inl 0) *
        ((72 / 65) / Real.log 2) +
      lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x) (Sum.inr 0) *
        ((48 / 85) / Real.log 2) := by
    rw [FunLike.coe_sum, Finset.sum_apply, show sAll = Finset.univ from rfl, Fintype.sum_sum_type,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Xall, Yall, Sum.elim_inl,
      Sum.elim_inr]
    rw [← hd_bs, ← hd_sat, hv_bs, hv_sat]
  have hsum_rhs : ((∑ j ∈ sTu, lseWeight sTu 1 (fun _ ↦ logRayleighQuotient Xbs Y x) j •
        fderiv ℝ (logRayleighQuotient Xbs Y) x) +
      (∑ i ∈ sSu, lseWeight sSu 1 (fun _ ↦ logRayleighQuotient Xsat Y x) i •
        fderiv ℝ (logRayleighQuotient Xsat Y) x)) e₀ =
      (72 / 65) / Real.log 2 + (48 / 85) / Real.log 2 := by
    simp only [sTu, sSu, Fin.sum_univ_one, hwTu, hwSu, one_smul, FunLike.coe_add, Pi.add_apply,
      hv_bs, hv_sat]
  rw [hsum_lhs, hsum_rhs] at heval
  have hw_pos1 : 0 < lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x)
      (Sum.inl 0) := lseWeight_pos Finset.univ_nonempty 1 _ _
  have hw_pos2 : 0 < lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x)
      (Sum.inr 0) := lseWeight_pos Finset.univ_nonempty 1 _ _
  have hw_sum1 : lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x) (Sum.inl 0) +
      lseWeight sAll 1 (fun j ↦ logRayleighQuotient (Xall j) (Yall j) x) (Sum.inr 0) = 1 := by
    rw [← Fin.sum_univ_one (fun i ↦ lseWeight sAll 1 (fun j ↦
        logRayleighQuotient (Xall j) (Yall j) x) (Sum.inl i)),
      ← Fin.sum_univ_one (fun i ↦ lseWeight sAll 1 (fun j ↦
        logRayleighQuotient (Xall j) (Yall j) x) (Sum.inr i)),
      ← Fintype.sum_sum_type]
    simp [sAll, stinSatCommonWeight_def] at hsum_all ⊢
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 < (72 / 65) / Real.log 2 := div_pos (by norm_num) hlog2
  have hc2 : 0 < (48 / 85) / Real.log 2 := div_pos (by norm_num) hlog2
  nlinarith

/-- Explicit positive-definite witness on `ℂ¹` (`Fin 1 → ℂ`) at unit vector `v = ![1]` showing that
`sumLogRayleighEig` equals `2 ^ sumLogRayleigh` (`4` when `S = 4 • 1, U = 1`, and `1` when
`S = U = 1`), whereas the product of base-2 logarithmic Rayleigh quotients
`∏ j ∈ s, logRayleighQuotient (S j) (U j) v` evaluates to `2 ≠ 4` in the first case and `0 ≠ 1` in
the second. -/
theorem counterexample_lemma1_eigenvalue_prod_vs_rpow :
    let s : Finset (Fin 1) := Finset.univ
    let S : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let U : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let v : Fin 1 → ℂ := ![1]
    normSqVec v = 1 ∧
      sumLogRayleighEig s S U v = 4 ∧
      (2 : ℝ) ^ sumLogRayleigh s S U v = 4 ∧
      (∏ j ∈ s, logRayleighQuotient (S j) (U j) v) = 2 ∧
      (∏ j ∈ s, logRayleighQuotient (S j) (U j) v) ≠ sumLogRayleighEig s S U v ∧
      sumLogRayleighEig s U U v = 1 ∧
      (2 : ℝ) ^ sumLogRayleigh s U U v = 1 ∧
      (∏ j ∈ s, logRayleighQuotient (U j) (U j) v) = 0 ∧
      (∏ j ∈ s, logRayleighQuotient (U j) (U j) v) ≠ sumLogRayleighEig s U U v := by
  intro s S U v
  have hv1 : normSqVec v = 1 := by
    rw [normSqVec_def, Fin.sum_univ_one]
    simp [v]
  have hqU : hermitianQuadForm (U 0) v = 1 := by
    simp [U, hermitianQuadForm_one, hv1]
  have hqS : hermitianQuadForm (S 0) v = 4 := by
    simp [S, hermitianQuadForm_real_smul, hermitianQuadForm_one, hv1]
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have heig4 : sumLogRayleighEig s S U v = 4 := by
    simp [sumLogRayleighEig_def, sumLogRayleighEigNum_def, sumLogRayleighEigDen_def, s, hqS, hqU]
  have hrpow4 : (2 : ℝ) ^ sumLogRayleigh s S U v = 4 := by
    rw [← sumLogRayleighEig_eq_rpow s S U (fun j _ ↦ by fin_cases j; linarith)
      (fun j _ ↦ by fin_cases j; linarith), heig4]
  have hprod4 : ∏ j ∈ s, logRayleighQuotient (S j) (U j) v = 2 := by
    simp [s, logRayleighQuotient_def, hqS, hqU, hlog4]
  have heig1 : sumLogRayleighEig s U U v = 1 := by
    simp [sumLogRayleighEig_def, sumLogRayleighEigNum_def, sumLogRayleighEigDen_def, s, hqU]
  have hrpow1 : (2 : ℝ) ^ sumLogRayleigh s U U v = 1 := by
    rw [← sumLogRayleighEig_eq_rpow s U U (fun j _ ↦ by fin_cases j; linarith)
      (fun j _ ↦ by fin_cases j; linarith), heig1]
  have hprod1 : ∏ j ∈ s, logRayleighQuotient (U j) (U j) v = 0 := by
    simp [s, logRayleighQuotient_def, hqU]
  refine ⟨hv1, heig4, hrpow4, hprod4, ?_, heig1, hrpow1, hprod1, ?_⟩ <;> linarith

end Papers.arxiv_2309_06325
