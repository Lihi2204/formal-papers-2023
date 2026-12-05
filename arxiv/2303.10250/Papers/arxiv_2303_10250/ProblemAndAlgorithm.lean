module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yingnan Cui and Anuradha M. Annaswamy,
"Discrete-Time High Order Tuner With A Time-Varying Learning Rate", arXiv:2303.10250,
https://arxiv.org/abs/2303.10250. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Problem Statement, Persistent Excitation, High-Order Tuner Algorithm, and Gain Matrix Inversion

This module formalizes Sections 2 and 3 (plus the gain-matrix inversion identity from the start of
Section 4) of `arXiv:2303.10250` ("Discrete-Time High Order Tuner With A Time-Varying Learning
Rate" by Yingnan Cui and Anuradha M. Annaswamy):

1. **Nonlinear ARMA plant & linear regression** (`armaOutputHistory`, `armaInputHistory`,
   `armaNonlinearStep`, `IsArmaPlantTrajectory`, `IsAnalyticNonlinearArma`, `IsBIBOStable`,
   `armaRegressor`, `armaSignedParam`, `armaLiteralParam`, `armaPlant_eq_inner_armaSignedParam`):
   reformulates the nonlinear ARMA plant as an inner product in `EuclideanSpace ℝ (Fin (n + m + p))`
   and isolates the sign discrepancy against the literal positive parameter vector.
2. **Estimator, prediction error, squared loss, gradient & normalized GD** (`estimatorOutput`,
   `predictionError`, `predictionError_eq_inner_sub`, `outerSelf`, `squaredLoss`,
   `squaredLoss_eq_half_quadForm`, `hasGradientAt_squaredLoss`, `gradient_squaredLoss_eq`,
   `normalizedGDStep`, `norm_sq_normalizedGDStep_sub_le`): exact quadratic-form and gradient
   identities plus Lyapunov non-increase for normalized gradient descent with `0 ≤ α ≤ 2`.
3. **Persistent excitation and `ℓ_p` / `ℓ_∞` spaces** (`peGramSum`, `IsPersistentlyExciting`,
   `peGramSumInt`, `IsPersistentlyExcitingInt`, `IsPersistentlyExcitingInt.toNat`,
   `IsPersistentlyExciting.norm_sq_le`, `IsPersistentlyExciting.bddAbove_norm_sq`,
   `IsPersistentlyExciting.card_mul_le`, `IsPersistentlyExciting.supNormSq_pos`,
   `memℓp_infty_iff_sup`, `memℓp_of_real_iff`): connects the PE Gramian bounds in the Loewner
   matrix order to uniform regressor norm bounds, positive supremum norm, and Mathlib's `Memℓp`.
4. **High-order tuner algorithm and matrix inversion lemma** (`heavyBallStep`, `tunerNormalizer`,
   `gainMatrixStep`, `gainMatrixHist`, `tunerStep`, `tunerTrajectory`, `gainMatrixStep_posDef`,
   `gainMatrixHist_posDef`, `inv_gainMatrixStep_eq`, `gainMatrixStep_le_smul`, `inv_le_smul_inv`,
   `inv_gainMatrixHist_add_eq`): establishes positive definiteness preservation, the rank-one
   inverse update via Sherman–Morrison–Woodbury, Loewner step monotonicity, and exact `m`-step
   unrolling of `F_k⁻¹`.

## Main declarations

* `Papers.arxiv_2303_10250.armaNonlinearStep`,
  `Papers.arxiv_2303_10250.IsArmaPlantTrajectory`,
  `Papers.arxiv_2303_10250.IsAnalyticNonlinearArma`, `Papers.arxiv_2303_10250.IsBIBOStable`,
  `Papers.arxiv_2303_10250.armaRegressor`, `Papers.arxiv_2303_10250.armaSignedParam`,
  `Papers.arxiv_2303_10250.armaLiteralParam`,
  `Papers.arxiv_2303_10250.armaPlant_eq_inner_armaSignedParam`,
  `Papers.arxiv_2303_10250.exists_armaLiteralParam_ne_armaPlant`.
* `Papers.arxiv_2303_10250.estimatorOutput`, `Papers.arxiv_2303_10250.predictionError`,
  `Papers.arxiv_2303_10250.outerSelf`, `Papers.arxiv_2303_10250.squaredLoss`,
  `Papers.arxiv_2303_10250.hasGradientAt_squaredLoss`,
  `Papers.arxiv_2303_10250.gradient_squaredLoss_eq`,
  `Papers.arxiv_2303_10250.normalizedGDStep`,
  `Papers.arxiv_2303_10250.norm_sq_normalizedGDStep_sub_le`.
* `Papers.arxiv_2303_10250.peGramSum`, `Papers.arxiv_2303_10250.IsPersistentlyExciting`,
  `Papers.arxiv_2303_10250.peGramSumInt`, `Papers.arxiv_2303_10250.IsPersistentlyExcitingInt`,
  `Papers.arxiv_2303_10250.IsPersistentlyExcitingInt.toNat`,
  `Papers.arxiv_2303_10250.IsPersistentlyExciting.norm_sq_le`,
  `Papers.arxiv_2303_10250.IsPersistentlyExciting.bddAbove_norm_sq`,
  `Papers.arxiv_2303_10250.IsPersistentlyExciting.card_mul_le`,
  `Papers.arxiv_2303_10250.IsPersistentlyExciting.supNormSq_pos`,
  `Papers.arxiv_2303_10250.memℓp_infty_iff_sup`,
  `Papers.arxiv_2303_10250.memℓp_of_real_iff`.
* `Papers.arxiv_2303_10250.heavyBallStep`, `Papers.arxiv_2303_10250.tunerNormalizer`,
  `Papers.arxiv_2303_10250.gainMatrixStep`, `Papers.arxiv_2303_10250.gainMatrixHist`,
  `Papers.arxiv_2303_10250.tunerStep`, `Papers.arxiv_2303_10250.tunerTrajectory`,
  `Papers.arxiv_2303_10250.gainMatrixStep_posDef`,
  `Papers.arxiv_2303_10250.gainMatrixHist_posDef`,
  `Papers.arxiv_2303_10250.inv_gainMatrixStep_eq`,
  `Papers.arxiv_2303_10250.gainMatrixStep_le_smul`,
  `Papers.arxiv_2303_10250.inv_le_smul_inv`,
  `Papers.arxiv_2303_10250.inv_gainMatrixHist_add_eq`.

## Source correspondence

`main.tex` (compiled lines 91–286):
* `\eqref{eq:10}`, `\eqref{eq:11}`: `armaOutputHistory`, `armaInputHistory`, `armaNonlinearStep`,
  `IsArmaPlantTrajectory`, `IsAnalyticNonlinearArma`, `IsBIBOStable`, `armaRegressor`,
  `armaSignedParam`, `armaLiteralParam`, `armaPlant_eq_inner_armaSignedParam`.
* `\eqref{eq:estimate}`, `\eqref{eq:12}`, `\eqref{eq:7}`, `\eqref{eq:gd}`: `estimatorOutput`,
  `predictionError`, `predictionError_eq_inner_sub`, `outerSelf`, `squaredLoss`,
  `squaredLoss_eq_half_quadForm`, `hasGradientAt_squaredLoss`, `gradient_squaredLoss_eq`,
  `normalizedGDStep`, `norm_sq_normalizedGDStep_sub_le`.
* `\label{def:pe}`, `\eqref{eq:pe}`: `peGramSum`, `IsPersistentlyExciting`, `peGramSumInt`,
  `IsPersistentlyExcitingInt`, `IsPersistentlyExcitingInt.toNat`.
* `\eqref{eq:102}`, `\eqref{eq:103}` (Definition 2.2): `memℓp_of_real_iff`, `memℓp_infty_iff_sup`.
* `\eqref{eq:1}`–`\eqref{eq:4}`: `heavyBallStep`, `tunerNormalizer`, `gainMatrixStep`,
  `gainMatrixHist`, `tunerStep`, `tunerTrajectory`.
* `\eqref{eq:5}`: `gainMatrixStep_posDef`, `gainMatrixHist_posDef`, `inv_gainMatrixStep_eq`,
  `gainMatrixStep_le_smul`, `inv_le_smul_inv`, `inv_gainMatrixHist_add_eq`.

## Formalization Notes

* Section 2 (`\eqref{eq:10}`–`\eqref{eq:11}`, lines 94–103): `\eqref{eq:10}` includes a minus sign
  in `-\sum_{i=1}^n a_i^* y_{k-i}`, whereas line 103 defines `\theta^*` with `+a_1^*, \dots, +a_n^*`
  (and prints `c_\ell^*` for the last component `c_p^*`). Consequently `\eqref{eq:11}` holds with
  `armaSignedParam` (`-a` in the first block) and fails in general with `armaLiteralParam`
  (`exists_armaLiteralParam_ne_armaPlant`).
* Section 2 (`\label{def:pe}`, `\eqref{eq:pe}`, lines 129–136): Definition 2.1 quantifies over
  `k ≥ 0` for the sum from `k - ΔT` to `k - 1`, which accesses negative indices when `k < ΔT`.
  This matches `IsPersistentlyExcitingInt` on `ℤ`, while on `ℕ` (`IsPersistentlyExciting`) the
  `ΔT`-term window applies for `k ≥ ΔT` (and `peGramSum φ 0 ΔT = 0`).
* Section 2 (`\eqref{eq:102}`, lines 137–148): the display writes `\|\xi\|_\infty` as a
  typographical misprint for the `\ell_p` norm
  `( \lim_{k\to\infty} \sum_{i=0}^k \|\xi_i\|^p )^{1/p}` when `p ∈ [1, ∞)`.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2303_10250

/-! ### 1. Nonlinear ARMA Plant and Linear Regression -/

section ArmaPlant

/-- Delayed plant output history vector `z_{k-1} = [y_{k-1}, ..., y_{k-n}]ᵀ`. -/
def armaOutputHistory (y : ℤ → ℝ) (n : ℕ) (k : ℤ) : Fin n → ℝ :=
  fun i : Fin n ↦ y (k - ((i : ℕ) + 1 : ℤ))

/-- Definitional expansion of `armaOutputHistory`. -/
theorem armaOutputHistory_def (y : ℤ → ℝ) (n : ℕ) (k : ℤ) :
    armaOutputHistory y n k = fun i : Fin n ↦ y (k - ((i : ℕ) + 1 : ℤ)) := rfl

/-- Coordinate evaluation of `armaOutputHistory`. -/
@[simp, grind =]
theorem armaOutputHistory_apply (y : ℤ → ℝ) (n : ℕ) (k : ℤ) (i : Fin n) :
    armaOutputHistory y n k i = y (k - ((i : ℕ) + 1 : ℤ)) := rfl

/-- Delayed plant input history vector `v_{k-d-1} = [u_{k-1-d}, ..., u_{k-m-d}]ᵀ`. -/
def armaInputHistory (u : ℤ → ℝ) (m d : ℕ) (k : ℤ) : Fin m → ℝ :=
  fun j : Fin m ↦ u (k - ((j : ℕ) + 1 : ℤ) - d)

/-- Definitional expansion of `armaInputHistory`. -/
theorem armaInputHistory_def (u : ℤ → ℝ) (m d : ℕ) (k : ℤ) :
    armaInputHistory u m d k = fun j : Fin m ↦ u (k - ((j : ℕ) + 1 : ℤ) - d) := rfl

/-- Coordinate evaluation of `armaInputHistory`. -/
@[simp, grind =]
theorem armaInputHistory_apply (u : ℤ → ℝ) (m d : ℕ) (k : ℤ) (j : Fin m) :
    armaInputHistory u m d k j = u (k - ((j : ℕ) + 1 : ℤ) - d) := rfl

/-- Right-hand side of the discrete-time nonlinear ARMA plant model:
`-\sum_{i=1}^n a_i y_{k-i} + \sum_{j=1}^m b_j u_{k-j-d} + \sum_{\ell=1}^p c_\ell f_\ell(...)`. -/
def armaNonlinearStep {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (y u : ℤ → ℝ) (k : ℤ) : ℝ :=
  -∑ i : Fin n, a i * armaOutputHistory y n k i +
    ∑ j : Fin m, b j * armaInputHistory u m d k j +
    ∑ ℓ : Fin p, c ℓ * f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k)

/-- Definitional expansion of `armaNonlinearStep`. -/
theorem armaNonlinearStep_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (y u : ℤ → ℝ) (k : ℤ) :
    armaNonlinearStep a b c f d y u k =
      -∑ i : Fin n, a i * armaOutputHistory y n k i +
        ∑ j : Fin m, b j * armaInputHistory u m d k j +
        ∑ ℓ : Fin p, c ℓ * f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k) := rfl

/-- Predicate asserting that `(u, y)` is a trajectory of the nonlinear ARMA plant for every integer
time `k : ℤ`. -/
def IsArmaPlantTrajectory {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (u y : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, y k = armaNonlinearStep a b c f d y u k

/-- Definitional equality for `IsArmaPlantTrajectory`. -/
theorem isArmaPlantTrajectory_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (u y : ℤ → ℝ) :
    IsArmaPlantTrajectory a b c f d u y =
      ∀ k : ℤ, y k = armaNonlinearStep a b c f d y u k := rfl

/-- Characterization of `IsArmaPlantTrajectory`. -/
@[simp, grind =]
theorem isArmaPlantTrajectory_iff {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (u y : ℤ → ℝ) :
    IsArmaPlantTrajectory a b c f d u y ↔
      ∀ k : ℤ, y k = armaNonlinearStep a b c f d y u k := Iff.rfl

/-- Analyticity of all nonlinear basis maps `f ℓ` on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def IsAnalyticNonlinearArma {n m p : ℕ}
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) : Prop :=
  ∀ ℓ : Fin p, AnalyticOnNhd ℝ (Function.uncurry (f ℓ)) Set.univ

/-- Definitional equality for `IsAnalyticNonlinearArma`. -/
theorem isAnalyticNonlinearArma_def {n m p : ℕ}
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    IsAnalyticNonlinearArma f =
      ∀ ℓ : Fin p, AnalyticOnNhd ℝ (Function.uncurry (f ℓ)) Set.univ := rfl

/-- Characterization of `IsAnalyticNonlinearArma`. -/
@[simp, grind =]
theorem isAnalyticNonlinearArma_iff {n m p : ℕ}
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    IsAnalyticNonlinearArma f ↔
      ∀ ℓ : Fin p, AnalyticOnNhd ℝ (Function.uncurry (f ℓ)) Set.univ := Iff.rfl

/-- Bounded-input bounded-output (BIBO) stability of the nonlinear ARMA plant: every uniform input
bound `M ≥ 0` yields a uniform output bound `B ≥ 0` across all trajectories `(u, y)`. -/
def IsBIBOStable {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) : Prop :=
  ∀ M ≥ 0, ∃ B ≥ 0, ∀ u y : ℤ → ℝ,
    IsArmaPlantTrajectory a b c f d u y → (∀ k : ℤ, |u k| ≤ M) → ∀ k : ℤ, |y k| ≤ B

/-- Definitional equality for `IsBIBOStable`. -/
theorem isBIBOStable_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) :
    IsBIBOStable a b c f d =
      ∀ M ≥ 0, ∃ B ≥ 0, ∀ u y : ℤ → ℝ,
        IsArmaPlantTrajectory a b c f d u y → (∀ k : ℤ, |u k| ≤ M) → ∀ k : ℤ, |y k| ≤ B := rfl

/-- Characterization of `IsBIBOStable`. -/
@[simp, grind =]
theorem isBIBOStable_iff {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ)
    (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) :
    IsBIBOStable a b c f d ↔
      ∀ M ≥ 0, ∃ B ≥ 0, ∀ u y : ℤ → ℝ,
        IsArmaPlantTrajectory a b c f d u y → (∀ k : ℤ, |u k| ≤ M) → ∀ k : ℤ, |y k| ≤ B := Iff.rfl

/-- Regressor vector `φ_k = [z_{k-1}ᵀ, v_{k-d-1}ᵀ, f_1(...), ..., f_p(...)]ᵀ` in
`EuclideanSpace ℝ (Fin (n + m + p))`. -/
noncomputable def armaRegressor {n m p : ℕ} (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (d : ℕ) (y u : ℤ → ℝ) (k : ℤ) : EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2
    (Fin.append
      (Fin.append (armaOutputHistory y n k) (armaInputHistory u m d k))
      (fun ℓ ↦ f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k)))

/-- Definitional expansion of `armaRegressor`. -/
theorem armaRegressor_def {n m p : ℕ} (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (d : ℕ) (y u : ℤ → ℝ) (k : ℤ) :
    armaRegressor f d y u k =
      WithLp.toLp 2
        (Fin.append
          (Fin.append (armaOutputHistory y n k) (armaInputHistory u m d k))
          (fun ℓ ↦ f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k))) := rfl

/-- True plant parameter vector `θ* = [-a_1^*, ..., -a_n^*, b_1^*, ..., b_m^*, c_1^*, ..., c_p^*]ᵀ`
with negated `a` block matching the negative autoregressive sum in the plant equation. -/
noncomputable def armaSignedParam {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2 (Fin.append (Fin.append (fun i ↦ -a i) b) c)

/-- Definitional expansion of `armaSignedParam`. -/
theorem armaSignedParam_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    armaSignedParam a b c = WithLp.toLp 2 (Fin.append (Fin.append (fun i ↦ -a i) b) c) := rfl

/-- Literal parameter vector `[a_1^*, ..., a_n^*, b_1^*, ..., b_m^*, c_1^*, ..., c_p^*]ᵀ` without
negating `a`, used to exhibit the sign discrepancy with the plant equation. -/
noncomputable def armaLiteralParam {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin (n + m + p)) :=
  WithLp.toLp 2 (Fin.append (Fin.append a b) c)

/-- Definitional expansion of `armaLiteralParam`. -/
theorem armaLiteralParam_def {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) :
    armaLiteralParam a b c = WithLp.toLp 2 (Fin.append (Fin.append a b) c) := rfl

private lemma inner_append_append {n m p : ℕ} (x₁ x₂ : Fin n → ℝ) (y₁ y₂ : Fin m → ℝ)
    (z₁ z₂ : Fin p → ℝ) :
    ⟪WithLp.toLp 2 (Fin.append (Fin.append x₁ y₁) z₁),
        WithLp.toLp 2 (Fin.append (Fin.append x₂ y₂) z₂)⟫_ℝ =
      (∑ i : Fin n, x₁ i * x₂ i) + (∑ j : Fin m, y₁ j * y₂ j) + (∑ ℓ : Fin p, z₁ ℓ * z₂ ℓ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _

/-- Linear regression identity for `armaNonlinearStep` using `armaSignedParam`. -/
theorem armaNonlinearStep_eq_inner_armaSignedParam {n m p : ℕ} (a : Fin n → ℝ) (b : Fin m → ℝ)
    (c : Fin p → ℝ) (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ) (y u : ℤ → ℝ)
    (k : ℤ) :
    armaNonlinearStep a b c f d y u k =
      ⟪armaRegressor f d y u k, armaSignedParam a b c⟫_ℝ := by
  rw [armaNonlinearStep_def, armaRegressor_def, armaSignedParam_def, inner_append_append]
  simp only [mul_neg, Finset.sum_neg_distrib]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _

/-- Linear regression form of a nonlinear ARMA plant trajectory: `y_k = ⟪φ_k, θ*⟫` using
`armaSignedParam`. -/
theorem armaPlant_eq_inner_armaSignedParam {n m p : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    {c : Fin p → ℝ} {f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {d : ℕ} {u y : ℤ → ℝ}
    (hy : IsArmaPlantTrajectory a b c f d u y) (k : ℤ) :
    y k = ⟪armaRegressor f d y u k, armaSignedParam a b c⟫_ℝ := by
  rw [hy k, armaNonlinearStep_eq_inner_armaSignedParam]

/-- Exact difference between the literal inner product `⟪φ_k, armaLiteralParam a b c⟫` and the
plant step `armaNonlinearStep`. -/
theorem inner_armaRegressor_armaLiteralParam_sub_armaNonlinearStep {n m p : ℕ} (a : Fin n → ℝ)
    (b : Fin m → ℝ) (c : Fin p → ℝ) (f : Fin p → (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (d : ℕ)
    (y u : ℤ → ℝ) (k : ℤ) :
    ⟪armaRegressor f d y u k, armaLiteralParam a b c⟫_ℝ - armaNonlinearStep a b c f d y u k =
      2 * ∑ i : Fin n, a i * armaOutputHistory y n k i := by
  rw [armaRegressor_def, armaLiteralParam_def, armaNonlinearStep_def, inner_append_append]
  have h1 : (∑ i : Fin n, armaOutputHistory y n k i * a i) =
      ∑ i : Fin n, a i * armaOutputHistory y n k i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h2 : (∑ j : Fin m, armaInputHistory u m d k j * b j) =
      ∑ j : Fin m, b j * armaInputHistory u m d k j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h3 : (∑ ℓ : Fin p, f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k) * c ℓ) =
      ∑ ℓ : Fin p, c ℓ * f ℓ (armaOutputHistory y n k) (armaInputHistory u m d k) :=
    Finset.sum_congr rfl fun ℓ _ ↦ mul_comm _ _
  rw [h1, h2, h3]
  ring

/-- Concrete witness of the sign discrepancy between the plant equation and the literal positive
parameter vector `armaLiteralParam`: on a `1`-tap linear plant `y_k = -(1/2) y_{k-1} + u_{k-1}`
with constant trajectory `u ≡ 1`, `y ≡ 2/3`, `y 0 = 2/3` equals `⟪φ_0, armaSignedParam a b c⟫`
but differs from `⟪φ_0, armaLiteralParam a b c⟫ = 4/3`. -/
theorem exists_armaLiteralParam_ne_armaPlant :
    ∃ (a : Fin 1 → ℝ) (b : Fin 1 → ℝ) (c : Fin 0 → ℝ)
      (f : Fin 0 → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (u y : ℤ → ℝ),
      IsAnalyticNonlinearArma f ∧
      IsArmaPlantTrajectory a b c f 0 u y ∧
      y 0 = ⟪armaRegressor f 0 y u 0, armaSignedParam a b c⟫_ℝ ∧
      y 0 ≠ ⟪armaRegressor f 0 y u 0, armaLiteralParam a b c⟫_ℝ := by
  refine ⟨![1 / 2], ![1], Fin.elim0, Fin.elim0, fun _ ↦ 1, fun _ ↦ 2 / 3,
    fun ℓ ↦ Fin.elim0 ℓ, ?_, ?_, ?_⟩
  · intro k
    simp [armaNonlinearStep_def]
    norm_num
  · rw [← armaNonlinearStep_eq_inner_armaSignedParam]
    simp [armaNonlinearStep_def]
    norm_num
  · rw [armaRegressor_def, armaLiteralParam_def, inner_append_append]
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
      armaOutputHistory_apply, armaInputHistory_apply, add_zero]
    norm_num

/-- Non-vacuity check: the zero-AR FIR plant (`a = 0`, `f = 0`) is both analytic and BIBO stable. -/
theorem isBIBOStable_and_isAnalytic_zero_ar {n m p : ℕ} (b : Fin m → ℝ) (c : Fin p → ℝ)
    (d : ℕ) :
    IsAnalyticNonlinearArma (n := n) (m := m) (p := p) (fun _ _ _ ↦ 0) ∧
      IsBIBOStable (0 : Fin n → ℝ) b c (fun _ _ _ ↦ 0) d := by
  refine ⟨fun _ ↦ analyticOnNhd_const, fun M hM ↦ ⟨M * ∑ j : Fin m, |b j|, ?_, ?_⟩⟩
  · exact mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · intro u y hy hu k
    rw [hy k, armaNonlinearStep_def]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, mul_zero, zero_add,
      add_zero]
    calc
      |∑ j : Fin m, b j * armaInputHistory u m d k j|
          ≤ ∑ j : Fin m, |b j * armaInputHistory u m d k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |b j| * |u (k - ((j : ℕ) + 1 : ℤ) - d)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, armaInputHistory_apply]
      _ ≤ ∑ j : Fin m, |b j| * M := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)
      _ = M * ∑ j : Fin m, |b j| := by rw [← Finset.sum_mul, mul_comm]

end ArmaPlant

/-! ### 2. Estimator, Prediction Error, Squared Loss, Gradient, and Normalized GD -/

section OuterSelfBasic

variable {ι : Type*}

/-- Rank-one self-outer product `v vᵀ` of a Euclidean vector `v : EuclideanSpace ℝ ι`. -/
def outerSelf (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional expansion of `outerSelf`. -/
theorem outerSelf_def (v : EuclideanSpace ℝ ι) :
    outerSelf v = Matrix.vecMulVec v.ofLp v.ofLp := rfl

/-- Entrywise formula for `outerSelf`. -/
@[simp, grind =]
theorem outerSelf_apply (v : EuclideanSpace ℝ ι) (i j : ι) :
    outerSelf v i j = v i * v j := rfl

/-- The outer product of `0` is `0`. -/
@[simp, grind =]
theorem outerSelf_zero : outerSelf (0 : EuclideanSpace ℝ ι) = 0 := by
  ext i j
  simp

/-- Negation invariance of `outerSelf`. -/
@[simp, grind =]
theorem outerSelf_neg (v : EuclideanSpace ℝ ι) : outerSelf (-v) = outerSelf v := by
  ext i j
  simp

/-- Quadratic scaling of `outerSelf` under scalar multiplication. -/
theorem outerSelf_smul (c : ℝ) (v : EuclideanSpace ℝ ι) :
    outerSelf (c • v) = (c ^ 2) • outerSelf v := by
  ext i j
  simp only [outerSelf_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- `outerSelf v` is symmetric. -/
theorem isSymm_outerSelf (v : EuclideanSpace ℝ ι) : (outerSelf v).IsSymm := by
  ext i j
  simp [mul_comm]

/-- `outerSelf v` is positive semidefinite. -/
theorem posSemidef_outerSelf [Finite ι] (v : EuclideanSpace ℝ ι) : (outerSelf v).PosSemidef := by
  simpa [outerSelf_def, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v.ofLp

/-- `outerSelf v` is nonnegative in the Loewner matrix order. -/
theorem outerSelf_nonneg [Finite ι] (v : EuclideanSpace ℝ ι) : 0 ≤ outerSelf v :=
  (posSemidef_outerSelf v).nonneg

end OuterSelfBasic

section EstimatorAndLoss

variable {ι : Type*} [Fintype ι]

/-- Linear estimator output `\hat{y}_k = φ_kᵀ θ_k`. -/
noncomputable def estimatorOutput (φ θ : EuclideanSpace ℝ ι) : ℝ := ⟪φ, θ⟫_ℝ

/-- Definitional expansion of `estimatorOutput`. -/
theorem estimatorOutput_def (φ θ : EuclideanSpace ℝ ι) :
    estimatorOutput φ θ = ⟪φ, θ⟫_ℝ := rfl

/-- Evaluation of `estimatorOutput` at `0` on the right. -/
@[simp, grind =]
theorem estimatorOutput_zero_right (φ : EuclideanSpace ℝ ι) :
    estimatorOutput φ 0 = 0 := inner_zero_right φ

/-- Evaluation of `estimatorOutput` at `0` on the left. -/
@[simp, grind =]
theorem estimatorOutput_zero_left (θ : EuclideanSpace ℝ ι) :
    estimatorOutput 0 θ = 0 := inner_zero_left θ

/-- Output prediction error `e_{y,k} = \hat{y}_k - y_k = φ_kᵀ θ_k - φ_kᵀ θ*`. -/
noncomputable def predictionError (φ θStar θ : EuclideanSpace ℝ ι) : ℝ :=
  estimatorOutput φ θ - estimatorOutput φ θStar

/-- Definitional expansion of `predictionError`. -/
theorem predictionError_def (φ θStar θ : EuclideanSpace ℝ ι) :
    predictionError φ θStar θ = estimatorOutput φ θ - estimatorOutput φ θStar := rfl

/-- Prediction error at the true parameter vanishes. -/
@[simp, grind =]
theorem predictionError_self (φ θStar : EuclideanSpace ℝ ι) :
    predictionError φ θStar θStar = 0 := sub_self _

/-- Reformulation of `predictionError` in terms of the parameter error `θ - θ*`. -/
theorem predictionError_eq_inner_sub (φ θStar θ : EuclideanSpace ℝ ι) :
    predictionError φ θStar θ = ⟪φ, θ - θStar⟫_ℝ := by
  rw [predictionError_def, estimatorOutput_def, estimatorOutput_def, inner_sub_right]

/-- Matrix-vector product of `outerSelf v` with `x.ofLp` is `⟪v, x⟫ • v.ofLp`. -/
theorem outerSelf_mulVec (v x : EuclideanSpace ℝ ι) :
    outerSelf v *ᵥ x.ofLp = ⟪v, x⟫_ℝ • v.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, outerSelf_apply, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form of `outerSelf v` at `x.ofLp` equals `⟪v, x⟫²`. -/
theorem dotProduct_outerSelf_mulVec (v x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ outerSelf v *ᵥ x.ofLp = ⟪v, x⟫_ℝ ^ 2 := by
  rw [outerSelf_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot : x.ofLp ⬝ᵥ v.ofLp = ⟪v, x⟫_ℝ := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [hdot, sq]

/-- Trace of `outerSelf v` equals `‖v‖²`. -/
theorem trace_outerSelf (v : EuclideanSpace ℝ ι) : (outerSelf v).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.diag, Real.norm_eq_abs, sq]

/-- Loewner upper bound `v vᵀ ≤ ‖v‖² I`. -/
theorem outerSelf_le_norm_sq_smul_one [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    outerSelf v ≤ (‖v‖ ^ 2) • (1 : Matrix ι ι ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · have h1 : ((‖v‖ ^ 2) • (1 : Matrix ι ι ℝ)).IsHermitian :=
      ((Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sq_nonneg ‖v‖)).isHermitian
    exact h1.sub (posSemidef_outerSelf v).isHermitian
  · let xv : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hxv : xv.ofLp = x := rfl
    have hself : x ⬝ᵥ x = ‖xv‖ ^ 2 := by
      have hi := real_inner_self_eq_norm_sq xv
      simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        dotProduct, hxv] using hi
    have hdot : x ⬝ᵥ outerSelf v *ᵥ x = ⟪v, xv⟫_ℝ ^ 2 := by
      simpa [hxv] using dotProduct_outerSelf_mulVec v xv
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, hself, hdot]
    have hcs : ⟪v, xv⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖xv‖ ^ 2 := by
      have h1 : |⟪v, xv⟫_ℝ| ≤ ‖v‖ * ‖xv‖ := abs_real_inner_le_norm v xv
      have h2 : |⟪v, xv⟫_ℝ| ^ 2 ≤ (‖v‖ * ‖xv‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs, mul_pow] using h2
    linarith

/-- Squared prediction loss `L_k(θ) = (1 / 2) ⟪φ, θ - θ*⟫²`. -/
noncomputable def squaredLoss (φ θStar θ : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2) * (⟪φ, θ - θStar⟫_ℝ) ^ 2

/-- Definitional expansion of `squaredLoss`. -/
theorem squaredLoss_def (φ θStar θ : EuclideanSpace ℝ ι) :
    squaredLoss φ θStar θ = (1 / 2) * (⟪φ, θ - θStar⟫_ℝ) ^ 2 := rfl

/-- Squared loss vanishes at `θ = θ*`. -/
@[simp, grind =]
theorem squaredLoss_self (φ θStar : EuclideanSpace ℝ ι) :
    squaredLoss φ θStar θStar = 0 := by
  simp [squaredLoss_def]

/-- Squared loss expressed as half the squared prediction error. -/
theorem squaredLoss_eq_half_predictionError_sq (φ θStar θ : EuclideanSpace ℝ ι) :
    squaredLoss φ θStar θ = (1 / 2) * (predictionError φ θStar θ) ^ 2 := by
  rw [squaredLoss_def, predictionError_eq_inner_sub]

/-- Quadratic-form formula for the squared loss:
`L_k(θ) = (1 / 2) * ((θ - θ*)ᵀ (φ φᵀ) (θ - θ*))`. -/
theorem squaredLoss_eq_half_quadForm (φ θStar θ : EuclideanSpace ℝ ι) :
    squaredLoss φ θStar θ =
      (1 / 2) * ((θ - θStar).ofLp ⬝ᵥ (outerSelf φ *ᵥ (θ - θStar).ofLp)) := by
  rw [squaredLoss_def, dotProduct_outerSelf_mulVec]

/-- Explicit `HasGradientAt` formula for `squaredLoss φ θStar` at any `θ`. -/
theorem hasGradientAt_squaredLoss (φ θStar θ : EuclideanSpace ℝ ι) :
    HasGradientAt (squaredLoss φ θStar) (⟪φ, θ - θStar⟫_ℝ • φ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ (innerSL ℝ φ) x - ⟪φ, θStar⟫_ℝ)
      (innerSL ℝ φ) θ :=
    (innerSL ℝ φ).hasFDerivAt.sub_const ⟪φ, θStar⟫_ℝ
  have hlin : HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ ⟪φ, x - θStar⟫_ℝ) (innerSL ℝ φ) θ :=
    h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [inner_sub_right])
  have hsq : HasFDerivAt (squaredLoss φ θStar)
      ((1 / 2 : ℝ) • ((2 : ℕ) • ⟪φ, θ - θStar⟫_ℝ ^ (2 - 1)) • innerSL ℝ φ) θ :=
    (hlin.pow 2).const_mul (1 / 2 : ℝ)
  convert hsq using 1
  ext y
  simp only [toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_apply,
    innerSL_apply_apply, Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Gradient of `squaredLoss φ θStar` at `θ`: `∇ L_k(θ) = ⟪φ, θ - θ*⟫ • φ`. -/
theorem gradient_squaredLoss_eq (φ θStar θ : EuclideanSpace ℝ ι) :
    gradient (squaredLoss φ θStar) θ = ⟪φ, θ - θStar⟫_ℝ • φ :=
  (hasGradientAt_squaredLoss φ θStar θ).gradient

/-- Coordinate form of `gradient (squaredLoss φ θStar) θ`: `(∇ L_k(θ)).ofLp = φ φᵀ (θ - θ*)`. -/
theorem gradient_squaredLoss_ofLp (φ θStar θ : EuclideanSpace ℝ ι) :
    (gradient (squaredLoss φ θStar) θ).ofLp = outerSelf φ *ᵥ (θ - θStar).ofLp := by
  rw [gradient_squaredLoss_eq, outerSelf_mulVec]
  rfl

/-- Normalized gradient descent update `θ_{k+1} = θ_k - (α / (1 + ‖φ_k‖²)) • ∇ L_k(θ_k)`. -/
noncomputable def normalizedGDStep (α : ℝ) (φ θStar θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  θ - (α / (1 + ‖φ‖ ^ 2)) • gradient (squaredLoss φ θStar) θ

/-- Definitional expansion of `normalizedGDStep`. -/
theorem normalizedGDStep_def (α : ℝ) (φ θStar θ : EuclideanSpace ℝ ι) :
    normalizedGDStep α φ θStar θ =
      θ - (α / (1 + ‖φ‖ ^ 2)) • gradient (squaredLoss φ θStar) θ := rfl

/-- Simplified form of `normalizedGDStep` substituting the explicit gradient. -/
theorem normalizedGDStep_eq (α : ℝ) (φ θStar θ : EuclideanSpace ℝ ι) :
    normalizedGDStep α φ θStar θ =
      θ - (α * ⟪φ, θ - θStar⟫_ℝ / (1 + ‖φ‖ ^ 2)) • φ := by
  rw [normalizedGDStep_def, gradient_squaredLoss_eq, smul_smul]
  ring_nf

/-- Exact single-step parameter-error norm-squared identity for normalized gradient descent. -/
theorem norm_sq_normalizedGDStep_sub_eq (α : ℝ) (φ θStar θ : EuclideanSpace ℝ ι) :
    ‖normalizedGDStep α φ θStar θ - θStar‖ ^ 2 =
      ‖θ - θStar‖ ^ 2 -
        α * ⟪φ, θ - θStar⟫_ℝ ^ 2 * (2 + (2 - α) * ‖φ‖ ^ 2) / (1 + ‖φ‖ ^ 2) ^ 2 := by
  rw [normalizedGDStep_eq, sub_right_comm, norm_sub_sq_real]
  have hinner : ⟪θ - θStar, (α * ⟪φ, θ - θStar⟫_ℝ / (1 + ‖φ‖ ^ 2)) • φ⟫_ℝ =
      (α * ⟪φ, θ - θStar⟫_ℝ / (1 + ‖φ‖ ^ 2)) * ⟪φ, θ - θStar⟫_ℝ := by
    rw [inner_smul_right, real_inner_comm]
  rw [hinner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hden : 1 + ‖φ‖ ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Lyapunov non-increase of parameter error for normalized gradient descent when `0 ≤ α ≤ 2`. -/
theorem norm_sq_normalizedGDStep_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    (φ θStar θ : EuclideanSpace ℝ ι) :
    ‖normalizedGDStep α φ θStar θ - θStar‖ ^ 2 ≤ ‖θ - θStar‖ ^ 2 := by
  rw [norm_sq_normalizedGDStep_sub_eq]
  have hdrop :
      0 ≤ α * ⟪φ, θ - θStar⟫_ℝ ^ 2 * (2 + (2 - α) * ‖φ‖ ^ 2) / (1 + ‖φ‖ ^ 2) ^ 2 := by
    have h2 : 0 ≤ 2 + (2 - α) * ‖φ‖ ^ 2 := by
      have hsub : 0 ≤ 2 - α := sub_nonneg.mpr hα2
      positivity
    positivity
  linarith

end EstimatorAndLoss

/-! ### 3. Persistent Excitation and `ℓ_p` / `ℓ_∞` Spaces -/

section PersistentExcitationBasic

variable {ι : Type*}

/-- Finite-window regressor Gramian sum `\sum_{i=k-\Delta T}^{k-1} φ_i φ_iᵀ` over `ℕ`. -/
def peGramSum (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) : Matrix ι ι ℝ :=
  ∑ i ∈ Finset.Ico (k - ΔT) k, outerSelf (φ i)

/-- Definitional expansion of `peGramSum`. -/
theorem peGramSum_def (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) :
    peGramSum φ k ΔT = ∑ i ∈ Finset.Ico (k - ΔT) k, outerSelf (φ i) := rfl

/-- At `k = 0`, `peGramSum` on `ℕ` vanishes. -/
@[simp, grind =]
theorem peGramSum_zero (φ : ℕ → EuclideanSpace ℝ ι) (ΔT : ℕ) :
    peGramSum φ 0 ΔT = 0 := by
  simp [peGramSum_def]

/-- `peGramSum` is symmetric. -/
theorem isSymm_peGramSum (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) :
    (peGramSum φ k ΔT).IsSymm := by
  rw [peGramSum_def]
  ext i j
  simp [Matrix.sum_apply, mul_comm]

/-- `peGramSum` is positive semidefinite. -/
theorem posSemidef_peGramSum [Finite ι] (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) :
    (peGramSum φ k ΔT).PosSemidef := by
  rw [peGramSum_def]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun i _ ↦ posSemidef_outerSelf (φ i)

/-- `peGramSum` is nonnegative in the Loewner order. -/
theorem peGramSum_nonneg [Finite ι] (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) :
    0 ≤ peGramSum φ k ΔT :=
  (posSemidef_peGramSum φ k ΔT).nonneg

/-- Any summand `outerSelf (φ i)` with `i ∈ [k - ΔT, k)` is Loewner-bounded by `peGramSum`. -/
theorem outerSelf_le_peGramSum [Finite ι] {φ : ℕ → EuclideanSpace ℝ ι} {i k ΔT : ℕ}
    (hi : i ∈ Finset.Ico (k - ΔT) k) :
    outerSelf (φ i) ≤ peGramSum φ k ΔT := by
  classical
  rw [peGramSum_def, ← Finset.add_sum_erase _ _ hi, Matrix.le_iff, add_sub_cancel_left]
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    Matrix.PosSemidef.zero fun j _ ↦ posSemidef_outerSelf (φ j)

/-- Persistent excitation (PE) condition for a `ℕ`-indexed regressor sequence `φ` over window
`ΔT > 0` with Loewner bounds `0 < ε₁, ε₂`. -/
def IsPersistentlyExciting [DecidableEq ι] (φ : ℕ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) : Prop :=
  0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
    ∀ k ≥ ΔT, ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSum φ k ΔT ∧
      peGramSum φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ)

/-- Definitional equality for `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def [DecidableEq ι] (φ : ℕ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) :
    IsPersistentlyExciting φ ΔT ε₁ ε₂ =
      (0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
        ∀ k ≥ ΔT, ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSum φ k ΔT ∧
          peGramSum φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ)) := rfl

/-- Characterization of `IsPersistentlyExciting`. -/
@[simp, grind =]
theorem isPersistentlyExciting_iff [DecidableEq ι] (φ : ℕ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) :
    IsPersistentlyExciting φ ΔT ε₁ ε₂ ↔
      0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
        ∀ k ≥ ΔT, ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSum φ k ΔT ∧
          peGramSum φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ) := Iff.rfl

/-- Finite-window regressor Gramian sum `\sum_{i=k-\Delta T}^{k-1} φ_i φ_iᵀ` over `ℤ`. -/
def peGramSumInt (φ : ℤ → EuclideanSpace ℝ ι) (k : ℤ) (ΔT : ℕ) : Matrix ι ι ℝ :=
  ∑ i ∈ Finset.Ico (k - (ΔT : ℤ)) k, outerSelf (φ i)

/-- Definitional expansion of `peGramSumInt`. -/
theorem peGramSumInt_def (φ : ℤ → EuclideanSpace ℝ ι) (k : ℤ) (ΔT : ℕ) :
    peGramSumInt φ k ΔT = ∑ i ∈ Finset.Ico (k - (ΔT : ℤ)) k, outerSelf (φ i) := rfl

/-- On `k : ℕ` with `ΔT ≤ k`, `peGramSumInt` coincides with `peGramSum` on the `ℕ`-restriction. -/
theorem peGramSumInt_coe_nat (φ : ℤ → EuclideanSpace ℝ ι) {k ΔT : ℕ} (hk : ΔT ≤ k) :
    peGramSumInt φ (k : ℤ) ΔT = peGramSum (fun n : ℕ ↦ φ (n : ℤ)) k ΔT := by
  rw [peGramSumInt_def, peGramSum_def]
  have hmap : Finset.Ico ((k : ℤ) - (ΔT : ℤ)) (k : ℤ) =
      (Finset.Ico (k - ΔT) k).map Nat.castEmbedding := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_map, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨hz1, hz2⟩
      have hz0 : 0 ≤ z := by omega
      lift z to ℕ using hz0
      refine ⟨z, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨n, ⟨hn1, hn2⟩, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hmap, Finset.sum_map]
  rfl

/-- Two-sided / `ℤ`-indexed persistent excitation condition for `k ≥ 0` matching the literal
equation `\epsilon_1 I ≤ \sum_{i=k-\Delta T}^{k-1} \phi_i \phi_i^\top ≤ \epsilon_2 I`. -/
def IsPersistentlyExcitingInt [DecidableEq ι] (φ : ℤ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) : Prop :=
  0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
    ∀ k : ℤ, 0 ≤ k → ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSumInt φ k ΔT ∧
      peGramSumInt φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ)

/-- Definitional equality for `IsPersistentlyExcitingInt`. -/
theorem isPersistentlyExcitingInt_def [DecidableEq ι] (φ : ℤ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) :
    IsPersistentlyExcitingInt φ ΔT ε₁ ε₂ =
      (0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
        ∀ k : ℤ, 0 ≤ k → ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSumInt φ k ΔT ∧
          peGramSumInt φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ)) := rfl

/-- Characterization of `IsPersistentlyExcitingInt`. -/
@[simp, grind =]
theorem isPersistentlyExcitingInt_iff [DecidableEq ι] (φ : ℤ → EuclideanSpace ℝ ι) (ΔT : ℕ)
    (ε₁ ε₂ : ℝ) :
    IsPersistentlyExcitingInt φ ΔT ε₁ ε₂ ↔
      0 < ΔT ∧ 0 < ε₁ ∧ 0 < ε₂ ∧
        ∀ k : ℤ, 0 ≤ k → ε₁ • (1 : Matrix ι ι ℝ) ≤ peGramSumInt φ k ΔT ∧
          peGramSumInt φ k ΔT ≤ ε₂ • (1 : Matrix ι ι ℝ) := Iff.rfl

/-- Restriction of a `ℤ`-indexed persistently exciting regressor to `ℕ` (`k ≥ ΔT`). -/
theorem IsPersistentlyExcitingInt.toNat [DecidableEq ι] {φ : ℤ → EuclideanSpace ℝ ι} {ΔT : ℕ}
    {ε₁ ε₂ : ℝ} (h : IsPersistentlyExcitingInt φ ΔT ε₁ ε₂) :
    IsPersistentlyExciting (fun k : ℕ ↦ φ (k : ℤ)) ΔT ε₁ ε₂ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun k hk ↦ ?_⟩
  simpa only [peGramSumInt_coe_nat φ hk] using h.2.2.2 (k : ℤ) (Int.natCast_nonneg k)

end PersistentExcitationBasic

section PersistentExcitationFintype

variable {ι : Type*} [Fintype ι]

/-- Trace of `peGramSum` equals `\sum_{i=k-\Delta T}^{k-1} ‖φ_i‖²`. -/
theorem trace_peGramSum (φ : ℕ → EuclideanSpace ℝ ι) (k ΔT : ℕ) :
    (peGramSum φ k ΔT).trace = ∑ i ∈ Finset.Ico (k - ΔT) k, ‖φ i‖ ^ 2 := by
  rw [peGramSum_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ trace_outerSelf (φ i)

/-- Under persistent excitation, every regressor vector satisfies `‖φ i‖² ≤ ε₂`. -/
theorem IsPersistentlyExciting.norm_sq_le [DecidableEq ι] {φ : ℕ → EuclideanSpace ℝ ι} {ΔT : ℕ}
    {ε₁ ε₂ : ℝ} (h : IsPersistentlyExciting φ ΔT ε₁ ε₂) (i : ℕ) :
    ‖φ i‖ ^ 2 ≤ ε₂ := by
  let k : ℕ := max (i + 1) ΔT
  have hkΔ : ΔT ≤ k := le_max_right _ _
  have hmem : i ∈ Finset.Ico (k - ΔT) k := by
    refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
    · have hΔpos : 1 ≤ ΔT := h.1
      omega
    · omega
  have hle : outerSelf (φ i) ≤ ε₂ • (1 : Matrix ι ι ℝ) :=
    (outerSelf_le_peGramSum hmem).trans (h.2.2.2 k hkΔ).2
  have hquad : 0 ≤ (φ i).ofLp ⬝ᵥ ((ε₂ • (1 : Matrix ι ι ℝ) - outerSelf (φ i)) *ᵥ (φ i).ofLp) :=
    (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (φ i).ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_outerSelf_mulVec] at hquad
  have hdot : (φ i).ofLp ⬝ᵥ (φ i).ofLp = ‖φ i‖ ^ 2 := by
    have hi := real_inner_self_eq_norm_sq (φ i)
    simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      dotProduct] using hi
  have hinner : ⟪φ i, φ i⟫_ℝ = ‖φ i‖ ^ 2 := real_inner_self_eq_norm_sq (φ i)
  rw [hdot, hinner] at hquad
  by_cases h0 : ‖φ i‖ ^ 2 = 0
  · rw [h0]
    exact h.2.2.1.le
  · have hpos : 0 < ‖φ i‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
    have hmul : 0 ≤ ‖φ i‖ ^ 2 * (ε₂ - ‖φ i‖ ^ 2) := by linarith
    have hdiff : 0 ≤ ε₂ - ‖φ i‖ ^ 2 := nonneg_of_mul_nonneg_right hmul hpos
    linarith

/-- Under persistent excitation, `Set.range (fun i ↦ ‖φ i‖²)` is bounded above. -/
theorem IsPersistentlyExciting.bddAbove_norm_sq [DecidableEq ι] {φ : ℕ → EuclideanSpace ℝ ι}
    {ΔT : ℕ} {ε₁ ε₂ : ℝ} (h : IsPersistentlyExciting φ ΔT ε₁ ε₂) :
    BddAbove (Set.range fun i ↦ ‖φ i‖ ^ 2) :=
  ⟨ε₂, by rintro _ ⟨i, rfl⟩; exact h.norm_sq_le i⟩

/-- Trace lower bound from persistent excitation at `k = ΔT`:
`(Fintype.card ι : ℝ) * ε₁ ≤ ΔT * sup_i ‖φ i‖²`. -/
theorem IsPersistentlyExciting.card_mul_le [DecidableEq ι] {φ : ℕ → EuclideanSpace ℝ ι} {ΔT : ℕ}
    {ε₁ ε₂ : ℝ} (h : IsPersistentlyExciting φ ΔT ε₁ ε₂) :
    (Fintype.card ι : ℝ) * ε₁ ≤ (ΔT : ℝ) * sSup (Set.range fun i ↦ ‖φ i‖ ^ 2) := by
  have hlow := Matrix.le_iff.mp (h.2.2.2 ΔT le_rfl).1
  have htr : 0 ≤ (peGramSum φ ΔT ΔT - ε₁ • (1 : Matrix ι ι ℝ)).trace :=
    Finset.sum_nonneg fun j _ ↦ hlow.diag_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    trace_peGramSum, Nat.sub_self, Nat.Ico_zero_eq_range] at htr
  have hsum_le : ∑ i ∈ Finset.range ΔT, ‖φ i‖ ^ 2 ≤
      (ΔT : ℝ) * sSup (Set.range fun j ↦ ‖φ j‖ ^ 2) := by
    calc
      ∑ i ∈ Finset.range ΔT, ‖φ i‖ ^ 2
          ≤ ∑ _i ∈ Finset.range ΔT, sSup (Set.range fun j ↦ ‖φ j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ le_csSup h.bddAbove_norm_sq ⟨i, rfl⟩
      _ = (ΔT : ℝ) * sSup (Set.range fun j ↦ ‖φ j‖ ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- On a nonempty coordinate space, persistent excitation implies `0 < sup_i ‖φ i‖²`. -/
theorem IsPersistentlyExciting.supNormSq_pos [DecidableEq ι] [Nonempty ι]
    {φ : ℕ → EuclideanSpace ℝ ι} {ΔT : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsPersistentlyExciting φ ΔT ε₁ ε₂) :
    0 < sSup (Set.range fun i ↦ ‖φ i‖ ^ 2) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : 0 < (ΔT : ℝ) * sSup (Set.range fun i ↦ ‖φ i‖ ^ 2) :=
    lt_of_lt_of_le (mul_pos hcard h.2.1) h.card_mul_le
  have hΔ : (0 : ℝ) < (ΔT : ℝ) := Nat.cast_pos.mpr h.1
  exact pos_of_mul_pos_right hmul hΔ.le

/-- Concrete non-vacuity witness: alternating standard basis vectors in `ℝ²` satisfy
`IsPersistentlyExciting` with `ΔT = 2`, `ε₁ = 1`, `ε₂ = 1`, whereas `peGramSum` at `k = 0` is `0`.
-/
theorem exists_isPersistentlyExciting_fin2 :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2),
      IsPersistentlyExciting φ 2 1 1 ∧
      ¬ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ peGramSum φ 0 2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let φ : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ if Even n then e0 else e1
  refine ⟨φ, ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩, ?_⟩
  · have hk_sub : Finset.Ico (k - 2) k = {k - 2, k - 1} := by
      ext m
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hne : k - 2 ≠ k - 1 := by omega
    have hgram : peGramSum φ k 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [peGramSum_def, hk_sub, Finset.sum_pair hne]
      have hk_eq : k - 2 = (k - 1) - 1 := by omega
      have hpar : Even (k - 2) ↔ ¬ Even (k - 1) := by
        rw [hk_eq, Nat.even_sub (by omega : 1 ≤ k - 1)]
        simp
      ext i j
      by_cases hev : Even (k - 2)
      · have hodd : ¬ Even (k - 1) := hpar.mp hev
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hodd, e0, e1]
      · have hev1 : Even (k - 1) := not_not.mp (hpar.not.mp hev)
        fin_cases i <;> fin_cases j <;> simp [φ, hev, hev1, e0, e1]
    simp [hgram]
  · rw [peGramSum_zero, one_smul]
    intro hle
    have h00 := (Matrix.le_iff.mp hle).diag_nonneg (i := (0 : Fin 2))
    simp at h00
    linarith

end PersistentExcitationFintype

section SequenceSpaces

/-- Bridge between Definition 2.2 (`\ell_\infty`) and Mathlib's `Memℓp ξ ∞`: a sequence `ξ` belongs
to `Memℓp ξ ∞` if and only if its norms admit a uniform finite upper bound. -/
theorem memℓp_infty_iff_sup {E : Type*} [NormedAddCommGroup E] (ξ : ℕ → E) :
    Memℓp ξ ∞ ↔ ∃ C : ℝ, ∀ i : ℕ, ‖ξ i‖ ≤ C := by
  rw [memℓp_infty_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, fun i ↦ hC ⟨i, rfl⟩⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨i, rfl⟩; exact hC i⟩

/-- Norm of an `ℓ_∞` sequence in Mathlib's `lp` space equals `sSup (Set.range (‖ξ ·‖))`. -/
theorem lp_infty_norm_eq_sSup {E : Type*} [NormedAddCommGroup E] {ξ : ℕ → E}
    (h : Memℓp ξ ∞) :
    ‖(⟨ξ, h⟩ : lp (fun _ : ℕ ↦ E) ∞)‖ = sSup (Set.range fun i : ℕ ↦ ‖ξ i‖) := by
  rw [lp.norm_eq_ciSup]
  rfl

/-- Bridge between Definition 2.2 (`\ell_p`, `p ∈ [1, ∞)`) and Mathlib's `Memℓp`: for `0 < p`,
`Memℓp ξ (ENNReal.ofReal p)` holds if and only if `(∑_{i=0}^k ‖ξ i‖^p)^{1/p}` converges to a
finite limit as `k → ∞`. -/
theorem memℓp_of_real_iff {E : Type*} [NormedAddCommGroup E] (ξ : ℕ → E) {p : ℝ} (hp : 0 < p) :
    Memℓp ξ (ENNReal.ofReal p) ↔
      ∃ L : ℝ, Tendsto (fun k : ℕ ↦ (∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p) ^ (1 / p))
        atTop (𝓝 L) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [memℓp_gen_iff (by simpa [hp_toReal] using hp), hp_toReal]
  constructor
  · intro hsum
    have hlim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p)
        atTop (𝓝 (∑' i : ℕ, ‖ξ i‖ ^ p)) :=
      hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact ⟨(∑' i : ℕ, ‖ξ i‖ ^ p) ^ (1 / p),
      hlim.rpow tendsto_const_nhds (Or.inr (one_div_pos.mpr hp))⟩
  · rintro ⟨L, hL⟩
    have hpow : Tendsto (fun k : ℕ ↦
        ((∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p) ^ (1 / p)) ^ p) atTop (𝓝 (L ^ p)) :=
      hL.rpow tendsto_const_nhds (Or.inr hp)
    have hlim : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p) atTop (𝓝 (L ^ p)) :=
      hpow.congr fun k ↦ by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hp.ne',
          Real.rpow_one]
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p) :=
      hlim.bddAbove_range
    obtain ⟨C, hC⟩ := hbdd
    refine summable_of_sum_range_le (c := C) (fun _ ↦ by positivity) fun n ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Finset.sum_nonneg fun _ _ ↦ by positivity).trans (hC ⟨0, rfl⟩)
    | succ m => exact hC ⟨m, rfl⟩

/-- Bounded-partial-sums characterization of `Memℓp ξ (ENNReal.ofReal p)` for `0 < p`. -/
theorem memℓp_of_real_iff_bddAbove {E : Type*} [NormedAddCommGroup E] (ξ : ℕ → E) {p : ℝ}
    (hp : 0 < p) :
    Memℓp ξ (ENNReal.ofReal p) ↔
      BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), ‖ξ i‖ ^ p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [memℓp_gen_iff (by simpa [hp_toReal] using hp), hp_toReal]
  constructor
  · intro hsum
    exact (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).bddAbove_range
  · rintro ⟨C, hC⟩
    refine summable_of_sum_range_le (c := C) (fun _ ↦ by positivity) fun n ↦ ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (Finset.sum_nonneg fun _ _ ↦ by positivity).trans (hC ⟨0, rfl⟩)
    | succ m => exact hC ⟨m, rfl⟩

/-- Norm of an `ℓ_p` sequence (`0 < p`) in Mathlib's `lp` space equals `(∑' i, ‖ξ i‖^p)^{1/p}`. -/
theorem lp_of_real_norm_eq_tsum_rpow {E : Type*} [NormedAddCommGroup E] {ξ : ℕ → E} {p : ℝ}
    (hp : 0 < p) (h : Memℓp ξ (ENNReal.ofReal p)) :
    ‖(⟨ξ, h⟩ : lp (fun _ : ℕ ↦ E) (ENNReal.ofReal p))‖ =
      (∑' i : ℕ, ‖ξ i‖ ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [lp.norm_eq_tsum_rpow (by simpa [hp_toReal] using hp), hp_toReal]

end SequenceSpaces

/-! ### 4. High-Order Tuner Algorithm and Matrix Inversion Lemma -/

section AlgorithmAndInversion

variable {ι : Type*} [Fintype ι]

/-- Heavy Ball momentum step:
`θ_{k+1} = θ_k - (\bar{γ} / (1 + ‖φ_k‖²)) • ∇ L_k(θ_k) + \bar{β} • (θ_k - θ_{k-1})`. -/
noncomputable def heavyBallStep (γBar βBar : ℝ) (φ θStar θ θPrev : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  θ - (γBar / (1 + ‖φ‖ ^ 2)) • gradient (squaredLoss φ θStar) θ + βBar • (θ - θPrev)

/-- Definitional expansion of `heavyBallStep`. -/
theorem heavyBallStep_def (γBar βBar : ℝ) (φ θStar θ θPrev : EuclideanSpace ℝ ι) :
    heavyBallStep γBar βBar φ θStar θ θPrev =
      θ - (γBar / (1 + ‖φ‖ ^ 2)) • gradient (squaredLoss φ θStar) θ + βBar • (θ - θPrev) := rfl

/-- Explicit formula for `heavyBallStep` substituting the squared-loss gradient. -/
theorem heavyBallStep_eq (γBar βBar : ℝ) (φ θStar θ θPrev : EuclideanSpace ℝ ι) :
    heavyBallStep γBar βBar φ θStar θ θPrev =
      θ - (γBar * ⟪φ, θ - θStar⟫_ℝ / (1 + ‖φ‖ ^ 2)) • φ + βBar • (θ - θPrev) := by
  rw [heavyBallStep_def, gradient_squaredLoss_eq, smul_smul]
  ring_nf

/-- Tuner normalizing signal `\mathcal{N}_k = 1 + η φ_kᵀ F_{k-1} φ_k`. -/
def tunerNormalizer (η : ℝ) (φ : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) : ℝ :=
  1 + η * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)

/-- Definitional expansion of `tunerNormalizer`. -/
theorem tunerNormalizer_def (η : ℝ) (φ : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    tunerNormalizer η φ F = 1 + η * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) := rfl

/-- At `φ = 0`, `tunerNormalizer` equals `1`. -/
@[simp, grind =]
theorem tunerNormalizer_zero_vec (η : ℝ) (F : Matrix ι ι ℝ) :
    tunerNormalizer η 0 F = 1 := by
  simp [tunerNormalizer_def]

/-- At `η = 0`, `tunerNormalizer` equals `1`. -/
@[simp, grind =]
theorem tunerNormalizer_zero_param (φ : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    tunerNormalizer 0 φ F = 1 := by
  simp [tunerNormalizer_def]

/-- Single-step gain matrix update:
`F_k = λ (F_{k-1} - (κ / (1 + η φ_kᵀ F_{k-1} φ_k)) F_{k-1} φ_k φ_kᵀ F_{k-1})`. -/
noncomputable def gainMatrixStep (lmd κ η : ℝ) (φ : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  lmd • (F - (κ / tunerNormalizer η φ F) • (F * outerSelf φ * F))

/-- Definitional expansion of `gainMatrixStep`. -/
theorem gainMatrixStep_def (lmd κ η : ℝ) (φ : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    gainMatrixStep lmd κ η φ F =
      lmd • (F - (κ / tunerNormalizer η φ F) • (F * outerSelf φ * F)) := rfl

/-- At `φ = 0`, `gainMatrixStep` reduces to scaling `lmd • F`. -/
@[simp, grind =]
theorem gainMatrixStep_zero_vec (lmd κ η : ℝ) (F : Matrix ι ι ℝ) :
    gainMatrixStep lmd κ η 0 F = lmd • F := by
  simp [gainMatrixStep_def]

/-- Symmetry preservation under `gainMatrixStep`. -/
theorem isSymm_gainMatrixStep (lmd κ η : ℝ) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.IsSymm) : (gainMatrixStep lmd κ η φ F).IsSymm := by
  rw [gainMatrixStep_def]
  refine (hF.sub ?_).smul lmd
  refine Matrix.IsSymm.smul ?_ _
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hF.eq,
    (isSymm_outerSelf φ).eq, Matrix.mul_assoc]

/-- Trajectory of gain matrices starting from `F₀`: `gainMatrixHist ... 0 = F₀` (representing
`F_{-1}`), and `gainMatrixHist ... (k + 1) = gainMatrixStep lmd κ η (φ k) (gainMatrixHist ... k)`
(representing `F_k`). -/
noncomputable def gainMatrixHist (lmd κ η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) :
    ℕ → Matrix ι ι ℝ
  | 0 => F₀
  | k + 1 => gainMatrixStep lmd κ η (φ k) (gainMatrixHist lmd κ η φ F₀ k)

/-- Initial value of `gainMatrixHist`. -/
@[simp, grind =]
theorem gainMatrixHist_zero (lmd κ η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) :
    gainMatrixHist lmd κ η φ F₀ 0 = F₀ := rfl

/-- Recursive step of `gainMatrixHist`. -/
@[simp, grind =]
theorem gainMatrixHist_succ (lmd κ η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ)
    (k : ℕ) :
    gainMatrixHist lmd κ η φ F₀ (k + 1) =
      gainMatrixStep lmd κ η (φ k) (gainMatrixHist lmd κ η φ F₀ k) := rfl

/-- Single-step high-order tuner update producing `(ϑ_{k+1}, θ_{k+1})` from `(ϑ_k, θ_k)` and
previous gain matrix `FPrev = F_{k-1}`:
`θ_{k+1} = θ_k - β (θ_k - ϑ_k)`, `F_k = gainMatrixStep lmd κ η φ FPrev`, and
`ϑ_{k+1} = ϑ_k - \mathcal{N}_k⁻¹ F_k ∇ L_k(θ_{k+1})`. -/
noncomputable def tunerStep (lmd κ β η : ℝ) (φ θStar : EuclideanSpace ℝ ι) (FPrev : Matrix ι ι ℝ)
    (ϑ θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let θNext := θ - β • (θ - ϑ)
  let FNext := gainMatrixStep lmd κ η φ FPrev
  let ϑNext :=
    ϑ - (tunerNormalizer η φ FPrev)⁻¹ •
      WithLp.toLp 2 (FNext *ᵥ (gradient (squaredLoss φ θStar) θNext).ofLp)
  (ϑNext, θNext)

/-- Definitional expansion of `tunerStep`. -/
theorem tunerStep_def (lmd κ β η : ℝ) (φ θStar : EuclideanSpace ℝ ι) (FPrev : Matrix ι ι ℝ)
    (ϑ θ : EuclideanSpace ℝ ι) :
    tunerStep lmd κ β η φ θStar FPrev ϑ θ =
      (ϑ - (tunerNormalizer η φ FPrev)⁻¹ •
          WithLp.toLp 2
            (gainMatrixStep lmd κ η φ FPrev *ᵥ
              (gradient (squaredLoss φ θStar) (θ - β • (θ - ϑ))).ofLp),
        θ - β • (θ - ϑ)) := rfl

/-- Second component (`θ_{k+1}`) of `tunerStep`. -/
theorem tunerStep_snd (lmd κ β η : ℝ) (φ θStar : EuclideanSpace ℝ ι) (FPrev : Matrix ι ι ℝ)
    (ϑ θ : EuclideanSpace ℝ ι) :
    (tunerStep lmd κ β η φ θStar FPrev ϑ θ).2 = θ - β • (θ - ϑ) := rfl

/-- Parameter error decomposition for `θ_{k+1}`:
`θ_{k+1} - θ* = (1 - β) • (θ_k - ϑ_k) + (ϑ_k - θ*)`. -/
theorem tunerStep_snd_sub (lmd κ β η : ℝ) (φ θStar : EuclideanSpace ℝ ι) (FPrev : Matrix ι ι ℝ)
    (ϑ θ : EuclideanSpace ℝ ι) :
    (tunerStep lmd κ β η φ θStar FPrev ϑ θ).2 - θStar =
      (1 - β) • (θ - ϑ) + (ϑ - θStar) := by
  rw [tunerStep_snd, sub_smul, one_smul]
  abel

/-- First component (`ϑ_{k+1}`) of `tunerStep`, simplified using `gradient_squaredLoss_eq`. -/
theorem tunerStep_fst (lmd κ β η : ℝ) (φ θStar : EuclideanSpace ℝ ι) (FPrev : Matrix ι ι ℝ)
    (ϑ θ : EuclideanSpace ℝ ι) :
    (tunerStep lmd κ β η φ θStar FPrev ϑ θ).1 =
      ϑ - (⟪φ, (θ - β • (θ - ϑ)) - θStar⟫_ℝ / tunerNormalizer η φ FPrev) •
        WithLp.toLp 2 (gainMatrixStep lmd κ η φ FPrev *ᵥ φ.ofLp) := by
  rw [tunerStep_def, gradient_squaredLoss_eq]
  have hmul :
      WithLp.toLp 2
          (gainMatrixStep lmd κ η φ FPrev *ᵥ (⟪φ, θ - β • (θ - ϑ) - θStar⟫_ℝ • φ).ofLp) =
        ⟪φ, θ - β • (θ - ϑ) - θStar⟫_ℝ •
          WithLp.toLp 2 (gainMatrixStep lmd κ η φ FPrev *ᵥ φ.ofLp) := by
    ext i
    simp [Matrix.mulVec_smul]
  rw [hmul, smul_smul, mul_comm, ← div_eq_mul_inv]

/-- Trajectory `(ϑ_k, θ_k)` of the discrete-time high-order tuner initialized at `(ϑ₀, θ₀)` and
`F₀`. -/
noncomputable def tunerTrajectory (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0 => (ϑ₀, θ₀)
  | k + 1 =>
    let st := tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k
    tunerStep lmd κ β η (φ k) θStar (gainMatrixHist lmd κ η φ F₀ k) st.1 st.2

/-- Initial state of `tunerTrajectory`. -/
@[simp, grind =]
theorem tunerTrajectory_zero (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) :
    tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ 0 = (ϑ₀, θ₀) := rfl

/-- Recursive step of `tunerTrajectory`. -/
@[simp, grind =]
theorem tunerTrajectory_succ (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1) =
      tunerStep lmd κ β η (φ k) θStar (gainMatrixHist lmd κ η φ F₀ k)
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1
        (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 := rfl

/-- Second component update `θ_{k+1} = θ_k - β (θ_k - ϑ_k)` along `tunerTrajectory`. -/
theorem tunerTrajectory_succ_snd (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).2 =
      (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
        β • ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) := rfl

/-- Parameter error decomposition `θ_{k+1} - θ* = (1 - β) (θ_k - ϑ_k) + (ϑ_k - θ*)` along
`tunerTrajectory`. -/
theorem tunerTrajectory_succ_snd_sub (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).2 - θStar =
      (1 - β) • ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).2 -
          (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1) +
        ((tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 - θStar) :=
  tunerStep_snd_sub lmd κ β η (φ k) θStar (gainMatrixHist lmd κ η φ F₀ k) _ _

/-- First component update `ϑ_{k+1}` along `tunerTrajectory` expressed via `gradient`. -/
theorem tunerTrajectory_succ_fst (lmd κ β η : ℝ) (φ : ℕ → EuclideanSpace ℝ ι)
    (θStar : EuclideanSpace ℝ ι) (F₀ : Matrix ι ι ℝ) (ϑ₀ θ₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).1 =
      (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ k).1 -
        (tunerNormalizer η (φ k) (gainMatrixHist lmd κ η φ F₀ k))⁻¹ •
          WithLp.toLp 2
            (gainMatrixHist lmd κ η φ F₀ (k + 1) *ᵥ
              (gradient (squaredLoss (φ k) θStar)
                (tunerTrajectory lmd κ β η φ θStar F₀ ϑ₀ θ₀ (k + 1)).2).ofLp) := rfl

/-- Lower bound `1 ≤ tunerNormalizer η φ F` when `0 ≤ η` and `F.PosSemidef`. -/
theorem one_le_tunerNormalizer {η : ℝ} (hη : 0 ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) :
    1 ≤ tunerNormalizer η φ F := by
  rw [tunerNormalizer_def]
  have hq : 0 ≤ φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp := hF.dotProduct_mulVec_nonneg φ.ofLp
  linarith [mul_nonneg hη hq]

/-- Strict positivity of `tunerNormalizer η φ F` when `0 ≤ η` and `F.PosSemidef`. -/
theorem tunerNormalizer_pos {η : ℝ} (hη : 0 ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) :
    0 < tunerNormalizer η φ F :=
  lt_of_lt_of_le zero_lt_one (one_le_tunerNormalizer hη φ hF)

/-- Lower bound `1 ≤ 1 + (η - κ) * (φᵀ F φ)` when `κ ≤ η` and `F.PosSemidef`. -/
theorem one_le_one_add_sub {κ η : ℝ} (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) :
    1 ≤ 1 + (η - κ) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) := by
  have hq : 0 ≤ φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp := hF.dotProduct_mulVec_nonneg φ.ofLp
  linarith [mul_nonneg (sub_nonneg.mpr hκη) hq]

/-- Strict positivity `0 < 1 + (η - κ) * (φᵀ F φ)` when `κ ≤ η` and `F.PosSemidef`. -/
theorem one_add_sub_pos {κ η : ℝ} (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) :
    0 < 1 + (η - κ) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp) :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_sub hκη φ hF)

omit [Fintype ι] in
private lemma replicateCol_mul_conjTranspose_eq_outerSelf (φ : EuclideanSpace ℝ ι) :
    Matrix.replicateCol (Fin 1) φ.ofLp * (Matrix.replicateCol (Fin 1) φ.ofLp)ᴴ =
      outerSelf φ := by
  ext i j
  simp [Matrix.mul_apply, outerSelf_apply]

private lemma inv_inv_smul_pos [DecidableEq ι] {lmd : ℝ} (hlmd : 0 < lmd)
    {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    (lmd⁻¹ • F⁻¹)⁻¹ = lmd • F := by
  let _ : Invertible F := hF.isUnit.invertible
  let _ : Invertible lmd⁻¹ := invertibleOfNonzero (inv_ne_zero hlmd.ne')
  rw [Matrix.inv_smul F⁻¹ lmd⁻¹ ((Matrix.isUnit_iff_isUnit_det F⁻¹).mp hF.inv.isUnit),
    Matrix.inv_inv_of_invertible, invOf_eq_inv, inv_inv]

private lemma conjTranspose_replicateCol_mul_smul_mul (lmd : ℝ) (φ : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) :
    (Matrix.replicateCol (Fin 1) φ.ofLp)ᴴ * (lmd • F) * Matrix.replicateCol (Fin 1) φ.ofLp =
      (lmd * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext a b
  fin_cases a
  fin_cases b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.replicateCol_apply,
    star_trivial, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, dotProduct,
    Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma woodbury_gainMatrixStep_aux [DecidableEq ι] {lmd κ η : ℝ} (hlmd : 0 < lmd)
    (hκ : 0 ≤ κ) (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    let B : Matrix ι ι ℝ :=
      lmd⁻¹ • F⁻¹ +
        (κ / (lmd * (1 + (η - κ) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)))) • outerSelf φ
    B.PosDef ∧ B⁻¹ = gainMatrixStep lmd κ η φ F := by
  set q : ℝ := φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp
  set d : ℝ := lmd * (1 + (η - κ) * q)
  set P : Matrix ι ι ℝ := lmd⁻¹ • F⁻¹
  set U : Matrix ι (Fin 1) ℝ := Matrix.replicateCol (Fin 1) φ.ofLp
  have hP : P.PosDef := hF.inv.smul (inv_pos.mpr hlmd)
  have hd : 0 < d := mul_pos hlmd (one_add_sub_pos hκη φ hF.posSemidef)
  have hUU : U * Uᴴ = outerSelf φ := replicateCol_mul_conjTranspose_eq_outerSelf φ
  have hPinv : P⁻¹ = lmd • F := inv_inv_smul_pos hlmd hF
  have hBpos : (P + ((κ / d : ℝ) : ℝ) • (U * Uᴴ)).PosDef :=
    hP.add_div_smul_self_mul_conjTranspose hd hκ U
  have hBinv :
      (P + ((κ / d : ℝ) : ℝ) • (U * Uᴴ))⁻¹ =
        P⁻¹ - (κ : ℝ) • (P⁻¹ * U *
          ((d : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (κ : ℝ) • (Uᴴ * P⁻¹ * U))⁻¹ *
            Uᴴ * P⁻¹) :=
    hP.woodbury_inv_add_div_smul_self_mul_conjTranspose hd hκ U
  have hcap : (d : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (κ : ℝ) • (Uᴴ * P⁻¹ * U) =
      (lmd * tunerNormalizer η φ F) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hPinv, conjTranspose_replicateCol_mul_smul_mul, smul_smul, ← add_smul]
    congr 1
    rw [tunerNormalizer_def]
    dsimp [d, q]
    ring
  have hNpos : 0 < lmd * tunerNormalizer η φ F :=
    mul_pos hlmd (tunerNormalizer_pos (hκ.trans hκη) φ hF.posSemidef)
  have hcapInv :
      ((d : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (κ : ℝ) • (Uᴴ * P⁻¹ * U))⁻¹ =
        (lmd * tunerNormalizer η φ F)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hcap]
    let _ : Invertible (lmd * tunerNormalizer η φ F) := invertibleOfNonzero hNpos.ne'
    rw [Matrix.inv_smul (1 : Matrix (Fin 1) (Fin 1) ℝ) (lmd * tunerNormalizer η φ F) (by simp),
      inv_one, invOf_eq_inv]
  rw [hUU] at hBpos hBinv
  refine ⟨hBpos, ?_⟩
  rw [hBinv, hcapInv, hPinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc, hUU, smul_smul]
  rw [gainMatrixStep_def, smul_sub, smul_smul, ← Matrix.mul_assoc]
  congr 1
  congr 1
  field_simp [hlmd.ne']

/-- Positive-definiteness preservation for `gainMatrixStep`: if `0 < lmd`, `0 ≤ κ ≤ η`, and
`F.PosDef`, then `(gainMatrixStep lmd κ η φ F).PosDef`. -/
theorem gainMatrixStep_posDef {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ) (hκη : κ ≤ η)
    (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    (gainMatrixStep lmd κ η φ F).PosDef := by
  classical
  obtain ⟨hB, hBinv⟩ := woodbury_gainMatrixStep_aux hlmd hκ hκη φ hF
  rw [← hBinv]
  exact hB.inv

/-- Positive-definiteness preservation along the full gain-matrix trajectory `gainMatrixHist`. -/
theorem gainMatrixHist_posDef {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ) (hκη : κ ≤ η)
    (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef) (k : ℕ) :
    (gainMatrixHist lmd κ η φ F₀ k).PosDef := by
  induction k with
  | zero => exact hF₀
  | succ k ih => exact gainMatrixStep_posDef hlmd hκ hκη (φ k) ih

/-- Matrix inversion lemma for `gainMatrixStep` (`\eqref{eq:5}`):
`(gainMatrixStep lmd κ η φ F)⁻¹ = lmd⁻¹ • F⁻¹ + (κ / (lmd * (1 + (η - κ) φᵀ F φ))) • φ φᵀ`. -/
theorem inv_gainMatrixStep_eq [DecidableEq ι] {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ)
    (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    (gainMatrixStep lmd κ η φ F)⁻¹ =
      lmd⁻¹ • F⁻¹ +
        (κ / (lmd * (1 + (η - κ) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)))) • outerSelf φ := by
  obtain ⟨hB, hBinv⟩ := woodbury_gainMatrixStep_aux hlmd hκ hκη φ hF
  rw [← hBinv]
  let _ := hB.isUnit.invertible
  exact Matrix.inv_inv_of_invertible _

/-- Single-step Loewner upper bound `gainMatrixStep lmd κ η φ F ≤ lmd • F`. -/
theorem gainMatrixStep_le_smul {lmd κ η : ℝ} (hlmd : 0 ≤ lmd) (hκ : 0 ≤ κ) (hη : 0 ≤ η)
    (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    gainMatrixStep lmd κ η φ F ≤ lmd • F := by
  rw [Matrix.le_iff, gainMatrixStep_def, smul_sub, sub_sub_cancel, smul_smul]
  have hc : 0 ≤ lmd * (κ / tunerNormalizer η φ F) :=
    mul_nonneg hlmd (div_nonneg hκ (tunerNormalizer_pos hη φ hF).le)
  have hmid : (F * outerSelf φ * F).PosSemidef := by
    have hmul : Fᴴ * outerSelf φ * F = F * outerSelf φ * F := by rw [hF.isHermitian]
    rw [← hmul]
    exact (posSemidef_outerSelf φ).conjTranspose_mul_mul_same F
  exact hmid.smul hc

/-- Single-step inverse Loewner monotonicity `F⁻¹ ≤ lmd • (gainMatrixStep lmd κ η φ F)⁻¹`. -/
theorem inv_le_smul_inv [DecidableEq ι] {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ)
    (hκη : κ ≤ η) (φ : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosDef) :
    F⁻¹ ≤ lmd • (gainMatrixStep lmd κ η φ F)⁻¹ := by
  rw [Matrix.le_iff, inv_gainMatrixStep_eq hlmd hκ hκη φ hF, smul_add, smul_smul,
    mul_inv_cancel₀ hlmd.ne', one_smul, add_sub_cancel_left, smul_smul]
  have hpos := one_add_sub_pos hκη φ hF.posSemidef
  have hc : 0 ≤ lmd * (κ / (lmd * (1 + (η - κ) * (φ.ofLp ⬝ᵥ F *ᵥ φ.ofLp)))) := by positivity
  exact (posSemidef_outerSelf φ).smul hc

/-- Exact `m`-step unrolling of `(gainMatrixHist lmd κ η φ F₀ (k + m))⁻¹`:
`F_{k+m-1}⁻¹ = λ⁻ᵐ F_{k-1}⁻¹ + ∑_{j=0}^{m-1} λ^{-(m-j)} κ / (1 + (η - κ) q_{k+j}) φ_{k+j} φ_{k+j}ᵀ`,
where `q_n = φ_nᵀ F_{n-1} φ_n`. -/
theorem inv_gainMatrixHist_add_eq [DecidableEq ι] {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ)
    (hκη : κ ≤ η) (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (k m : ℕ) :
    (gainMatrixHist lmd κ η φ F₀ (k + m))⁻¹ =
      lmd⁻¹ ^ m • (gainMatrixHist lmd κ η φ F₀ k)⁻¹ +
        ∑ j ∈ Finset.range m,
          (lmd⁻¹ ^ (m - j) * (κ / (1 + (η - κ) *
            ((φ (k + j)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + j) *ᵥ (φ (k + j)).ofLp)))) •
            outerSelf (φ (k + j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, gainMatrixHist_succ,
      inv_gainMatrixStep_eq hlmd hκ hκη (φ (k + m))
        (gainMatrixHist_posDef hlmd hκ hκη φ hF₀ (k + m)),
      ih, smul_add, smul_smul, ← pow_succ', Finset.smul_sum]
    have hsum :
        (∑ j ∈ Finset.range m,
          lmd⁻¹ •
            ((lmd⁻¹ ^ (m - j) * (κ / (1 + (η - κ) *
              ((φ (k + j)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + j) *ᵥ
                (φ (k + j)).ofLp)))) •
              outerSelf (φ (k + j)))) =
        ∑ j ∈ Finset.range m,
          (lmd⁻¹ ^ (m + 1 - j) * (κ / (1 + (η - κ) *
            ((φ (k + j)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + j) *ᵥ (φ (k + j)).ofLp)))) •
            outerSelf (φ (k + j)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hexp : m + 1 - j = (m - j) + 1 := by omega
      rw [smul_smul, hexp, pow_succ', mul_assoc]
    have hlast :
        (κ / (lmd * (1 + (η - κ) *
          ((φ (k + m)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + m) *ᵥ (φ (k + m)).ofLp)))) •
          outerSelf (φ (k + m)) =
        (lmd⁻¹ ^ (m + 1 - m) * (κ / (1 + (η - κ) *
          ((φ (k + m)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + m) *ᵥ (φ (k + m)).ofLp)))) •
          outerSelf (φ (k + m)) := by
      have hm1 : m + 1 - m = 1 := by omega
      rw [hm1, pow_one, div_mul_eq_div_mul_one_div, inv_eq_one_div]
      ring_nf
    rw [hsum, Finset.sum_range_succ, hlast, add_assoc]

/-- Multi-step Loewner upper bound `gainMatrixHist ... (k + m) ≤ λ^m • gainMatrixHist ... k`. -/
theorem gainMatrixHist_add_le_pow_smul {lmd κ η : ℝ} (hlmd : 0 < lmd) (hκ : 0 ≤ κ)
    (hκη : κ ≤ η) (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ} (hF₀ : F₀.PosDef)
    (k m : ℕ) :
    gainMatrixHist lmd κ η φ F₀ (k + m) ≤ lmd ^ m • gainMatrixHist lmd κ η φ F₀ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, gainMatrixHist_succ]
    have hstep := gainMatrixStep_le_smul hlmd.le hκ (hκ.trans hκη) (φ (k + m))
      (gainMatrixHist_posDef hlmd hκ hκη φ hF₀ (k + m)).posSemidef
    have hih : lmd • gainMatrixHist lmd κ η φ F₀ (k + m) ≤
        lmd ^ (m + 1) • gainMatrixHist lmd κ η φ F₀ k := by
      rw [Matrix.le_iff] at ih ⊢
      have hsmul := ih.smul hlmd.le
      rwa [smul_sub, smul_smul, ← pow_succ'] at hsmul
    exact hstep.trans hih

/-- Multi-step inverse Loewner monotonicity:
`(gainMatrixHist ... k)⁻¹ ≤ λ^m • (gainMatrixHist ... (k + m))⁻¹`. -/
theorem inv_gainMatrixHist_le_pow_smul_inv_add [DecidableEq ι] {lmd κ η : ℝ} (hlmd : 0 < lmd)
    (hκ : 0 ≤ κ) (hκη : κ ≤ η) (φ : ℕ → EuclideanSpace ℝ ι) {F₀ : Matrix ι ι ℝ}
    (hF₀ : F₀.PosDef) (k m : ℕ) :
    (gainMatrixHist lmd κ η φ F₀ k)⁻¹ ≤ lmd ^ m • (gainMatrixHist lmd κ η φ F₀ (k + m))⁻¹ := by
  rw [Matrix.le_iff, inv_gainMatrixHist_add_eq hlmd hκ hκη φ hF₀ k m, smul_add, smul_smul,
    ← mul_pow, mul_inv_cancel₀ hlmd.ne', one_pow, one_smul, add_sub_cancel_left, Finset.smul_sum]
  refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
  rw [smul_smul]
  have hpos := one_add_sub_pos hκη (φ (k + j))
    (gainMatrixHist_posDef hlmd hκ hκη φ hF₀ (k + j)).posSemidef
  have hc :
      0 ≤ lmd ^ m * (lmd⁻¹ ^ (m - j) * (κ / (1 + (η - κ) *
        ((φ (k + j)).ofLp ⬝ᵥ gainMatrixHist lmd κ η φ F₀ (k + j) *ᵥ (φ (k + j)).ofLp)))) := by
    positivity
  exact (posSemidef_outerSelf (φ (k + j))).smul hc

end AlgorithmAndInversion

end Papers.arxiv_2303_10250
