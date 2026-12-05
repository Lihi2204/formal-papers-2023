module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Hao Sun, Liang Ding,
   Dacheng Tao, "Efficient Federated Learning via Local Adaptive Amended Optimizer with Linear
   Speedup", arXiv:2308.00522 (v1), https://arxiv.org/abs/2308.00522v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity

/-!
# Definitions, Problem Setup, Assumptions, and Convergence Constants for FedLADA

Foundational definitions on the canonical Euclidean carrier `EuclideanSpace ℝ (Fin d)`:
coordinatewise vector operations, finite-sum federated optimization objective and gradient,
smooth activations and local gradient-correction formulations, Assumptions 3.1–3.4 (reusing
`TauCeti.HasLipschitzGrad`), adaptive optimizer state and hyperparameter structures, and
convergence constants from `arXiv:2308.00522v1`.

## Main declarations

- **Coordinatewise operations on `EuclideanSpace ℝ (Fin d)`**:
  `Papers.arxiv_2308_00522.hadamard`, `Papers.arxiv_2308_00522.vecDiv`,
  `Papers.arxiv_2308_00522.vecSq`, `Papers.arxiv_2308_00522.vecSqrt`,
  `Papers.arxiv_2308_00522.vecMax`, `Papers.arxiv_2308_00522.invSqrt`,
  `Papers.arxiv_2308_00522.constVec`, `Papers.arxiv_2308_00522.linfNorm`,
  `Papers.arxiv_2308_00522.norm_sq_eq_sum`, `Papers.arxiv_2308_00522.inner_eq_sum`.
- **Finite-sum federated optimization setup**:
  `Papers.arxiv_2308_00522.globalObj`, `Papers.arxiv_2308_00522.globalGrad`,
  `Papers.arxiv_2308_00522.serverAverage`,
  `Papers.arxiv_2308_00522.hasLipschitzGrad_globalObj`,
  `Papers.arxiv_2308_00522.linfNorm_globalGrad_le`,
  `Papers.arxiv_2308_00522.norm_sq_le_dim_mul_linfNorm_sq`.
- **Smooth activations and local gradient-correction rules**:
  `Papers.arxiv_2308_00522.geluApprox`, `Papers.arxiv_2308_00522.smuActivation`,
  `Papers.arxiv_2308_00522.scaffoldCorrection`, `Papers.arxiv_2308_00522.fedLADACorrection`,
  `Papers.arxiv_2308_00522.scaledScaffoldCorrection`.
- **Assumptions 3.1–3.4**:
  `Papers.arxiv_2308_00522.hasGradientAt_globalObj`,
  `Papers.arxiv_2308_00522.AssumptionSmoothness`,
  `Papers.arxiv_2308_00522.AssumptionBoundedStochGrad1`,
  `Papers.arxiv_2308_00522.AssumptionBoundedStochGrad2`,
  `Papers.arxiv_2308_00522.AssumptionBoundedHeterogeneity`,
  `Papers.arxiv_2308_00522.norm_gradF_loc_sq_le_two_mul`.
- **Optimizer states and FedLADA hyperparameters**:
  `Papers.arxiv_2308_00522.AdaptiveState`, `Papers.arxiv_2308_00522.FedLADAParams`,
  `Papers.arxiv_2308_00522.FedLADALocalState`, `Papers.arxiv_2308_00522.FedLADAGlobalState`.
- **Convergence constants (`src/convergence_analysis.tex:42-50`)**:
  `Papers.arxiv_2308_00522.constC`, `Papers.arxiv_2308_00522.constC_eff`,
  `Papers.arxiv_2308_00522.constC1`, `Papers.arxiv_2308_00522.constC2`,
  `Papers.arxiv_2308_00522.constC2_repaired`, `Papers.arxiv_2308_00522.constC3`,
  `Papers.arxiv_2308_00522.constSigmaSq`, `Papers.arxiv_2308_00522.partialRatio`,
  `Papers.arxiv_2308_00522.constGc`, `Papers.arxiv_2308_00522.constGc_appendix`,
  `Papers.arxiv_2308_00522.constGc_repaired`, `Papers.arxiv_2308_00522.constPsi_stated`,
  `Papers.arxiv_2308_00522.constPsi_repaired`, `Papers.arxiv_2308_00522.constPsi_partial`.

## Source correspondence

- `src/method.tex:33-41`: finite-sum objective `globalObj`, global
  gradient `globalGrad`, server average `serverAverage`, and coordinatewise vector operations.
- `src/method.tex:71-80, 106-148`: adaptive state `AdaptiveState`, FedLADA hyperparameters
  `FedLADAParams`, local state `FedLADALocalState`, and global state `FedLADAGlobalState`.
- `src/convergence_analysis.tex:4-21`: Assumptions 3.1–3.4 and Euclidean-to-supremum comparison.
- `src/convergence_analysis.tex:42-50`: Theorem 3.5 constants.
- `src/appendix.tex:48-66`: `geluApprox` and `smuActivation`.
- `src/appendix.tex:652-705`:
  gradient correction rules.

## Formalization Notes

See `README.md#formalization-notes` for the comparison between `constC2` / `constGc` /
`constPsi_stated` (`src/convergence_analysis.tex:46-50`, `src/appendix.tex:364, 371, 453`),
`constC2_repaired` / `constGc_repaired` / `constPsi_repaired`, and `constPsi_partial`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2308_00522

noncomputable section

/-! ### Coordinatewise operations on `EuclideanSpace ℝ (Fin d)` -/

section VectorOps

variable {d : ℕ}

/-- Coordinatewise (Hadamard) product `x ⊙ y` on `EuclideanSpace ℝ (Fin d)`. -/
def hadamard (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ x j * y j

/-- Definitional unfolding of `hadamard`. -/
theorem hadamard_def (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ x j * y j := rfl

@[simp, grind =]
theorem hadamard_apply (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    hadamard x y j = x j * y j := rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamard_comm (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x y = hadamard y x := by
  ext j; simp [mul_comm]

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (hadamard x y) z = hadamard x (hadamard y z) := by
  ext j; simp [mul_assoc]

@[simp, grind =]
theorem hadamard_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    hadamard 0 x = 0 := by
  ext j; simp

@[simp, grind =]
theorem hadamard_zero_right (x : EuclideanSpace ℝ (Fin d)) :
    hadamard x 0 = 0 := by
  ext j; simp

/-- Left distributivity of the Hadamard product over vector addition. -/
theorem hadamard_add_left (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (x + y) z = hadamard x z + hadamard y z := by
  ext j; simp [add_mul]

/-- Right distributivity of the Hadamard product over vector addition. -/
theorem hadamard_add_right (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y + z) = hadamard x y + hadamard x z := by
  ext j; simp [mul_add]

/-- Left distributivity of the Hadamard product over vector subtraction. -/
theorem hadamard_sub_left (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard (x - y) z = hadamard x z - hadamard y z := by
  ext j; simp [sub_mul]

/-- Right distributivity of the Hadamard product over vector subtraction. -/
theorem hadamard_sub_right (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamard x (y - z) = hadamard x y - hadamard x z := by
  ext j; simp [mul_sub]

/-- Compatibility of the Hadamard product with scalar multiplication on the left. -/
theorem hadamard_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard (c • x) y = c • hadamard x y := by
  ext j; simp [mul_assoc]

/-- Compatibility of the Hadamard product with scalar multiplication on the right. -/
theorem hadamard_smul_right (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamard x (c • y) = c • hadamard x y := by
  ext j; simp [mul_left_comm]

/-- Coordinatewise finite sum distributivity for the Hadamard product. -/
theorem sum_hadamard {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, hadamard (f i) z) = hadamard (∑ i ∈ s, f i) z := by
  ext j
  simp [Finset.sum_mul]

/-- Coordinatewise division `x / y` on `EuclideanSpace ℝ (Fin d)`. -/
def vecDiv (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ x j / y j

/-- Definitional unfolding of `vecDiv`. -/
theorem vecDiv_def (x y : EuclideanSpace ℝ (Fin d)) :
    vecDiv x y = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ x j / y j := rfl

@[simp, grind =]
theorem vecDiv_apply (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecDiv x y j = x j / y j := rfl

/-- Coordinatewise square `x ⊙ x` on `EuclideanSpace ℝ (Fin d)`. -/
def vecSq (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  hadamard x x

/-- Definitional unfolding of `vecSq`. -/
theorem vecSq_def (x : EuclideanSpace ℝ (Fin d)) :
    vecSq x = hadamard x x := rfl

@[simp, grind =]
theorem vecSq_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecSq x j = x j * x j := rfl

/-- Nonnegativity of every coordinate of `vecSq x`. -/
theorem vecSq_apply_nonneg (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ vecSq x j :=
  mul_self_nonneg (x j)

/-- Coordinatewise square root `√x` on `EuclideanSpace ℝ (Fin d)`. -/
def vecSqrt (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ Real.sqrt (x j)

/-- Definitional unfolding of `vecSqrt`. -/
theorem vecSqrt_def (x : EuclideanSpace ℝ (Fin d)) :
    vecSqrt x = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ Real.sqrt (x j) := rfl

@[simp, grind =]
theorem vecSqrt_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecSqrt x j = Real.sqrt (x j) := rfl

/-- Coordinatewise nonnegativity of `vecSqrt x`. -/
theorem vecSqrt_apply_nonneg (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ vecSqrt x j :=
  Real.sqrt_nonneg (x j)

/-- For a vector `v` with nonnegative coordinates, `vecSqrt v ⊙ vecSqrt v = v`. -/
theorem hadamard_vecSqrt_self {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j) :
    hadamard (vecSqrt v) (vecSqrt v) = v := by
  ext j
  simp [Real.mul_self_sqrt (hv j)]

/-- Coordinatewise maximum `max(x, y)` on `EuclideanSpace ℝ (Fin d)`. -/
def vecMax (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ max (x j) (y j)

/-- Definitional unfolding of `vecMax`. -/
theorem vecMax_def (x y : EuclideanSpace ℝ (Fin d)) :
    vecMax x y = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ max (x j) (y j) := rfl

@[simp, grind =]
theorem vecMax_apply (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    vecMax x y j = max (x j) (y j) := rfl

/-- Left upper-bound property of `vecMax`. -/
theorem le_vecMax_left (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    x j ≤ vecMax x y j :=
  le_max_left (x j) (y j)

/-- Right upper-bound property of `vecMax`. -/
theorem le_vecMax_right (x y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    y j ≤ vecMax x y j :=
  le_max_right (x j) (y j)

/-- Coordinatewise reciprocal square root `ϑ(v̂) = 1 / √v̂` on `EuclideanSpace ℝ (Fin d)`. -/
def invSqrt (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ 1 / Real.sqrt (v j)

/-- Definitional unfolding of `invSqrt`. -/
theorem invSqrt_def (v : EuclideanSpace ℝ (Fin d)) :
    invSqrt v = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦ 1 / Real.sqrt (v j) := rfl

@[simp, grind =]
theorem invSqrt_apply (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    invSqrt v j = 1 / Real.sqrt (v j) := rfl

/-- Coordinatewise nonnegativity of `invSqrt v`. -/
theorem invSqrt_apply_nonneg (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 ≤ invSqrt v j :=
  one_div_nonneg.mpr (Real.sqrt_nonneg (v j))

/-- Coordinatewise division by `vecSqrt v` coincides with Hadamard multiplication by
`invSqrt v`. -/
theorem vecDiv_vecSqrt_eq_hadamard_invSqrt (m v : EuclideanSpace ℝ (Fin d)) :
    vecDiv m (vecSqrt v) = hadamard m (invSqrt v) := by
  ext j
  simp only [vecDiv_apply, vecSqrt_apply, hadamard_apply, invSqrt_apply]
  ring

/-- Constant vector `(c, c, ..., c)` in `EuclideanSpace ℝ (Fin d)`. -/
def constVec (d : ℕ) (c : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ c

/-- Definitional unfolding of `constVec`. -/
theorem constVec_def (d : ℕ) (c : ℝ) :
    constVec d c = (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ c := rfl

@[simp, grind =]
theorem constVec_apply (d : ℕ) (c : ℝ) (j : Fin d) :
    constVec d c j = c := rfl

@[simp, grind =]
theorem constVec_zero (d : ℕ) :
    constVec d 0 = 0 := by
  ext j; simp

/-- The `ℓ_∞` (supremum) norm `‖x‖_∞ = max_j |x_j|` on `EuclideanSpace ℝ (Fin d)`, defined as the
canonical `Pi` supremum norm of the underlying coordinate function `Fin d → ℝ`. -/
def linfNorm (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.equiv 2 (Fin d → ℝ) x‖

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm x = ‖WithLp.equiv 2 (Fin d → ℝ) x‖ := rfl

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ linfNorm x :=
  norm_nonneg _

@[simp, grind =]
theorem linfNorm_zero : linfNorm (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  norm_zero

@[simp, grind =]
theorem linfNorm_neg (x : EuclideanSpace ℝ (Fin d)) : linfNorm (-x) = linfNorm x :=
  norm_neg _

/-- Triangle inequality for `linfNorm`. -/
theorem linfNorm_add_le (x y : EuclideanSpace ℝ (Fin d)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y :=
  norm_add_le _ _

/-- Homogeneity of `linfNorm` under scalar multiplication. -/
theorem linfNorm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm (c • x) = |c| * linfNorm x :=
  norm_smul c (WithLp.equiv 2 (Fin d → ℝ) x)

/-- Triangle inequality for `linfNorm` of a finite sum. -/
theorem linfNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin d)) :
    linfNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, linfNorm (f i) := by
  simpa [linfNorm_def] using norm_sum_le s fun i ↦ (f i).ofLp

/-- Every coordinate magnitude `|x j|` is bounded by `linfNorm x`. -/
theorem abs_apply_le_linfNorm (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |x j| ≤ linfNorm x := by
  simpa [linfNorm_def] using norm_le_pi_norm (WithLp.equiv 2 (Fin d → ℝ) x) j

/-- Coordinatewise characterization of `linfNorm x ≤ r` for `0 ≤ r`. -/
theorem linfNorm_le_iff {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 ≤ r) :
    linfNorm x ≤ r ↔ ∀ j : Fin d, |x j| ≤ r := by
  simpa [linfNorm_def, Real.norm_eq_abs] using
    pi_norm_le_iff_of_nonneg (x := (WithLp.equiv 2 (Fin d → ℝ) x)) hr

/-- Coordinatewise square bound `(x j) ^ 2 ≤ linfNorm x ^ 2`. -/
theorem sq_apply_le_linfNorm_sq (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (x j) ^ 2 ≤ linfNorm x ^ 2 := by
  rw [← sq_abs (x j)]
  refine sq_le_sq.mpr ?_
  rw [abs_abs, abs_of_nonneg (linfNorm_nonneg x)]
  exact abs_apply_le_linfNorm x j

/-- For a vector `v` with nonnegative coordinates, `linfNorm (vecSqrt v) ^ 2 = linfNorm v`. -/
theorem linfNorm_vecSqrt_sq {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j) :
    linfNorm (vecSqrt v) ^ 2 = linfNorm v := by
  apply le_antisymm
  · have hle : linfNorm (vecSqrt v) ≤ Real.sqrt (linfNorm v) := by
      rw [linfNorm_le_iff (Real.sqrt_nonneg _)]
      intro j
      rw [vecSqrt_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      have hj := abs_apply_le_linfNorm v j
      rwa [abs_of_nonneg (hv j)] at hj
    calc
      linfNorm (vecSqrt v) ^ 2 ≤ Real.sqrt (linfNorm v) ^ 2 :=
        pow_le_pow_left₀ (linfNorm_nonneg _) hle 2
      _ = linfNorm v := Real.sq_sqrt (linfNorm_nonneg v)
  · rw [linfNorm_le_iff (sq_nonneg _)]
    intro j
    rw [abs_of_nonneg (hv j)]
    have hj := sq_apply_le_linfNorm_sq (vecSqrt v) j
    simpa [vecSqrt_apply, Real.sq_sqrt (hv j)] using hj

/-- Explicit coordinate expansion of the squared Euclidean norm on `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_sq_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  simpa using EuclideanSpace.norm_sq_eq x

/-- Explicit coordinate expansion of the Euclidean inner product on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ j : Fin d, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

/-- Weighted inner product reorganization:
`⟪x, y ⊙ v⟫_ℝ = ⟪x ⊙ √v, y ⊙ √v⟫_ℝ` whenever `v` has nonnegative coordinates. -/
theorem inner_hadamard_eq_inner_vecSqrt {x y v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ j, 0 ≤ v j) :
    ⟪x, hadamard y v⟫_ℝ = ⟪hadamard x (vecSqrt v), hadamard y (vecSqrt v)⟫_ℝ := by
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq : Real.sqrt (v j) * Real.sqrt (v j) = v j := Real.mul_self_sqrt (hv j)
  simp only [hadamard_apply, vecSqrt_apply]
  calc
    x j * (y j * v j) = x j * y j * (Real.sqrt (v j) * Real.sqrt (v j)) := by rw [hsq]; ring
    _ = x j * Real.sqrt (v j) * (y j * Real.sqrt (v j)) := by ring

/-- Euclidean-to-supremum norm bound (`src/convergence_analysis.tex:21`):
`‖x‖ ^ 2 ≤ d * ‖x‖_∞ ^ 2` for every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem norm_sq_le_dim_mul_linfNorm_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 ≤ (d : ℝ) * linfNorm x ^ 2 := by
  rw [norm_sq_eq_sum]
  calc
    ∑ j : Fin d, (x j) ^ 2 ≤ ∑ _j : Fin d, linfNorm x ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ sq_apply_le_linfNorm_sq x j
    _ = (d : ℝ) * linfNorm x ^ 2 := by simp

end VectorOps

/-! ### Finite-sum federated optimization setup (`\label{core-problem}`, `src/method.tex:33-38`) -/

section FiniteSumProblem

variable {m d : ℕ}

/-- The finite-sum global objective function (`\label{core-problem}`, `src/method.tex:35`):
`F(x) = (1 / m) * ∑_{i=1}^m F_i(x)`. -/
def globalObj (F : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, F i x

/-- Definitional unfolding of `globalObj`. -/
theorem globalObj_def (F : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObj F x = (1 / (m : ℝ)) * ∑ i : Fin m, F i x := rfl

/-- The finite-sum global gradient field:
`∇F(x) = (1 / m) • ∑_{i=1}^m ∇F_i(x)`. -/
def globalGrad (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (m : ℝ)) • ∑ i : Fin m, gradF i x

/-- Definitional unfolding of `globalGrad`. -/
theorem globalGrad_def (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    globalGrad gradF x = (1 / (m : ℝ)) • ∑ i : Fin m, gradF i x := rfl

@[simp, grind =]
theorem globalGrad_apply (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    globalGrad gradF x j = (1 / (m : ℝ)) * ∑ i : Fin m, gradF i x j := by
  simp [globalGrad_def, Finset.sum_apply]

/-- Simplification of `globalObj` for identical client objectives. -/
@[simp]
theorem globalObj_const (hm : 0 < m) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObj (fun _ : Fin m ↦ F) x = F x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [globalObj_def]
  simp [hm_ne]

/-- Simplification of `globalGrad` for identical client gradients. -/
@[simp]
theorem globalGrad_const (hm : 0 < m)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    globalGrad (fun _ : Fin m ↦ g) x = g x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext j
  rw [globalGrad_def]
  simp [hm_ne]

/-- Server average `Average_{i ∈ S^t}(u_i)` over the sampled active client set `S^t`
(`src/method.tex:21, 62, 130-131`). -/
def serverAverage (S_t : Finset (Fin m))
    (vec : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (S_t.card : ℝ)) • ∑ i ∈ S_t, vec i

/-- Definitional unfolding of `serverAverage`. -/
theorem serverAverage_def (S_t : Finset (Fin m))
    (vec : Fin m → EuclideanSpace ℝ (Fin d)) :
    serverAverage S_t vec = (1 / (S_t.card : ℝ)) • ∑ i ∈ S_t, vec i := rfl

@[simp, grind =]
theorem serverAverage_univ (vec : Fin m → EuclideanSpace ℝ (Fin d)) :
    serverAverage Finset.univ vec = (1 / (m : ℝ)) • ∑ i : Fin m, vec i := by
  simp [serverAverage_def]

/-- Sum of client gradients equals `m • ∇F(x)` when `m > 0`. -/
theorem sum_gradF_eq_smul_globalGrad (hm : 0 < m)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin m, gradF i x) = (m : ℝ) • globalGrad gradF x := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [globalGrad_def, smul_smul, mul_one_div_cancel hm_ne, one_smul]

/-- The average of `(∇F(x) - ∇F_i(x))` over all clients `i ∈ Fin m` vanishes
(`src/appendix.tex:298`). -/
theorem sum_globalGrad_sub_gradF_eq_zero (hm : 0 < m)
    (gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin m, (globalGrad gradF x - gradF i x)) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    sum_gradF_eq_smul_globalGrad hm, Nat.cast_smul_eq_nsmul, sub_self]

/-- Under Assumption 3.1, if every client objective `F_i` is `L`-smooth
with gradient `gradF i`, then the global objective `globalObj F` is `L`-smooth with gradient
`globalGrad gradF` (`src/appendix.tex:219`). -/
theorem hasLipschitzGrad_globalObj (hm : 0 < m) {L : ℝ}
    {F : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ∀ i : Fin m, TauCeti.HasLipschitzGrad L (F i) (gradF i)) :
    TauCeti.HasLipschitzGrad L (globalObj F) (globalGrad gradF) := by
  have hne : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hL : 0 ≤ L := (hF (Classical.arbitrary (Fin m))).nonneg
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (∑ i : Fin m, F i)
        (∑ i : Fin m, innerSL ℝ (gradF i x)) x :=
      HasFDerivAt.sum fun i _ ↦ (hF i).hasFDerivAt x
    have hconst := hsum.const_smul (1 / (m : ℝ))
    have hfun : (1 / (m : ℝ)) • (∑ i : Fin m, F i) = globalObj F := by
      ext z
      simp [globalObj_def, Finset.sum_apply]
    have hlin : (1 / (m : ℝ)) • ∑ i : Fin m, innerSL ℝ (gradF i x) =
        innerSL ℝ (globalGrad gradF x) := by
      ext v
      simp [globalGrad_def, Finset.mul_sum]
    rwa [hfun, hlin] at hconst
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hm_pos.le), ← Finset.sum_sub_distrib]
    calc
      1 / (m : ℝ) * ‖∑ i : Fin m, (gradF i x - gradF i y)‖
        ≤ 1 / (m : ℝ) * ∑ i : Fin m, ‖gradF i x - gradF i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / (m : ℝ) * ∑ _i : Fin m, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hF i).lipschitz x y) (by positivity)
      _ = L * ‖x - y‖ := by
          simp [inv_mul_cancel_left₀ hm_pos.ne']

/-- If every client gradient satisfies `‖∇F_i(x)‖_∞ ≤ G_g`, then the global gradient satisfies
`‖∇F(x)‖_∞ ≤ G_g` and `‖∇F(x)‖^2 ≤ d * G_g^2` (`src/convergence_analysis.tex:21`). -/
theorem linfNorm_globalGrad_le (hm : 0 < m)
    {gradF : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {G_g : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hbound : ∀ i : Fin m, linfNorm (gradF i x) ≤ G_g) :
    linfNorm (globalGrad gradF x) ≤ G_g ∧
      ‖globalGrad gradF x‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlinf : linfNorm (globalGrad gradF x) ≤ G_g := by
    rw [globalGrad_def, linfNorm_smul, abs_of_nonneg (by positivity)]
    calc
      1 / (m : ℝ) * linfNorm (∑ i : Fin m, gradF i x)
        ≤ 1 / (m : ℝ) * ∑ i : Fin m, linfNorm (gradF i x) :=
          mul_le_mul_of_nonneg_left (linfNorm_sum_le _ _) (by positivity)
      _ ≤ 1 / (m : ℝ) * ∑ _i : Fin m, G_g :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbound i) (by positivity)
      _ = G_g := by simp [inv_mul_cancel_left₀ hm_pos.ne']
  refine ⟨hlinf, ?_⟩
  calc
    ‖globalGrad gradF x‖ ^ 2 ≤ (d : ℝ) * linfNorm (globalGrad gradF x) ^ 2 :=
      norm_sq_le_dim_mul_linfNorm_sq _
    _ ≤ (d : ℝ) * G_g ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (linfNorm_nonneg _) hlinf 2) (Nat.cast_nonneg d)

end FiniteSumProblem

/-! ### Smooth activations and local gradient-correction rules -/

section ActivationsAndCorrections

variable {d : ℕ}

/-- Smooth GeLU cubic-tanh approximation from Table 3 (`\label{activation}`,
`src/appendix.tex:59`):
`GeLU(w) = (w / 2) * (1 + tanh(√(2 / π) * (w + 0.044715 * w^3)))`,
where `tanh(u) = sinh(u) / cosh(u)`. -/
def geluApprox (w : ℝ) : ℝ :=
  let u := Real.sqrt (2 / Real.pi) * (w + (44715 / 1000000 : ℝ) * w ^ 3)
  (w / 2) * (1 + Real.sinh u / Real.cosh u)

/-- Definitional unfolding of `geluApprox`. -/
theorem geluApprox_def (w : ℝ) :
    geluApprox w =
      (w / 2) *
        (1 +
          Real.sinh
              (Real.sqrt (2 / Real.pi) * (w + (44715 / 1000000 : ℝ) * w ^ 3)) /
            Real.cosh
              (Real.sqrt (2 / Real.pi) * (w + (44715 / 1000000 : ℝ) * w ^ 3))) := rfl

@[simp, grind =]
theorem geluApprox_zero : geluApprox 0 = 0 := by
  simp [geluApprox_def]

/-- Smooth SMU activation from Table 3 (`\label{activation}`, `src/appendix.tex:60`) using the
canonical error function `TauCeti.Real.erf`:
`SMU(x) = (1 / 2) * (x + x * erf(μ * x))`. -/
def smuActivation (μ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x + x * TauCeti.Real.erf (μ * x))

/-- Definitional unfolding of `smuActivation`. -/
theorem smuActivation_def (μ x : ℝ) :
    smuActivation μ x = (1 / 2 : ℝ) * (x + x * TauCeti.Real.erf (μ * x)) := rfl

@[simp, grind =]
theorem smuActivation_zero (μ : ℝ) :
    smuActivation μ 0 = 0 := by
  simp [smuActivation_def]

/-- SCAFFOLD variance-reduced local gradient correction (`\label{scaffold}`,
`src/appendix.tex:652-655`):
`g_correct = g_{i,τ}^t + g_a^t - g̅_i^{t-1}`. -/
def scaffoldCorrection (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gLocal + gGlobal - gPrevLocal

/-- Definitional unfolding of `scaffoldCorrection`. -/
theorem scaffoldCorrection_def (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    scaffoldCorrection gLocal gGlobal gPrevLocal = gLocal + gGlobal - gPrevLocal := rfl

/-- FedLADA locally amended update direction (`\label{amended}`, `src/appendix.tex:658-661`):
`g_correct = α • g_{i,τ}^t + (1 - α) • g_a^t`. -/
def fedLADACorrection (α : ℝ) (gLocal gGlobal : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  α • gLocal + (1 - α) • gGlobal

/-- Definitional unfolding of `fedLADACorrection`. -/
theorem fedLADACorrection_def (α : ℝ) (gLocal gGlobal : EuclideanSpace ℝ (Fin d)) :
    fedLADACorrection α gLocal gGlobal = α • gLocal + (1 - α) • gGlobal := rfl

/-- Equivalent residual form of `fedLADACorrection` (`\label{amended}`, `src/appendix.tex:660`):
`α • g_{i,τ}^t + (1 - α) • g_a^t = g_{i,τ}^t + (1 - α) • (g_a^t - g_{i,τ}^t)`. -/
theorem fedLADACorrection_eq_add_one_sub_smul (α : ℝ)
    (gLocal gGlobal : EuclideanSpace ℝ (Fin d)) :
    fedLADACorrection α gLocal gGlobal = gLocal + (1 - α) • (gGlobal - gLocal) := by
  rw [fedLADACorrection_def]
  module

/-- At `α = 1`, `fedLADACorrection` degenerates to the pure local update `gLocal`
(`src/experiments.tex:204`). -/
@[simp, grind =]
theorem fedLADACorrection_one (gLocal gGlobal : EuclideanSpace ℝ (Fin d)) :
    fedLADACorrection 1 gLocal gGlobal = gLocal := by
  simp [fedLADACorrection_def]

/-- Scaled-coefficient SCAFFOLD gradient correction (`\label{add_alpha}`,
`src/appendix.tex:701-704`):
`g_correct = g_{i,τ}^t + α • (g_a^t - g̅_i^{t-1})`. -/
def scaledScaffoldCorrection (α : ℝ) (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  gLocal + α • (gGlobal - gPrevLocal)

/-- Definitional unfolding of `scaledScaffoldCorrection`. -/
theorem scaledScaffoldCorrection_def (α : ℝ)
    (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    scaledScaffoldCorrection α gLocal gGlobal gPrevLocal =
      gLocal + α • (gGlobal - gPrevLocal) := rfl

/-- At `α = 0`, `scaledScaffoldCorrection` reduces to vanilla FedAvg (`src/appendix.tex:725`). -/
@[simp, grind =]
theorem scaledScaffoldCorrection_zero (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    scaledScaffoldCorrection 0 gLocal gGlobal gPrevLocal = gLocal := by
  simp [scaledScaffoldCorrection_def]

/-- At `α = 1`, `scaledScaffoldCorrection` coincides with `scaffoldCorrection`
(`src/appendix.tex:725`). -/
@[simp, grind =]
theorem scaledScaffoldCorrection_one (gLocal gGlobal gPrevLocal : EuclideanSpace ℝ (Fin d)) :
    scaledScaffoldCorrection 1 gLocal gGlobal gPrevLocal =
      scaffoldCorrection gLocal gGlobal gPrevLocal := by
  rw [scaledScaffoldCorrection_def, scaffoldCorrection_def, one_smul, add_sub_assoc]

/-- Exact two-round similarity equivalence for SCAFFOLD (`\label{scaffold_condition}`,
`src/appendix.tex:664-671`):
`g_a^{t+1} - g̅_i^t = g_a^t - g̅_i^{t-1} ↔ g_a^{t+1} - g_a^t = g̅_i^t - g̅_i^{t-1}`. -/
theorem scaffold_similarity_iff (gGlobalNext gGlobal gLocalCurr gLocalPrev :
    EuclideanSpace ℝ (Fin d)) :
    gGlobalNext - gLocalCurr = gGlobal - gLocalPrev ↔
      gGlobalNext - gGlobal = gLocalCurr - gLocalPrev := by
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor <;> intro h <;> (rw [h]; abel)

end ActivationsAndCorrections

/-! ### Assumptions 3.1–3.4 (`src/convergence_analysis.tex:4-21`) -/

section Assumptions

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace Gradient

variable {d m : ℕ}

/-- The finite-sum global objective `globalObj F_loc` has gradient `globalGrad gradF_loc x`
whenever each local objective `F_loc i` has gradient `gradF_loc i x` at `x`. -/
theorem hasGradientAt_globalObj
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hGrad : ∀ i : Fin m, HasGradientAt (F_loc i) (gradF_loc i x) x) :
    HasGradientAt (globalObj F_loc) (globalGrad gradF_loc x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, globalGrad_def, map_smul, map_sum]
  exact (HasFDerivAt.fun_sum fun i _ ↦ (hGrad i).hasFDerivAt).const_smul (1 / (m : ℝ))

/-- Smoothness assumption (`\label{smoothness}`, `src/convergence_analysis.tex:4-7`):
each local objective `F_i` is differentiable with gradient `∇F_i = gradF_loc i` and is
$L$-smooth (`‖∇F_i(x) - ∇F_i(y)‖ ≤ L * ‖x - y‖` for all `x, y ∈ ℝ^d`). -/
structure AssumptionSmoothness
    (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (L : ℝ) : Prop where
  /-- Non-negativity of the smoothness constant `L ≥ 0`. -/
  L_nonneg : 0 ≤ L
  /-- Each local function `F_loc i` has gradient `gradF_loc i x` at every `x`. -/
  hasGrad : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    HasGradientAt (F_loc i) (gradF_loc i x) x
  /-- Each local gradient `gradF_loc i` is $L$-Lipschitz. -/
  lipschitz : ∀ (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)),
    ‖gradF_loc i x - gradF_loc i y‖ ≤ L * ‖x - y‖

/-- Under `AssumptionSmoothness`, each local pair `(F_loc i, gradF_loc i)` satisfies the
canonical `TauCeti.HasLipschitzGrad L` predicate. -/
theorem AssumptionSmoothness.hasLipschitzGrad_local
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (h : AssumptionSmoothness F_loc gradF_loc L) (i : Fin m) :
    TauCeti.HasLipschitzGrad L (F_loc i) (gradF_loc i) :=
  ⟨h.L_nonneg, fun x ↦ (h.hasGrad i x).hasFDerivAt, h.lipschitz i⟩

/-- Under `AssumptionSmoothness`, each local function `F_loc i` satisfies the quadratic
smoothness upper bound via `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`. -/
theorem AssumptionSmoothness.local_descent_le
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (h : AssumptionSmoothness F_loc gradF_loc L)
    (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)) :
    F_loc i y ≤ F_loc i x + ⟪gradF_loc i x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  (h.hasLipschitzGrad_local i).apply_le_add_inner_add_div_norm_sq x y

/-- Under `AssumptionSmoothness` with `m > 0`, the global objective `globalObj F_loc`
satisfies `TauCeti.HasLipschitzGrad L (globalObj F_loc) (globalGrad gradF_loc)`. -/
theorem AssumptionSmoothness.hasLipschitzGrad_globalObj
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hm : 0 < m) (h : AssumptionSmoothness F_loc gradF_loc L) :
    TauCeti.HasLipschitzGrad L (globalObj F_loc) (globalGrad gradF_loc) :=
  Papers.arxiv_2308_00522.hasLipschitzGrad_globalObj hm h.hasLipschitzGrad_local

/-- Under `AssumptionSmoothness` with `m > 0`, the global gradient `globalGrad` is
$L$-Lipschitz. -/
theorem AssumptionSmoothness.lipschitz_globalGrad
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hm : 0 < m) (h : AssumptionSmoothness F_loc gradF_loc L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖globalGrad gradF_loc x - globalGrad gradF_loc y‖ ≤ L * ‖x - y‖ :=
  (h.hasLipschitzGrad_globalObj hm).lipschitz x y

/-- Under `AssumptionSmoothness` with `m > 0`, the global objective `globalObj F_loc`
satisfies the $L$-smooth quadratic descent inequality (`src/appendix.tex:218-219`, step (a)). -/
theorem AssumptionSmoothness.global_descent_le
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hm : 0 < m) (h : AssumptionSmoothness F_loc gradF_loc L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    globalObj F_loc y ≤
      globalObj F_loc x + ⟪globalGrad gradF_loc x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  (h.hasLipschitzGrad_globalObj hm).apply_le_add_inner_add_div_norm_sq x y

/-- Unbiasedness and bounded local variance assumption (`\label{bounded_stochastic_gradient_I}`,
`src/convergence_analysis.tex:8-11`):
on a probability space `(Ω, μ)`, the jointly measurable mini-batch stochastic gradient
estimator `g_est i x` is an unbiased estimator of `gradF_loc i x` with variance bounded by
`σ_l^2`. -/
structure AssumptionBoundedStochGrad1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (σ_l : ℝ) : Prop where
  /-- Non-negativity of `σ_l`. -/
  σ_l_nonneg : 0 ≤ σ_l
  /-- Joint measurability of `(x, ω) ↦ g_est i x ω`. -/
  meas : ∀ i : Fin m, Measurable (Function.uncurry (g_est i))
  /-- Bochner integrability of the stochastic gradient estimator. -/
  integrable : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), Integrable (g_est i x) μ
  /-- Integrability of the squared stochastic gradient error. -/
  integrable_sq : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    Integrable (fun ω ↦ ‖g_est i x ω - gradF_loc i x‖ ^ 2) μ
  /-- Unbiasedness: `𝔼[g_i(x, ε_i)] = ∇F_i(x)`. -/
  unbiased : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    ∫ ω, g_est i x ω ∂μ = gradF_loc i x
  /-- Bounded variance: `𝔼‖g_i(x, ε_i) - ∇F_i(x)‖^2 ≤ σ_l^2`. -/
  variance_le : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    ∫ ω, ‖g_est i x ω - gradF_loc i x‖ ^ 2 ∂μ ≤ σ_l ^ 2

/-- Coordinatewise bounded gradient assumption (`\label{bounded_stochastic_gradient_II}`,
`src/convergence_analysis.tex:12-15, 21`):
each coordinate of the stochastic gradient and local gradient is bounded by `G_g` in `ℓ_∞` norm:
`‖g_i(x, ε_i)‖_∞ ≤ G_g` and `‖∇F_i(x)‖_∞ ≤ G_g`. -/
structure AssumptionBoundedStochGrad2
    {Ω : Type*}
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (G_g : ℝ) : Prop where
  /-- Non-negativity of `G_g`. -/
  G_g_nonneg : 0 ≤ G_g
  /-- Coordinatewise `ℓ_∞` bound on stochastic gradients. -/
  stoch_linf_le : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω),
    linfNorm (g_est i x ω) ≤ G_g
  /-- Coordinatewise `ℓ_∞` bound on local gradients (`src/convergence_analysis.tex:21`). -/
  local_linf_le : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    linfNorm (gradF_loc i x) ≤ G_g

/-- Under `AssumptionBoundedStochGrad2` with `m > 0`, the global gradient satisfies
`‖∇F(x)‖_∞ ≤ G_g` and `‖∇F(x)‖^2 ≤ d * G_g^2` (`src/convergence_analysis.tex:21`). -/
theorem AssumptionBoundedStochGrad2.globalGrad_bounds
    {Ω : Type*} (hm : 0 < m)
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_est : Fin m → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {G_g : ℝ} (h : AssumptionBoundedStochGrad2 gradF_loc g_est G_g)
    (x : EuclideanSpace ℝ (Fin d)) :
    linfNorm (globalGrad gradF_loc x) ≤ G_g ∧
      ‖globalGrad gradF_loc x‖ ^ 2 ≤ (d : ℝ) * G_g ^ 2 :=
  linfNorm_globalGrad_le hm fun i ↦ h.local_linf_le i x

/-- Bounded gradient heterogeneity assumption (`\label{bounded_heterogeneity}`,
`src/convergence_analysis.tex:16-19`):
the gradient dissimilarity between each local client `i` and the global objective is bounded:
`‖∇F_i(x) - ∇F(x)‖^2 ≤ σ_g^2` for all `x ∈ ℝ^d`. -/
structure AssumptionBoundedHeterogeneity
    (gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ_g : ℝ) : Prop where
  /-- Non-negativity of `σ_g`. -/
  σ_g_nonneg : 0 ≤ σ_g
  /-- Squared Euclidean norm bound on local-global gradient dissimilarity. -/
  heterogeneity_le : ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    ‖gradF_loc i x - globalGrad gradF_loc x‖ ^ 2 ≤ σ_g ^ 2

/-- Local full-gradient squared norm bound (`src/appendix.tex:509-510`):
if `‖∇F_i(x) - ∇F(x)‖^2 ≤ σ_g^2` and `‖∇F(x)‖^2 ≤ σ_u^2`, then
`‖∇F_i(x)‖^2 ≤ 2 * (σ_g^2 + σ_u^2)`. -/
theorem norm_gradF_loc_sq_le_two_mul
    {gradF_loc : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ_g σ_u : ℝ} (hHet : AssumptionBoundedHeterogeneity gradF_loc σ_g)
    {x : EuclideanSpace ℝ (Fin d)} (hGlob : ‖globalGrad gradF_loc x‖ ^ 2 ≤ σ_u ^ 2)
    (i : Fin m) :
    ‖gradF_loc i x‖ ^ 2 ≤ 2 * (σ_g ^ 2 + σ_u ^ 2) := by
  have h1 :
      ‖gradF_loc i x‖ ^ 2 ≤
        2 * ‖gradF_loc i x - globalGrad gradF_loc x‖ ^ 2 +
          2 * ‖globalGrad gradF_loc x‖ ^ 2 := by
    have h2 :
        ‖gradF_loc i x‖ ^ 2 ≤
          (1 + 1 : ℝ) * ‖gradF_loc i x - globalGrad gradF_loc x‖ ^ 2 +
            (1 + 1 / (1 : ℝ)) * ‖globalGrad gradF_loc x‖ ^ 2 := by
      have hid : gradF_loc i x =
          (gradF_loc i x - globalGrad gradF_loc x) + globalGrad gradF_loc x := by abel
      conv_lhs => rw [hid]
      rw [norm_add_sq_real]
      have hcs := real_inner_le_norm (gradF_loc i x - globalGrad gradF_loc x)
        (globalGrad gradF_loc x)
      nlinarith [sq_nonneg (‖gradF_loc i x - globalGrad gradF_loc x‖ -
        ‖globalGrad gradF_loc x‖)]
    linarith
  have h2 := hHet.heterogeneity_le i x
  linarith

end Assumptions

/-! ### Optimizer State and Hyperparameter Structures (`src/method.tex:71-80, 106-148`) -/

section OptimizerStructures

/-- State of a general adaptive optimizer (`src/method.tex:71-80`, Eq. (2)):
parameter vector `x`, first-order momentum `m`, second-order momentum `v`, and mapped
second-order accumulator `vHat`. -/
@[ext]
structure AdaptiveState (d : ℕ) where
  /-- Model parameter vector `x_t ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- First-order momentum `m_t ∈ ℝ^d`. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Second-order momentum `v_t ∈ ℝ^d`. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Historical mapped second-order accumulator `v̂_t ∈ ℝ^d`. -/
  vHat : EuclideanSpace ℝ (Fin d)

/-- Hyperparameters of the FedLADA algorithm (Algorithm 3,
`src/method.tex:111`):
local learning rate `η_l`, global learning rate `η_g`, local interval `K`, initial second-order
floor `ε_v`, amended weight `α`, first-order momentum weight `β₁`, and second-order momentum
weight `β₂`. -/
@[ext]
structure FedLADAParams where
  /-- Local learning rate `η_l`. -/
  η_l : ℝ
  /-- Global learning rate `η_g`. -/
  η_g : ℝ
  /-- Number of local training iterations `K` per communication round. -/
  K : ℕ
  /-- Second-order momentum initialization floor `ε_v` (with `v̂^0 = ε_v^2`). -/
  ε_v : ℝ
  /-- Amended weight `α ∈ (0, 1]`. -/
  α : ℝ
  /-- First-order momentum decay parameter `β₁ ∈ [0, 1)`. -/
  β₁ : ℝ
  /-- Second-order momentum decay parameter `β₂ ∈ [0, 1)`. -/
  β₂ : ℝ

/-- Effective global learning rate `η = K * η_g` (`src/appendix.tex:214`). -/
def FedLADAParams.effLR (cfg : FedLADAParams) : ℝ :=
  (cfg.K : ℝ) * cfg.η_g

/-- Definitional unfolding of `FedLADAParams.effLR`. -/
theorem FedLADAParams.effLR_def (cfg : FedLADAParams) :
    cfg.effLR = (cfg.K : ℝ) * cfg.η_g := rfl

/-- Local client state `(x_{i,τ}^t, m_{i,τ}^t, v_{i,τ}^t, v̂_{i,τ}^t)` in Algorithm 3
(`\label{algorithm_fedLada}`, `src/method.tex:119-126`). -/
@[ext]
structure FedLADALocalState (d : ℕ) where
  /-- Local model parameter `x_{i,τ}^t ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Local restarted first-order momentum `m_{i,τ}^t ∈ ℝ^d`. -/
  m : EuclideanSpace ℝ (Fin d)
  /-- Local second-order momentum `v_{i,τ}^t ∈ ℝ^d`. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Local AMSGrad historical maximum second-order momentum `v̂_{i,τ}^t ∈ ℝ^d`. -/
  vHat : EuclideanSpace ℝ (Fin d)

/-- Preconditioner vector `ϑ_{i,τ}^t = 1 / √v̂_{i,τ}^t` in Algorithm 3 (`src/method.tex:125`). -/
def FedLADALocalState.vartheta {d : ℕ} (st : FedLADALocalState d) :
    EuclideanSpace ℝ (Fin d) :=
  invSqrt st.vHat

/-- Definitional unfolding of `FedLADALocalState.vartheta`. -/
theorem FedLADALocalState.vartheta_def {d : ℕ} (st : FedLADALocalState d) :
    st.vartheta = invSqrt st.vHat := rfl

@[simp, grind =]
theorem FedLADALocalState.vartheta_apply {d : ℕ} (st : FedLADALocalState d) (j : Fin d) :
    st.vartheta j = 1 / Real.sqrt (st.vHat j) := rfl

/-- Global server state `(x^t, v^t, g_a^t, x^{t-1})` of FedLADA at communication round `t`
(`\label{algorithm_fedLada}`, `src/method.tex:111-133`, `src/appendix.tex:194`). -/
@[ext]
structure FedLADAGlobalState (d : ℕ) where
  /-- Global model parameters `x^t ∈ ℝ^d`. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Global averaged second-order momentum `v^t ∈ ℝ^d`. -/
  v : EuclideanSpace ℝ (Fin d)
  /-- Global average offset estimation `g_a^t ∈ ℝ^d`. -/
  g_a : EuclideanSpace ℝ (Fin d)
  /-- Previous global model parameters `x^{t-1} ∈ ℝ^d` (with `x^{-1} = x^0`). -/
  xPrev : EuclideanSpace ℝ (Fin d)

/-- Auxiliary sequence vector `z^t = (1 / α) • x^t - ((1 - α) / α) • x^{t-1}`
(`src/convergence_analysis.tex:40`, `src/appendix.tex:194`). -/
def FedLADAGlobalState.z {d : ℕ} (cfg : FedLADAParams) (st : FedLADAGlobalState d) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / cfg.α) • st.x - ((1 - cfg.α) / cfg.α) • st.xPrev

/-- Definitional unfolding of `FedLADAGlobalState.z`. -/
theorem FedLADAGlobalState.z_def {d : ℕ} (cfg : FedLADAParams) (st : FedLADAGlobalState d) :
    st.z cfg = (1 / cfg.α) • st.x - ((1 - cfg.α) / cfg.α) • st.xPrev := rfl

end OptimizerStructures

/-! ### Theorem 3.5 Convergence Constants (`src/convergence_analysis.tex:42-50`) -/

section ConvergenceConstants

/-- Constant `C = (1 / 2) * (1 - β₁ / ((1 - β₁) * K))` (`src/convergence_analysis.tex:44`;
denoted `C₄` in `src/appendix.tex:589`). -/
def constC (β₁ : ℝ) (K : ℕ) : ℝ :=
  (1 / 2) * (1 - β₁ / ((1 - β₁) * (K : ℝ)))

/-- Definitional unfolding of `constC`. -/
theorem constC_def (β₁ : ℝ) (K : ℕ) :
    constC β₁ K = (1 / 2) * (1 - β₁ / ((1 - β₁) * (K : ℝ))) := rfl

/-- Positivity of `constC β₁ K` when `β₁ < 1`, `0 < K`, and `β₁ < (1 - β₁) * K`. -/
theorem constC_pos {β₁ : ℝ} {K : ℕ} (hβ1 : β₁ < 1) (hK_pos : 0 < K)
    (hK : β₁ < (1 - β₁) * (K : ℝ)) :
    0 < constC β₁ K := by
  rw [constC_def]
  have hden : 0 < (1 - β₁) * (K : ℝ) :=
    mul_pos (sub_pos.mpr hβ1) (Nat.cast_pos.mpr hK_pos)
  have hdiv : β₁ / ((1 - β₁) * (K : ℝ)) < 1 := (div_lt_one hden).mpr hK
  linarith

/-- Upper bound `constC β₁ K ≤ 1 / 2` when `0 ≤ β₁ < 1`. -/
theorem constC_le_half {β₁ : ℝ} {K : ℕ} (hβ0 : 0 ≤ β₁) (hβ1 : β₁ < 1) :
    constC β₁ K ≤ 1 / 2 := by
  rw [constC_def]
  have hden : 0 ≤ (1 - β₁) * (K : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hβ1.le) (Nat.cast_nonneg K)
  have hnonneg : 0 ≤ β₁ / ((1 - β₁) * (K : ℝ)) := div_nonneg hβ0 hden
  linarith

/-- Effective descent constant `C_eff`: `constC β₁ K` when `S = m` (full participation)
and `constC β₁ K / 2` when `S ≠ m` (partial participation). -/
def constC_eff (β₁ : ℝ) (K m S : ℕ) : ℝ :=
  if S = m then constC β₁ K else constC β₁ K / 2

/-- Definitional unfolding of `constC_eff`. -/
theorem constC_eff_def (β₁ : ℝ) (K m S : ℕ) :
    constC_eff β₁ K m S = if S = m then constC β₁ K else constC β₁ K / 2 := rfl

@[simp, grind =]
theorem constC_eff_self (β₁ : ℝ) (K m : ℕ) :
    constC_eff β₁ K m m = constC β₁ K := by
  simp [constC_eff_def]

/-- Positivity of `constC_eff` whenever `constC β₁ K > 0`. -/
theorem constC_eff_pos {β₁ : ℝ} {K m S : ℕ} (hC : 0 < constC β₁ K) :
    0 < constC_eff β₁ K m S := by
  rw [constC_eff_def]
  split_ifs <;> linarith

/-- Constant `C₁ = α * (1 + a) * (1 + 1 / a) / (1 + a - β₁)`
(`src/convergence_analysis.tex:50`, `src/appendix.tex:437, 453`). -/
def constC1 (α β₁ a : ℝ) : ℝ :=
  α * (1 + a) * (1 + 1 / a) / (1 + a - β₁)

/-- Definitional unfolding of `constC1`. -/
theorem constC1_def (α β₁ a : ℝ) :
    constC1 α β₁ a = α * (1 + a) * (1 + 1 / a) / (1 + a - β₁) := rfl

/-- Constant `C₂ = 6 * (1 - α) * (1 + 1 / a) * K * G_ϑ^2`
(`src/convergence_analysis.tex:50`, `src/appendix.tex:453`). -/
def constC2 (α a : ℝ) (K : ℕ) (G_ϑ : ℝ) : ℝ :=
  6 * (1 - α) * (1 + 1 / a) * (K : ℝ) * G_ϑ ^ 2

/-- Definitional unfolding of `constC2`. -/
theorem constC2_def (α a : ℝ) (K : ℕ) (G_ϑ : ℝ) :
    constC2 α a K G_ϑ = 6 * (1 - α) * (1 + 1 / a) * (K : ℝ) * G_ϑ ^ 2 := rfl

/-- Repaired constant `C_{2,\mathrm{repaired}} = 6 * (1 - α) * (1 + 1 / a) * K`:
drops the spurious `G_ϑ^2` factor arising from `src/appendix.tex:364` because Algorithm 3
(`src/method.tex:126`) does not precondition `(1 - α) g_a^t` by `ϑ_{i,τ}^t`. -/
def constC2_repaired (α a : ℝ) (K : ℕ) : ℝ :=
  6 * (1 - α) * (1 + 1 / a) * (K : ℝ)

/-- Definitional unfolding of `constC2_repaired`. -/
theorem constC2_repaired_def (α a : ℝ) (K : ℕ) :
    constC2_repaired α a K = 6 * (1 - α) * (1 + 1 / a) * (K : ℝ) := rfl

/-- Comparison `constC2_repaired α a K ≤ constC2 α a K G_ϑ` whenever `1 ≤ G_ϑ`, `α ≤ 1`,
and `0 < a`. -/
theorem constC2_repaired_le_constC2 {α a G_ϑ : ℝ} {K : ℕ}
    (hα : α ≤ 1) (ha : 0 < a) (hGϑ : 1 ≤ G_ϑ) :
    constC2_repaired α a K ≤ constC2 α a K G_ϑ := by
  rw [constC2_repaired_def, constC2_def]
  have hcoeff : 0 ≤ 6 * (1 - α) * (1 + 1 / a) * (K : ℝ) := by
    have : 0 ≤ 1 - α := sub_nonneg.mpr hα
    positivity
  have hsq : 1 ≤ G_ϑ ^ 2 := by nlinarith
  nlinarith

/-- Constant `C₃ = 24 * (1 - β₁) * K * G_ϑ^2 * C₁`
(`src/convergence_analysis.tex:50`, `src/appendix.tex:453`). -/
def constC3 (α β₁ a : ℝ) (K : ℕ) (G_ϑ : ℝ) : ℝ :=
  24 * (1 - β₁) * (K : ℝ) * G_ϑ ^ 2 * constC1 α β₁ a

/-- Definitional unfolding of `constC3`. -/
theorem constC3_def (α β₁ a : ℝ) (K : ℕ) (G_ϑ : ℝ) :
    constC3 α β₁ a K G_ϑ = 24 * (1 - β₁) * (K : ℝ) * G_ϑ ^ 2 * constC1 α β₁ a := rfl

/-- Combined gradient variance constant `σ^2 = σ_l^2 + σ_g^2 + σ_u^2`
(`src/convergence_analysis.tex:50`, `src/appendix.tex:388`). -/
def constSigmaSq (σ_l σ_g σ_u : ℝ) : ℝ :=
  σ_l ^ 2 + σ_g ^ 2 + σ_u ^ 2

/-- Definitional unfolding of `constSigmaSq`. -/
theorem constSigmaSq_def (σ_l σ_g σ_u : ℝ) :
    constSigmaSq σ_l σ_g σ_u = σ_l ^ 2 + σ_g ^ 2 + σ_u ^ 2 := rfl

/-- Partial-participation variance multiplier `(m - S) / (S * (m - 1))` (and `0` when
`m ≤ 1`), arising from uniform subset sampling without replacement (`src/appendix.tex:266`). -/
def partialRatio (m S : ℕ) : ℝ :=
  if m ≤ 1 then 0 else ((m : ℝ) - (S : ℝ)) / ((S : ℝ) * ((m : ℝ) - 1))

/-- Definitional unfolding of `partialRatio`. -/
theorem partialRatio_def (m S : ℕ) :
    partialRatio m S =
      if m ≤ 1 then 0 else ((m : ℝ) - (S : ℝ)) / ((S : ℝ) * ((m : ℝ) - 1)) := rfl

@[simp, grind =]
theorem partialRatio_self (m : ℕ) : partialRatio m m = 0 := by
  rw [partialRatio_def]
  split_ifs <;> simp

/-- Nonnegativity of `partialRatio m S` whenever `S ≤ m`. -/
theorem partialRatio_nonneg {m S : ℕ} (hSm : S ≤ m) : 0 ≤ partialRatio m S := by
  rw [partialRatio_def]
  split_ifs with hm1
  · exact le_rfl
  · have hm_gt : 1 < m := Nat.lt_of_not_ge hm1
    have h1 : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm_gt
    have hle : (S : ℝ) ≤ m := Nat.cast_le.mpr hSm
    have hnum : 0 ≤ (m : ℝ) - (S : ℝ) := sub_nonneg.mpr hle
    have hden : 0 ≤ (S : ℝ) * ((m : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg S) (by linarith)
    exact div_nonneg hnum hden

/-- Constant `G_c` as printed in Theorem 3.5 (`src/convergence_analysis.tex:50`):
`2 * G_g^4 / ε_v^4 + 2 * β₁^2 * G_ϑ^2 * σ_l^2 / (S * K) + 4 * G_ϑ^2 * (σ_g^2 + σ_u^2)`. -/
def constGc (S K : ℕ) (β₁ G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) : ℝ :=
  2 * G_g ^ 4 / ε_v ^ 4 +
    2 * β₁ ^ 2 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
    4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2)

/-- Definitional unfolding of `constGc`. -/
theorem constGc_def (S K : ℕ) (β₁ G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) :
    constGc S K β₁ G_g ε_v G_ϑ σ_l σ_g σ_u =
      2 * G_g ^ 4 / ε_v ^ 4 +
        2 * β₁ ^ 2 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
        4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := rfl

/-- Dimension-indexed constant `G_c(d)` from Appendix B.2
(`src/appendix.tex:522, 531, 602`), retaining `d` in the first term. -/
def constGc_appendix (d S K : ℕ) (β₁ G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) : ℝ :=
  2 * (d : ℝ) * G_g ^ 4 / ε_v ^ 4 +
    2 * β₁ ^ 2 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
    4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2)

/-- Definitional unfolding of `constGc_appendix`. -/
theorem constGc_appendix_def (d S K : ℕ) (β₁ G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) :
    constGc_appendix d S K β₁ G_g ε_v G_ϑ σ_l σ_g σ_u =
      2 * (d : ℝ) * G_g ^ 4 / ε_v ^ 4 +
        2 * β₁ ^ 2 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
        4 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := rfl

@[simp]
theorem constGc_appendix_one (S K : ℕ) (β₁ G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) :
    constGc_appendix 1 S K β₁ G_g ε_v G_ϑ σ_l σ_g σ_u =
      constGc S K β₁ G_g ε_v G_ϑ σ_l σ_g σ_u := by
  simp [constGc_appendix, constGc]

/-- Repaired `G_c` constant (`src/convergence_analysis.tex:50`, `src/appendix.tex:518-531`):
retains the dimension factor `d` on `2 * d * G_g^4 / ε_v^4`, the true EMA local stochastic
variance `4 * G_ϑ^2 * σ_l^2 / (S * K)` (which does not vanish at `β₁ = 0`), and the outer
factor `2` from splitting `‖d_0 + δ_ϑ‖^2 ≤ 2‖d_0‖^2 + 2‖δ_ϑ‖^2`. -/
def constGc_repaired (d S K : ℕ) (G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) : ℝ :=
  2 * (d : ℝ) * G_g ^ 4 / ε_v ^ 4 +
    4 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
    8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2)

/-- Definitional unfolding of `constGc_repaired`. -/
theorem constGc_repaired_def (d S K : ℕ) (G_g ε_v G_ϑ σ_l σ_g σ_u : ℝ) :
    constGc_repaired d S K G_g ε_v G_ϑ σ_l σ_g σ_u =
      2 * (d : ℝ) * G_g ^ 4 / ε_v ^ 4 +
        4 * G_ϑ ^ 2 * σ_l ^ 2 / ((S : ℝ) * (K : ℝ)) +
        8 * G_ϑ ^ 2 * (σ_g ^ 2 + σ_u ^ 2) := rfl

/-- Residual term `Ψ` as literally printed in Theorem 3.5 (`src/convergence_analysis.tex:46-49`,
with `G_ϑ` in the denominator and `constGc`). -/
def constPsi_stated (cfg : FedLADAParams) (d S T : ℕ)
    (L G_g G_ϑ σ_l σ_g σ_u a : ℝ) : ℝ :=
  let C := constC cfg.β₁ cfg.K
  let C2 := constC2 cfg.α a cfg.K G_ϑ
  let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
  let Gc := constGc S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  let σ2 := constSigmaSq σ_l σ_g σ_u
  (cfg.effLR * cfg.η_l) *
      (2 * cfg.β₁ ^ 2 * G_ϑ * L * σ_l ^ 2 / (C * (S : ℝ) * (cfg.K : ℝ)) +
        (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * G_ϑ * (T : ℝ))) +
    (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * G_ϑ * (T : ℝ)) +
    cfg.η_l ^ 2 * (L ^ 2 * C2 * Gc / C + L ^ 2 * C3 * σ2 / C) +
    (cfg.effLR * cfg.η_l) ^ 2 * ((1 - cfg.α) ^ 2 * L ^ 2 * Gc / (cfg.α ^ 2 * C))

/-- Definitional unfolding of `constPsi_stated`. -/
theorem constPsi_stated_def (cfg : FedLADAParams) (d S T : ℕ)
    (L G_g G_ϑ σ_l σ_g σ_u a : ℝ) :
    constPsi_stated cfg d S T L G_g G_ϑ σ_l σ_g σ_u a =
      let C := constC cfg.β₁ cfg.K
      let C2 := constC2 cfg.α a cfg.K G_ϑ
      let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
      let Gc := constGc S cfg.K cfg.β₁ G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
      let σ2 := constSigmaSq σ_l σ_g σ_u
      (cfg.effLR * cfg.η_l) *
          (2 * cfg.β₁ ^ 2 * G_ϑ * L * σ_l ^ 2 / (C * (S : ℝ) * (cfg.K : ℝ)) +
            (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * G_ϑ * (T : ℝ))) +
        (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * G_ϑ * (T : ℝ)) +
        cfg.η_l ^ 2 * (L ^ 2 * C2 * Gc / C + L ^ 2 * C3 * σ2 / C) +
        (cfg.effLR * cfg.η_l) ^ 2 * ((1 - cfg.α) ^ 2 * L ^ 2 * Gc / (cfg.α ^ 2 * C)) := rfl

/-- Repaired residual term `Ψ_repaired` for Theorem 3.5 under full participation (`S = m`) or
deterministic homogeneous clients (`σ_g = σ_l = 0`): uses `C * ϑ_min` in the descent denominator,
`constC2_repaired` (removing the spurious `G_ϑ^2` factor from `src/appendix.tex:364`), and
`constGc_repaired` (removing the spurious `β₁^2` factor and retaining dimension `d` and outer
factor `2`). -/
def constPsi_repaired (cfg : FedLADAParams) (d S T : ℕ)
    (L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ) : ℝ :=
  let C := constC cfg.β₁ cfg.K
  let C2 := constC2_repaired cfg.α a cfg.K
  let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
  let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  let σ2 := constSigmaSq σ_l σ_g σ_u
  (cfg.effLR * cfg.η_l) *
      (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min * (S : ℝ) * (cfg.K : ℝ)) +
        (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * ϑ_min * (T : ℝ))) +
    (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min * (T : ℝ)) +
    cfg.η_l ^ 2 *
      ((1 + μ) * G_ϑ * L ^ 2 * C2 * Gc / (2 * C * ϑ_min) +
        (1 + μ) * G_ϑ * L ^ 2 * C3 * σ2 / (2 * C * ϑ_min)) +
    (cfg.effLR * cfg.η_l) ^ 2 *
      ((1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc / (2 * cfg.α ^ 2 * C * ϑ_min))

/-- Definitional unfolding of `constPsi_repaired`. -/
theorem constPsi_repaired_def (cfg : FedLADAParams) (d S T : ℕ)
    (L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ) :
    constPsi_repaired cfg d S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ =
      let C := constC cfg.β₁ cfg.K
      let C2 := constC2_repaired cfg.α a cfg.K
      let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
      let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
      let σ2 := constSigmaSq σ_l σ_g σ_u
      (cfg.effLR * cfg.η_l) *
          (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C * ϑ_min * (S : ℝ) * (cfg.K : ℝ)) +
            (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C * ϑ_min * (T : ℝ))) +
        (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C * ϑ_min * (T : ℝ)) +
        cfg.η_l ^ 2 *
          ((1 + μ) * G_ϑ * L ^ 2 * C2 * Gc / (2 * C * ϑ_min) +
            (1 + μ) * G_ϑ * L ^ 2 * C3 * σ2 / (2 * C * ϑ_min)) +
        (cfg.effLR * cfg.η_l) ^ 2 *
          ((1 + 1 / μ) * (1 - cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc /
            (2 * cfg.α ^ 2 * C * ϑ_min)) := rfl

/-- Repaired residual term `Ψ_partial` for general partial participation `1 ≤ S ≤ m`: uses
`C_eff = constC_eff cfg.β₁ cfg.K m S`, `constC2_repaired`, and retains explicit `partialRatio m S`
heterogeneity and drift residuals (which vanish identically when `S = m`, reducing to
`constPsi_repaired`). -/
def constPsi_partial (cfg : FedLADAParams) (d m S T : ℕ)
    (L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ) : ℝ :=
  let C_eff := constC_eff cfg.β₁ cfg.K m S
  let C2 := constC2_repaired cfg.α a cfg.K
  let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
  let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
  let σ2 := constSigmaSq σ_l σ_g σ_u
  let η_eff := cfg.effLR * cfg.η_l
  let pRatio := partialRatio m S
  let B_coef :=
    cfg.η_l ^ 2 * ((1 + μ) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2)) +
      η_eff ^ 2 * ((1 + 1 / μ) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
  η_eff *
      (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min * (S : ℝ) * (cfg.K : ℝ)) +
        (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C_eff * ϑ_min * (T : ℝ))) +
    (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C_eff * ϑ_min * (T : ℝ)) +
    (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef / (C_eff * ϑ_min) +
    18 * L * G_ϑ ^ 2 * η_eff * pRatio * σ_g ^ 2 / (C_eff * ϑ_min)

/-- Definitional unfolding of `constPsi_partial`. -/
theorem constPsi_partial_def (cfg : FedLADAParams) (d m S T : ℕ)
    (L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ) :
    constPsi_partial cfg d m S T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ =
      let C_eff := constC_eff cfg.β₁ cfg.K m S
      let C2 := constC2_repaired cfg.α a cfg.K
      let C3 := constC3 cfg.α cfg.β₁ a cfg.K G_ϑ
      let Gc := constGc_repaired d S cfg.K G_g cfg.ε_v G_ϑ σ_l σ_g σ_u
      let σ2 := constSigmaSq σ_l σ_g σ_u
      let η_eff := cfg.effLR * cfg.η_l
      let pRatio := partialRatio m S
      let B_coef :=
        cfg.η_l ^ 2 * ((1 + μ) * G_ϑ * L ^ 2 * (C2 * Gc + C3 * σ2)) +
          η_eff ^ 2 * ((1 + 1 / μ) * ((1 - cfg.α) / cfg.α) ^ 2 * G_ϑ * L ^ 2 * Gc)
      η_eff *
          (2 * G_ϑ ^ 2 * L * σ_l ^ 2 / (C_eff * ϑ_min * (S : ℝ) * (cfg.K : ℝ)) +
            (d : ℝ) * G_g ^ 4 * L / (cfg.ε_v ^ 4 * C_eff * ϑ_min * (T : ℝ))) +
        (d : ℝ) * G_g ^ 4 / (2 * cfg.ε_v ^ 3 * C_eff * ϑ_min * (T : ℝ)) +
        (1 / 2 + 6 * L * G_ϑ * η_eff * pRatio) * B_coef / (C_eff * ϑ_min) +
        18 * L * G_ϑ ^ 2 * η_eff * pRatio * σ_g ^ 2 / (C_eff * ϑ_min) := rfl

/-- Under full participation (`S = m`), `constPsi_partial` coincides identically with
`constPsi_repaired`. -/
@[simp]
theorem constPsi_partial_self (cfg : FedLADAParams) (d m T : ℕ)
    (L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ : ℝ) :
    constPsi_partial cfg d m m T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ =
      constPsi_repaired cfg d m T L G_g G_ϑ ϑ_min σ_l σ_g σ_u a μ := by
  rw [constPsi_partial_def, constPsi_repaired_def, constC_eff_self, partialRatio_self]
  simp only [mul_zero, add_zero]
  rw [div_pow]
  ring

end ConvergenceConstants

end

end Papers.arxiv_2308_00522
