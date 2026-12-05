module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen and Sina Ober-Blöbaum, "Learning discrete Lagrangians for variational PDEs from
data and detection of travelling waves", arXiv:2302.08232 (arXiv:2302.08232),
https://arxiv.org/abs/2302.08232, DOI: 10.1007/978-3-031-38271-0_57. Original paper copyright
(c) 2023 Christian Offen and Sina Ober-Blöbaum, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2302_08232.NewtonConvergence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Regularised Training Loss, Neural Discrete Lagrangians, and Spectral Conditioning

This module formalizes Section 3 (`sec:mlarchitectures`: `eq:lossDEL`, `eq:lossReg`, total
training loss, constant-Lagrangian degeneracy and singular blowup, $d$-dimensional feedforward
neural-network discrete Lagrangians, and the spectral-norm / smallest-Gram-eigenvalue conditioning
identity) of Christian Offen and Sina Ober-Blöbaum, *Learning discrete Lagrangians for variational
PDEs from data and detection of travelling waves* (`arXiv:2302.08232`).

## Main declarations

- **Mesh DEL residuals, consistency loss, and extended-real regularised loss**:
  - `Papers.arxiv_2302_08232.delMeshGrad`,
    `Papers.arxiv_2302_08232.toDual_delMeshGrad_eq_discreteEL`,
    `Papers.arxiv_2302_08232.mixedSecondDerivOp`, `Papers.arxiv_2302_08232.lossDEL`,
    `Papers.arxiv_2302_08232.lossReg`, `Papers.arxiv_2302_08232.totalLoss`,
    `Papers.arxiv_2302_08232.lossRegReal`, `Papers.arxiv_2302_08232.totalLossReal`.
  - `Papers.arxiv_2302_08232.lossDEL_eq_zero_iff`,
    `Papers.arxiv_2302_08232.lossDEL_eq_zero_iff_discreteEL`,
    `Papers.arxiv_2302_08232.lossDEL_const_eq_zero`,
    `Papers.arxiv_2302_08232.mixedSecondDerivOp_const_eq_zero`,
    `Papers.arxiv_2302_08232.lossReg_const_eq_top`,
    `Papers.arxiv_2302_08232.totalLoss_const_eq_top`,
    `Papers.arxiv_2302_08232.lossReg_eq_ofReal_lossRegReal`,
    `Papers.arxiv_2302_08232.totalLoss_eq_ofReal_totalLossReal`,
    `Papers.arxiv_2302_08232.lossReg_lt_top_of_isInvertible`,
    `Papers.arxiv_2302_08232.lossReg_pos_of_isInvertible`,
    `Papers.arxiv_2302_08232.totalLoss_lt_top_of_isInvertible`,
    `Papers.arxiv_2302_08232.totalLoss_pos_of_isInvertible`.
- **Feedforward neural-network discrete Lagrangians in dimension `d` and scalar `d = 1`**:
  - `Papers.arxiv_2302_08232.packTripleVec`,
    `Papers.arxiv_2302_08232.nnDiscreteLagrangianVec`,
    `Papers.arxiv_2302_08232.contDiff_nnDiscreteLagrangianVec`,
    `Papers.arxiv_2302_08232.contDiff_nnDiscreteLagrangianVec_tanh`,
    `Papers.arxiv_2302_08232.nnDiscreteLagrangian`,
    `Papers.arxiv_2302_08232.contDiff_nnDiscreteLagrangian`,
    `Papers.arxiv_2302_08232.contDiff_nnDiscreteLagrangian_tanh`,
    `Papers.arxiv_2302_08232.nnDiscreteLagrangian_eq_vec`,
    `Papers.arxiv_2302_08232.exists_nnDiscreteLagrangianVec_tanh_lossReg_lt_top`.
- **Spectral conditioning and `1 × 1` specialization**:
  - `Papers.arxiv_2302_08232.posDef_transpose_mul_self_of_isUnit`,
    `Papers.arxiv_2302_08232.l2_opNorm_inv_sq_eq_inv_minEigenvalue`,
    `Papers.arxiv_2302_08232.l2_opNorm_inverse_toEuclideanCLM_sq_eq_inv_minEigenvalue`,
    `Papers.arxiv_2302_08232.lossReg_eq_sum_inv_minEigenvalue`,
    `Papers.arxiv_2302_08232.lossRegReal_eq_sum_inv_minEigenvalue`,
    `Papers.arxiv_2302_08232.l2_opNorm_inv_fin_one`,
    `Papers.arxiv_2302_08232.l2_opNorm_inv_sq_fin_one`.

## Source correspondence

Read against `LDensityLearning.tex` (lines 252–286 and 368):
`\label{sec:mlarchitectures}`, `\label{eq:lossReg}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2302_08232

/-! ### Part 1: Mesh Residuals, Data-Consistency Loss, and Singular-Guarded Regularisation -/

section MLLossAndRegularisation

variable {d K N M : ℕ}

/-- Discrete Euler–Lagrange gradient evaluated on a discrete spacetime field
`U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)` at an interior time index `i : Fin (N - 1)`
(representing slice `i.1 + 1`) and periodic spatial index `j : ZMod M`. -/
noncomputable def delMeshGrad (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (i : Fin (N - 1)) (j : ZMod M) : EuclideanSpace ℝ (Fin d) :=
  let ti : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
  let tip1 : Fin (N + 1) := ⟨i.1 + 2, by omega⟩
  let tim1 : Fin (N + 1) := ⟨i.1, by omega⟩
  delPointGrad L_d (U ti j) (U tip1 j) (U ti (j + 1)) (U tim1 j) (U tim1 (j + 1))
    (U ti (j - 1)) (U tip1 (j - 1))

/-- Definitional expansion of `delMeshGrad`. -/
theorem delMeshGrad_def (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (i : Fin (N - 1)) (j : ZMod M) :
    delMeshGrad L_d U i j =
      delPointGrad L_d (U ⟨i.1 + 1, by omega⟩ j) (U ⟨i.1 + 2, by omega⟩ j)
        (U ⟨i.1 + 1, by omega⟩ (j + 1)) (U ⟨i.1, by omega⟩ j)
        (U ⟨i.1, by omega⟩ (j + 1)) (U ⟨i.1 + 1, by omega⟩ (j - 1))
        (U ⟨i.1 + 2, by omega⟩ (j - 1)) := rfl

/-- Under `InnerProductSpace.toDual`, the pointwise training residual `delMeshGrad L_d U i j`
equals `discreteEL L_d U ⟨i.1 + 1, ...⟩` at the corresponding interior time
index `i.1 + 1`. -/
theorem toDual_delMeshGrad_eq_discreteEL
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) (i : Fin (N - 1)) (j : ZMod M) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (delMeshGrad L_d U i j) =
      discreteEL L_d U ⟨i.1 + 1, by omega⟩ (Nat.succ_pos i.1)
        (Nat.add_lt_of_lt_sub i.2) j := by
  rw [delMeshGrad_def, toDual_delPointGrad_eq_discreteELStencil,
    discreteEL_def, discreteELStencil_def]
  simp only [Nat.add_sub_cancel]

/-- The mixed second partial derivative operator
$\frac{\partial^2 L_d}{\partial u_j^i \partial u_j^{i+1}}
(u_j^i, u_j^{i+1}, u_{j+1}^i)$ on `EuclideanSpace ℝ (Fin d)` at an interior spacetime node. -/
noncomputable def mixedSecondDerivOp (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (i : Fin (N - 1)) (j : ZMod M) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  delMixedSecondDeriv L_d (U ⟨i.1 + 1, by omega⟩ j) (U ⟨i.1 + 2, by omega⟩ j)
    (U ⟨i.1 + 1, by omega⟩ (j + 1))

/-- Definitional expansion of `mixedSecondDerivOp`. -/
theorem mixedSecondDerivOp_def (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) → ℝ) (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (i : Fin (N - 1)) (j : ZMod M) :
    mixedSecondDerivOp L_d U i j =
      delMixedSecondDeriv L_d (U ⟨i.1 + 1, by omega⟩ j) (U ⟨i.1 + 2, by omega⟩ j)
        (U ⟨i.1 + 1, by omega⟩ (j + 1)) := rfl

/-- Data-consistency loss
$\ell_{\mathrm{DEL}}(L_d) = \sum_{k=1}^K \sum_{i=1}^{N-1} \sum_{j=0}^{M-1}
\|\mathrm{DEL}(L_d)^i_j(U^{(k)})\|_2^2$. -/
noncomputable def lossDEL [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M, ‖delMeshGrad L_d (U k) i j‖ ^ 2

/-- Definitional expansion of `lossDEL`. -/
theorem lossDEL_def [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossDEL L_d U =
      ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M, ‖delMeshGrad L_d (U k) i j‖ ^ 2 := rfl

/-- Extended-real regularisation loss $\ell_{\mathrm{reg}}(L_d) \in [0, \infty]$: sums
$\|(A_{\mathrm{reg}}^{i,j,k})^{-1}\|_2^2$ across all interior nodes where the mixed second
derivative operator `mixedSecondDerivOp L_d (U k) i j` is invertible, and returns `⊤` whenever any
node has a singular mixed second derivative (avoiding Mathlib's totalized `0.inverse = 0`). -/
noncomputable def lossReg [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M,
    @ite ℝ≥0∞ (mixedSecondDerivOp L_d (U k) i j).IsInvertible (Classical.propDecidable _)
      (ENNReal.ofReal (‖(mixedSecondDerivOp L_d (U k) i j).inverse‖ ^ 2)) ⊤

/-- Definitional expansion of `lossReg`. -/
theorem lossReg_def [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossReg L_d U = ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M,
      @ite ℝ≥0∞ (mixedSecondDerivOp L_d (U k) i j).IsInvertible (Classical.propDecidable _)
        (ENNReal.ofReal (‖(mixedSecondDerivOp L_d (U k) i j).inverse‖ ^ 2)) ⊤ := rfl

/-- Extended-real total training loss $\ell = \ell_{\mathrm{DEL}} + \ell_{\mathrm{reg}} \in [0,
\infty]$, returning `⊤` whenever any mixed second partial derivative operator is singular. -/
noncomputable def totalLoss [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (lossDEL L_d U) + lossReg L_d U

/-- Definitional expansion of `totalLoss`. -/
theorem totalLoss_def [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    totalLoss L_d U = ENNReal.ofReal (lossDEL L_d U) + lossReg L_d U := rfl

/-- Finite real-valued regularisation loss using `ContinuousLinearMap.inverse`; mathematically
represents $\ell_{\mathrm{reg}}(L_d)$ on datasets where every `mixedSecondDerivOp L_d (U k) i j` is
invertible (since `ContinuousLinearMap.inverse` defaults to `0` on singular operators). -/
noncomputable def lossRegReal [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M, ‖(mixedSecondDerivOp L_d (U k) i j).inverse‖ ^ 2

/-- Definitional expansion of `lossRegReal`. -/
theorem lossRegReal_def [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossRegReal L_d U =
      ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M,
        ‖(mixedSecondDerivOp L_d (U k) i j).inverse‖ ^ 2 := rfl

/-- Finite real-valued total training loss `lossDEL + lossRegReal` for invertible mixed Hessians.
-/
noncomputable def totalLossReal [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) : ℝ :=
  lossDEL L_d U + lossRegReal L_d U

/-- Definitional expansion of `totalLossReal`. -/
theorem totalLossReal_def [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    totalLossReal L_d U = lossDEL L_d U + lossRegReal L_d U := rfl

/-- The data-consistency loss `lossDEL` is always nonnegative. -/
theorem lossDEL_nonneg [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ lossDEL L_d U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The finite real-valued regularisation loss `lossRegReal` is always nonnegative. -/
theorem lossRegReal_nonneg [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ lossRegReal L_d U :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The finite real-valued total loss `totalLossReal` is always nonnegative. -/
theorem totalLossReal_nonneg [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    0 ≤ totalLossReal L_d U :=
  add_nonneg (lossDEL_nonneg L_d U) (lossRegReal_nonneg L_d U)

/-- When every mixed second derivative operator `mixedSecondDerivOp L_d (U k) i j` is invertible,
`lossReg L_d U` equals `ENNReal.ofReal (lossRegReal L_d U)`. -/
theorem lossReg_eq_ofReal_lossRegReal [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    lossReg L_d U = ENNReal.ofReal (lossRegReal L_d U) := by
  rw [lossReg_def, lossRegReal_def]
  simp only [hinv, ↓reduceIte]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]

/-- When every mixed second derivative operator is invertible, `totalLoss L_d U` equals
`ENNReal.ofReal (totalLossReal L_d U)`. -/
theorem totalLoss_eq_ofReal_totalLossReal [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    totalLoss L_d U = ENNReal.ofReal (totalLossReal L_d U) := by
  rw [totalLoss_def, totalLossReal_def, lossReg_eq_ofReal_lossRegReal L_d U hinv,
    ENNReal.ofReal_add (lossDEL_nonneg L_d U) (lossRegReal_nonneg L_d U)]

/-- Under invertibility of every mixed second derivative operator, `lossReg` is finite (`< ⊤`). -/
theorem lossReg_lt_top_of_isInvertible [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    lossReg L_d U < ⊤ := by
  rw [lossReg_eq_ofReal_lossRegReal L_d U hinv]
  exact ENNReal.ofReal_lt_top

/-- Under invertibility of every mixed second derivative operator, `totalLoss` is finite (`< ⊤`). -/
theorem totalLoss_lt_top_of_isInvertible [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    totalLoss L_d U < ⊤ := by
  rw [totalLoss_eq_ofReal_totalLossReal L_d U hinv]
  exact ENNReal.ofReal_lt_top

private lemma norm_inverse_pos_of_isInvertible {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {T : E →L[ℝ] E} (hT : T.IsInvertible) :
    0 < ‖T.inverse‖ := by
  obtain ⟨e, rfl⟩ := hT
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [ContinuousLinearMap.inverse_equiv]
  by_contra hle
  have hzero : (e.symm : E →L[ℝ] E) = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
  have hev : (e.symm : E →L[ℝ] E) (e v) = 0 := by rw [hzero, zero_apply]
  have hid : (e.symm : E →L[ℝ] E) (e v) = v := e.symm_apply_apply v
  exact hv (hid.symm.trans hev)

/-- On a nonempty interior mesh in positive dimension `d`, any discrete Lagrangian with invertible
mixed second derivative operators has strictly positive `lossRegReal`. -/
theorem lossRegReal_pos_of_isInvertible [NeZero d] [NeZero K] [NeZero M] (hN : 2 ≤ N)
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    0 < lossRegReal L_d U := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h0 ↦ by
      have hval := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, NeZero.pos d⟩) h0
      simp at hval⟩⟩
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  let j₀ : ZMod M := 0
  rw [lossRegReal_def]
  refine Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ _,
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _,
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ _,
        sq_pos_of_pos (norm_inverse_pos_of_isInvertible (hinv k₀ i₀ j₀))⟩⟩⟩

/-- On a nonempty interior mesh in positive dimension `d`, any discrete Lagrangian with invertible
mixed second derivative operators has strictly positive `lossReg` and `totalLoss`. -/
theorem lossReg_pos_of_isInvertible [NeZero d] [NeZero K] [NeZero M] (hN : 2 ≤ N)
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    0 < lossReg L_d U := by
  rw [lossReg_eq_ofReal_lossRegReal L_d U hinv, ENNReal.ofReal_pos]
  exact lossRegReal_pos_of_isInvertible hN L_d U hinv

/-- On a nonempty interior mesh in positive dimension `d`, any discrete Lagrangian with invertible
mixed second derivative operators has strictly positive `totalLoss`. -/
theorem totalLoss_pos_of_isInvertible [NeZero d] [NeZero K] [NeZero M] (hN : 2 ≤ N)
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible) :
    0 < totalLoss L_d U :=
  lt_of_lt_of_le (lossReg_pos_of_isInvertible hN L_d U hinv) le_add_self

/-- `lossDEL L_d U = 0` iff every observation `U k` satisfies the discrete Euler–Lagrange equation
`delMeshGrad L_d (U k) i j = 0` at every interior spacetime node `(i, j)`. -/
theorem lossDEL_eq_zero_iff [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossDEL L_d U = 0 ↔ ∀ k i j, delMeshGrad L_d (U k) i j = 0 := by
  rw [lossDEL_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h k i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp (h k) i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hi j
      (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h k
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [h k i j]

/-- `lossDEL L_d U = 0` iff every observation `U k` solves `discreteEL` at
every interior mesh point `(i, j)`. -/
theorem lossDEL_eq_zero_iff_discreteEL [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossDEL L_d U = 0 ↔
      ∀ (k : Fin K) (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M),
        discreteEL L_d (U k) i hi0 hiN j = 0 := by
  rw [lossDEL_eq_zero_iff]
  constructor
  · intro h k i hi0 hiN j
    have hi_sub : i.1 - 1 < N - 1 := by omega
    have hidx : (⟨(i.1 - 1) + 1, by omega⟩ : Fin (N + 1)) = i := by
      ext; exact Nat.sub_add_cancel hi0
    have heq := toDual_delMeshGrad_eq_discreteEL L_d (U k) ⟨i.1 - 1, hi_sub⟩ j
    rw [h k ⟨i.1 - 1, hi_sub⟩ j, map_zero] at heq
    have hcongr : ∀ {i₁ i₂ : Fin (N + 1)} (h1a : 0 < i₁.1) (h1b : i₁.1 < N)
        (h2a : 0 < i₂.1) (h2b : i₂.1 < N), i₁ = i₂ →
        discreteEL L_d (U k) i₁ h1a h1b j =
          discreteEL L_d (U k) i₂ h2a h2b j := fun _ _ _ _ he ↦ by
      subst he; rfl
    exact (hcongr (Nat.succ_pos (i.1 - 1)) (Nat.add_lt_of_lt_sub hi_sub) hi0 hiN hidx).symm.trans
      heq.symm
  · intro h k i j
    rw [← (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).map_eq_zero_iff,
      toDual_delMeshGrad_eq_discreteEL]
    exact h k ⟨i.1 + 1, by omega⟩ (Nat.succ_pos i.1) (Nat.add_lt_of_lt_sub i.2) j

/-- **Constant-Lagrangian degeneracy**: any constant discrete Lagrangian $L_d \equiv c$
achieves `lossDEL = 0` identically on every observation dataset `U`. -/
@[simp]
theorem lossDEL_const_eq_zero [NeZero M] (c : ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossDEL (fun _ ↦ c) U = 0 :=
  (lossDEL_eq_zero_iff _ U).mpr fun _ _ _ ↦ by
    simp [delMeshGrad_def, delPointGrad_const]

/-- **Singular mixed Jacobian of a constant Lagrangian**: for $L_d \equiv c$, the mixed second
partial derivative operator is identically zero (singular). -/
@[simp]
theorem mixedSecondDerivOp_const_eq_zero (c : ℝ)
    (U : Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) (i : Fin (N - 1)) (j : ZMod M) :
    mixedSecondDerivOp (fun _ ↦ c) U i j = 0 := by
  simp [mixedSecondDerivOp_def, delMixedSecondDeriv_const]

/-- **Regularisation blowup for constant Lagrangians**: on a nonempty interior mesh in positive
dimension `d`, any constant discrete Lagrangian $L_d \equiv c$ has singular zero mixed Hessian and
therefore yields `lossReg (fun _ ↦ c) U = ⊤`. -/
theorem lossReg_const_eq_top [NeZero d] [NeZero K] [NeZero M] (hN : 2 ≤ N) (c : ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    lossReg (fun _ ↦ c) U = ⊤ := by
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  let i₀ : Fin (N - 1) := ⟨0, by omega⟩
  let j₀ : ZMod M := 0
  have hnotinv : ¬ (mixedSecondDerivOp (fun _ ↦ c) (U k₀) i₀ j₀).IsInvertible := by
    rw [mixedSecondDerivOp_const_eq_zero]
    rintro ⟨e, he⟩
    let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hv : v ≠ 0 := fun h0 ↦ by
      have hval := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, NeZero.pos d⟩) h0
      simp [v] at hval
    have hev : (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) v = 0 := by
      rw [he, zero_apply]
    exact hv (e.injective (by simpa [map_zero] using hev))
  rw [lossReg_def, ENNReal.sum_eq_top]
  refine ⟨k₀, Finset.mem_univ _, ENNReal.sum_eq_top.mpr ⟨i₀, Finset.mem_univ _,
    ENNReal.sum_eq_top.mpr ⟨j₀, Finset.mem_univ _, ?_⟩⟩⟩
  simp only [ite_eq_right_iff]
  intro hinv
  exact absurd hinv hnotinv

/-- On a nonempty interior mesh in positive dimension `d`, any constant discrete Lagrangian
$L_d \equiv c$ yields `totalLoss (fun _ ↦ c) U = ⊤`, ruling out constant Lagrangians as
minimizers of `totalLoss` while regular Lagrangians attain finite `totalLoss < ⊤`. -/
theorem totalLoss_const_eq_top [NeZero d] [NeZero K] [NeZero M] (hN : 2 ≤ N) (c : ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d)) :
    totalLoss (fun _ ↦ c) U = ⊤ := by
  rw [totalLoss_def, lossReg_const_eq_top hN c U, add_top]

end MLLossAndRegularisation

/-! ### Part 2: Feedforward Neural Network Discrete Lagrangians -/

section NeuralDiscreteLagrangian

/-- Flatten a triple `(a, b, c)` of `d`-dimensional Euclidean vectors into `Fin (3 * d) → ℝ`. -/
def packTripleVec {d : ℕ} (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d)) : Fin (3 * d) → ℝ := fun idx ↦
  if h1 : idx.1 < d then q.1 ⟨idx.1, h1⟩
  else if h2 : idx.1 < 2 * d then q.2.1 ⟨idx.1 - d, by omega⟩
  else q.2.2 ⟨idx.1 - 2 * d, by omega⟩

/-- Definitional expansion of `packTripleVec`. -/
theorem packTripleVec_def {d : ℕ} (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d)) (idx : Fin (3 * d)) :
    packTripleVec q idx =
      if h1 : idx.1 < d then q.1 ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * d then q.2.1 ⟨idx.1 - d, by omega⟩
      else q.2.2 ⟨idx.1 - 2 * d, by omega⟩ := rfl

private lemma contDiff_packTripleVec {d : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (packTripleVec (d := d)) := by
  refine contDiff_pi.mpr fun idx ↦ ?_
  by_cases h1 : idx.1 < d
  · have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ packTripleVec q idx) =
        fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) ⟨idx.1, h1⟩) q.1 := by
      funext q; simp [packTripleVec, h1]
    rw [heq]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨idx.1, h1⟩ : Fin d)).contDiff.comp contDiff_fst
  · by_cases h2 : idx.1 < 2 * d
    · have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ packTripleVec q idx) =
          fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨idx.1 - d, by omega⟩ : Fin d)) q.2.1 := by
        funext q; simp [packTripleVec, h1, h2]
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨idx.1 - d, by omega⟩ : Fin d)).contDiff.comp
        (contDiff_fst.comp contDiff_snd)
    · have heq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ packTripleVec q idx) =
          fun q ↦ (EuclideanSpace.proj (𝕜 := ℝ) (⟨idx.1 - 2 * d, by omega⟩ : Fin d)) q.2.2 := by
        funext q; simp [packTripleVec, h1, h2]
      rw [heq]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨idx.1 - 2 * d, by omega⟩ : Fin d)).contDiff.comp
        (contDiff_snd.comp contDiff_snd)

/-- Realization of a feedforward artificial neural network `net : NeuralNetwork.ANN` with
`net.inDim = 3 * d` and `net.outDim = 1` as a $d$-dimensional discrete Lagrangian density
$L_d : (\mathbb{R}^d)^3 \to \mathbb{R}$, directly compatible with `lossDEL`, `lossReg`, and
`totalLoss`. -/
def nnDiscreteLagrangianVec {d : ℕ} (net : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : net.inDim = 3 * d) (hout : net.outDim = 1)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  net.realizeAt a hin hout (packTripleVec q) 0

/-- Definitional expansion of `nnDiscreteLagrangianVec`. -/
theorem nnDiscreteLagrangianVec_def {d : ℕ} (net : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : net.inDim = 3 * d) (hout : net.outDim = 1)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    nnDiscreteLagrangianVec net a hin hout q =
      net.realizeAt a hin hout (packTripleVec q) 0 := rfl

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then `nnDiscreteLagrangianVec net a hin hout`
is `ContDiff ℝ k` on `(EuclideanSpace ℝ (Fin d))³`. -/
theorem contDiff_nnDiscreteLagrangianVec {d : ℕ} (net : NeuralNetwork.ANN) {k : WithTop ℕ∞}
    {a : ℝ → ℝ} (ha : ContDiff ℝ k a) (hin : net.inDim = 3 * d) (hout : net.outDim = 1) :
    ContDiff ℝ k (nnDiscreteLagrangianVec net a hin hout) :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((net.contDiff_realizeAt ha hin hout).comp contDiff_packTripleVec)

/-- Every `Real.tanh`-activated $d$-dimensional neural discrete Lagrangian is smooth
(`ContDiff ℝ ⊤`). -/
theorem contDiff_nnDiscreteLagrangianVec_tanh {d : ℕ} (net : NeuralNetwork.ANN)
    (hin : net.inDim = 3 * d) (hout : net.outDim = 1) :
    ContDiff ℝ ⊤ (nnDiscreteLagrangianVec net Real.tanh hin hout) :=
  contDiff_nnDiscreteLagrangianVec net NeuralNetwork.contDiff_tanh hin hout

/-- Realization of a scalar feedforward artificial neural network `net : NeuralNetwork.ANN` with
`net.inDim = 3` and `net.outDim = 1` as a scalar discrete Lagrangian density
`ℝ × ℝ × ℝ → ℝ`. -/
def nnDiscreteLagrangian (net : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : net.inDim = 3) (hout : net.outDim = 1) (q : ℝ × ℝ × ℝ) : ℝ :=
  net.realizeAt a hin hout ![q.1, q.2.1, q.2.2] 0

/-- Definitional expansion of `nnDiscreteLagrangian`. -/
theorem nnDiscreteLagrangian_def (net : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : net.inDim = 3) (hout : net.outDim = 1) (q : ℝ × ℝ × ℝ) :
    nnDiscreteLagrangian net a hin hout q =
      net.realizeAt a hin hout ![q.1, q.2.1, q.2.2] 0 := rfl

/-- The scalar neural discrete Lagrangian `nnDiscreteLagrangian` agrees with the `d = 1`
Euclidean vector realization `nnDiscreteLagrangianVec`. -/
theorem nnDiscreteLagrangian_eq_vec (net : NeuralNetwork.ANN) (a : ℝ → ℝ)
    (hin : net.inDim = 3) (hout : net.outDim = 1) (q : ℝ × ℝ × ℝ) :
    nnDiscreteLagrangian net a hin hout q =
      nnDiscreteLagrangianVec (d := 1) net a hin hout
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ q.1), WithLp.toLp 2 (fun _ : Fin 1 ↦ q.2.1),
          WithLp.toLp 2 (fun _ : Fin 1 ↦ q.2.2)) := by
  rw [nnDiscreteLagrangian_def, nnDiscreteLagrangianVec_def]
  congr 1
  ext idx
  fin_cases idx <;> simp [packTripleVec]

/-- If the activation `a : ℝ → ℝ` is `ContDiff ℝ k`, then `nnDiscreteLagrangian net a hin hout` is
`ContDiff ℝ k` on $\mathbb{R}^3$. -/
theorem contDiff_nnDiscreteLagrangian (net : NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hin : net.inDim = 3) (hout : net.outDim = 1) :
    ContDiff ℝ k (nnDiscreteLagrangian net a hin hout) := by
  have hpack : ContDiff ℝ k (fun q : ℝ × ℝ × ℝ ↦ (![q.1, q.2.1, q.2.2] : Fin 3 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((net.contDiff_realizeAt ha hin hout).comp hpack)

/-- Every `Real.tanh`-activated scalar neural discrete Lagrangian is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_nnDiscreteLagrangian_tanh (net : NeuralNetwork.ANN)
    (hin : net.inDim = 3) (hout : net.outDim = 1) :
    ContDiff ℝ ⊤ (nnDiscreteLagrangian net Real.tanh hin hout) :=
  contDiff_nnDiscreteLagrangian net NeuralNetwork.contDiff_tanh hin hout

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have hdiv := ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ Real.tanh_eq_sinh_div_cosh t)
  refine hdiv.congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [(Real.cosh_pos x).ne']
  linarith

private lemma hasDerivAt_sech_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹ ^ 2)
      (-2 * Real.tanh x * (Real.cosh x)⁻¹ ^ 2) x := by
  have hpos : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.cosh t)⁻¹)
      (-(Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_cosh x).inv hpos
  have hsq := (hinv.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  refine hsq.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hpos]

/-- **Non-degenerate 2D `Real.tanh` neural discrete Lagrangian witness**: there exists an explicit
1-hidden-layer `Real.tanh` feedforward neural network `net : NeuralNetwork.ANN` with `inDim = 6`,
`outDim = 1` and a 2D training grid `U` such that `nnDiscreteLagrangianVec net Real.tanh` is smooth,
has invertible mixed second derivative operators everywhere on `U`, and attains finite strictly
positive `lossReg` and `totalLoss < ⊤`. -/
theorem exists_nnDiscreteLagrangianVec_tanh_lossReg_lt_top :
    ∃ (net : NeuralNetwork.ANN) (hin : net.inDim = 3 * 2) (hout : net.outDim = 1)
      (U : Fin 1 → Fin 3 → ZMod 2 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ (nnDiscreteLagrangianVec net Real.tanh hin hout) ∧
      0 < lossReg (nnDiscreteLagrangianVec net Real.tanh hin hout) U ∧
      lossReg (nnDiscreteLagrangianVec net Real.tanh hin hout) U < ⊤ ∧
      totalLoss (nnDiscreteLagrangianVec net Real.tanh hin hout) U < ⊤ := by
  let L₁ : NeuralNetwork.AffineLayer 6 2 :=
    { weight := fun i j ↦ if j.1 = i.1 ∨ j.1 = 2 + i.1 then 1 else 0
      bias := 0 }
  let L₂ : NeuralNetwork.AffineLayer 2 1 :=
    { weight := fun _ _ ↦ 1
      bias := 0 }
  let net : NeuralNetwork.ANN :=
    ⟨6, 1, NeuralNetwork.ANNChain.cons L₁ (NeuralNetwork.ANNChain.single L₂)⟩
  let L_nn := nnDiscreteLagrangianVec (d := 2) net Real.tanh rfl rfl
  let U : Fin 1 → Fin 3 → ZMod 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ i _ ↦ if i.1 = 1 then WithLp.toLp 2 ![1, 1] else 0
  have hformula : ∀ (a b c : EuclideanSpace ℝ (Fin 2)),
      L_nn (a, b, c) = Real.tanh (a 0 + b 0) + Real.tanh (a 1 + b 1) := fun a b c ↦ by
    change L₂.eval (NeuralNetwork.multidimAct Real.tanh (L₁.eval (packTripleVec (a, b, c)))) 0 = _
    simp only [L₂, L₁, NeuralNetwork.AffineLayer.eval_def, NeuralNetwork.multidimAct_def,
      Matrix.mulVec, dotProduct, Pi.add_apply, Pi.zero_apply, add_zero, Fin.sum_univ_two,
      Fin.sum_univ_six, packTripleVec]
    norm_num
  have hgrad : ∀ (a b c : EuclideanSpace ℝ (Fin 2)),
      gradient (fun x ↦ L_nn (x, b, c)) a =
        WithLp.toLp 2 (fun i : Fin 2 ↦ (Real.cosh (a i + b i))⁻¹ ^ 2) := fun a b c ↦ by
    let g : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ (Real.cosh (a i + b i))⁻¹ ^ 2)
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.tanh (s + b 0)) ((Real.cosh (a 0 + b 0))⁻¹ ^ 2)
        (a 0) := by
      have ha : HasDerivAt (fun s : ℝ ↦ s + b 0) 1 (a 0) := (hasDerivAt_id (a 0)).add_const (b 0)
      exact ((hasDerivAt_real_tanh (a 0 + b 0)).comp (a 0) ha).congr_deriv (mul_one _)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.tanh (s + b 1)) ((Real.cosh (a 1 + b 1))⁻¹ ^ 2)
        (a 1) := by
      have ha : HasDerivAt (fun s : ℝ ↦ s + b 1) 1 (a 1) := (hasDerivAt_id (a 1)).add_const (b 1)
      exact ((hasDerivAt_real_tanh (a 1 + b 1)).comp (a 1) ha).congr_deriv (mul_one _)
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := a)
    have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := a)
    have htot := (h0.comp_hasFDerivAt a hp0).add (h1.comp_hasFDerivAt a hp1)
    have hdual : ((Real.cosh (a 0 + b 0))⁻¹ ^ 2 •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (Real.cosh (a 1 + b 1))⁻¹ ^ 2 •
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [g, smul_eq_mul, mul_comm]
    have hfd : HasFDerivAt (fun x ↦ L_nn (x, b, c))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g) a := by
      rw [← hdual]
      refine htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      exact hformula x b c
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hmderiv : ∀ (a b c : EuclideanSpace ℝ (Fin 2)),
      delMixedSecondDeriv L_nn a b c = Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun i : Fin 2 ↦
          -2 * Real.tanh (a i + b i) * (Real.cosh (a i + b i))⁻¹ ^ 2) := fun a b c ↦ by
    have hfun : (fun v ↦ gradient (fun x ↦ L_nn (x, v, c)) a) =
        fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ (Real.cosh (a i + v i))⁻¹ ^ 2) := by
      ext v i; exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (hgrad a v c)
    have hcoord : ∀ i : Fin 2,
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (Real.cosh (a i + v i))⁻¹ ^ 2)
          ((-2 * Real.tanh (a i + b i) * (Real.cosh (a i + b i))⁻¹ ^ 2) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) b := fun i ↦ by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := b)
      have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ a i + v i)
          (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) b :=
        (hp.const_add (a i)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact ((hasDerivAt_sech_sq (a i + b i)).comp_hasFDerivAt b hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    let toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
    have hpi := (toLpCLM.hasFDerivAt.comp b (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hclm_eq : toLpCLM.comp (ContinuousLinearMap.pi fun i : Fin 2 ↦
          (-2 * Real.tanh (a i + b i) * (Real.cosh (a i + b i))⁻¹ ^ 2) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i : Fin 2 ↦
          -2 * Real.tanh (a i + b i) * (Real.cosh (a i + b i))⁻¹ ^ 2) := by
      ext x i; simp [toLpCLM, Matrix.mulVec_diagonal]
    rw [hclm_eq] at hpi
    rw [delMixedSecondDeriv_def, hfun]
    exact hpi.fderiv
  have hinv : ∀ (k : Fin 1) (i : Fin 1) (j : ZMod 2),
      (mixedSecondDerivOp L_nn (U k) i j).IsInvertible := fun k i j ↦ by
    rw [mixedSecondDerivOp_def, hmderiv]
    let A := Matrix.diagonal fun r : Fin 2 ↦
      -2 * Real.tanh ((U k ⟨i.1 + 1, by omega⟩ j) r + (U k ⟨i.1 + 2, by omega⟩ j) r) *
        (Real.cosh ((U k ⟨i.1 + 1, by omega⟩ j) r + (U k ⟨i.1 + 2, by omega⟩ j) r))⁻¹ ^ 2
    have hval1 : ∀ r : Fin 2,
        (U k ⟨i.1 + 1, by omega⟩ j) r + (U k ⟨i.1 + 2, by omega⟩ j) r = 1 := fun r ↦ by
      fin_cases i; fin_cases r <;> simp [U]
    have htanh_pos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    have hdiag_ne : ∀ r : Fin 2,
        -2 * Real.tanh 1 * (Real.cosh 1)⁻¹ ^ 2 ≠ 0 := fun r ↦ by
      have hc : (Real.cosh 1)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos 1).ne')
      exact mul_ne_zero (mul_ne_zero (by norm_num) htanh_pos.ne') hc
    have hdet : A.det ≠ 0 := by
      simp only [A, hval1, Matrix.det_diagonal, Fin.prod_univ_two]
      exact mul_ne_zero (hdiag_ne 0) (hdiag_ne 1)
    exact ⟨A.toEuclideanCLE hdet, Matrix.coe_toEuclideanCLE A hdet⟩
  exact ⟨net, rfl, rfl, U, contDiff_nnDiscreteLagrangianVec_tanh net rfl rfl,
    lossReg_pos_of_isInvertible le_rfl L_nn U hinv,
    lossReg_lt_top_of_isInvertible L_nn U hinv,
    totalLoss_lt_top_of_isInvertible L_nn U hinv⟩

/-- **Concrete scalar (`d = 1`) three-layer `Real.tanh` neural discrete Lagrangian witness**
(`3 → 10 → 10 → 1`): constructing an explicit 3-layer feedforward network with hidden widths
`[10, 10]` and sparse unit weights along neuron `0` reduces the scalar discrete Lagrangian
`nnDiscreteLagrangian net Real.tanh` to $(a, b, c) \mapsto \tanh(\tanh(a + b))$. At $a + b = 1$,
$(\tanh \circ \tanh)''(1) = \tanh''(\tanh 1)(\tanh' 1)^2 + \tanh'(\tanh 1)\tanh''(1) < 0$, so the
mixed second derivative is invertible and the network attains smooth regularity with
$0 < \ell_{\mathrm{reg}} < \infty$ and $\ell < \infty$ on a concrete scalar grid. -/
theorem witness_threeLayer_tenNode_nnDiscreteLagrangian :
    ∃ (net : NeuralNetwork.ANN) (hin : net.inDim = 3) (hout : net.outDim = 1)
      (U : Fin 1 → Fin 3 → ZMod 2 → EuclideanSpace ℝ (Fin 1)),
      net.dims = [3, 10, 10, 1] ∧
      net.inDim = 3 ∧ net.outDim = 1 ∧
      ContDiff ℝ ⊤ (nnDiscreteLagrangian net Real.tanh hin hout) ∧
      0 < lossReg (nnDiscreteLagrangianVec (d := 1) net Real.tanh hin hout) U ∧
      lossReg (nnDiscreteLagrangianVec (d := 1) net Real.tanh hin hout) U < ⊤ ∧
      totalLoss (nnDiscreteLagrangianVec (d := 1) net Real.tanh hin hout) U < ⊤ := by
  let L₁ : NeuralNetwork.AffineLayer 3 10 :=
    { weight := fun i j ↦ if i.1 = 0 ∧ (j.1 = 0 ∨ j.1 = 1) then 1 else 0
      bias := 0 }
  let L₂ : NeuralNetwork.AffineLayer 10 10 :=
    { weight := fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 1 else 0
      bias := 0 }
  let L₃ : NeuralNetwork.AffineLayer 10 1 :=
    { weight := fun _ j ↦ if j.1 = 0 then 1 else 0
      bias := 0 }
  let net : NeuralNetwork.ANN :=
    ⟨3, 1, NeuralNetwork.ANNChain.cons L₁
      (NeuralNetwork.ANNChain.cons L₂ (NeuralNetwork.ANNChain.single L₃))⟩
  let L_nn := nnDiscreteLagrangianVec (d := 1) net Real.tanh rfl rfl
  let U : Fin 1 → Fin 3 → ZMod 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ i _ ↦ if i.1 = 1 then WithLp.toLp 2 ![1] else 0
  let φ : ℝ → ℝ := fun t ↦ Real.tanh (Real.tanh t)
  let φ' : ℝ → ℝ := fun t ↦ (Real.cosh (Real.tanh t))⁻¹ ^ 2 * (Real.cosh t)⁻¹ ^ 2
  let φ'' : ℝ → ℝ := fun t ↦
    (-2 * Real.tanh (Real.tanh t) * (Real.cosh (Real.tanh t))⁻¹ ^ 2) *
      ((Real.cosh t)⁻¹ ^ 2) ^ 2 +
    (Real.cosh (Real.tanh t))⁻¹ ^ 2 * (-2 * Real.tanh t * (Real.cosh t)⁻¹ ^ 2)
  have hformula : ∀ (a b c : EuclideanSpace ℝ (Fin 1)),
      L_nn (a, b, c) = φ (a 0 + b 0) := fun a b c ↦ by
    change L₃.eval (NeuralNetwork.multidimAct Real.tanh
      (L₂.eval (NeuralNetwork.multidimAct Real.tanh
        (L₁.eval (packTripleVec (a, b, c)))))) 0 = _
    have hl1 : (L₁.eval (packTripleVec (a, b, c))) 0 = a 0 + b 0 := by
      simp only [L₁, NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct,
        Pi.add_apply, Pi.zero_apply, add_zero, Fin.sum_univ_three, packTripleVec]
      norm_num
    have hl2 : (L₂.eval (NeuralNetwork.multidimAct Real.tanh
        (L₁.eval (packTripleVec (a, b, c))))) 0 = Real.tanh (a 0 + b 0) := by
      simp only [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct, Pi.add_apply]
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · have hw : L₂.weight 0 0 = 1 := rfl
        have hb : L₂.bias 0 = 0 := rfl
        rw [hw, one_mul, hb, add_zero]
        exact congrArg Real.tanh hl1
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        have hw : L₂.weight 0 j = 0 := by simp [L₂, hj0]
        rw [hw, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp only [NeuralNetwork.AffineLayer.eval_def, Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [Finset.sum_eq_single (0 : Fin 10)]
    · have hw : L₃.weight 0 0 = 1 := rfl
      have hb : L₃.bias 0 = 0 := rfl
      rw [hw, one_mul, hb, add_zero]
      exact congrArg Real.tanh hl2
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hw : L₃.weight 0 j = 0 := by simp [L₃, hj0]
      rw [hw, zero_mul]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (hasDerivAt_real_tanh (Real.tanh t)).comp t (hasDerivAt_real_tanh t)
  have hderiv2 : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (Real.cosh (Real.tanh s))⁻¹ ^ 2)
        ((-2 * Real.tanh (Real.tanh t) * (Real.cosh (Real.tanh t))⁻¹ ^ 2) *
          (Real.cosh t)⁻¹ ^ 2) t :=
      (hasDerivAt_sech_sq (Real.tanh t)).comp t (hasDerivAt_real_tanh t)
    refine (hd1.mul (hasDerivAt_sech_sq t)).congr_deriv ?_
    dsimp only [φ'']
    ring
  have hgrad : ∀ (a b c : EuclideanSpace ℝ (Fin 1)),
      gradient (fun x ↦ L_nn (x, b, c)) a =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ φ' (a 0 + b 0)) := fun a b c ↦ by
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ φ' (a 0 + b 0))
    have h0 : HasDerivAt (fun s : ℝ ↦ φ (s + b 0)) (φ' (a 0 + b 0)) (a 0) := by
      have ha : HasDerivAt (fun s : ℝ ↦ s + b 0) 1 (a 0) :=
        (hasDerivAt_id (a 0)).add_const (b 0)
      exact ((hderiv1 (a 0 + b 0)).comp (a 0) ha).congr_deriv (mul_one _)
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := a)
    have htot := h0.comp_hasFDerivAt a hp0
    have hdual : (φ' (a 0 + b 0) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) g := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
      simp [g, smul_eq_mul, mul_comm]
    have hfd : HasFDerivAt (fun x ↦ L_nn (x, b, c))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) g) a := by
      rw [← hdual]
      exact htot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hformula x b c)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hmderiv : ∀ (a b c : EuclideanSpace ℝ (Fin 1)),
      delMixedSecondDeriv L_nn a b c = Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun _ : Fin 1 ↦ φ'' (a 0 + b 0)) := fun a b c ↦ by
    have hfun : (fun v ↦ gradient (fun x ↦ L_nn (x, v, c)) a) =
        fun v ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ φ' (a 0 + v 0)) := by
      ext v i
      exact congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z i) (hgrad a v c)
    have hcoord : ∀ i : Fin 1,
        HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ φ' (a 0 + v 0))
          (φ'' (a 0 + b 0) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) b := fun i ↦ by
      fin_cases i
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := b)
      have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ a 0 + v 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) b :=
        (hp.const_add (a 0)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact ((hderiv2 (a 0 + b 0)).comp_hasFDerivAt b hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    let toLpCLM : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
    have hpi := (toLpCLM.hasFDerivAt.comp b (hasFDerivAt_pi.mpr hcoord)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hclm_eq : toLpCLM.comp (ContinuousLinearMap.pi fun i : Fin 1 ↦
          φ'' (a 0 + b 0) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun _ : Fin 1 ↦ φ'' (a 0 + b 0)) := by
      ext x i
      simp [toLpCLM, Matrix.mulVec_diagonal]
    rw [hclm_eq] at hpi
    rw [delMixedSecondDeriv_def, hfun]
    exact hpi.fderiv
  have htanh_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.tanh x := fun {x} hx ↦ by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
  have hsech_pos : ∀ x : ℝ, 0 < (Real.cosh x)⁻¹ ^ 2 := fun x ↦
    sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos x))
  have hphi''_ne : φ'' 1 ≠ 0 := by
    have ht1 : 0 < Real.tanh 1 := htanh_pos one_pos
    have htt1 : 0 < Real.tanh (Real.tanh 1) := htanh_pos ht1
    have hterm1 : (-2 * Real.tanh (Real.tanh 1) * (Real.cosh (Real.tanh 1))⁻¹ ^ 2) *
        ((Real.cosh 1)⁻¹ ^ 2) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) htt1) (hsech_pos _))
        (sq_pos_of_pos (hsech_pos 1))
    have hterm2 : (Real.cosh (Real.tanh 1))⁻¹ ^ 2 *
        (-2 * Real.tanh 1 * (Real.cosh 1)⁻¹ ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (hsech_pos _)
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ht1) (hsech_pos 1))
    exact ne_of_lt (add_neg hterm1 hterm2)
  have hinv : ∀ (k : Fin 1) (i : Fin 1) (j : ZMod 2),
      (mixedSecondDerivOp L_nn (U k) i j).IsInvertible := fun k i j ↦ by
    rw [mixedSecondDerivOp_def, hmderiv]
    let A := Matrix.diagonal fun _ : Fin 1 ↦
      φ'' ((U k ⟨i.1 + 1, by omega⟩ j) 0 + (U k ⟨i.1 + 2, by omega⟩ j) 0)
    have hval1 : (U k ⟨i.1 + 1, by omega⟩ j) 0 + (U k ⟨i.1 + 2, by omega⟩ j) 0 = 1 := by
      fin_cases i
      simp [U]
    have hdet : A.det ≠ 0 := by
      simp only [A, hval1, Matrix.det_diagonal, Fin.prod_univ_one]
      exact hphi''_ne
    exact ⟨A.toEuclideanCLE hdet, Matrix.coe_toEuclideanCLE A hdet⟩
  exact ⟨net, rfl, rfl, U, rfl, rfl, rfl,
    contDiff_nnDiscreteLagrangian_tanh net rfl rfl,
    lossReg_pos_of_isInvertible le_rfl L_nn U hinv,
    lossReg_lt_top_of_isInvertible L_nn U hinv,
    totalLoss_lt_top_of_isInvertible L_nn U hinv⟩

end NeuralDiscreteLagrangian

/-! ### Part 3: Spectral Conditioning and Smallest Gram Eigenvalue -/

section SpectralConditioning

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For every invertible real square matrix `A`, the Gram matrix `Aᵀ * A` is positive definite. -/
theorem posDef_transpose_mul_self_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) :
    (Aᵀ * A).PosDef := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hunit : IsUnit (Aᵀ * A) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose]
    exact hdetA.mul hdetA
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- **Spectral-norm / smallest-Gram-eigenvalue identity**: for every invertible real matrix
`A : Matrix n n ℝ` on a nonempty finite index type `n`,
$$\|A^{-1}\|_2^2 = \frac{1}{\lambda_{\min}(A^\top A)}.$$ -/
theorem l2_opNorm_inv_sq_eq_inv_minEigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    ‖A⁻¹‖ ^ 2 = ((posDef_transpose_mul_self_of_isUnit hA).isHermitian.minEigenvalue)⁻¹ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hdetA
  have hmul : (Aᵀ * A) * (A⁻¹ * (A⁻¹)ᵀ) = 1 := by
    calc (Aᵀ * A) * (A⁻¹ * (A⁻¹)ᵀ)
        = Aᵀ * (A * A⁻¹) * (A⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (Aᵀ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one, Matrix.transpose_nonsing_inv]
      _ = 1 := Matrix.mul_nonsing_inv Aᵀ hdetAT
  have hinv_eq : A⁻¹ * (A⁻¹)ᵀ = (Aᵀ * A)⁻¹ := by
    have hdetG : IsUnit (Aᵀ * A).det := by
      rw [Matrix.det_mul]; exact hdetAT.mul hdetA
    calc A⁻¹ * (A⁻¹)ᵀ = (Aᵀ * A)⁻¹ * ((Aᵀ * A) * (A⁻¹ * (A⁻¹)ᵀ)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetG, Matrix.one_mul]
      _ = (Aᵀ * A)⁻¹ := by rw [hmul, Matrix.mul_one]
  have hsq : ‖A⁻¹‖ ^ 2 = ‖(Aᵀ * A)⁻¹‖ := by
    calc ‖A⁻¹‖ ^ 2 = ‖(A⁻¹)ᴴ‖ * ‖(A⁻¹)ᴴ‖ := by rw [pow_two, Matrix.l2_opNorm_conjTranspose]
      _ = ‖((A⁻¹)ᴴ)ᴴ * (A⁻¹)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self (A⁻¹)ᴴ).symm
      _ = ‖A⁻¹ * (A⁻¹)ᵀ‖ := by
          rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ‖(Aᵀ * A)⁻¹‖ := by rw [hinv_eq]
  rw [hsq, (posDef_transpose_mul_self_of_isUnit hA).l2_opNorm_inv_eq_inv_minEigenvalue]

/-- Operator-level form of `l2_opNorm_inv_sq_eq_inv_minEigenvalue` connecting
`ContinuousLinearMap.inverse` of `Matrix.toEuclideanCLM A` to `λ_min(Aᵀ * A)⁻¹`. -/
theorem l2_opNorm_inverse_toEuclideanCLM_sq_eq_inv_minEigenvalue {d : ℕ} [NeZero d]
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A).inverse‖ ^ 2 =
      ((posDef_transpose_mul_self_of_isUnit hA).isHermitian.minEigenvalue)⁻¹ := by
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  rw [← Matrix.coe_toEuclideanCLE A hdet, ContinuousLinearMap.inverse_equiv]
  have hsymm : ((A.toEuclideanCLE hdet).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
    ext x; simp [Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]
  rw [hsymm, Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_inv_sq_eq_inv_minEigenvalue hA]

/-- When every mixed second derivative operator `mixedSecondDerivOp L_d (U k) i j` is
represented by an invertible matrix `A k i j`, the finite regularisation loss `lossRegReal` equals
the sum of reciprocal smallest eigenvalues of `(A k i j)ᵀ * (A k i j)`. -/
theorem lossRegReal_eq_sum_inv_minEigenvalue {d K N M : ℕ} [NeZero d] [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (A : Fin K → Fin (N - 1) → ZMod M → Matrix (Fin d) (Fin d) ℝ)
    (hrep : ∀ k i j, mixedSecondDerivOp L_d (U k) i j = Matrix.toEuclideanCLM (𝕜 := ℝ) (A k i j))
    (hunit : ∀ k i j, IsUnit (A k i j)) :
    lossRegReal L_d U = ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M,
      ((posDef_transpose_mul_self_of_isUnit (hunit k i j)).isHermitian.minEigenvalue)⁻¹ := by
  rw [lossRegReal_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hrep k i j, l2_opNorm_inverse_toEuclideanCLM_sq_eq_inv_minEigenvalue (hunit k i j)]

/-- When every mixed second derivative operator `mixedSecondDerivOp L_d (U k) i j` is
represented by an invertible matrix `A k i j`, the extended-real regularisation loss `lossReg`
equals the sum of `ENNReal.ofReal` of reciprocal smallest eigenvalues of `(A k i j)ᵀ * (A k i j)`.
-/
theorem lossReg_eq_sum_inv_minEigenvalue {d K N M : ℕ} [NeZero d] [NeZero M]
    (L_d : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Fin K → Fin (N + 1) → ZMod M → EuclideanSpace ℝ (Fin d))
    (A : Fin K → Fin (N - 1) → ZMod M → Matrix (Fin d) (Fin d) ℝ)
    (hrep : ∀ k i j, mixedSecondDerivOp L_d (U k) i j = Matrix.toEuclideanCLM (𝕜 := ℝ) (A k i j))
    (hunit : ∀ k i j, IsUnit (A k i j)) :
    lossReg L_d U = ∑ k : Fin K, ∑ i : Fin (N - 1), ∑ j : ZMod M,
      ENNReal.ofReal
        ((posDef_transpose_mul_self_of_isUnit (hunit k i j)).isHermitian.minEigenvalue)⁻¹ := by
  have hinv : ∀ k i j, (mixedSecondDerivOp L_d (U k) i j).IsInvertible := fun k i j ↦ by
    have hdet : (A k i j).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp (hunit k i j)).ne_zero
    rw [hrep k i j]
    exact ⟨(A k i j).toEuclideanCLE hdet, Matrix.coe_toEuclideanCLE (A k i j) hdet⟩
  rw [lossReg_eq_ofReal_lossRegReal L_d U hinv, lossRegReal_eq_sum_inv_minEigenvalue L_d U A hrep
    hunit]
  have hnonneg : ∀ k i j,
      0 ≤ ((posDef_transpose_mul_self_of_isUnit (hunit k i j)).isHermitian.minEigenvalue)⁻¹ :=
    fun k i j ↦
      inv_nonneg.mpr (posDef_transpose_mul_self_of_isUnit (hunit k i j)).minEigenvalue_pos.le
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hnonneg k i j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg k i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnonneg k i j)]

/-- **One-dimensional ($d = 1$) specialization of the inverse spectral norm**: for an invertible
$1 \times 1$ real matrix `A`, `‖A⁻¹‖ = |A 0 0|⁻¹`. -/
theorem l2_opNorm_inv_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A 0 0 ≠ 0) :
    ‖A⁻¹‖ = |A 0 0|⁻¹ := by
  have hdiag : A⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (A 0 0)⁻¹) := by
    ext i j
    fin_cases i; fin_cases j
    have hdet : A.det = A 0 0 := Matrix.det_fin_one A
    have h1 : (A * A⁻¹) 0 0 = 1 := by
      rw [Matrix.mul_nonsing_inv A (by rw [hdet]; exact isUnit_iff_ne_zero.mpr hA)]
      rfl
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.diagonal_apply_eq] at h1 ⊢
    exact (eq_inv_of_mul_eq_one_right h1)
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def, Real.norm_eq_abs]

/-- **One-dimensional ($d = 1$) squared inverse spectral norm**: for a $1 \times 1$ real matrix
with `A 0 0 ≠ 0`, `‖A⁻¹‖ ^ 2 = (A 0 0)⁻¹ ^ 2`. -/
theorem l2_opNorm_inv_sq_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A 0 0 ≠ 0) :
    ‖A⁻¹‖ ^ 2 = (A 0 0)⁻¹ ^ 2 := by
  rw [l2_opNorm_inv_fin_one hA, ← abs_inv, sq_abs]

end SpectralConditioning

end Papers.arxiv_2302_08232
