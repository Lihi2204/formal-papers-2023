/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Definitions, Gradients, Gradient Flows, and Bregman Divergence

This module establishes the foundational mathematical objects for
*Robust Implicit Regularization via Weight Normalization* (`arXiv:2305.05448v4`):

- Entrywise Hadamard products, natural and real powers, componentwise logarithms, and entrywise
  positivity/non-negativity predicates on `EuclideanSpace ℝ (Fin N)`.
- Orthogonal projections $\mathcal{P}_{\mathbf{A}} = \mathbf{A}^\dagger \mathbf{A}$ (via
  `LinearMap.moorePenroseInverse`) and $\mathcal{P}_{\mathbf{u}} = \mathbf{u}\mathbf{u}^\top /
  \|\mathbf{u}\|_2^2$.
- Polar weight-normalization parameterization $\mathbf{x} = (r / \|\mathbf{u}\|_2)\mathbf{u}$,
  factorized objectives $\mathcal{L}(\mathbf{x})$ and $\widetilde{\mathcal{L}}(r, \mathbf{u})$,
  exact directional/chain-rule derivatives (`\eqref{eq:dLdx}`–`\eqref{eq:dLdw}`), and
  continuous-time gradient flows without and with weight normalization (`\eqref{eq:dxdt}`,
  `\eqref{eq:dgdt}`–`\eqref{eq:dwdt}`).
- Non-negative solution set $S_+$, weighted $\ell_1$-norm $\|\cdot\|_{\mathbf{w},1}$, threshold
  constant $c_L$, error functional $\epsilon(\beta_1, \beta_{\min})$, rescaling factor
  $\gamma(r_0, r)$, and magnification factor $\rho$.
- General Bregman divergence $D_F(p, q)$ (`\ref{def:Bregman_Divergence}`) with non-negativity and
  strict convexity in the first argument (`\ref{lemma:Bregman_divergence}`).

## Main declarations

- `Papers.arxiv_2305_05448.hadamardMul`, `hadamardPowNat`, `hadamardPowReal`, `vecLog`,
  `onesVec`, `isPosVec`, `isNonnegVec`.
- `Papers.arxiv_2305_05448.projA`, `projU`, `projA_isSymmetric`, `projA_idempotent`,
  `inner_projA_eq_zero_of_mulVec_eq_zero`, `norm_moorePenrose_le_of_mulVec_eq`.
- `Papers.arxiv_2305_05448.polarParam`, `factorizedLoss`, `gradFactorizedLoss`, `wnLoss`,
  `gradWnLossR`, `gradWnLossU`, `IsUnnormGradientFlow`, `IsWnGradientFlow`.
- `Papers.arxiv_2305_05448.nonnegSolSet`, `weightedL1Norm`, `minWeightedL1Norm`,
  `exists_isMinOn_weightedL1Norm`, `thresholdConst`, `l1ErrorBound`, `rescalingFactor`,
  `magnificationFactor`.
- `Papers.arxiv_2305_05448.bregmanDiv`, `bregmanDiv_nonneg_of_convexOn`,
  `strictConvexOn_bregmanDiv_left`.

## Source correspondence

- `\label{eq:polar}` (`main.tex:262`): `polarParam`.
- `\label{eq:factorized_loss}`, `\label{eq:dxdt}` (`main.tex:353-360`):
  `factorizedLoss`, `IsUnnormGradientFlow`.
- `\label{eq:factorized_loss_weight_normalization}`, `\label{eq:dwdt}`
  (`main.tex:363-376`): `wnLoss`, `IsWnGradientFlow`.
- `\label{subsection:notation}` (`main.tex:380-384`): `projA`, `projU`, `hadamardMul`,
  `hadamardPowNat`, `hadamardPowReal`, `vecLog`, `onesVec`, `isPosVec`, `isNonnegVec`,
  `nonnegSolSet`, `weightedL1Norm`.
- `\label{eq:cL}`, `\label{eq:rho}` (`main.tex:410-432`):
  `thresholdConst`, `l1ErrorBound`, `magnificationFactor`.
- `\label{eq:dLdx}`, `\label{eq:dLdw}` (`main.tex:554-556`):
  `gradFactorizedLoss`, `gradWnLossR`, `gradWnLossU`,
  `hasDerivAt_factorizedLoss_comp`, `hasDerivAt_wnLoss_comp`.
- `\label{eq:re-scaling factor}` (`main.tex:742-744`): `rescalingFactor`.
- `\label{def:Bregman_Divergence}`, `\label{lemma:Bregman_divergence}` (`main.tex:911-920`):
  `bregmanDiv`, `bregmanDiv_nonneg_of_convexOn`, `strictConvexOn_bregmanDiv_left`.

## Formalization notes

None in this definitions module (note `\eqref{eq:eps}` at `main.tex:421` prints exponent
$1 - L/2$ in `v4`; `l1ErrorBound` uses the intended Chou–Maly–Rauhut exponent $1 - 2/L$).
-/

public section

noncomputable section

open Filter Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Entrywise Vector Operations and Positivity Predicates -/

section VectorOps

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^N$. -/
def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))

theorem onesVec_def (N : ℕ) : onesVec N = WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)) := by
  unfold onesVec; rfl

@[simp]
theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by
  unfold onesVec; rfl

/-- Entrywise strict positivity $\mathbf{x} > 0$. -/
def isPosVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ i : Fin N, 0 < x i

theorem isPosVec_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    isPosVec x = ∀ i : Fin N, 0 < x i := by
  unfold isPosVec; rfl

@[simp]
theorem isPosVec_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    isPosVec x ↔ ∀ i : Fin N, 0 < x i := by
  unfold isPosVec; exact Iff.rfl

/-- Entrywise non-negativity $\mathbf{x} \ge 0$. -/
def isNonnegVec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ i : Fin N, 0 ≤ x i

theorem isNonnegVec_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    isNonnegVec x = ∀ i : Fin N, 0 ≤ x i := by
  unfold isNonnegVec; rfl

@[simp]
theorem isNonnegVec_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    isNonnegVec x ↔ ∀ i : Fin N, 0 ≤ x i := by
  unfold isNonnegVec; exact Iff.rfl

theorem isPosVec.isNonnegVec {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : isPosVec x) :
    isNonnegVec x :=
  fun i ↦ le_of_lt (hx i)

/-- Entrywise Hadamard product $\mathbf{x} \odot \mathbf{y}$ on `EuclideanSpace ℝ (Fin N)`. -/
def hadamardMul {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ x i * y i)

theorem hadamardMul_def {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    hadamardMul x y = WithLp.toLp 2 (fun i : Fin N ↦ x i * y i) := by
  unfold hadamardMul; rfl

@[simp]
theorem hadamardMul_apply {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    hadamardMul x y i = x i * y i := by
  unfold hadamardMul; rfl

theorem hadamardMul_comm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    hadamardMul x y = hadamardMul y x := by
  ext i; simp [mul_comm]

theorem hadamardMul_assoc {N : ℕ} (x y z : EuclideanSpace ℝ (Fin N)) :
    hadamardMul (hadamardMul x y) z = hadamardMul x (hadamardMul y z) := by
  ext i; simp [mul_assoc]

/-- Entrywise natural-number power $\mathbf{x}^{\odot L}$ on `EuclideanSpace ℝ (Fin N)`. -/
def hadamardPowNat {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (L : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ x i ^ L)

theorem hadamardPowNat_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    hadamardPowNat x L = WithLp.toLp 2 (fun i : Fin N ↦ x i ^ L) := by
  unfold hadamardPowNat; rfl

@[simp]
theorem hadamardPowNat_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (L : ℕ) (i : Fin N) :
    hadamardPowNat x L i = x i ^ L := by
  unfold hadamardPowNat; rfl

@[simp]
theorem hadamardPowNat_zero {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    hadamardPowNat x 0 = onesVec N := by
  ext i; simp

@[simp]
theorem hadamardPowNat_one {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    hadamardPowNat x 1 = x := by
  ext i; simp

theorem isPosVec_hadamardPowNat {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : isPosVec x)
    (L : ℕ) : isPosVec (hadamardPowNat x L) :=
  fun i ↦ pow_pos (hx i) L

theorem isNonnegVec_hadamardPowNat {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : isNonnegVec x)
    (L : ℕ) : isNonnegVec (hadamardPowNat x L) :=
  fun i ↦ pow_nonneg (hx i) L

/-- Entrywise real power $\mathbf{x}^{\odot p}$ on `EuclideanSpace ℝ (Fin N)`. -/
def hadamardPowReal {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (p : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ x i ^ p)

theorem hadamardPowReal_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (p : ℝ) :
    hadamardPowReal x p = WithLp.toLp 2 (fun i : Fin N ↦ x i ^ p) := by
  unfold hadamardPowReal; rfl

@[simp]
theorem hadamardPowReal_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (p : ℝ) (i : Fin N) :
    hadamardPowReal x p i = x i ^ p := by
  unfold hadamardPowReal; rfl

theorem isPosVec_hadamardPowReal {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} (hx : isPosVec x)
    (p : ℝ) : isPosVec (hadamardPowReal x p) :=
  fun i ↦ Real.rpow_pos_of_pos (hx i) p

/-- Entrywise natural logarithm $\log(\mathbf{x})$ on `EuclideanSpace ℝ (Fin N)`. -/
def vecLog {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ Real.log (x i))

theorem vecLog_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    vecLog x = WithLp.toLp 2 (fun i : Fin N ↦ Real.log (x i)) := by
  unfold vecLog; rfl

@[simp]
theorem vecLog_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    vecLog x i = Real.log (x i) := by
  unfold vecLog; rfl

theorem inner_onesVec_eq_sum {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, onesVec N⟫_ℝ = ∑ i : Fin N, x i := by
  simp [PiLp.inner_apply]

end VectorOps

/-! ### Orthogonal Projections $\mathcal{P}_{\mathbf{A}}$ and $\mathcal{P}_{\mathbf{u}}$ -/

section Projections

theorem inner_transpose_mulVec_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) (z : EuclideanSpace ℝ (Fin N)) :
    ⟪Aᵀ.toEuclideanLin w, z⟫_ℝ = ⟪w, A.toEuclideanLin z⟫_ℝ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Orthogonal projection $\mathcal{P}_{\mathbf{A}} = \mathbf{A}^\dagger \mathbf{A}$ onto
$\ker(\mathbf{A})^\perp = \mathrm{range}(\mathbf{A}^\top)$. -/
def projA {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  (LinearMap.moorePenroseInverse A.toEuclideanLin).comp A.toEuclideanLin

theorem projA_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    projA A = (LinearMap.moorePenroseInverse A.toEuclideanLin).comp A.toEuclideanLin := by
  unfold projA; rfl

theorem projA_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    projA A x = LinearMap.moorePenroseInverse A.toEuclideanLin (A.toEuclideanLin x) := by
  unfold projA; rfl

theorem projA_isSymmetric {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    (projA A).IsSymmetric := by
  unfold projA
  exact A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp'

theorem projA_idempotent {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    projA A (projA A x) = projA A x := by
  have h := A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x
  simpa [projA_apply] using congrArg (LinearMap.moorePenroseInverse A.toEuclideanLin) h

theorem inner_projA_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪projA A x, y⟫_ℝ = ⟪x, projA A y⟫_ℝ :=
  projA_isSymmetric A x y

theorem inner_projA_eq_zero_of_mulVec_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {v : EuclideanSpace ℝ (Fin N)} (hv : A.toEuclideanLin v = 0)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪projA A x, v⟫_ℝ = 0 := by
  rw [inner_projA_eq, projA_apply, hv, map_zero, inner_zero_right]

theorem sub_projA_transpose_mulVec_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (w : EuclideanSpace ℝ (Fin M)) :
    Aᵀ.toEuclideanLin w - projA A (Aᵀ.toEuclideanLin w) = 0 := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_zero_left, inner_sub_left, inner_projA_eq,
    inner_transpose_mulVec_eq, inner_transpose_mulVec_eq]
  have hpen := A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply z
  rw [projA_apply, hpen, sub_self]

theorem norm_moorePenrose_le_of_mulVec_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {b : EuclideanSpace ℝ (Fin M)} {z : EuclideanSpace ℝ (Fin N)}
    (hz : A.toEuclideanLin z = b) :
    ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ≤ ‖z‖ := by
  have hdecomp : z = projA A z + (z - projA A z) := by abel
  have horth : ⟪projA A z, z - projA A z⟫_ℝ = 0 := by
    rw [inner_sub_right, ← inner_projA_eq, projA_idempotent, sub_self]
  have hpyth : ‖z‖ ^ 2 = ‖projA A z‖ ^ 2 + ‖z - projA A z‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hle_sq : ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← hz, ← projA_apply]
    nlinarith [sq_nonneg ‖z - projA A z‖]
  nlinarith [norm_nonneg (LinearMap.moorePenroseInverse A.toEuclideanLin b), norm_nonneg z]

theorem norm_moorePenrose_pos_of_mulVec_eq_of_ne_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {b : EuclideanSpace ℝ (Fin M)} {z : EuclideanSpace ℝ (Fin N)}
    (hz : A.toEuclideanLin z = b) (hb : b ≠ 0) :
    0 < ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ := by
  rw [norm_pos_iff]
  intro hzero
  have hpen := A.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply z
  rw [hz, hzero, map_zero] at hpen
  exact hb hpen.symm

/-- Orthogonal projection $\mathcal{P}_{\mathbf{u}} = \frac{\mathbf{u}\mathbf{u}^\top}
{\|\mathbf{u}\|_2^2}$ onto $\mathrm{span}\{\mathbf{u}\}$. -/
def projU {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y := (⟪u, y⟫_ℝ / ‖u‖ ^ 2) • u
  map_add' y₁ y₂ := by simp [inner_add_right, add_div, add_smul]
  map_smul' c y := by
    simp only [inner_smul_right, RingHom.id_apply]
    rw [mul_div_assoc, smul_smul]

@[simp]
theorem projU_apply {N : ℕ} (u y : EuclideanSpace ℝ (Fin N)) :
    projU u y = (⟪u, y⟫_ℝ / ‖u‖ ^ 2) • u := by
  unfold projU; rfl

theorem inner_self_sub_projU {N : ℕ} {u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    ⟪u, y - projU u y⟫_ℝ = 0 := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [inner_sub_right, projU_apply, inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hnorm, sub_self]

theorem projU_idempotent {N : ℕ} {u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    projU u (projU u y) = projU u y := by
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  simp only [projU_apply, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]

end Projections

/-! ### Non-Negative Solution Set, Weighted $\ell_1$ Norm, and Rate Constants -/

section OptimizationConstants

/-- Non-negative solution set $S_+ := \{\mathbf{z} \ge 0 : \mathbf{A}\mathbf{z} = \mathbf{b}\}$. -/
def nonnegSolSet {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {z | isNonnegVec z ∧ A.toEuclideanLin z = b}

theorem nonnegSolSet_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (b : EuclideanSpace ℝ (Fin M)) :
    nonnegSolSet A b = {z | isNonnegVec z ∧ A.toEuclideanLin z = b} := by
  unfold nonnegSolSet; rfl

@[simp]
theorem mem_nonnegSolSet_iff {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {z : EuclideanSpace ℝ (Fin N)} :
    z ∈ nonnegSolSet A b ↔ isNonnegVec z ∧ A.toEuclideanLin z = b := by
  unfold nonnegSolSet; exact Iff.rfl

/-- Weighted $\ell_1$-norm $\|\mathbf{z}\|_{\mathbf{w}, 1} := \|\mathbf{w} \odot \mathbf{z}\|_1$. -/
def weightedL1Norm {N : ℕ} (w z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N, |w i * z i|

theorem weightedL1Norm_def {N : ℕ} (w z : EuclideanSpace ℝ (Fin N)) :
    weightedL1Norm w z = ∑ i : Fin N, |w i * z i| := by
  unfold weightedL1Norm; rfl

theorem weightedL1Norm_nonneg {N : ℕ} (w z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ weightedL1Norm w z := by
  unfold weightedL1Norm
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem weightedL1Norm_eq_sum_of_nonneg {N : ℕ} {w z : EuclideanSpace ℝ (Fin N)}
    (hw : isNonnegVec w) (hz : isNonnegVec z) :
    weightedL1Norm w z = ∑ i : Fin N, w i * z i := by
  unfold weightedL1Norm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact abs_of_nonneg (mul_nonneg (hw i) (hz i))

/-- Minimum weighted $\ell_1$-norm
$Q := \min_{\mathbf{z} \in S_+} \|\mathbf{z}\|_{\mathbf{w},1}$. -/
def minWeightedL1Norm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf (weightedL1Norm w '' nonnegSolSet A b)

theorem minWeightedL1Norm_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (w : EuclideanSpace ℝ (Fin N)) :
    minWeightedL1Norm A b w = sInf (weightedL1Norm w '' nonnegSolSet A b) := by
  unfold minWeightedL1Norm; rfl

theorem exists_isMinOn_weightedL1Norm {M N : ℕ} [NeZero N] {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {w : EuclideanSpace ℝ (Fin N)}
    (hS : (nonnegSolSet A b).Nonempty) (hw : isPosVec w) :
    ∃ zstar ∈ nonnegSolSet A b,
      weightedL1Norm w zstar = minWeightedL1Norm A b w ∧
      ∀ z ∈ nonnegSolSet A b, minWeightedL1Norm A b w ≤ weightedL1Norm w z := by
  obtain ⟨z₀, hz₀⟩ := hS
  let C : ℝ := weightedL1Norm w z₀
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ w i)
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  let K : Set (EuclideanSpace ℝ (Fin N)) :=
    nonnegSolSet A b ∩ Metric.closedBall 0 (C / wmin)
  have hS_closed : IsClosed (nonnegSolSet A b) := by
    have h1 : IsClosed {z : EuclideanSpace ℝ (Fin N) | isNonnegVec z} := by
      have heq : {z : EuclideanSpace ℝ (Fin N) | isNonnegVec z} =
          ⋂ i : Fin N, {z : EuclideanSpace ℝ (Fin N) | 0 ≤ z i} := by ext z; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
    have h2 : IsClosed {z : EuclideanSpace ℝ (Fin N) | A.toEuclideanLin z = b} :=
      isClosed_eq A.toEuclideanLin.continuous_of_finiteDimensional continuous_const
    exact h1.inter h2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (C / wmin)).inter_left hS_closed
  have hz₀_mem_K : z₀ ∈ K := by
    refine ⟨hz₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_le : ‖z₀‖ ≤ ∑ i : Fin N, |z₀ i| := by
      have hsq : ‖z₀‖ ^ 2 ≤ (∑ i : Fin N, |z₀ i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin N, ‖z₀ i‖ ^ 2
            = ∑ i : Fin N, |z₀ i| ^ 2 := by simp [Real.norm_eq_abs]
          _ ≤ (∑ i : Fin N, |z₀ i|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [norm_nonneg z₀,
        Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z₀ i))]
    have hsum_le : ∑ i : Fin N, |z₀ i| ≤ C / wmin := by
      rw [le_div_iff₀ hwmin_pos, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : wmin ≤ w i := Finset.inf'_le (fun j ↦ w j) (Finset.mem_univ i)
      calc |z₀ i| * wmin ≤ |z₀ i| * w i := mul_le_mul_of_nonneg_left hwi (abs_nonneg _)
        _ = |w i * z₀ i| := by rw [abs_mul, abs_of_pos (hw i), mul_comm]
    exact hnorm_le.trans hsum_le
  have hcont : Continuous (weightedL1Norm w) := by
    unfold weightedL1Norm
    fun_prop
  obtain ⟨zstar, hzstar_K, hmin⟩ :=
    hK_compact.exists_isMinOn ⟨z₀, hz₀_mem_K⟩ hcont.continuousOn
  have hall : ∀ z ∈ nonnegSolSet A b, weightedL1Norm w zstar ≤ weightedL1Norm w z := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact hmin hzK
    · have hgt : C / wmin < ‖z‖ := by
        by_contra hle
        exact hzK ⟨hz, Metric.mem_closedBall.mpr (by simpa using not_lt.mp hle)⟩
      have hC_lt : C < weightedL1Norm w z := by
        have h1 : C < wmin * ‖z‖ := by
          have := (div_lt_iff₀ hwmin_pos).mp hgt
          linarith
        have h2 : wmin * ‖z‖ ≤ weightedL1Norm w z := by
          have hnorm_le : ‖z‖ ≤ ∑ i : Fin N, |z i| := by
            have hsq : ‖z‖ ^ 2 ≤ (∑ i : Fin N, |z i|) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              calc ∑ i : Fin N, ‖z i‖ ^ 2
                  = ∑ i : Fin N, |z i| ^ 2 := by simp [Real.norm_eq_abs]
                _ ≤ (∑ i : Fin N, |z i|) ^ 2 :=
                    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
            nlinarith [norm_nonneg z,
              Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z i))]
          calc wmin * ‖z‖ ≤ wmin * ∑ i : Fin N, |z i| :=
                mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hwmin_pos)
            _ = ∑ i : Fin N, wmin * |z i| := Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin N, |w i * z i| := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hwi : wmin ≤ w i := Finset.inf'_le (fun j ↦ w j) (Finset.mem_univ i)
                rw [abs_mul, abs_of_pos (hw i)]
                exact mul_le_mul_of_nonneg_right hwi (abs_nonneg _)
        linarith
      exact (hmin hz₀_mem_K).trans (le_of_lt hC_lt)
  have hbdd : BddBelow (weightedL1Norm w '' nonnegSolSet A b) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact weightedL1Norm_nonneg w z⟩
  have heq_inf : minWeightedL1Norm A b w = weightedL1Norm w zstar := by
    unfold minWeightedL1Norm
    exact le_antisymm (csInf_le hbdd ⟨zstar, hzstar_K.1, rfl⟩)
      (le_csInf ⟨weightedL1Norm w zstar, zstar, hzstar_K.1, rfl⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hall z hz))
  exact ⟨zstar, hzstar_K.1, heq_inf.symm, fun z hz ↦ heq_inf ▸ hall z hz⟩

/-- Initialization weight vector $\mathbf{w} = \tilde{\mathbf{x}}(0)^{\odot \frac{2}{L} - 1}$
in Theorem 2.1 of Chou–Maly–Rauhut (2023). -/
def initWeight {N : ℕ} (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    EuclideanSpace ℝ (Fin N) :=
  hadamardPowReal xtilde0 ((2 : ℝ) / (L : ℝ) - 1)

theorem initWeight_def {N : ℕ} (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    initWeight xtilde0 L = hadamardPowReal xtilde0 ((2 : ℝ) / (L : ℝ) - 1) := by
  unfold initWeight; rfl

/-- Initial weighted $\ell_1$-norm $\beta_1 = \|\tilde{\mathbf{x}}(0)\|_{\mathbf{w},1}$. -/
def betaOne {N : ℕ} (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) : ℝ :=
  weightedL1Norm (initWeight xtilde0 L) xtilde0

theorem betaOne_def {N : ℕ} (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    betaOne xtilde0 L = weightedL1Norm (initWeight xtilde0 L) xtilde0 := by
  unfold betaOne; rfl

/-- Minimum weighted initial coordinate $\beta_{\min} = \min_{n \in [N]} w_n \tilde{x}_n(0)$. -/
def betaMin {N : ℕ} [NeZero N] (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ initWeight xtilde0 L i * xtilde0 i)

theorem betaMin_def {N : ℕ} [NeZero N] (xtilde0 : EuclideanSpace ℝ (Fin N)) (L : ℕ) :
    betaMin xtilde0 L =
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin N ↦ initWeight xtilde0 L i * xtilde0 i) := by
  unfold betaMin; rfl

/-- Depth-dependent threshold constant $c_L$ (`\eqref{eq:cL}`). -/
def thresholdConst (L : ℕ) : ℝ :=
  if L = 2 then 1 else ((L : ℝ) / 2) ^ ((L : ℝ) / ((L : ℝ) - 2))

theorem thresholdConst_def (L : ℕ) :
    thresholdConst L =
      if L = 2 then 1 else ((L : ℝ) / 2) ^ ((L : ℝ) / ((L : ℝ) - 2)) := by
  unfold thresholdConst; rfl

/-- Weighted $\ell_1$-optimality error functional $\epsilon(\beta_1, \beta_{\min})$
(`\eqref{eq:eps}`). -/
def l1ErrorBound (L : ℕ) (Q β₁ βmin : ℝ) : ℝ :=
  if L = 2 then
    Real.log (β₁ / βmin) / Real.log (Q / β₁)
  else
    let γ : ℝ := 1 - (2 : ℝ) / (L : ℝ)
    (L : ℝ) * (β₁ ^ γ - βmin ^ γ) / (2 * Q ^ γ - (L : ℝ) * β₁ ^ γ)

theorem l1ErrorBound_def (L : ℕ) (Q β₁ βmin : ℝ) :
    l1ErrorBound L Q β₁ βmin =
      if L = 2 then Real.log (β₁ / βmin) / Real.log (Q / β₁)
      else
        let γ : ℝ := 1 - (2 : ℝ) / (L : ℝ)
        (L : ℝ) * (β₁ ^ γ - βmin ^ γ) / (2 * Q ^ γ - (L : ℝ) * β₁ ^ γ) := by
  unfold l1ErrorBound; rfl

/-- Rescaling factor $\gamma(r_0, r) := \frac{r}{r_0} \exp\left(\frac{r_0^2 - r^2}
{2\tilde{\eta}}\right)$ (`\eqref{eq:re-scaling factor}`). -/
def rescalingFactor (ηtilde r₀ r : ℝ) : ℝ :=
  (r / r₀) * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde))

theorem rescalingFactor_def (ηtilde r₀ r : ℝ) :
    rescalingFactor ηtilde r₀ r =
      (r / r₀) * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde)) := by
  unfold rescalingFactor; rfl

theorem rescalingFactor_self {ηtilde r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    rescalingFactor ηtilde r₀ r₀ = 1 := by
  simp [rescalingFactor, div_self hr₀]

/-- Magnification factor $\rho := \frac{r_0}{\|\mathbf{A}^\dagger \mathbf{b}\|_2^{1/L}}
\exp\left(\frac{\|\mathbf{A}^\dagger \mathbf{b}\|_2^{2/L} - r_0^2}{2\tilde{\eta}}\right)$
(`\eqref{eq:rho}`). -/
def magnificationFactor {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηtilde r₀ : ℝ) : ℝ :=
  let rstar : ℝ :=
    ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))
  (r₀ / rstar) * Real.exp ((rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde))

theorem magnificationFactor_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηtilde r₀ : ℝ) :
    magnificationFactor A b L ηtilde r₀ =
      let rstar : ℝ :=
        ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))
      (r₀ / rstar) * Real.exp ((rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde)) := by
  unfold magnificationFactor; rfl

theorem magnificationFactor_mul_rescalingFactor {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) {ηtilde r₀ : ℝ} (hr₀ : r₀ ≠ 0)
    (hb : LinearMap.moorePenroseInverse A.toEuclideanLin b ≠ 0) :
    magnificationFactor A b L ηtilde r₀ *
      rescalingFactor ηtilde r₀
        (‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))) = 1 := by
  set rstar : ℝ :=
    ‖LinearMap.moorePenroseInverse A.toEuclideanLin b‖ ^ ((1 : ℝ) / (L : ℝ))
  have hrstar : rstar ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (norm_pos_iff.mpr hb) _)
  simp only [magnificationFactor, rescalingFactor, rstar]
  calc ((r₀ / rstar) * Real.exp ((rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde))) *
        ((rstar / r₀) * Real.exp ((r₀ ^ 2 - rstar ^ 2) / (2 * ηtilde)))
      = ((r₀ / rstar) * (rstar / r₀)) *
          (Real.exp ((rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde)) *
            Real.exp ((r₀ ^ 2 - rstar ^ 2) / (2 * ηtilde))) := by ring
    _ = 1 * Real.exp ((rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde) +
          (r₀ ^ 2 - rstar ^ 2) / (2 * ηtilde)) := by
        rw [div_mul_div_cancel₀ hrstar, div_self hr₀, ← Real.exp_add]
    _ = 1 := by
        have hsum : (rstar ^ 2 - r₀ ^ 2) / (2 * ηtilde) +
            (r₀ ^ 2 - rstar ^ 2) / (2 * ηtilde) = 0 := by ring
        rw [hsum, Real.exp_zero, mul_one]

end OptimizationConstants

/-! ### Polar Parameterization, Losses, Gradients, and Gradient Flows -/

section LossesAndFlows

/-- Polar reparameterization $\mathbf{x} = \frac{r}{\|\mathbf{u}\|_2}\mathbf{u}$
(`\eqref{eq:polar}`). -/
def polarParam {N : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (r / ‖u‖) • u

theorem polarParam_def {N : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    polarParam r u = (r / ‖u‖) • u := by
  unfold polarParam; rfl

@[simp]
theorem polarParam_apply {N : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    polarParam r u i = (r / ‖u‖) * u i := by
  unfold polarParam; rfl

theorem norm_polarParam_of_ne_zero {N : ℕ} (r : ℝ) {u : EuclideanSpace ℝ (Fin N)}
    (hu : u ≠ 0) :
    ‖polarParam r u‖ = |r| := by
  rw [polarParam, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]

/-- Overparameterized diagonal linear loss $\mathcal{L}(\mathbf{x}) =
\frac{1}{2L} \|\mathbf{A}\mathbf{x}^{\odot L} - \mathbf{b}\|_2^2$
(`\eqref{eq:factorized_loss}`). -/
def factorizedLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / (2 * (L : ℝ))) * ‖A.toEuclideanLin (hadamardPowNat x L) - b‖ ^ 2

theorem factorizedLoss_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    factorizedLoss A b L x =
      (1 / (2 * (L : ℝ))) * ‖A.toEuclideanLin (hadamardPowNat x L) - b‖ ^ 2 := by
  unfold factorizedLoss; rfl

theorem factorizedLoss_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    0 ≤ factorizedLoss A b L x := by
  unfold factorizedLoss
  positivity

/-- Euclidean gradient $\nabla \mathcal{L}(\mathbf{x}) = [\mathbf{A}^\top
(\mathbf{A}\mathbf{x}^{\odot L} - \mathbf{b})] \odot (\mathbf{x}^{\odot (L-1)})$
(`\eqref{eq:dLdx}`). -/
def gradFactorizedLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  hadamardMul
    (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b))
    (hadamardPowNat x (L - 1))

theorem gradFactorizedLoss_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    gradFactorizedLoss A b L x =
      hadamardMul
        (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b))
        (hadamardPowNat x (L - 1)) := by
  unfold gradFactorizedLoss; rfl

@[simp]
theorem gradFactorizedLoss_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    gradFactorizedLoss A b L x i =
      (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat x L) - b)) i * x i ^ (L - 1) := by
  unfold gradFactorizedLoss; rfl

/-- Weight-normalized loss $\widetilde{\mathcal{L}}(r, \mathbf{u}) =
\mathcal{L}\left(\frac{r}{\|\mathbf{u}\|_2}\mathbf{u}\right)$
(`\eqref{eq:factorized_loss_weight_normalization}`). -/
def wnLoss {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  factorizedLoss A b L (polarParam r u)

theorem wnLoss_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    wnLoss A b L r u = factorizedLoss A b L (polarParam r u) := by
  unfold wnLoss; rfl

/-- Partial derivative $\nabla_r \widetilde{\mathcal{L}}(r, \mathbf{u}) =
\frac{\mathbf{u}^\top}{\|\mathbf{u}\|_2} \nabla \mathcal{L}
\left(\frac{r}{\|\mathbf{u}\|_2}\mathbf{u}\right)$ (`\eqref{eq:dLdg}`). -/
def gradWnLossR {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / ‖u‖) * ⟪u, gradFactorizedLoss A b L (polarParam r u)⟫_ℝ

theorem gradWnLossR_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    gradWnLossR A b L r u =
      (1 / ‖u‖) * ⟪u, gradFactorizedLoss A b L (polarParam r u)⟫_ℝ := by
  unfold gradWnLossR; rfl

/-- Partial gradient $\nabla_{\mathbf{u}} \widetilde{\mathcal{L}}(r, \mathbf{u}) =
\frac{r}{\|\mathbf{u}\|_2} (\mathbf{I} - \mathcal{P}_{\mathbf{u}}) \nabla \mathcal{L}
\left(\frac{r}{\|\mathbf{u}\|_2}\mathbf{u}\right)$ (`\eqref{eq:dLdw}`). -/
def gradWnLossU {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (r / ‖u‖) •
    (gradFactorizedLoss A b L (polarParam r u) -
      projU u (gradFactorizedLoss A b L (polarParam r u)))

theorem gradWnLossU_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    gradWnLossU A b L r u =
      (r / ‖u‖) •
        (gradFactorizedLoss A b L (polarParam r u) -
          projU u (gradFactorizedLoss A b L (polarParam r u))) := by
  unfold gradWnLossU; rfl

private lemma hasDerivAt_euclidean_apply {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx)

/-- Chain-rule derivative of $\mathcal{L}(\mathbf{x}(t))$ along a differentiable curve
$\mathbf{x} : \mathbb{R} \to \mathbb{R}^N$ (`\eqref{eq:dLdx}`). -/
theorem hasDerivAt_factorizedLoss_comp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 1 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ factorizedLoss A b L (x s))
      ⟪gradFactorizedLoss A b L (x t), x'⟫_ℝ t := by
  have hpow : ∀ i : Fin N,
      HasDerivAt (fun s ↦ x s i ^ L) ((L : ℝ) * x t i ^ (L - 1) * x' i) t := fun i ↦ by
    simpa [mul_comm, mul_left_comm] using (hasDerivAt_euclidean_apply hx i).fun_pow L
  have hres : ∀ j : Fin M,
      HasDerivAt (fun s ↦ (A.toEuclideanLin (hadamardPowNat (x s) L) - b) j)
        (∑ i : Fin N, A j i * ((L : ℝ) * x t i ^ (L - 1) * x' i)) t := fun j ↦ by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, A j i * x s i ^ L)
        (∑ i : Fin N, A j i * ((L : ℝ) * x t i ^ (L - 1) * x' i)) t := by
      simpa using HasDerivAt.fun_sum fun i _ ↦ (hpow i).const_mul (A j i)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      hsum.sub_const (b j)
  have hsq : HasDerivAt (fun s ↦ ∑ j : Fin M, (A.toEuclideanLin (hadamardPowNat (x s) L) - b) j ^ 2)
      (∑ j : Fin M, 2 * (A.toEuclideanLin (hadamardPowNat (x t) L) - b) j *
        (∑ i : Fin N, A j i * ((L : ℝ) * x t i ^ (L - 1) * x' i))) t := by
    have hterm : ∀ j : Fin M,
        HasDerivAt (fun s ↦ (A.toEuclideanLin (hadamardPowNat (x s) L) - b) j ^ 2)
          (2 * (A.toEuclideanLin (hadamardPowNat (x t) L) - b) j *
            (∑ i : Fin N, A j i * ((L : ℝ) * x t i ^ (L - 1) * x' i))) t := fun j ↦ by
      simpa [Nat.add_sub_cancel, mul_assoc] using (hres j).fun_pow 2
    simpa using HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hfun : (fun s ↦ factorizedLoss A b L (x s)) =
      (fun s ↦ (1 / (2 * (L : ℝ))) *
        ∑ j : Fin M, (A.toEuclideanLin (hadamardPowNat (x s) L) - b) j ^ 2) := by
    ext s
    simp [factorizedLoss_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  rw [hfun]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert hsq.const_mul (1 / (2 * (L : ℝ))) using 1
  rw [PiLp.inner_apply]
  simp only [gradFactorizedLoss_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hL_ne]

/-- Chain-rule derivative of $\widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ along differentiable
curves $(r, \mathbf{u})$ with $\mathbf{u}(t) \neq 0$ (`\eqref{eq:dLdg}`, `\eqref{eq:dLdw}`). -/
theorem hasDerivAt_wnLoss_comp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} (hL : 1 ≤ L)
    {r : ℝ → ℝ} {r' : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    {u' : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hr : HasDerivAt r r' t) (hu : HasDerivAt u u' t) (hut : u t ≠ 0) :
    HasDerivAt (fun s ↦ wnLoss A b L (r s) (u s))
      (gradWnLossR A b L (r t) (u t) * r' + ⟪gradWnLossU A b L (r t) (u t), u'⟫_ℝ) t := by
  have hnorm_sq_deriv : HasDerivAt (fun s ↦ ‖u s‖ ^ 2) ((2 : ℝ) * ⟪u t, u'⟫_ℝ) t := by
    have hsum : HasDerivAt (fun s ↦ ∑ i : Fin N, u s i ^ 2)
        (∑ i : Fin N, 2 * u t i * u' i) t := by
      simpa using HasDerivAt.fun_sum fun i _ ↦ by
        simpa [Nat.add_sub_cancel, mul_assoc] using (hasDerivAt_euclidean_apply hu i).fun_pow 2
    have hfun : (fun s ↦ ‖u s‖ ^ 2) = (fun s ↦ ∑ i : Fin N, u s i ^ 2) := by
      ext s; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    rw [hfun, PiLp.inner_apply, Finset.mul_sum]
    simpa [RCLike.inner_apply, conj_trivial, mul_assoc, mul_comm, mul_left_comm] using hsum
  have hnorm_sq_pos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hut)
  have hnorm_deriv : HasDerivAt (fun s ↦ ‖u s‖) ((1 / ‖u t‖) * ⟪u t, u'⟫_ℝ) t := by
    have hsqrt := hnorm_sq_deriv.sqrt (ne_of_gt hnorm_sq_pos)
    have hfun : (fun s ↦ Real.sqrt (‖u s‖ ^ 2)) = (fun s ↦ ‖u s‖) := by
      ext s; exact Real.sqrt_sq (norm_nonneg (u s))
    rw [hfun, Real.sqrt_sq (norm_nonneg (u t))] at hsqrt
    convert hsqrt using 1
    field_simp [norm_ne_zero_iff.mpr hut]
  have hdiv : HasDerivAt (fun s ↦ r s / ‖u s‖)
      ((r' * ‖u t‖ - r t * ((1 / ‖u t‖) * ⟪u t, u'⟫_ℝ)) / ‖u t‖ ^ 2) t :=
    hr.fun_div hnorm_deriv (norm_ne_zero_iff.mpr hut)
  have hpolar : HasDerivAt (fun s ↦ polarParam (r s) (u s))
      (((r' * ‖u t‖ - r t * ((1 / ‖u t‖) * ⟪u t, u'⟫_ℝ)) / ‖u t‖ ^ 2) • u t +
        (r t / ‖u t‖) • u') t := by
    have hfun : (fun s ↦ polarParam (r s) (u s)) = (fun s ↦ (r s / ‖u s‖) • u s) :=
      funext fun s ↦ polarParam_def (r s) (u s)
    rw [hfun]
    simpa [add_comm] using hdiv.fun_smul hu
  have hloss := hasDerivAt_factorizedLoss_comp A b hL hpolar
  have hnorm_ne : ‖u t‖ ≠ 0 := norm_ne_zero_iff.mpr hut
  have hwn_eq : (fun s ↦ wnLoss A b L (r s) (u s)) =
      (fun s ↦ factorizedLoss A b L (polarParam (r s) (u s))) :=
    funext fun s ↦ wnLoss_def A b L (r s) (u s)
  rw [hwn_eq]
  convert hloss using 1
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [gradWnLossR_def, gradWnLossU_def, projU_apply, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real]
  rw [real_inner_comm (u t) (gradFactorizedLoss A b L (polarParam (r t) (u t)))]
  field_simp [hnorm_ne]
  ring

/-- Gradient flow without weight normalization (`\eqref{eq:dxdt}`):
$\partial_t \mathbf{x}(t) = -\nabla \mathcal{L}(\mathbf{x}(t))$ for all $t \ge 0$. -/
def IsUnnormGradientFlow {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradFactorizedLoss A b L (x t)) t

theorem isUnnormGradientFlow_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (x : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsUnnormGradientFlow A b L x =
      ∀ t ≥ (0 : ℝ), HasDerivAt x (-gradFactorizedLoss A b L (x t)) t := by
  unfold IsUnnormGradientFlow; rfl

/-- Gradient flow with weight normalization (`\eqref{eq:dgdt}` and `\eqref{eq:dwdt}`):
$\partial_t r(t) = -\eta_r(t) \nabla_r \widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ and
$\partial_t \mathbf{u}(t) = -\eta_{\mathbf{u}}(t) \nabla_{\mathbf{u}}
\widetilde{\mathcal{L}}(r(t), \mathbf{u}(t))$ for all $t \ge 0$. -/
def IsWnGradientFlow {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηr ηu : ℝ → ℝ)
    (r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ t ≥ (0 : ℝ),
    HasDerivAt r (-ηr t * gradWnLossR A b L (r t) (u t)) t ∧
    HasDerivAt u (-ηu t • gradWnLossU A b L (r t) (u t)) t

theorem isWnGradientFlow_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) (L : ℕ) (ηr ηu : ℝ → ℝ)
    (r : ℝ → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsWnGradientFlow A b L ηr ηu r u =
      ∀ t ≥ (0 : ℝ),
        HasDerivAt r (-ηr t * gradWnLossR A b L (r t) (u t)) t ∧
        HasDerivAt u (-ηu t • gradWnLossU A b L (r t) (u t)) t := by
  unfold IsWnGradientFlow; rfl

end LossesAndFlows

/-! ### Bregman Divergence (`\ref{def:Bregman_Divergence}`, `\ref{lemma:Bregman_divergence}`) -/

section Bregman

/-- Bregman divergence $D_F(p, q) = F(p) - F(q) - \langle \nabla F(q), p - q \rangle$
(`\eqref{eq:Bregman_divergence_general}`). -/
def bregmanDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (gradF : E → E) (p q : E) : ℝ :=
  F p - F q - ⟪gradF q, p - q⟫_ℝ

theorem bregmanDiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (gradF : E → E) (p q : E) :
    bregmanDiv F gradF p q = F p - F q - ⟪gradF q, p - q⟫_ℝ := by
  unfold bregmanDiv; rfl

@[simp]
theorem bregmanDiv_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (gradF : E → E) (p : E) :
    bregmanDiv F gradF p p = 0 := by
  simp [bregmanDiv]

/-- Non-negativity of the Bregman divergence $D_F(p, q) \ge 0$ for convex differentiable $F$
(`\ref{lemma:Bregman_divergence}`, part 1). -/
theorem bregmanDiv_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {F : E → ℝ} {gradF : E → E} (hconv : ConvexOn ℝ Ω F)
    (hgrad : ∀ x ∈ Ω, HasFDerivAt F (innerSL ℝ (gradF x)) x) {p q : E} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    0 ≤ bregmanDiv F gradF p q := by
  let g : ℝ → ℝ := fun t ↦ F (q + t • (p - q))
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
    have hpt₁ : q + t₁ • (p - q) ∈ Ω := by
      have hcomb : (1 - t₁) • q + t₁ • p ∈ Ω :=
        hconv.1 hq hp (sub_nonneg.mpr ht₁.2) ht₁.1 (sub_add_cancel 1 t₁)
      convert hcomb using 1; module
    have hpt₂ : q + t₂ • (p - q) ∈ Ω := by
      have hcomb : (1 - t₂) • q + t₂ • p ∈ Ω :=
        hconv.1 hq hp (sub_nonneg.mpr ht₂.2) ht₂.1 (sub_add_cancel 1 t₂)
      convert hcomb using 1; module
    have hcomb_eq : q + (a * t₁ + b * t₂) • (p - q) =
        a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := by
      calc q + (a * t₁ + b * t₂) • (p - q)
          = (a + b) • q + (a * t₁ + b * t₂) • (p - q) := by rw [hab, one_smul]
        _ = a • (q + t₁ • (p - q)) + b • (q + t₂ • (p - q)) := by module
    simpa [g, hcomb_eq] using hconv.2 hpt₁ hpt₂ ha hb hab
  have hg_deriv : HasDerivAt g ⟪gradF q, p - q⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ q + t • (p - q)) (p - q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p - q)).const_add q
    have h0 : q + (0 : ℝ) • (p - q) = q := by simp
    have hq' : HasFDerivAt F (innerSL ℝ (gradF q)) (q + (0 : ℝ) • (p - q)) :=
      h0.symm ▸ hgrad q hq
    simpa [g, Function.comp_def] using hq'.comp_hasDerivAt 0 hline
  have hslope_le : ∀ t ∈ Ioo (0 : ℝ) 1, (g t - g 0) / t ≤ g 1 - g 0 := by
    intro t ht
    have hmem0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
    have hmem1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    have hle := hg_conv.2 hmem0 hmem1 (sub_nonneg.mpr (le_of_lt ht.2)) (le_of_lt ht.1)
      (sub_add_cancel 1 t)
    have hcomb : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hle
    rw [div_le_iff₀ ht.1]
    nlinarith
  have htends : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 ⟪gradF q, p - q⟫_ℝ) := by
    have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    simpa [smul_eq_mul, div_eq_inv_mul] using hd
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ g 1 - g 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hslope_le t ht
  have hle := le_of_tendsto htends hev
  have hg0 : g 0 = F q := by simp [g]
  have hg1 : g 1 = F p := by simp [g]
  rw [hg0, hg1] at hle
  rw [bregmanDiv]
  linarith

/-- Strict convexity of $p \mapsto D_F(p, q)$ on $\Omega$ for strictly convex $F$
(`\ref{lemma:Bregman_divergence}`, part 2). -/
theorem strictConvexOn_bregmanDiv_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set E} {F : E → ℝ} (hF : StrictConvexOn ℝ Ω F) (gradF : E → E) (q : E) :
    StrictConvexOn ℝ Ω (fun p ↦ bregmanDiv F gradF p q) := by
  refine ⟨hF.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [bregmanDiv_def, smul_eq_mul]
  have hstrict : F (a • x + b • y) < a * F x + b * F y := by
    simpa [smul_eq_mul] using hF.2 hx hy hxy ha hb hab
  have hlin : ⟪gradF q, (a • x + b • y) - q⟫_ℝ =
      a * ⟪gradF q, x - q⟫_ℝ + b * ⟪gradF q, y - q⟫_ℝ := by
    have heq : (a • x + b • y) - q = a • (x - q) + b • (y - q) := by
      calc (a • x + b • y) - q = (a • x + b • y) - (a + b) • q := by rw [hab, one_smul]
        _ = a • (x - q) + b • (y - q) := by module
    rw [heq, inner_add_right, inner_smul_right, inner_smul_right]
  have hconst : F q = a * F q + b * F q := by
    calc F q = (a + b) * F q := by rw [hab, one_mul]
      _ = a * F q + b * F q := add_mul a b (F q)
  linarith

end Bregman

end Papers.arxiv_2305_05448
