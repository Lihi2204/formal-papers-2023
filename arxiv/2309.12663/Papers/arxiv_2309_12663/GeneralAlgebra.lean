module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Aryampilly, Muthukumar Balasundaram,
   Aamir Rashid, "Quantization of Length in Spaces with Position-Dependent Noncommutativity",
   arXiv:2309.12663 (v1), https://arxiv.org/abs/2309.12663, DOI:
   https://doi.org/10.1142/S021988782450244X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# General D-Dimensional Ladder Operators for Position-Dependent Noncommutativity

Formalizes Section 2 of Aryampilly, Balasundaram, and Rashid (2023),
*Quantization of Length in Spaces with Position-Dependent Noncommutativity* (`arXiv:2309.12663v1`).

## Main declarations

* `Papers.arxiv_2309_12663.IsCompletelyAntisym`: complete antisymmetry of the 3-index Lie
  noncommutativity tensor $B^{\mu\nu\rho}$.
* `Papers.arxiv_2309_12663.HasPositionDepCommutator`: the combined canonical and
  position-dependent commutation relation
  $[\hat{x}^\mu, \hat{x}^\nu] = i(\theta^{\mu\nu} + B^{\mu\nu}{}_\rho \hat{x}^\rho)$.
* `Papers.arxiv_2309_12663.lengthSqOp`: the length-square operator
  $\hat{L}^2 = g_{\mu\nu} \hat{x}^\mu \hat{x}^\nu$.
* `Papers.arxiv_2309_12663.comm_lengthSqOp_linearOpTransform`: elimination of the quadratic
  $B$-anticommutator term in $[\hat{L}^2, \hat{a}^\sigma]$.
* `Papers.arxiv_2309_12663.comm_lengthSqOp_of_eigenvector`: derivation of the ladder relation
  $[\hat{L}^2, \hat{a}^\sigma] = \lambda \hat{a}^\sigma$ from the metric-lowered matrix
  eigenvalue equation.
* `Papers.arxiv_2309_12663.lengthSqOp_eq_scaled_transformed`: invariance identity
  $\hat{L}^2 = \gamma^{-1} \hat{A}^\dagger g \hat{A}$ under $U^\dagger g U = \gamma g$.

## Source correspondence

* Equations `(commutator1)`, `(length-square1)`, `(length-lad-comm)`, `(lad-op-exp1)`,
  `(U-eigen-op-eqn)`, `(U-eigeneqn)`, `(len-sq-X)`, and `(len-sq-AdaggerA)` of
  `Quantization_of_length.tex`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2309_12663

open scoped ComplexConjugate Matrix

section TensorDefs

/-- A three-index real tensor `B` is completely antisymmetric when it changes sign under
transposition of its first two indices and under transposition of its last two indices. -/
def IsCompletelyAntisym {D : ℕ} (B : Fin D → Fin D → Fin D → ℝ) : Prop :=
  (∀ μ ν ρ, B μ ν ρ = -B ν μ ρ) ∧ (∀ μ ν ρ, B μ ν ρ = -B μ ρ ν)

lemma isCompletelyAntisym_def {D : ℕ} (B : Fin D → Fin D → Fin D → ℝ) :
    IsCompletelyAntisym B ↔
      (∀ μ ν ρ, B μ ν ρ = -B ν μ ρ) ∧ (∀ μ ν ρ, B μ ν ρ = -B μ ρ ν) := by
  unfold IsCompletelyAntisym; rfl

lemma IsCompletelyAntisym.swap12 {D : ℕ} {B : Fin D → Fin D → Fin D → ℝ}
    (hB : IsCompletelyAntisym B) (μ ν ρ : Fin D) : B μ ν ρ = -B ν μ ρ :=
  (isCompletelyAntisym_def B).mp hB |>.1 μ ν ρ

lemma IsCompletelyAntisym.swap23 {D : ℕ} {B : Fin D → Fin D → Fin D → ℝ}
    (hB : IsCompletelyAntisym B) (μ ν ρ : Fin D) : B μ ν ρ = -B μ ρ ν :=
  (isCompletelyAntisym_def B).mp hB |>.2 μ ν ρ

lemma IsCompletelyAntisym.swap13 {D : ℕ} {B : Fin D → Fin D → Fin D → ℝ}
    (hB : IsCompletelyAntisym B) (μ ν ρ : Fin D) : B μ ν ρ = -B ρ ν μ := by
  calc
    B μ ν ρ = -B ν μ ρ := hB.swap12 μ ν ρ
    _ = -(-B ν ρ μ) := by rw [hB.swap23 ν μ ρ]
    _ = B ν ρ μ := neg_neg _
    _ = -B ρ ν μ := hB.swap12 ν ρ μ

/-- Lowering the third index of a 3-tensor `B` using a metric matrix `g`:
$B^{\mu\nu}{}_\rho = \sum_\kappa g_{\rho\kappa} B^{\mu\nu\kappa}$. -/
def lowerThird {D : ℕ} (g : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (μ ν ρ : Fin D) : ℝ :=
  ∑ κ : Fin D, g ρ κ * B μ ν κ

lemma lowerThird_def {D : ℕ} (g : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (μ ν ρ : Fin D) :
    lowerThird g B μ ν ρ = ∑ κ : Fin D, g ρ κ * B μ ν κ := by
  unfold lowerThird; rfl

@[simp]
lemma lowerThird_one {D : ℕ} (B : Fin D → Fin D → Fin D → ℝ) (μ ν ρ : Fin D) :
    lowerThird (1 : Matrix (Fin D) (Fin D) ℝ) B μ ν ρ = B μ ν ρ := by
  simp [lowerThird_def, Matrix.one_apply]

/-- Lowering the first index of $\theta^{\nu\rho}$ via a symmetric metric `g`:
$\theta_\mu{}^\rho = \sum_\nu g_{\mu\nu} \theta^{\nu\rho}$. -/
def lowerFirstTheta {D : ℕ} (g θ : Matrix (Fin D) (Fin D) ℝ) (μ ρ : Fin D) : ℝ :=
  ∑ ν : Fin D, g μ ν * θ ν ρ

lemma lowerFirstTheta_def {D : ℕ} (g θ : Matrix (Fin D) (Fin D) ℝ) (μ ρ : Fin D) :
    lowerFirstTheta g θ μ ρ = ∑ ν : Fin D, g μ ν * θ ν ρ := by
  unfold lowerFirstTheta; rfl

@[simp]
lemma lowerFirstTheta_one {D : ℕ} (θ : Matrix (Fin D) (Fin D) ℝ) (μ ρ : Fin D) :
    lowerFirstTheta (1 : Matrix (Fin D) (Fin D) ℝ) θ μ ρ = θ μ ρ := by
  simp [lowerFirstTheta_def, Matrix.one_apply]

/-- Lowering the first and third indices of `B` via `g`:
$B_\nu{}^\rho{}_\kappa = \sum_\mu g_{\nu\mu} B^{\mu\rho}{}_\kappa$. -/
def loweredB {D : ℕ} (g : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (ν ρ κ : Fin D) : ℝ :=
  ∑ μ : Fin D, g ν μ * lowerThird g B μ ρ κ

lemma loweredB_def {D : ℕ} (g : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (ν ρ κ : Fin D) :
    loweredB g B ν ρ κ = ∑ μ : Fin D, g ν μ * lowerThird g B μ ρ κ := by
  unfold loweredB; rfl

/-- `loweredB g B ν ρ κ` is antisymmetric in its first and third indices `ν, κ` whenever `B` is
completely antisymmetric. -/
lemma loweredB_antisymm {D : ℕ} (g : Matrix (Fin D) (Fin D) ℝ)
    {B : Fin D → Fin D → Fin D → ℝ} (hB : IsCompletelyAntisym B)
    (ν ρ κ : Fin D) : loweredB g B ν ρ κ = -loweredB g B κ ρ ν := by
  simp only [loweredB_def, lowerThird_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hB.swap13 μ ρ α]
  ring

end TensorDefs

section AlgebraOperators

variable {D : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The position-dependent noncommutative coordinate commutation relation
$[\hat{x}^\mu, \hat{x}^\nu] = i(\theta^{\mu\nu} + B^{\mu\nu}{}_\rho \hat{x}^\rho)$. -/
def HasPositionDepCommutator (g θ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (x : Fin D → A) : Prop :=
  ∀ μ ν : Fin D, ⁅x μ, x ν⁆ =
    Complex.I • ((θ μ ν : ℂ) • (1 : A) + ∑ ρ : Fin D, (lowerThird g B μ ν ρ : ℂ) • x ρ)

lemma hasPositionDepCommutator_def (g θ : Matrix (Fin D) (Fin D) ℝ)
    (B : Fin D → Fin D → Fin D → ℝ) (x : Fin D → A) :
    HasPositionDepCommutator g θ B x ↔
      ∀ μ ν : Fin D, ⁅x μ, x ν⁆ =
        Complex.I • ((θ μ ν : ℂ) • (1 : A) + ∑ ρ : Fin D, (lowerThird g B μ ν ρ : ℂ) • x ρ) := by
  unfold HasPositionDepCommutator; rfl

/-- The length-square operator $\hat{L}^2 = \sum_{\mu, \nu} g_{\mu\nu} \hat{x}^\mu \hat{x}^\nu$. -/
def lengthSqOp (g : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → A) : A :=
  ∑ μ : Fin D, ∑ ν : Fin D, (g μ ν : ℂ) • (x μ * x ν)

lemma lengthSqOp_def (g : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → A) :
    lengthSqOp g x = ∑ μ : Fin D, ∑ ν : Fin D, (g μ ν : ℂ) • (x μ * x ν) := by
  unfold lengthSqOp; rfl

/-- Transformed coordinate operator $\hat{a}^\sigma = \sum_\rho U^\sigma{}_\rho \hat{x}^\rho$. -/
def linearOpTransform (U : Matrix (Fin D) (Fin D) ℂ) (x : Fin D → A) (σ : Fin D) : A :=
  ∑ ρ : Fin D, U σ ρ • x ρ

lemma linearOpTransform_def (U : Matrix (Fin D) (Fin D) ℂ) (x : Fin D → A) (σ : Fin D) :
    linearOpTransform U x σ = ∑ ρ : Fin D, U σ ρ • x ρ := by
  unfold linearOpTransform; rfl

omit [Algebra ℂ A] in
private lemma bracket_mul_left (a b c : A) :
    ⁅a * b, c⁆ = a * ⁅b, c⁆ + ⁅a, c⁆ * b := by
  simp only [Ring.lie_def, mul_sub_left_distrib, mul_sub_right_distrib, mul_assoc]
  abel

private lemma bracket_smul_left (c : ℂ) (a b : A) : ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma bracket_smul_right (c : ℂ) (a b : A) : ⁅a, c • b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

omit [Algebra ℂ A] in
private lemma bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (b : A) :
    ⁅∑ i ∈ s, f i, b⁆ = ∑ i ∈ s, ⁅f i, b⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

omit [Algebra ℂ A] in
private lemma bracket_sum_right {ι : Type*} (s : Finset ι) (a : A) (f : ι → A) :
    ⁅a, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅a, f i⁆ := by
  simp only [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private lemma sum_anticomm_antisym_eq_zero {c : Fin D → Fin D → ℂ}
    (hc : ∀ ν κ, c ν κ = -c κ ν) (x : Fin D → A) :
    (∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)) = 0 := by
  have hswap :
      (∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)) =
        -(∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)) := by
    calc
      ∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)
          = ∑ κ : Fin D, ∑ ν : Fin D, c ν κ • (x ν * x κ + x κ * x ν) := Finset.sum_comm
      _ = ∑ ν : Fin D, ∑ κ : Fin D, c κ ν • (x κ * x ν + x ν * x κ) := rfl
      _ = ∑ ν : Fin D, ∑ κ : Fin D, (-c ν κ) • (x ν * x κ + x κ * x ν) := by
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun κ _ ↦ ?_
          rw [hc κ ν, add_comm (x κ * x ν)]
      _ = -(∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)) := by
          simp only [neg_smul, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • (∑ ν : Fin D, ∑ κ : Fin D, c ν κ • (x ν * x κ + x κ * x ν)) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hswap
  have hinv := congrArg ((2 : ℂ)⁻¹ • ·) h2
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, smul_zero] at hinv

/-- Elimination of the $B$-anticommutator term in $[\hat{L}^2, \hat{a}^\sigma]$ (Eq. (9) in
the source): when `g` is symmetric and `B` is completely antisymmetric, the quadratic $B$-term
vanishes identically and
$[\hat{L}^2, \hat{a}^\sigma] = 2i \sum_{\mu,\rho} \theta_\mu{}^\rho U^\sigma{}_\rho \hat{x}^\mu$.
-/
theorem comm_lengthSqOp_linearOpTransform {g θ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin D → Fin D → Fin D → ℝ} {x : Fin D → A}
    (hg : g.IsSymm) (hB : IsCompletelyAntisym B)
    (hcomm : HasPositionDepCommutator g θ B x)
    (U : Matrix (Fin D) (Fin D) ℂ) (σ : Fin D) :
    ⁅lengthSqOp g x, linearOpTransform U x σ⁆ =
      ∑ μ : Fin D, (2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ) • x μ := by
  rw [lengthSqOp_def, linearOpTransform_def, bracket_sum_left]
  simp_rw [bracket_sum_left, bracket_sum_right, bracket_smul_left, bracket_smul_right,
    bracket_mul_left]
  have hcomm' : ∀ μ ρ,
      ⁅x μ, x ρ⁆ =
        (Complex.I * (θ μ ρ : ℂ)) • (1 : A) +
          ∑ κ : Fin D, (Complex.I * (lowerThird g B μ ρ κ : ℂ)) • x κ := by
    intro μ ρ
    rw [(hasPositionDepCommutator_def g θ B x).mp hcomm μ ρ, smul_add, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
  have hsplit : ∀ μ ν ρ : Fin D,
      (g μ ν : ℂ) • U σ ρ • (x μ * ⁅x ν, x ρ⁆ + ⁅x μ, x ρ⁆ * x ν) =
        ((Complex.I * ((g μ ν * θ ν ρ : ℝ) : ℂ) * U σ ρ) • x μ +
          (Complex.I * ((g μ ν * θ μ ρ : ℝ) : ℂ) * U σ ρ) • x ν) +
        ((∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) • (x μ * x κ)) +
          (∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) • (x κ * x ν))) := by
    intro μ ν ρ
    rw [hcomm' ν ρ, hcomm' μ ρ]
    simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
      Finset.mul_sum, Finset.sum_mul, smul_add, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
    have h1 :
        ((g μ ν : ℂ) * (U σ ρ * (Complex.I * (θ ν ρ : ℂ)))) • x μ +
          ((g μ ν : ℂ) * (U σ ρ * (Complex.I * (θ μ ρ : ℂ)))) • x ν =
          (Complex.I * ((g μ ν : ℂ) * (θ ν ρ : ℂ)) * U σ ρ) • x μ +
          (Complex.I * ((g μ ν : ℂ) * (θ μ ρ : ℂ)) * U σ ρ) • x ν := by
      congr 1 <;> congr 1 <;> ring
    have h2 :
        (∑ κ : Fin D, ((g μ ν : ℂ) * (U σ ρ * (Complex.I * (lowerThird g B ν ρ κ : ℂ)))) •
            (x μ * x κ)) +
          (∑ κ : Fin D, ((g μ ν : ℂ) * (U σ ρ * (Complex.I * (lowerThird g B μ ρ κ : ℂ)))) •
            (x κ * x ν)) =
          (∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) • (x μ * x κ)) +
          (∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) • (x κ * x ν)) := by
      congr 1 <;> refine Finset.sum_congr rfl fun κ _ ↦ ?_ <;> congr 1 <;> ring
    rw [add_add_add_comm, h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have htheta :
      (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D,
          (Complex.I * ((g μ ν * θ ν ρ : ℝ) : ℂ) * U σ ρ) • x μ) +
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D,
          (Complex.I * ((g μ ν * θ μ ρ : ℝ) : ℂ) * U σ ρ) • x ν) =
      ∑ μ : Fin D,
        (2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ) • x μ := by
    have h2 :
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D,
          (Complex.I * ((g μ ν * θ μ ρ : ℝ) : ℂ) * U σ ρ) • x ν) =
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D,
          (Complex.I * ((g μ ν * θ ν ρ : ℝ) : ℂ) * U σ ρ) • x μ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [hg.apply μ ν]
    rw [h2, ← two_smul ℂ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Finset.smul_sum, smul_smul, lowerFirstTheta_def, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    ring
  have hBzero :
      (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ κ : Fin D,
          (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) • (x μ * x κ)) +
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ κ : Fin D,
          (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) • (x κ * x ν)) =
        0 := by
    have hre1 :
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) •
              (x μ * x κ)) =
          ∑ μ : Fin D, ∑ κ : Fin D,
            (Complex.I * ∑ ρ : Fin D, U σ ρ * (loweredB g B μ ρ κ : ℂ)) • (x μ * x κ) := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      calc
        ∑ ρ : Fin D, ∑ ν : Fin D, ∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) • (x μ * x κ)
            = ∑ ρ : Fin D, ∑ κ : Fin D, ∑ ν : Fin D,
                (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) •
                  (x μ * x κ) := by
              refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_comm
        _ = ∑ κ : Fin D, ∑ ρ : Fin D, ∑ ν : Fin D,
              (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B ν ρ κ : ℂ)))) •
                (x μ * x κ) := Finset.sum_comm
        _ = ∑ κ : Fin D,
              (Complex.I * ∑ ρ : Fin D, U σ ρ * (loweredB g B μ ρ κ : ℂ)) • (x μ * x κ) := by
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            simp only [← Finset.sum_smul, loweredB_def, Complex.ofReal_sum, Complex.ofReal_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    have hre2 :
        (∑ μ : Fin D, ∑ ν : Fin D, ∑ ρ : Fin D, ∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) •
              (x κ * x ν)) =
          ∑ ν : Fin D, ∑ κ : Fin D,
            (Complex.I * ∑ ρ : Fin D, U σ ρ * (loweredB g B ν ρ κ : ℂ)) • (x κ * x ν) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [Finset.sum_comm]
      calc
        ∑ ρ : Fin D, ∑ μ : Fin D, ∑ κ : Fin D,
            (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) • (x κ * x ν)
            = ∑ ρ : Fin D, ∑ κ : Fin D, ∑ μ : Fin D,
                (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) •
                  (x κ * x ν) := by
              refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_comm
        _ = ∑ κ : Fin D, ∑ ρ : Fin D, ∑ μ : Fin D,
              (Complex.I * (U σ ρ * ((g μ ν : ℂ) * (lowerThird g B μ ρ κ : ℂ)))) •
                (x κ * x ν) := Finset.sum_comm
        _ = ∑ κ : Fin D,
              (Complex.I * ∑ ρ : Fin D, U σ ρ * (loweredB g B ν ρ κ : ℂ)) • (x κ * x ν) := by
            refine Finset.sum_congr rfl fun κ _ ↦ ?_
            simp only [← Finset.sum_smul, loweredB_def, Complex.ofReal_sum, Complex.ofReal_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [hg.apply μ ν]
    rw [hre1, hre2, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add]
    refine sum_anticomm_antisym_eq_zero (fun ν κ ↦ ?_) x
    simp only [loweredB_antisymm g hB ν _ κ, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  rw [htheta, hBzero, add_zero]

/-- If row `σ` of `U` satisfies the eigenvalue equation
$2i \sum_\rho \theta_\mu{}^\rho U^\sigma{}_\rho = \lambda U^\sigma{}_\mu$ (Eq. (10)),
then `linearOpTransform U x σ` is a ladder operator with eigenvalue `lam`. -/
theorem comm_lengthSqOp_of_eigenvector {g θ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin D → Fin D → Fin D → ℝ} {x : Fin D → A}
    (hg : g.IsSymm) (hB : IsCompletelyAntisym B)
    (hcomm : HasPositionDepCommutator g θ B x)
    (U : Matrix (Fin D) (Fin D) ℂ) (σ : Fin D) (lam : ℂ)
    (heig : ∀ μ : Fin D,
      2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ = lam * U σ μ) :
    ⁅lengthSqOp g x, linearOpTransform U x σ⁆ = lam • linearOpTransform U x σ := by
  rw [comm_lengthSqOp_linearOpTransform hg hB hcomm U σ, linearOpTransform_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [heig μ, smul_smul]

/-- Conversely, when `{x μ}` are `ℂ`-linearly independent in `A`, the ladder relation
$[\hat{L}^2, \hat{a}^\sigma] = \lambda \hat{a}^\sigma$ forces the matrix eigenvalue equation. -/
theorem eigenvector_of_comm_lengthSqOp {g θ : Matrix (Fin D) (Fin D) ℝ}
    {B : Fin D → Fin D → Fin D → ℝ} {x : Fin D → A}
    (hg : g.IsSymm) (hB : IsCompletelyAntisym B)
    (hcomm : HasPositionDepCommutator g θ B x)
    (hx : LinearIndependent ℂ x) (U : Matrix (Fin D) (Fin D) ℂ) (σ : Fin D) (lam : ℂ)
    (hlad : ⁅lengthSqOp g x, linearOpTransform U x σ⁆ = lam • linearOpTransform U x σ) :
    ∀ μ : Fin D,
      2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ = lam * U σ μ := by
  rw [comm_lengthSqOp_linearOpTransform hg hB hcomm U σ, linearOpTransform_def, Finset.smul_sum]
    at hlad
  have hlin : (∑ μ : Fin D,
      (2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ) • x μ) =
      ∑ μ : Fin D, (lam * U σ μ) • x μ := by
    refine hlad.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
    rw [smul_smul]
  have hzero : ∑ μ : Fin D,
      (2 * Complex.I * ∑ ρ : Fin D, (lowerFirstTheta g θ μ ρ : ℂ) * U σ ρ - lam * U σ μ) • x μ =
      0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hlin, sub_self]
  have hcoeff := (linearIndependent_iff'.mp hx) Finset.univ _ hzero
  intro μ
  exact sub_eq_zero.mp (hcoeff μ (Finset.mem_univ μ))

end AlgebraOperators

section StarOperators

variable {D : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Symmetry of the metric and self-adjointness of the coordinates imply self-adjointness of
`lengthSqOp g x`. -/
theorem isSelfAdjoint_lengthSqOp {g : Matrix (Fin D) (Fin D) ℝ} {x : Fin D → A}
    (hg : g.IsSymm) (hx : ∀ μ, IsSelfAdjoint (x μ)) : IsSelfAdjoint (lengthSqOp g x) := by
  rw [IsSelfAdjoint, lengthSqOp_def, star_sum]
  conv_lhs =>
    arg 2; ext μ
    rw [star_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [star_smul, star_mul, (hx ν).star_eq, (hx μ).star_eq, Complex.star_def,
    Complex.conj_ofReal, hg.apply μ ν]

/-- Length-square invariance identity (Eqs. (11)-(12)): if the coordinates are self-adjoint and
`Uᴴ * g.map Complex.ofReal * U = γ • g.map Complex.ofReal` with `γ ≠ 0`, then
$\hat{L}^2 = \gamma^{-1} \sum_{\sigma, \tau} g_{\sigma\tau} (\hat{a}^\sigma)^* \hat{a}^\tau$. -/
theorem lengthSqOp_eq_scaled_transformed {g : Matrix (Fin D) (Fin D) ℝ} {x : Fin D → A}
    (hx : ∀ μ, IsSelfAdjoint (x μ)) (U : Matrix (Fin D) (Fin D) ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hU : Uᴴ * g.map Complex.ofReal * U = γ • g.map Complex.ofReal) :
    lengthSqOp g x =
      γ⁻¹ • ∑ σ : Fin D, ∑ τ : Fin D,
        (g σ τ : ℂ) • (star (linearOpTransform U x σ) * linearOpTransform U x τ) := by
  have hxstar : ∀ μ : Fin D, star (x μ) = x μ := fun μ ↦ (hx μ).star_eq
  have hterm : ∀ σ τ : Fin D,
      (g σ τ : ℂ) • (star (linearOpTransform U x σ) * linearOpTransform U x τ) =
        ∑ μ : Fin D, ∑ ν : Fin D,
          ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) := by
    intro σ τ
    simp only [linearOpTransform_def, star_sum, star_smul, Complex.star_def, hxstar,
      Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    congr 1
    ring
  have hexpand :
      (∑ σ : Fin D, ∑ τ : Fin D,
        (g σ τ : ℂ) • (star (linearOpTransform U x σ) * linearOpTransform U x τ)) =
        ∑ μ : Fin D, ∑ ν : Fin D,
          (Uᴴ * g.map Complex.ofReal * U) μ ν • (x μ * x ν) := by
    simp_rw [hterm]
    calc
      ∑ σ : Fin D, ∑ τ : Fin D, ∑ μ : Fin D, ∑ ν : Fin D,
          ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν)
          = ∑ μ : Fin D, ∑ σ : Fin D, ∑ τ : Fin D, ∑ ν : Fin D,
              ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) := by
            calc
              ∑ σ : Fin D, ∑ τ : Fin D, ∑ μ : Fin D, ∑ ν : Fin D,
                  ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν)
                  = ∑ σ : Fin D, ∑ μ : Fin D, ∑ τ : Fin D, ∑ ν : Fin D,
                      ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) := by
                    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
              _ = ∑ μ : Fin D, ∑ σ : Fin D, ∑ τ : Fin D, ∑ ν : Fin D,
                    ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) :=
                  Finset.sum_comm
      _ = ∑ μ : Fin D, ∑ ν : Fin D, ∑ σ : Fin D, ∑ τ : Fin D,
            ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          calc
            ∑ σ : Fin D, ∑ τ : Fin D, ∑ ν : Fin D,
                ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν)
                = ∑ σ : Fin D, ∑ ν : Fin D, ∑ τ : Fin D,
                    ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) := by
                  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
            _ = ∑ ν : Fin D, ∑ σ : Fin D, ∑ τ : Fin D,
                  ((g σ τ : ℂ) * (starRingEnd ℂ (U σ μ) * U τ ν)) • (x μ * x ν) :=
                Finset.sum_comm
      _ = ∑ μ : Fin D, ∑ ν : Fin D, (Uᴴ * g.map Complex.ofReal * U) μ ν • (x μ * x ν) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
            simp only [← Finset.sum_smul]
            congr 1
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
              Complex.star_def, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
            ring
  rw [hexpand, hU]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_smul, Finset.smul_sum]
  rw [lengthSqOp_def]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

end StarOperators

end Papers.arxiv_2309_12663
