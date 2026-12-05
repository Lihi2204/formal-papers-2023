module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16441.MultiOutput

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Two-Layer Linear Network Gradient Flow and Frozen-Kernel Dynamics

This module formalizes the two-layer linear network extension of the teacher-student grokking
model in `arXiv:2310.16441v1`:

- `twoLayerTrainLoss`, `twoLayerTrainLoss_eq_empiricalLoss`, `twoLayerGenLoss`,
  `twoLayerGenLoss_eq_frobeniusLoss`: equivalence of the two-layer empirical and generalization
  MSE losses to the single-layer losses of the effective weight matrices `S⁽⁰⁾ S⁽¹⁾` and
  `T⁽⁰⁾ T⁽¹⁾`.
- `hasDerivAt_twoLayerLoss_S0`, `hasDerivAt_twoLayerLoss_S1`, `hasDerivAt_twoLayerDiffMat`,
  `hasDerivAt_twoLayerHessianTrace`: layerwise directional gradients, coupled matrix
  gradient-flow ODE for `D(t) = S⁽⁰⁾(t) S⁽¹⁾(t) - T`, and exact half-Hessian trace derivative
  `dh/dt = -(4 η₀ / d_out) Tr((T + D)ᵀ Cov D)`.
- `expected_twoLayer_kernel_init`, `expected_twoLayer_halfHessianTrace_init`,
  `twoLayerFrozenKernel_losses`: initialization kernel expectations `E[S⁽⁰⁾ S⁽⁰⁾ᵀ] = (2 d_in)⁻¹ I`
  and `E[S⁽¹⁾ᵀ S⁽¹⁾] = (2 d_out)⁻¹ I`, expected half-Hessian trace `E[h₀] = 1/2`, and
  frozen-kernel (`h = 1/2`) linear solution with effective learning rate `η₀ / (2 d_out²)` and
  columnwise decomposition into single-output losses.
- `twoLayer_ode_and_hessian_trace_counterexample`, `twoLayer_frozen_loss_counterexample`:
  concrete ODE trajectory and loss counterexamples for the prefactors in Eq. `\ref{eq:GF_2layer}`
  and Eq. `\ref{eq:non_linear_metrics}`.

## Source correspondence

- `arXiv:2310.16441v1`, Section 4.1 (`\label{sec:2layer}`, Eqs. `\ref{eq:2_layer_loss}`,
  `\ref{eq:GF_2layer}`, `\ref{eq:non_linear_metrics}`) and Appendix E (`\label{sec:app_2layer}`,
  `Main_Arxiv.tex:914`, Eqs. `(919)`–`(994)`).

## Formalization notes

- Eq. `\ref{eq:GF_2layer}` / Eq. (964) writes `dD/dt = -2 η₀ (h / d_out²) Σ_tr D` and
  `dh/dt = -8 η₀ (T + D)ᵀ Σ_tr D`, omitting the factor of `2 d_out` in `dD/dt` (at `h = 1/2`
  matching `(978)`'s `η₀ → η₀ / (2 d_out²)` only with `dD/dt = -(2 η₀ (2 h) / d_out²) Σ_tr D`
  when `S⁽⁰⁾ S⁽⁰⁾ᵀ ≈ (2 d_in)⁻¹ I` and `S⁽¹⁾ᵀ S⁽¹⁾ ≈ (2 d_out)⁻¹ I` or the exact scalar
  coupled identity in `hasDerivAt_twoLayerDiffMat`) and omitting `Tr[...]` and the
  `1 / (2 d_out)` factor in `dh/dt` (true derivative is `-(4 η₀ / d_out) Tr((T + D)ᵀ Σ_tr D)`;
  see `twoLayer_ode_and_hessian_trace_counterexample`).
- Eq. `\ref{eq:non_linear_metrics}` requires `L^{1-layer}` to be the `d_out`-output loss
  `(1 / d_out) L^{d_out = 1}` rather than the `d_out = 1` scalar-output loss (see
  `twoLayer_frozen_loss_counterexample`).
-/

public section

namespace Papers.arxiv_2310_16441

open Matrix Finset BigOperators MeasureTheory
open scoped NNReal

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section TwoLayer

private lemma hasDerivAt_matrix_entry {m n : ℕ}
    {S : ℝ → Matrix (Fin m) (Fin n) ℝ} {S' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ S s i j) (S' i j) t := by
  have hi : HasDerivAt (fun s ↦ S s i) (S' i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin n → ℝ) i
      |>.hasFDerivAt).comp_hasDerivAt t hS
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
    |>.hasFDerivAt).comp_hasDerivAt t hi

private lemma hasDerivAt_matrix_of_entries {m n : ℕ}
    {S : ℝ → Matrix (Fin m) (Fin n) ℝ} {S' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i : Fin m, ∀ j : Fin n, HasDerivAt (fun s ↦ S s i j) (S' i j) t) :
    HasDerivAt S S' t := by
  dsimp only [HasDerivAt, HasDerivAtFilter] at h ⊢
  exact hasFDerivAtFilter_pi.mpr fun i ↦ hasFDerivAtFilter_pi.mpr fun j ↦ h i j

/-- Empirical training MSE loss of a two-layer linear network `x ↦ (S⁽¹⁾)ᵀ (S⁽⁰⁾)ᵀ x` against
teacher `x ↦ (T⁽¹⁾)ᵀ (T⁽⁰⁾)ᵀ x` (Eq. `\ref{eq:2_layer_loss}` with linear activation `σ(z) = z`). -/
noncomputable def twoLayerTrainLoss {N dIn dH dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) : ℝ :=
  ((N : ℝ) * (dOut : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin dOut,
    (((S1ᵀ).mulVec ((S0ᵀ).mulVec (x i)) - (T1ᵀ).mulVec ((T0ᵀ).mulVec (x i))) j) ^ 2

theorem twoLayerTrainLoss_def {N dIn dH dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) :
    twoLayerTrainLoss x S0 T0 S1 T1 =
      ((N : ℝ) * (dOut : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin dOut,
        (((S1ᵀ).mulVec ((S0ᵀ).mulVec (x i)) - (T1ᵀ).mulVec ((T0ᵀ).mulVec (x i))) j) ^ 2 := by
  unfold twoLayerTrainLoss
  rfl

/-- Two-layer linear training loss equals the single-layer empirical loss of the effective weight
matrices `S = S⁽⁰⁾ S⁽¹⁾` and `T = T⁽⁰⁾ T⁽¹⁾`. -/
theorem twoLayerTrainLoss_eq_empiricalLoss {N dIn dH dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) :
    twoLayerTrainLoss x S0 T0 S1 T1 = empiricalLoss x (S0 * S1) (T0 * T1) := by
  rw [twoLayerTrainLoss_def, empiricalLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [Pi.sub_apply, mulVec, dotProduct, transpose_apply, col_apply]
  have hS : (∑ k : Fin dH, S1 k j * ∑ l : Fin dIn, S0 l k * x i l) =
      ∑ l : Fin dIn, (∑ k : Fin dH, S0 l k * S1 k j) * x i l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hT : (∑ k : Fin dH, T1 k j * ∑ l : Fin dIn, T0 l k * x i l) =
      ∑ l : Fin dIn, (∑ k : Fin dH, T0 l k * T1 k j) * x i l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hS, hT, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  ring

/-- Generalization MSE loss of a two-layer linear network `x ↦ (S⁽¹⁾)ᵀ (S⁽⁰⁾)ᵀ x` against
teacher `x ↦ (T⁽¹⁾)ᵀ (T⁽⁰⁾)ᵀ x` over input distribution `X` (Eq. `\ref{eq:2_layer_loss}`). -/
noncomputable def twoLayerGenLoss {Ω : Type*} [MeasureSpace Ω] {dIn dH dOut : ℕ}
    (X : Ω → Fin dIn → ℝ)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) : ℝ :=
  ∫ ω, (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
    (((S1ᵀ).mulVec ((S0ᵀ).mulVec (X ω)) - (T1ᵀ).mulVec ((T0ᵀ).mulVec (X ω))) j) ^ 2

theorem twoLayerGenLoss_def {Ω : Type*} [MeasureSpace Ω] {dIn dH dOut : ℕ}
    (X : Ω → Fin dIn → ℝ)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) :
    twoLayerGenLoss X S0 T0 S1 T1 =
      ∫ ω, (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
        (((S1ᵀ).mulVec ((S0ᵀ).mulVec (X ω)) - (T1ᵀ).mulVec ((T0ᵀ).mulVec (X ω))) j) ^ 2 := by
  unfold twoLayerGenLoss
  rfl

/-- Under i.i.d. standard normal inputs `X ~ N(0, I)`, the two-layer linear generalization MSE
loss equals the single-layer `frobeniusLoss` of the effective weight difference `S⁽⁰⁾ S⁽¹⁾ -
T⁽⁰⁾ T⁽¹⁾`. -/
theorem twoLayerGenLoss_eq_frobeniusLoss {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn dH dOut : ℕ} {X : Ω → Fin dIn → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 1) volume)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) volume)
    (S0 T0 : Matrix (Fin dIn) (Fin dH) ℝ)
    (S1 T1 : Matrix (Fin dH) (Fin dOut) ℝ) :
    twoLayerGenLoss X S0 T0 S1 T1 = frobeniusLoss (S0 * S1 - T0 * T1) := by
  rw [twoLayerGenLoss_def]
  have hint_eq :
      (fun ω ↦ (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
        (((S1ᵀ).mulVec ((S0ᵀ).mulVec (X ω)) -
          (T1ᵀ).mulVec ((T0ᵀ).mulVec (X ω))) j) ^ 2) =
        fun ω ↦ (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, ((S0 * S1 - T0 * T1).col j ⬝ᵥ X ω) ^ 2 := by
    ext ω
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [Pi.sub_apply, mulVec, dotProduct, transpose_apply, col_apply]
    have hS : (∑ k : Fin dH, S1 k j * ∑ l : Fin dIn, S0 l k * X ω l) =
        ∑ l : Fin dIn, (∑ k : Fin dH, S0 l k * S1 k j) * X ω l := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hT : (∑ k : Fin dH, T1 k j * ∑ l : Fin dIn, T0 l k * X ω l) =
        ∑ l : Fin dIn, (∑ k : Fin dH, T0 l k * T1 k j) * X ω l := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hS, hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    ring
  rw [hint_eq]
  exact expected_generalization_loss_eq_frobeniusLoss hLaw hIndep (S0 * S1) (T0 * T1)

/-- Directional derivative of the two-layer empirical loss `L_tr(S⁽⁰⁾, S⁽¹⁾) = gramLoss Cov
(S⁽⁰⁾ S⁽¹⁾ - T)` with respect to the first layer `S⁽⁰⁾` along direction `H₀`, giving the
gradient `(2 / dOut) Cov (S⁽⁰⁾ S⁽¹⁾ - T) S⁽¹⁾ᵀ` (Eq. `(931)`). -/
theorem hasDerivAt_twoLayerLoss_S0 {dIn dH dOut : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (S0 : Matrix (Fin dIn) (Fin dH) ℝ) (S1 : Matrix (Fin dH) (Fin dOut) ℝ)
    (T : Matrix (Fin dIn) (Fin dOut) ℝ) (H₀ : Matrix (Fin dIn) (Fin dH) ℝ) :
    HasDerivAt (fun s : ℝ ↦ gramLoss Cov ((S0 + s • H₀) * S1 - T))
      (Matrix.trace (H₀ᵀ * ((2 / (dOut : ℝ)) • (Cov * (S0 * S1 - T) * S1ᵀ)))) 0 := by
  have hfn : (fun s : ℝ ↦ gramLoss Cov ((S0 + s • H₀) * S1 - T)) =
      fun s : ℝ ↦ gramLoss Cov ((S0 * S1 - T) + s • (H₀ * S1)) := by
    ext s
    rw [Matrix.add_mul, Matrix.smul_mul]
    congr 1
    abel
  rw [hfn]
  have hd := hasDerivAt_gramLoss_along hCov (S0 * S1 - T) (H₀ * S1)
  convert hd using 1
  rw [Matrix.transpose_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  calc Matrix.trace (H₀ᵀ * (Cov * (S0 * S1 - T) * S1ᵀ))
      = Matrix.trace ((H₀ᵀ * (Cov * (S0 * S1 - T))) * S1ᵀ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (S1ᵀ * (H₀ᵀ * (Cov * (S0 * S1 - T)))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (S1ᵀ * H₀ᵀ * (Cov * (S0 * S1 - T))) := by simp only [Matrix.mul_assoc]

/-- Directional derivative of the two-layer empirical loss `L_tr(S⁽⁰⁾, S⁽¹⁾) = gramLoss Cov
(S⁽⁰⁾ S⁽¹⁾ - T)` with respect to the second layer `S⁽¹⁾` along direction `H₁`, giving the
gradient `(2 / dOut) S⁽⁰⁾ᵀ Cov (S⁽⁰⁾ S⁽¹⁾ - T)` (Eq. `(931)`). -/
theorem hasDerivAt_twoLayerLoss_S1 {dIn dH dOut : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (S0 : Matrix (Fin dIn) (Fin dH) ℝ) (S1 : Matrix (Fin dH) (Fin dOut) ℝ)
    (T : Matrix (Fin dIn) (Fin dOut) ℝ) (H₁ : Matrix (Fin dH) (Fin dOut) ℝ) :
    HasDerivAt (fun s : ℝ ↦ gramLoss Cov (S0 * (S1 + s • H₁) - T))
      (Matrix.trace (H₁ᵀ * ((2 / (dOut : ℝ)) • (S0ᵀ * Cov * (S0 * S1 - T))))) 0 := by
  have hfn : (fun s : ℝ ↦ gramLoss Cov (S0 * (S1 + s • H₁) - T)) =
      fun s : ℝ ↦ gramLoss Cov ((S0 * S1 - T) + s • (S0 * H₁)) := by
    ext s
    rw [Matrix.mul_add, Matrix.mul_smul]
    congr 1
    abel
  rw [hfn]
  have hd := hasDerivAt_gramLoss_along hCov (S0 * S1 - T) (S0 * H₁)
  convert hd using 1
  rw [Matrix.transpose_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_matrix_mul {dIn dH dOut : ℕ}
    {S0 : ℝ → Matrix (Fin dIn) (Fin dH) ℝ} {S0' : Matrix (Fin dIn) (Fin dH) ℝ}
    {S1 : ℝ → Matrix (Fin dH) (Fin dOut) ℝ} {S1' : Matrix (Fin dH) (Fin dOut) ℝ} {t : ℝ}
    (hS0 : HasDerivAt S0 S0' t) (hS1 : HasDerivAt S1 S1' t) :
    HasDerivAt (fun s ↦ S0 s * S1 s) (S0' * S1 t + S0 t * S1') t := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_matrix_entry hS0 i k).mul (hasDerivAt_matrix_entry hS1 k j)
  convert hsum using 1
  · ext s; simp [Matrix.mul_apply]
  · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- Exact coupled matrix gradient-flow ODE for `D(t) = S⁽⁰⁾(t) S⁽¹⁾(t) - T` in a two-layer
linear network (Appendix E, Eqs. (932)–(959)):
`dD/dt = -(2 η₀ / dOut) (Cov D (S⁽¹⁾ᵀ S⁽¹⁾) + (S⁽⁰⁾ S⁽⁰⁾ᵀ) Cov D)`. -/
theorem hasDerivAt_twoLayerDiffMat {dIn dH dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (T : Matrix (Fin dIn) (Fin dOut) ℝ) (η₀ : ℝ)
    {S0 : ℝ → Matrix (Fin dIn) (Fin dH) ℝ}
    {S1 : ℝ → Matrix (Fin dH) (Fin dOut) ℝ} {t : ℝ}
    (hS0 : HasDerivAt S0
      (-(2 * η₀ / (dOut : ℝ)) • (Cov * (S0 t * S1 t - T) * (S1 t)ᵀ)) t)
    (hS1 : HasDerivAt S1
      (-(2 * η₀ / (dOut : ℝ)) • ((S0 t)ᵀ * Cov * (S0 t * S1 t - T))) t) :
    HasDerivAt (fun s ↦ S0 s * S1 s - T)
      (-(2 * η₀ / (dOut : ℝ)) •
        (Cov * (S0 t * S1 t - T) * ((S1 t)ᵀ * S1 t) +
          (S0 t * (S0 t)ᵀ) * Cov * (S0 t * S1 t - T))) t := by
  have hmul : HasDerivAt (fun s ↦ S0 s * S1 s - T)
      ((-(2 * η₀ / (dOut : ℝ)) • (Cov * (S0 t * S1 t - T) * (S1 t)ᵀ)) * S1 t +
        S0 t * (-(2 * η₀ / (dOut : ℝ)) • ((S0 t)ᵀ * Cov * (S0 t * S1 t - T)))) t := by
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    simpa [Matrix.sub_apply] using
      (hasDerivAt_matrix_entry (hasDerivAt_matrix_mul hS0 hS1) i j).sub_const (T i j)
  convert hmul using 1
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma hasDerivAt_trace_transpose_mul_self {m n : ℕ}
    {S : ℝ → Matrix (Fin m) (Fin n) ℝ} {S' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) :
    HasDerivAt (fun s ↦ Matrix.trace ((S s)ᵀ * S s)) (2 * Matrix.trace ((S t)ᵀ * S')) t := by
  have hentry : ∀ i : Fin m, ∀ k : Fin n,
      HasDerivAt (fun s ↦ S s i k ^ 2) (2 * S t i k * S' i k) t := fun i k ↦ by
    have hik := hasDerivAt_matrix_entry hS i k
    convert hik.mul hik using 1
    · ext s; simp [sq]
    · ring
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hentry i k
  convert hsum using 1
  · ext s
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, mul_assoc]

/-- Exact time derivative of the half-Hessian trace
`h(t) = (Tr(S⁽⁰⁾ᵀ S⁽⁰⁾) + Tr(S⁽¹⁾ᵀ S⁽¹⁾)) / 2` along two-layer linear gradient flow:
`dh/dt = -(4 η₀ / dOut) * Tr((T + D)ᵀ Cov D)` (correcting the `1 / (2 dOut)` and `Tr` factors in
Eq. `\ref{eq:GF_2layer}` / Eq. (964)). -/
theorem hasDerivAt_twoLayerHessianTrace {dIn dH dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (T : Matrix (Fin dIn) (Fin dOut) ℝ) (η₀ : ℝ)
    {S0 : ℝ → Matrix (Fin dIn) (Fin dH) ℝ}
    {S1 : ℝ → Matrix (Fin dH) (Fin dOut) ℝ} {t : ℝ}
    (hS0 : HasDerivAt S0
      (-(2 * η₀ / (dOut : ℝ)) • (Cov * (S0 t * S1 t - T) * (S1 t)ᵀ)) t)
    (hS1 : HasDerivAt S1
      (-(2 * η₀ / (dOut : ℝ)) • ((S0 t)ᵀ * Cov * (S0 t * S1 t - T))) t) :
    HasDerivAt
      (fun s ↦ (Matrix.trace ((S0 s)ᵀ * S0 s) + Matrix.trace ((S1 s)ᵀ * S1 s)) / 2)
      (-(4 * η₀ / (dOut : ℝ)) *
        Matrix.trace ((T + (S0 t * S1 t - T))ᵀ * Cov * (S0 t * S1 t - T))) t := by
  have hd0 := hasDerivAt_trace_transpose_mul_self hS0
  have hd1 := hasDerivAt_trace_transpose_mul_self hS1
  have havg := (hd0.add hd1).div_const 2
  set D := S0 t * S1 t - T
  have hTD : T + D = S0 t * S1 t := add_sub_cancel T (S0 t * S1 t)
  have htr0 : Matrix.trace ((S0 t)ᵀ * (-(2 * η₀ / (dOut : ℝ)) • (Cov * D * (S1 t)ᵀ))) =
      -(2 * η₀ / (dOut : ℝ)) * Matrix.trace ((T + D)ᵀ * Cov * D) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTD, Matrix.transpose_mul]
    congr 1
    calc Matrix.trace ((S0 t)ᵀ * (Cov * D * (S1 t)ᵀ))
        = Matrix.trace (((S0 t)ᵀ * Cov * D) * (S1 t)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S1 t)ᵀ * ((S0 t)ᵀ * Cov * D)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((S1 t)ᵀ * (S0 t)ᵀ * Cov * D) := by simp only [Matrix.mul_assoc]
  have htr1 : Matrix.trace ((S1 t)ᵀ * (-(2 * η₀ / (dOut : ℝ)) • ((S0 t)ᵀ * Cov * D))) =
      -(2 * η₀ / (dOut : ℝ)) * Matrix.trace ((T + D)ᵀ * Cov * D) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hTD, Matrix.transpose_mul]
    congr 1
    simp only [Matrix.mul_assoc]
  convert havg using 1
  rw [htr0, htr1]
  ring

private lemma gaussianReal_zero_memLp_and_moments {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {f : Ω → ℝ} {v : ℝ≥0}
    (hf : ProbabilityTheory.HasLaw f (ProbabilityTheory.gaussianReal 0 v) volume) :
    MemLp f 2 volume ∧ ∫ ω, f ω = 0 ∧ Integrable (fun ω ↦ f ω ^ 2) volume ∧
      ∫ ω, f ω ^ 2 = (v : ℝ) := by
  have hmem : MemLp f 2 volume := by
    have hm := hf.aemeasurable
    have hgm : MemLp id 2 (volume.map f) := by
      rw [hf.map_eq]
      exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hm).mp hgm
  have hint_sq : Integrable (fun ω ↦ f ω ^ 2) volume := by
    convert hmem.integrable_mul hmem using 1
    ext ω
    simp [Pi.mul_apply, sq]
  have hmean : ∫ ω, f ω = 0 := by
    rw [hf.integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  have hvar : ProbabilityTheory.variance f volume = (v : ℝ) := by
    rw [hf.variance_eq, ProbabilityTheory.variance_id_gaussianReal]
  rw [ProbabilityTheory.variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, hmean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hvar
  exact ⟨hmem, hmean, hint_sq, hvar⟩

/-- Expected layerwise Gram kernels at Gaussian initialization (`Main_Arxiv.tex:595, 929`):
when `S⁽⁰⁾_{i,k} ~ N(0, 1 / (2 d_in d_H))` and `S⁽¹⁾_{k,j} ~ N(0, 1 / (2 d_out d_H))` are
i.i.d. across entries with `d_in, d_H, d_out > 0`, their expected Gram matrices satisfy
`E[S⁽⁰⁾ S⁽⁰⁾ᵀ] = (2 d_in)⁻¹ I` and `E[S⁽¹⁾ᵀ S⁽¹⁾] = (2 d_out)⁻¹ I`. -/
theorem expected_twoLayer_kernel_init {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {dIn dH dOut : ℕ}
    (hdIn : 0 < dIn) (hdH : 0 < dH) (hdOut : 0 < dOut)
    {S0 : Ω → Matrix (Fin dIn) (Fin dH) ℝ}
    {S1 : Ω → Matrix (Fin dH) (Fin dOut) ℝ}
    (hS0_law : ∀ i k, ProbabilityTheory.HasLaw (fun ω ↦ S0 ω i k)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ) * (dH : ℝ))⁻¹, by positivity⟩) volume)
    (hS1_law : ∀ k j, ProbabilityTheory.HasLaw (fun ω ↦ S1 ω k j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dOut : ℝ) * (dH : ℝ))⁻¹, by positivity⟩) volume)
    (hS0_indep : ProbabilityTheory.iIndepFun
      (fun ik : Fin dIn × Fin dH ↦ fun ω ↦ S0 ω ik.1 ik.2) volume)
    (hS1_indep : ProbabilityTheory.iIndepFun
      (fun kj : Fin dH × Fin dOut ↦ fun ω ↦ S1 ω kj.1 kj.2) volume) :
    (∀ i j : Fin dIn, ∫ ω, (S0 ω * (S0 ω)ᵀ) i j = if i = j then (2 * (dIn : ℝ))⁻¹ else 0) ∧
      (∀ i j : Fin dOut,
        ∫ ω, ((S1 ω)ᵀ * S1 ω) i j = if i = j then (2 * (dOut : ℝ))⁻¹ else 0) := by
  have hdIn0 : (dIn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdIn.ne'
  have hdH0 : (dH : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdH.ne'
  have hdOut0 : (dOut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdOut.ne'
  have h0 : ∀ i k, MemLp (fun ω ↦ S0 ω i k) 2 volume ∧ ∫ ω, S0 ω i k = 0 ∧
      Integrable (fun ω ↦ S0 ω i k ^ 2) volume ∧
      ∫ ω, S0 ω i k ^ 2 = (2 * (dIn : ℝ) * (dH : ℝ))⁻¹ := fun i k ↦
    gaussianReal_zero_memLp_and_moments (hS0_law i k)
  have h1 : ∀ k j, MemLp (fun ω ↦ S1 ω k j) 2 volume ∧ ∫ ω, S1 ω k j = 0 ∧
      Integrable (fun ω ↦ S1 ω k j ^ 2) volume ∧
      ∫ ω, S1 ω k j ^ 2 = (2 * (dOut : ℝ) * (dH : ℝ))⁻¹ := fun k j ↦
    gaussianReal_zero_memLp_and_moments (hS1_law k j)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hent : (fun ω ↦ (S0 ω * (S0 ω)ᵀ) i j) =
        fun ω ↦ ∑ k : Fin dH, S0 ω i k * S0 ω j k := by
      ext ω
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hint : ∀ k : Fin dH, Integrable (fun ω ↦ S0 ω i k * S0 ω j k) volume := fun k ↦
      (h0 i k).1.integrable_mul (h0 j k).1
    rw [hent, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k]
    by_cases hij : i = j
    · subst hij
      simp_rw [← sq, fun k ↦ (h0 i k).2.2.2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true]
      field_simp [hdIn0, hdH0]
    · have hzero : ∀ k : Fin dH, ∫ ω, S0 ω i k * S0 ω j k = 0 := fun k ↦ by
        have hne : (i, k) ≠ (j, k) := fun h ↦ hij (congrArg Prod.fst h)
        rw [(hS0_indep.indepFun hne).integral_fun_mul_eq_mul_integral
          ((h0 i k).1.integrable one_le_two).aestronglyMeasurable
          ((h0 j k).1.integrable one_le_two).aestronglyMeasurable, (h0 i k).2.1, zero_mul]
      simp [hij, hzero]
  · have hent : (fun ω ↦ ((S1 ω)ᵀ * S1 ω) i j) =
        fun ω ↦ ∑ k : Fin dH, S1 ω k i * S1 ω k j := by
      ext ω
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have hint : ∀ k : Fin dH, Integrable (fun ω ↦ S1 ω k i * S1 ω k j) volume := fun k ↦
      (h1 k i).1.integrable_mul (h1 k j).1
    rw [hent, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint k]
    by_cases hij : i = j
    · subst hij
      simp_rw [← sq, fun k ↦ (h1 k i).2.2.2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true]
      field_simp [hdOut0, hdH0]
    · have hzero : ∀ k : Fin dH, ∫ ω, S1 ω k i * S1 ω k j = 0 := fun k ↦ by
        have hne : (k, i) ≠ (k, j) := fun h ↦ hij (congrArg Prod.snd h)
        rw [(hS1_indep.indepFun hne).integral_fun_mul_eq_mul_integral
          ((h1 k i).1.integrable one_le_two).aestronglyMeasurable
          ((h1 k j).1.integrable one_le_two).aestronglyMeasurable, (h1 k i).2.1, zero_mul]
      simp [hij, hzero]

/-- Expected half-Hessian trace at Gaussian initialization (`Main_Arxiv.tex:613, 978`): when
`S⁽⁰⁾_{i,k} ~ N(0, 1 / (2 d_in d_H))` and `S⁽¹⁾_{k,j} ~ N(0, 1 / (2 d_out d_H))` with
`d_in, d_H, d_out > 0`, the expected half-Hessian trace satisfies
`E[(Tr(S⁽⁰⁾ᵀ S⁽⁰⁾) + Tr(S⁽¹⁾ᵀ S⁽¹⁾)) / 2] = 1 / 2`. -/
theorem expected_twoLayer_halfHessianTrace_init {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {dIn dH dOut : ℕ}
    (hdIn : 0 < dIn) (hdH : 0 < dH) (hdOut : 0 < dOut)
    {S0 : Ω → Matrix (Fin dIn) (Fin dH) ℝ}
    {S1 : Ω → Matrix (Fin dH) (Fin dOut) ℝ}
    (hS0 : ∀ i k, ProbabilityTheory.HasLaw (fun ω ↦ S0 ω i k)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dIn : ℝ) * (dH : ℝ))⁻¹, by positivity⟩) volume)
    (hS1 : ∀ k j, ProbabilityTheory.HasLaw (fun ω ↦ S1 ω k j)
      (ProbabilityTheory.gaussianReal 0 ⟨(2 * (dOut : ℝ) * (dH : ℝ))⁻¹, by positivity⟩) volume) :
    ∫ ω, (Matrix.trace ((S0 ω)ᵀ * S0 ω) + Matrix.trace ((S1 ω)ᵀ * S1 ω)) / 2 = 1 / 2 := by
  have h0 : ∀ i k, Integrable (fun ω ↦ S0 ω i k ^ 2) volume ∧
      ∫ ω, S0 ω i k ^ 2 = (2 * (dIn : ℝ) * (dH : ℝ))⁻¹ := fun i k ↦
    ⟨(gaussianReal_zero_memLp_and_moments (hS0 i k)).2.2.1,
      (gaussianReal_zero_memLp_and_moments (hS0 i k)).2.2.2⟩
  have h1 : ∀ k j, Integrable (fun ω ↦ S1 ω k j ^ 2) volume ∧
      ∫ ω, S1 ω k j ^ 2 = (2 * (dOut : ℝ) * (dH : ℝ))⁻¹ := fun k j ↦
    ⟨(gaussianReal_zero_memLp_and_moments (hS1 k j)).2.2.1,
      (gaussianReal_zero_memLp_and_moments (hS1 k j)).2.2.2⟩
  have htr0 : (fun ω ↦ Matrix.trace ((S0 ω)ᵀ * S0 ω)) =
      fun ω ↦ ∑ k : Fin dH, ∑ i : Fin dIn, S0 ω i k ^ 2 := by
    ext ω
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have htr1 : (fun ω ↦ Matrix.trace ((S1 ω)ᵀ * S1 ω)) =
      fun ω ↦ ∑ j : Fin dOut, ∑ k : Fin dH, S1 ω k j ^ 2 := by
    ext ω
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have hint0 : Integrable (fun ω ↦ Matrix.trace ((S0 ω)ᵀ * S0 ω)) volume := by
    rw [htr0]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ (h0 i k).1
  have hint1 : Integrable (fun ω ↦ Matrix.trace ((S1 ω)ᵀ * S1 ω)) volume := by
    rw [htr1]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (h1 k j).1
  have hdiv : (fun ω ↦ (Matrix.trace ((S0 ω)ᵀ * S0 ω) + Matrix.trace ((S1 ω)ᵀ * S1 ω)) / 2) =
      fun ω ↦ (2 : ℝ)⁻¹ * (Matrix.trace ((S0 ω)ᵀ * S0 ω) + Matrix.trace ((S1 ω)ᵀ * S1 ω)) := by
    ext ω
    ring
  rw [hdiv, integral_const_mul, integral_add hint0 hint1, htr0, htr1]
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ (h0 i k).1]
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (h1 k j).1]
  simp_rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ (h0 i _).1,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ (h1 k _).1]
  have hs0 : (∑ k : Fin dH, ∑ i : Fin dIn, ∫ ω, S0 ω i k ^ 2) =
      (dH : ℝ) * ((dIn : ℝ) * (2 * (dIn : ℝ) * (dH : ℝ))⁻¹) := by
    simp [fun k i ↦ (h0 i k).2]
  have hs1 : (∑ j : Fin dOut, ∑ k : Fin dH, ∫ ω, S1 ω k j ^ 2) =
      (dOut : ℝ) * ((dH : ℝ) * (2 * (dOut : ℝ) * (dH : ℝ))⁻¹) := by
    simp [fun j k ↦ (h1 k j).2]
  rw [hs0, hs1]
  have hdIn0 : (dIn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdIn.ne'
  have hdH0 : (dH : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdH.ne'
  have hdOut0 : (dOut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdOut.ne'
  field_simp [hdIn0, hdH0, hdOut0]
  norm_num

/-- Frozen-kernel two-layer linear solution (`h = 1/2`, Eq. `\ref{eq:non_linear_metrics}`):
`D(t) = gfDiffMat Cov (η₀ / (2 * dOut)) D₀ t` solves `dD/dt = -(2 η₀ (1/2) / dOut²) Cov D` with
`D(0) = D₀`, and its training and generalization losses equal `(1 / dOut)` times the sum of
single-output losses at rescaled learning rate `η₀ / (2 * dOut²)`. -/
theorem twoLayerFrozenKernel_losses {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) :
    let D := gfDiffMat Cov (η₀ / (2 * (dOut : ℝ))) D₀
    D 0 = D₀ ∧
      HasDerivAt D (-(2 * η₀ * (1 / 2) / (dOut : ℝ) ^ 2) • (Cov * D t)) t ∧
      gramLoss Cov (D t) =
        (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
          gfTrainLossVec Cov (η₀ / (2 * (dOut : ℝ) ^ 2)) (D₀.col j) t ∧
      frobeniusLoss (D t) =
        (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
          gfGenLossVec Cov (η₀ / (2 * (dOut : ℝ) ^ 2)) (D₀.col j) t := by
  dsimp only
  refine ⟨gfDiffMat_zero Cov _ D₀, ?_, ?_, ?_⟩
  · have hd := hasDerivAt_gfDiffMat Cov (η₀ / (2 * (dOut : ℝ))) D₀ t
    have hc : -2 * (η₀ / (2 * (dOut : ℝ))) / (dOut : ℝ) =
        -(2 * η₀ * (1 / 2) / (dOut : ℝ) ^ 2) := by ring
    rwa [hc] at hd
  · rw [gfTrainLossMat_eq_sum_cols]
    have hη : (η₀ / (2 * (dOut : ℝ))) / (dOut : ℝ) = η₀ / (2 * (dOut : ℝ) ^ 2) := by ring
    rw [hη]
  · rw [gfGenLossMat_eq_sum_cols]
    have hη : (η₀ / (2 * (dOut : ℝ))) / (dOut : ℝ) = η₀ / (2 * (dOut : ℝ) ^ 2) := by ring
    rw [hη]

/-- Concrete `1×1` gradient-flow trajectory counterexample for both parts of
Eq. `\ref{eq:GF_2layer}` / Eq. (964): along `S⁽⁰⁾(s) = S⁽¹⁾(s) = (1 - 2 s) • 1` with `Cov = 1`,
`T = 0`, `η₀ = 1`, `dOut = 1` (which satisfies the exact two-layer gradient-flow ODE at `s = 0`),
the true derivative `dD/dt(0) = -4` differs from `-2 η₀ (h₀ / dOut²) Cov D₀ = -2`, and the true
half-Hessian trace derivative `dh/dt(0) = -4` differs from `-8 η₀ Tr((T + D₀)ᵀ Cov D₀) = -8`. -/
theorem twoLayer_ode_and_hessian_trace_counterexample :
    let Cov : Matrix (Fin 1) (Fin 1) ℝ := 1;
    let T : Matrix (Fin 1) (Fin 1) ℝ := 0;
    let η₀ : ℝ := 1;
    let S0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun s ↦ (1 - 2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ);
    let S1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ := S0;
    HasDerivAt S0 (-(2 * η₀ / (1 : ℕ)) • (Cov * (S0 0 * S1 0 - T) * (S1 0)ᵀ)) 0 ∧
      HasDerivAt S1 (-(2 * η₀ / (1 : ℕ)) • ((S0 0)ᵀ * Cov * (S0 0 * S1 0 - T))) 0 ∧
      deriv (fun s ↦ (S0 s * S1 s - T) 0 0) 0 ≠
        (-(2 * η₀ * (((Matrix.trace ((S0 0)ᵀ * S0 0) +
          Matrix.trace ((S1 0)ᵀ * S1 0)) / 2) / (1 : ℝ) ^ 2)) •
          (Cov * (S0 0 * S1 0 - T))) 0 0 ∧
      deriv (fun s ↦
          (Matrix.trace ((S0 s)ᵀ * S0 s) + Matrix.trace ((S1 s)ᵀ * S1 s)) / 2) 0 ≠
        -8 * η₀ * Matrix.trace ((T + (S0 0 * S1 0 - T))ᵀ * Cov * (S0 0 * S1 0 - T)) := by
  intro Cov T η₀ S0 S1
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) 0 := by
    have hsub : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - 2 * s) (0 - 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    exact hsub.congr_deriv (by norm_num)
  have hS0 : HasDerivAt S0 (-(2 * η₀ / (1 : ℕ)) • (Cov * (S0 0 * S1 0 - T) * (S1 0)ᵀ)) 0 := by
    refine (hlin.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
    simp [Cov, T, η₀, S0, S1]
  have hS1 : HasDerivAt S1 (-(2 * η₀ / (1 : ℕ)) • ((S0 0)ᵀ * Cov * (S0 0 * S1 0 - T))) 0 := by
    refine (hlin.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
    simp [Cov, T, η₀, S0, S1]
  refine ⟨hS0, hS1, ?_, ?_⟩
  · have hD := hasDerivAt_twoLayerDiffMat Cov T η₀ hS0 hS1
    have hD00 := (hasDerivAt_matrix_entry hD 0 0).deriv
    rw [hD00]
    simp [Cov, T, η₀, S0, S1]
  · have hh := (hasDerivAt_twoLayerHessianTrace Cov T η₀ hS0 hS1).deriv
    rw [hh]
    simp [Cov, T, η₀, S0, S1]

/-- Counterexample showing `L^{1-layer}` in Eq. `\ref{eq:non_linear_metrics}` must be the
`d_out`-output loss `(1 / d_out) L^{d_out = 1}` rather than the `d_out = 1` scalar-output loss:
for `dOut = 2` and `D₀ = !![2, 0]` (`‖D₀‖² = 4`), `frobeniusLoss D₀ = 2`, whereas
`‖D₀‖² * frobeniusLoss (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 4`. -/
theorem twoLayer_frozen_loss_counterexample :
    let D₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (2 : ℝ) else 0;
    let D₀_scalar : Matrix (Fin 1) (Fin 1) ℝ := 1;
    frobeniusLoss D₀ ≠
      (∑ i : Fin 1, ∑ j : Fin 2, D₀ i j ^ 2) * frobeniusLoss D₀_scalar := by
  dsimp only
  rw [frobeniusLoss_eq_sum_sq, frobeniusLoss_eq_sum_sq]
  simp

end TwoLayer

end Papers.arxiv_2310_16441
