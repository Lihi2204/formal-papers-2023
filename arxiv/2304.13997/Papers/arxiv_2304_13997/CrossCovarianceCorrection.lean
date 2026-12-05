module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Damaschke, Volker Kühn, Holger Nobach,
   "Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral
   Densities from Gappy Data", arXiv:2304.13997 (v1), https://arxiv.org/abs/2304.13997. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13997.Basic
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Cross-Covariance Bias and Bessel-Type Matrix Deconvolution

This module formalizes the finite-sample bias analysis and matrix deconvolution correction for the
gappy cross-covariance estimator `gappyCrossCovariance` on jointly weakly stationary processes.

## Main declarations

- `Papers.arxiv_2304_13997.crossCov`: lag-`k` cross-covariance
  `\gamma_{xy,k} = \mathrm{Cov}(X_0, Y_k)`.
- `Papers.arxiv_2304_13997.IsJointlyStationary`: predicate that `X` and `Y` are weakly stationary
  with shift-invariant cross-covariance `\mathrm{Cov}(X_t, Y_s) = \mathrm{Cov}(X_0, Y_{s - t})`.
- `Papers.arxiv_2304_13997.crossCovarianceBias` and
  `Papers.arxiv_2304_13997.integral_gappyCrossCovariance_eq`: finite-sample bias
  `\varepsilon_{xy,k}` and expectation identity
  `\mathbb{E}[C_{xy,k}] = \gamma_{xy,k} + \varepsilon_{xy,k}`.
- `Papers.arxiv_2304_13997.crossTripleWeightG`, `Papers.arxiv_2304_13997.crossTripleWeightH`,
  `Papers.arxiv_2304_13997.crossBiasMatrix`, and
  `Papers.arxiv_2304_13997.integral_gappyCrossCovariance_eq_matrix_mul`: triple-weight sums
  `G_{xy,kj}`, `H_{xy,kj}`, bias matrix `\mathbf{A}_{xy}`, and linear relation
  `\mathbb{E}[\mathbf{C}_{xy}] = \mathbf{A}_{xy}\boldsymbol{\gamma}_{xy}`.
- `Papers.arxiv_2304_13997.correctedCrossCovariance` and
  `Papers.arxiv_2304_13997.integral_correctedCrossCovariance_eq`: Bessel-corrected estimator
  `\hat{\mathbf{C}}_{xy} = \mathbf{A}_{xy}^{-1} \mathbf{C}_{xy}` and its unbiasedness when
  `\mathbf{A}_{xy}` is invertible and `\gamma_{xy}` is supported in `[K_1, K_2]`.
- `Papers.arxiv_2304_13997.crossBiasMatrix_fullRange_det_eq_zero`: singularity of
  `\mathbf{A}_{xy}` on the full lag range `[-(N_x - 1), N_y - 1]`.

## Source correspondence

Corresponds to `Gappy_BiasFree_arXiv.tex` (`arXiv:2304.13997v1`):

- Section 3.3 (Eqs. (38)–(49), lines 656–734): `crossCovarianceBias`,
  `integral_gappyCrossCovariance_eq`, `crossTripleWeightG`, `crossTripleWeightH`,
  `crossBiasMatrix`, `integral_gappyCrossCovariance_eq_matrix_mul`, `correctedCrossCovariance`,
  `integral_correctedCrossCovariance_eq`, and `crossBiasMatrix_fullRange_det_eq_zero`.
- Appendix C (`\label{sec:appcovx}`, Eqs. (65)–(66), lines 1237–1255): expectation derivation of
  `integral_gappyCrossCovariance_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2304_13997

/-! ### Joint weak stationarity and cross-covariance -/

section JointStationarity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lag-`k` cross-covariance `\gamma_{xy,k} = \mathrm{Cov}_\mu(X_0, Y_k)`. -/
noncomputable def crossCov (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℤ) : ℝ :=
  cov[X 0, Y k; μ]

/-- Function-level definitional equality for `crossCov`. -/
lemma crossCov_def (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    crossCov X Y μ = fun k ↦ cov[X 0, Y k; μ] := by unfold crossCov; rfl

/-- Pointwise evaluation of `crossCov` at lag `k`. -/
@[simp, grind =]
lemma crossCov_apply (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) (k : ℤ) :
    crossCov X Y μ k = cov[X 0, Y k; μ] := by unfold crossCov; rfl

/-- Predicate stating that `X` and `Y` are weakly stationary with shift-invariant cross-covariance
`\mathrm{Cov}_\mu(X_t, Y_s) = \mathrm{Cov}_\mu(X_0, Y_{s - t})`. -/
def IsJointlyStationary (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.IsWeaklyStationary X μ ∧ ProbabilityTheory.IsWeaklyStationary Y μ ∧
    ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ]

/-- Definitional equality for `IsJointlyStationary`. -/
lemma isJointlyStationary_def (X Y : ℤ → Ω → ℝ) (μ : Measure Ω) :
    IsJointlyStationary X Y μ =
      (ProbabilityTheory.IsWeaklyStationary X μ ∧ ProbabilityTheory.IsWeaklyStationary Y μ ∧
        ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ]) := by
  unfold IsJointlyStationary; rfl

/-- Unfolding equivalence for `IsJointlyStationary`. -/
@[grind =]
lemma isJointlyStationary_iff {X Y : ℤ → Ω → ℝ} {μ : Measure Ω} :
    IsJointlyStationary X Y μ ↔
      ProbabilityTheory.IsWeaklyStationary X μ ∧ ProbabilityTheory.IsWeaklyStationary Y μ ∧
        ∀ t s : ℤ, cov[X t, Y s; μ] = cov[X 0, Y (s - t); μ] := by
  unfold IsJointlyStationary; exact Iff.rfl

/-- For jointly weakly stationary processes, `\mathrm{Cov}_\mu(X_t, Y_s) = \gamma_{xy, s - t}`. -/
lemma IsJointlyStationary.cov_eq_crossCov {X Y : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hXY : IsJointlyStationary X Y μ) (t s : ℤ) :
    cov[X t, Y s; μ] = crossCov X Y μ (s - t) := hXY.2.2 t s

/-- Product expectation `\mathbb{E}[X_t Y_s] = \gamma_{xy, s - t} + \mu_x \mu_y` for jointly
weakly stationary processes on a probability space. -/
lemma IsJointlyStationary.integral_mul_eq {X Y : ℤ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hXY : IsJointlyStationary X Y μ) (t s : ℤ) :
    ∫ ω, X t ω * Y s ω ∂μ =
      crossCov X Y μ (s - t) + (∫ ω, X 0 ω ∂μ) * (∫ ω, Y 0 ω ∂μ) := by
  have hcov := ProbabilityTheory.covariance_eq_sub (hXY.1.memLp t) (hXY.2.1.memLp s)
  rw [hXY.cov_eq_crossCov t s, hXY.1.integral_eq t, hXY.2.1.integral_eq s] at hcov
  change crossCov X Y μ (s - t) =
    (∫ ω, X t ω * Y s ω ∂μ) - (∫ ω, X 0 ω ∂μ) * (∫ ω, Y 0 ω ∂μ) at hcov
  linarith

end JointStationarity

/-! ### Finite-sample cross-covariance bias (Eqs. (38)–(39) and Appendix C) -/

section CrossBias

/-- Finite-sample bias `\varepsilon_{xy,k}` of the gappy cross-covariance estimator
(Eq. (39)). -/
noncomputable def crossCovarianceBias {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (γ_xy : ℤ → ℝ) (k : ℤ) : ℝ :=
  (totalWeight w_x * totalWeight w_y)⁻¹ *
    (∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * γ_xy ((j.1 : ℤ) - (i.1 : ℤ))) -
  (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ *
    (∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j * γ_xy ((j.1 : ℤ) - (i.1 : ℤ)) else 0) -
  (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ *
    (∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j *
        γ_xy ((i.1 : ℤ) + k - (j.1 : ℤ)) else 0)

/-- Definitional equality for `crossCovarianceBias`. -/
lemma crossCovarianceBias_def {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (γ_xy : ℤ → ℝ) (k : ℤ) :
    crossCovarianceBias w_x w_y γ_xy k =
      (totalWeight w_x * totalWeight w_y)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * γ_xy ((j.1 : ℤ) - (i.1 : ℤ))) -
      (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j *
            γ_xy ((j.1 : ℤ) - (i.1 : ℤ)) else 0) -
      (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j *
            γ_xy ((i.1 : ℤ) + k - (j.1 : ℤ)) else 0) := by
  unfold crossCovarianceBias; rfl

private lemma gappyCrossCovariance_congr_masked {N_x N_y : ℕ}
    {w_x : Fin N_x → ℝ} {z_x x : Fin N_x → ℝ} {w_y : Fin N_y → ℝ} {z_y y : Fin N_y → ℝ} (k : ℤ)
    (hx : ∀ i : Fin N_x, w_x i * z_x i = w_x i * x i)
    (hy : ∀ j : Fin N_y, w_y j * z_y j = w_y j * y j) :
    gappyCrossCovariance w_x z_x w_y z_y k = gappyCrossCovariance w_x x w_y y k := by
  have hmx : gappyMean w_x z_x = gappyMean w_x x := by
    rw [gappyMean_def, gappyMean_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ hx i
  have hmy : gappyMean w_y z_y = gappyMean w_y y := by
    rw [gappyMean_def, gappyMean_def]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hy j
  rw [gappyCrossCovariance_def, gappyCrossCovariance_def]; congr 1
  rw [crossProductSum_def, crossProductSum_def, hmx, hmy]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · set j := shiftFin i.1 k h.nonneg h.lt
    calc w_x i * w_y j * (z_x i - gappyMean w_x x) * (z_y j - gappyMean w_y y)
        = (w_x i * z_x i - w_x i * gappyMean w_x x) *
            (w_y j * z_y j - w_y j * gappyMean w_y y) := by ring
      _ = (w_x i * x i - w_x i * gappyMean w_x x) *
            (w_y j * y j - w_y j * gappyMean w_y y) := by rw [hx i, hy j]
      _ = w_x i * w_y j * (x i - gappyMean w_x x) * (y j - gappyMean w_y y) := by ring
  · rfl

private lemma integrable_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) μ :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1

private lemma integral_sum_aux {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_sum_mul_prod {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ) {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (t u : ι → ℤ) :
    Integrable (fun ω ↦ ∑ i ∈ s, c i * (X (t i) ω * Y (u i) ω)) μ :=
  integrable_sum_aux s fun i _ ↦
    ((hXY.1.memLp (t i)).integrable_mul (hXY.2.1.memLp (u i))).const_mul (c i)

private lemma integral_sum_mul_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ)
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (t u : ι → ℤ) :
    (∫ ω, ∑ i ∈ s, c i * (X (t i) ω * Y (u i) ω) ∂μ) =
      (∑ i ∈ s, c i * crossCov X Y μ (u i - t i)) +
        (∑ i ∈ s, c i) * ((∫ ω, X 0 ω ∂μ) * (∫ ω, Y 0 ω ∂μ)) := by
  rw [integral_sum_aux s (f := fun i ω ↦ c i * (X (t i) ω * Y (u i) ω)) fun i _ ↦
    ((hXY.1.memLp (t i)).integrable_mul (hXY.2.1.memLp (u i))).const_mul (c i)]
  simp_rw [integral_const_mul, hXY.integral_mul_eq, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]

private lemma gappyCrossCovariance_underlying_eq_linear_comb {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : crossPairWeightSum w_x w_y k ≠ 0) (X Y : ℤ → ℝ) :
    gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ))
      w_y (fun j : Fin N_y ↦ Y (j.1 : ℤ)) k =
      (crossPairWeightSum w_x w_y k)⁻¹ * (∑ i : Fin N_x,
        (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0) * (X (i.1 : ℤ) * Y ((i.1 : ℤ) + k))) -
      (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ * (∑ p : Fin N_x × Fin N_y,
        (if h : validCrossLag N_x N_y k p.1.1 then
          w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_y p.2 else 0) *
        (X (p.1.1 : ℤ) * Y (p.2.1 : ℤ))) -
      (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ * (∑ p : Fin N_x × Fin N_x,
        (if h : validCrossLag N_x N_y k p.1.1 then
          w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_x p.2 else 0) *
        (X (p.2.1 : ℤ) * Y ((p.1.1 : ℤ) + k))) +
      (totalWeight w_x * totalWeight w_y)⁻¹ *
        (∑ p : Fin N_x × Fin N_y, (w_x p.1 * w_y p.2) * (X (p.1.1 : ℤ) * Y (p.2.1 : ℤ))) := by
  rw [gappyCrossCovariance_eq_expand _ _ _ _ k hDx hDy hWk]
  simp_rw [Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h <;> [simp only [coe_shiftFin]; simp]
    ring
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h <;> [simp only [coe_shiftFin]; simp]
    ring
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_gappyCrossCovariance_underlying {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ)
    {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : crossPairWeightSum w_x w_y k ≠ 0) :
    Integrable
      (fun ω ↦ gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ) ω)
        w_y (fun j : Fin N_y ↦ Y (j.1 : ℤ) ω) k) μ := by
  have hfn :
      (fun ω ↦ gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ) ω)
        w_y (fun j : Fin N_y ↦ Y (j.1 : ℤ) ω) k) = _ :=
    funext fun ω ↦ gappyCrossCovariance_underlying_eq_linear_comb w_x w_y k hDx hDy hWk
      (fun t ↦ X t ω) (fun s ↦ Y s ω)
  rw [hfn]
  exact (((integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _).sub
    ((integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _)).sub
    ((integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _) |>.add
    ((integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _)

/-- Expectation of the gappy cross-covariance estimator on jointly weakly stationary processes
(Eqs. (38)–(39) and Appendix C Eqs. (65)–(66)):
`\mathbb{E}[C_{xy,k}] = \gamma_{xy,k} + \varepsilon_{xy,k}`. -/
theorem integral_gappyCrossCovariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ)
    {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (Z_x : Fin N_x → Ω → ℝ)
    (w_y : Fin N_y → ℝ) (Z_y : Fin N_y → Ω → ℝ) (k : ℤ)
    (hmask_x : ∀ ω (i : Fin N_x), w_x i * Z_x i ω = w_x i * X (i.1 : ℤ) ω)
    (hmask_y : ∀ ω (j : Fin N_y), w_y j * Z_y j ω = w_y j * Y (j.1 : ℤ) ω)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : crossPairWeightSum w_x w_y k ≠ 0) :
    ∫ ω, gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun j ↦ Z_y j ω) k ∂μ =
      crossCov X Y μ k + crossCovarianceBias w_x w_y (crossCov X Y μ) k := by
  have hcongr :
      (fun ω ↦ gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun j ↦ Z_y j ω) k) =
        fun ω ↦ gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ) ω)
          w_y (fun j : Fin N_y ↦ Y (j.1 : ℤ) ω) k :=
    funext fun ω ↦ gappyCrossCovariance_congr_masked k (hmask_x ω) (hmask_y ω)
  let f1 : Ω → ℝ := fun ω ↦ (crossPairWeightSum w_x w_y k)⁻¹ * (∑ i : Fin N_x,
    (if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0) * (X (i.1 : ℤ) ω * Y ((i.1 : ℤ) + k) ω))
  let f2 : Ω → ℝ := fun ω ↦ (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ *
    (∑ p : Fin N_x × Fin N_y, (if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_y p.2 else 0) *
      (X (p.1.1 : ℤ) ω * Y (p.2.1 : ℤ) ω))
  let f3 : Ω → ℝ := fun ω ↦ (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ *
    (∑ p : Fin N_x × Fin N_x, (if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_x p.2 else 0) *
      (X (p.2.1 : ℤ) ω * Y ((p.1.1 : ℤ) + k) ω))
  let f4 : Ω → ℝ := fun ω ↦ (totalWeight w_x * totalWeight w_y)⁻¹ *
    (∑ p : Fin N_x × Fin N_y, (w_x p.1 * w_y p.2) * (X (p.1.1 : ℤ) ω * Y (p.2.1 : ℤ) ω))
  have hfn :
      (fun ω ↦ gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ) ω)
        w_y (fun j : Fin N_y ↦ Y (j.1 : ℤ) ω) k) = fun ω ↦ f1 ω - f2 ω - f3 ω + f4 ω :=
    funext fun ω ↦ gappyCrossCovariance_underlying_eq_linear_comb w_x w_y k hDx hDy hWk
      (fun t ↦ X t ω) (fun s ↦ Y s ω)
  have hI1 : Integrable f1 μ := (integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _
  have hI2 : Integrable f2 μ := (integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _
  have hI3 : Integrable f3 μ := (integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _
  have hI4 : Integrable f4 μ := (integrable_sum_mul_prod hXY Finset.univ _ _ _).const_mul _
  have hadd : (∫ ω, ((f1 - f2 - f3) + f4) ω ∂μ) =
      (∫ ω, (f1 - f2 - f3) ω ∂μ) + (∫ ω, f4 ω ∂μ) := integral_add ((hI1.sub hI2).sub hI3) hI4
  have hsub2 : (∫ ω, (f1 - f2 - f3) ω ∂μ) = (∫ ω, (f1 - f2) ω ∂μ) - (∫ ω, f3 ω ∂μ) :=
    integral_sub (hI1.sub hI2) hI3
  have hsub1 : (∫ ω, (f1 - f2) ω ∂μ) = (∫ ω, f1 ω ∂μ) - (∫ ω, f2 ω ∂μ) := integral_sub hI1 hI2
  rw [hcongr, hfn]
  change (∫ ω, ((f1 - f2 - f3) + f4) ω ∂μ) = _
  rw [hadd, hsub2, hsub1]
  dsimp only [f1, f2, f3, f4]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sum_mul_prod hXY, integral_sum_mul_prod hXY,
    integral_sum_mul_prod hXY, integral_sum_mul_prod hXY]
  set Dx := totalWeight w_x; set Dy := totalWeight w_y; set Wk := crossPairWeightSum w_x w_y k
  have hS1 : (∑ i : Fin N_x, (if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0) *
      crossCov X Y μ ((i.1 : ℤ) + k - (i.1 : ℤ))) = Wk * crossCov X Y μ k := by
    simp_rw [add_sub_cancel_left, ← Finset.sum_mul, Wk, crossPairWeightSum_def]
  have hW1 : (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0) = Wk :=
    (crossPairWeightSum_def w_x w_y k).symm
  have hS2 : (∑ p : Fin N_x × Fin N_y, (if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_y p.2 else 0) *
      crossCov X Y μ ((p.2.1 : ℤ) - (p.1.1 : ℤ))) =
    ∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j *
        crossCov X Y μ ((j.1 : ℤ) - (i.1 : ℤ)) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have hW2 : (∑ p : Fin N_x × Fin N_y, if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_y p.2 else 0) = Wk * Dy := by
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j else 0) = Wk * Dy
    dsimp only [Wk, Dy]; rw [crossPairWeightSum_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [rw [Finset.mul_sum]; simp]
  have hS3 : (∑ p : Fin N_x × Fin N_x, (if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_x p.2 else 0) *
      crossCov X Y μ ((p.1.1 : ℤ) + k - (p.2.1 : ℤ))) =
    ∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j *
        crossCov X Y μ ((i.1 : ℤ) + k - (j.1 : ℤ)) else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  have hW3 : (∑ p : Fin N_x × Fin N_x, if h : validCrossLag N_x N_y k p.1.1 then
      w_x p.1 * w_y (shiftFin p.1.1 k h.nonneg h.lt) * w_x p.2 else 0) = Wk * Dx := by
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
      w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j else 0) = Wk * Dx
    dsimp only [Wk, Dx]; rw [crossPairWeightSum_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [rw [Finset.mul_sum]; simp]
  have hS4 : (∑ p : Fin N_x × Fin N_y, (w_x p.1 * w_y p.2) *
      crossCov X Y μ ((p.2.1 : ℤ) - (p.1.1 : ℤ))) =
    ∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * crossCov X Y μ ((j.1 : ℤ) - (i.1 : ℤ)) :=
    Fintype.sum_prod_type _
  have hW4 : (∑ p : Fin N_x × Fin N_y, w_x p.1 * w_y p.2) = Dx * Dy := by
    rw [Fintype.sum_prod_type]
    change (∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j) = Dx * Dy
    dsimp only [Dx, Dy]; rw [totalWeight_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  rw [hS1, hW1, hS2, hW2, hS3, hW3, hS4, hW4, crossCovarianceBias_def]
  dsimp only [Dx, Dy, Wk] at hDx hDy hWk ⊢
  set Dx' := totalWeight w_x; set Dy' := totalWeight w_y; set Wk' := crossPairWeightSum w_x w_y k
  change Wk'⁻¹ * (Wk' * crossCov X Y μ k + Wk' * _) - (Dy' * Wk')⁻¹ * (_ + Wk' * Dy' * _) -
    (Dx' * Wk')⁻¹ * (_ + Wk' * Dx' * _) + (Dx' * Dy')⁻¹ * (_ + Dx' * Dy' * _) = _
  field_simp [hDx, hDy, hWk]; ring

end CrossBias

/-! ### Triple-weight sums, bias matrix, Bessel correction, and full-range singularity -/

section BiasMatrix

/-- Triple-weight sum `G_{xy,kj} = \sum_{i=\max(0,-j,-k)}^{\min(N_x,N_y-j,N_y-k)-1}
w_{x,i} w_{y,i+j} w_{y,i+k}` (Eq. (45)). -/
def crossTripleWeightG {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k j : ℤ) : ℝ :=
  ∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validCrossLag N_x N_y k i.1 then
    w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) * w_y (shiftFin i.1 k h.2.nonneg h.2.lt)
  else 0

/-- Definitional equality for `crossTripleWeightG`. -/
lemma crossTripleWeightG_def {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k j : ℤ) :
    crossTripleWeightG w_x w_y k j =
      ∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) * w_y (shiftFin i.1 k h.2.nonneg h.2.lt)
      else 0 := by unfold crossTripleWeightG; rfl

/-- Equivalence between the summation predicate of `crossTripleWeightG` and the explicit bounds
`\max(0, -j, -k) \le i \le \min(N_x, N_y - j, N_y - k) - 1` (Eq. (45)). -/
theorem crossTripleWeightG_iff_bounds (N_x N_y : ℕ) (k j : ℤ) (i : ℕ) :
    (validCrossLag N_x N_y j i ∧ validCrossLag N_x N_y k i) ↔
      max 0 (max (-j) (-k)) ≤ (i : ℤ) ∧
        (i : ℤ) ≤ min (N_x : ℤ) (min ((N_y : ℤ) - j) ((N_y : ℤ) - k)) - 1 := by
  rw [validCrossLag_def, validCrossLag_def]; omega

/-- Triple-weight sum `H_{xy,kj} = \sum_{i=\max(0,-j,k-j)}^{\min(N_x,N_y-j,N_x+k-j)-1}
w_{x,i} w_{y,i+j} w_{x,i+j-k}` (Eq. (46)). -/
def crossTripleWeightH {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k j : ℤ) : ℝ :=
  ∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validAutoLag N_x (j - k) i.1 then
    w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) * w_x (shiftFin i.1 (j - k) h.2.nonneg h.2.lt)
  else 0

/-- Definitional equality for `crossTripleWeightH`. -/
lemma crossTripleWeightH_def {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k j : ℤ) :
    crossTripleWeightH w_x w_y k j =
      ∑ i : Fin N_x, if h : validCrossLag N_x N_y j i.1 ∧ validAutoLag N_x (j - k) i.1 then
        w_x i * w_y (shiftFin i.1 j h.1.nonneg h.1.lt) *
          w_x (shiftFin i.1 (j - k) h.2.nonneg h.2.lt)
      else 0 := by unfold crossTripleWeightH; rfl

/-- Equivalence between the summation predicate of `crossTripleWeightH` and the explicit bounds
`\max(0, -j, k - j) \le i \le \min(N_x, N_y - j, N_x + k - j) - 1` (Eq. (46)). -/
theorem crossTripleWeightH_iff_bounds (N_x N_y : ℕ) (k j : ℤ) (i : ℕ) :
    (validCrossLag N_x N_y j i ∧ validAutoLag N_x (j - k) i) ↔
      max 0 (max (-j) (k - j)) ≤ (i : ℤ) ∧
        (i : ℤ) ≤ min (N_x : ℤ) (min ((N_y : ℤ) - j) ((N_x : ℤ) + k - j)) - 1 := by
  rw [validCrossLag_def, validAutoLag_def]; omega

/-- Cross-covariance bias mapping matrix `\mathbf{A}_{xy}` on the lag window `[K_1, K_2]`
(Eq. (44)):
`a_{xy,kj} = \delta_{k-j} + W_{xy,j}/(D_x D_y) - G_{xy,kj}/(D_y W_{xy,k})
- H_{xy,kj}/(D_x W_{xy,k})`. -/
noncomputable def crossBiasMatrix (N_x N_y : ℕ)
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (K₁ K₂ : ℤ) :
    Matrix (Finset.Icc K₁ K₂) (Finset.Icc K₁ K₂) ℝ :=
  Matrix.of fun (k j : Finset.Icc K₁ K₂) ↦
    (if (k : ℤ) = (j : ℤ) then 1 else 0) +
      crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
      crossTripleWeightG w_x w_y k j / (totalWeight w_y * crossPairWeightSum w_x w_y k) -
      crossTripleWeightH w_x w_y k j / (totalWeight w_x * crossPairWeightSum w_x w_y k)

/-- Function-level definitional equality for `crossBiasMatrix`. -/
lemma crossBiasMatrix_def (N_x N_y : ℕ)
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (K₁ K₂ : ℤ) :
    crossBiasMatrix N_x N_y w_x w_y K₁ K₂ = Matrix.of fun (k j : Finset.Icc K₁ K₂) ↦
      (if (k : ℤ) = (j : ℤ) then 1 else 0) +
        crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
        crossTripleWeightG w_x w_y k j / (totalWeight w_y * crossPairWeightSum w_x w_y k) -
        crossTripleWeightH w_x w_y k j / (totalWeight w_x * crossPairWeightSum w_x w_y k) := by
  unfold crossBiasMatrix; rfl

/-- Entrywise evaluation of `crossBiasMatrix`. -/
@[simp, grind =]
lemma crossBiasMatrix_apply (N_x N_y : ℕ) (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ)
    (K₁ K₂ : ℤ) (k j : Finset.Icc K₁ K₂) :
    crossBiasMatrix N_x N_y w_x w_y K₁ K₂ k j =
      (if (k : ℤ) = (j : ℤ) then 1 else 0) +
        crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
        crossTripleWeightG w_x w_y k j / (totalWeight w_y * crossPairWeightSum w_x w_y k) -
        crossTripleWeightH w_x w_y k j / (totalWeight w_x * crossPairWeightSum w_x w_y k) := by
  unfold crossBiasMatrix; rfl

private lemma sum_Icc_crossPairWeightSum_mul {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (γ : ℤ → ℝ) :
    ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossPairWeightSum w_x w_y j * γ j =
      ∑ i : Fin N_x, ∑ m : Fin N_y, w_x i * w_y m * γ ((m.1 : ℤ) - (i.1 : ℤ)) := by
  simp_rw [crossPairWeightSum_eq_sum_pairs, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hmem : (m.1 : ℤ) - (i.1 : ℤ) ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) := by
    simp only [Finset.mem_Icc]; have := i.2; have := m.2; omega
  rw [Finset.sum_eq_single ((m.1 : ℤ) - (i.1 : ℤ))
    (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h ↦ (h hmem).elim)]
  simp

private lemma sum_Icc_crossTripleWeightG_mul {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (γ : ℤ → ℝ) (k : ℤ) :
    ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossTripleWeightG w_x w_y k j * γ j =
      ∑ i : Fin N_x, ∑ m : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y m * γ ((m.1 : ℤ) - (i.1 : ℤ)) else 0 := by
  simp_rw [crossTripleWeightG_def, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hk : validCrossLag N_x N_y k i.1
  · simp only [hk, dite_true]
    have hexp :
        (∑ m : Fin N_y,
          w_x i * w_y (shiftFin i.1 k hk.nonneg hk.lt) * w_y m * γ ((m.1 : ℤ) - (i.1 : ℤ))) =
        ∑ m : Fin N_y, ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ),
          if (m.1 : ℤ) - (i.1 : ℤ) = j then
            w_x i * w_y (shiftFin i.1 k hk.nonneg hk.lt) * w_y m * γ j else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmem : (m.1 : ℤ) - (i.1 : ℤ) ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) := by
        simp only [Finset.mem_Icc]; have := i.2; have := m.2; omega
      rw [Finset.sum_eq_single ((m.1 : ℤ) - (i.1 : ℤ))
        (fun j _ hj ↦ ite_eq_right (Ne.symm hj)) (fun h ↦ (h hmem).elim)]
      simp
    rw [hexp, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : validCrossLag N_x N_y j i.1 ∧ validCrossLag N_x N_y k i.1
    · rw [dite_eq_left ⟨hjk.1, trivial⟩]
      set m₀ := shiftFin i.1 j hjk.1.nonneg hjk.1.lt
      have hm₀ : (m₀.1 : ℤ) - (i.1 : ℤ) = j := by simp only [m₀, coe_shiftFin]; ring
      rw [Finset.sum_eq_single_of_mem m₀ (Finset.mem_univ m₀)
        (fun m _ hm ↦ ite_eq_right fun hmj ↦ hm (by ext; simp only [m₀]; omega))]
      simp only [hm₀, ↓reduceIte]; ring
    · rw [dite_eq_right (fun h ↦ hjk ⟨h.1, hk⟩), zero_mul]; symm
      refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hmj ↦ hjk ⟨?_, hk⟩
      rw [validCrossLag_def]; exact ⟨i.2, by omega, by omega⟩
  · simp [hk]

private lemma sum_Icc_crossTripleWeightH_mul {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (γ : ℤ → ℝ) (k : ℤ) :
    ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossTripleWeightH w_x w_y k j * γ j =
      ∑ i : Fin N_x, ∑ m : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x m *
          γ ((i.1 : ℤ) + k - (m.1 : ℤ)) else 0 := by
  simp_rw [crossTripleWeightH_def, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)) (t := Finset.univ)]
  symm; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp :
      (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x m * γ ((i.1 : ℤ) + k - (m.1 : ℤ)) else 0) =
      ∑ i : Fin N_x, ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ),
        if (i.1 : ℤ) + k - (m.1 : ℤ) = j then
          (if h : validCrossLag N_x N_y k i.1 then
            w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x m * γ j else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : validCrossLag N_x N_y k i.1
    · have hmem : (i.1 : ℤ) + k - (m.1 : ℤ) ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) := by
        simp only [Finset.mem_Icc]; have := m.2; have := hki.nonneg; have := hki.lt; omega
      rw [Finset.sum_eq_single ((i.1 : ℤ) + k - (m.1 : ℤ))
        (fun j _ hj ↦ ite_eq_right (Ne.symm hj)) (fun h ↦ (h hmem).elim)]
      simp [hki]
    · simp [hki]
  rw [hexp, Finset.sum_comm (s := Finset.univ) (t := Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hmj : validCrossLag N_x N_y j m.1 ∧ validAutoLag N_x (j - k) m.1
  · rw [dite_eq_left hmj]
    set i₀ := shiftFin m.1 (j - k) hmj.2.nonneg hmj.2.lt
    have hi₀_valid : validCrossLag N_x N_y k i₀.1 := by
      rw [validCrossLag_def]; have := hmj.1.nonneg; have := hmj.1.lt
      refine ⟨i₀.2, ?_, ?_⟩ <;> simp only [i₀, coe_shiftFin] <;> omega
    have hi₀_shift : shiftFin i₀.1 k hi₀_valid.nonneg hi₀_valid.lt =
        shiftFin m.1 j hmj.1.nonneg hmj.1.lt := by
      apply Fin.ext; apply Nat.cast_inj (R := ℤ).mp; simp only [i₀, coe_shiftFin]; ring
    have hi₀_lag : (i₀.1 : ℤ) + k - (m.1 : ℤ) = j := by simp only [i₀, coe_shiftFin]; ring
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
      (fun i _ hi ↦ ite_eq_right fun hij ↦ hi (by
        apply Fin.ext; apply Nat.cast_inj (R := ℤ).mp; simp only [i₀, coe_shiftFin]; omega))]
    simp only [hi₀_valid, dite_true, hi₀_lag, ↓reduceIte, hi₀_shift]; ring
  · rw [dite_eq_right hmj, zero_mul]
    refine Finset.sum_eq_zero (M := ℝ) fun i _ ↦ ?_
    by_cases hij : (i.1 : ℤ) + k - (m.1 : ℤ) = j
    · simp only [hij, ↓reduceIte]
      refine dite_eq_right fun hki ↦ hmj ?_
      rw [validCrossLag_def, validAutoLag_def]
      have := i.2; have := hki.nonneg; have := hki.lt
      exact ⟨⟨m.2, by omega, by omega⟩, ⟨m.2, by omega, by omega⟩⟩
    · exact ite_eq_right hij

private lemma sum_Icc_div_mul_eq_fullRange {N_x N_y : ℕ} (K₁ K₂ : ℤ) (c : ℝ) {f γ : ℤ → ℝ}
    (hf : ∀ j ∉ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), f j = 0)
    (hγ : ∀ j ∉ Finset.Icc K₁ K₂, γ j = 0) :
    (∑ j ∈ Finset.Icc K₁ K₂, f j / c * γ j) =
      c⁻¹ * ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), f j * γ j := by
  have hr : (∑ j ∈ Finset.Icc K₁ K₂, f j / c * γ j) = c⁻¹ * ∑ j ∈ Finset.Icc K₁ K₂, f j * γ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  let U := Finset.Icc K₁ K₂ ∪ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)
  rw [hr]; congr 1
  calc ∑ j ∈ Finset.Icc K₁ K₂, f j * γ j
      = ∑ j ∈ U, f j * γ j :=
        Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by rw [hγ j hj, mul_zero]
    _ = ∑ j ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), f j * γ j :=
        (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by rw [hf j hj, zero_mul]).symm

private lemma sum_Icc_crossBias_entries_mul {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (K₁ K₂ : ℤ) (γ : ℤ → ℝ)
    (hγ : ∀ j ∉ Finset.Icc K₁ K₂, γ j = 0) (k : ℤ) :
    ∑ j ∈ Finset.Icc K₁ K₂,
      ((if k = j then (1 : ℝ) else 0) +
        crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
        crossTripleWeightG w_x w_y k j / (totalWeight w_y * crossPairWeightSum w_x w_y k) -
        crossTripleWeightH w_x w_y k j / (totalWeight w_x * crossPairWeightSum w_x w_y k)) * γ j =
    (if k ∈ Finset.Icc K₁ K₂ then γ k else 0) +
      (totalWeight w_x * totalWeight w_y)⁻¹ *
        (∑ i : Fin N_x, ∑ m : Fin N_y, w_x i * w_y m * γ ((m.1 : ℤ) - (i.1 : ℤ))) -
      (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ m : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y m * γ ((m.1 : ℤ) - (i.1 : ℤ)) else 0) -
      (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ m : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x m *
            γ ((i.1 : ℤ) + k - (m.1 : ℤ)) else 0) := by
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j ∈ Finset.Icc K₁ K₂, (if k = j then (1 : ℝ) else 0) * γ j) =
      if k ∈ Finset.Icc K₁ K₂ then γ k else 0 := by
    by_cases hk : k ∈ Finset.Icc K₁ K₂
    · rw [ite_eq_left hk, Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj])
        (fun h ↦ (h hk).elim)]
      simp
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]
  have hW0 : ∀ j ∉ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossPairWeightSum w_x w_y j = 0 := by
    intro j hj; rw [crossPairWeightSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun h ↦ hj ?_
    simp only [Finset.mem_Icc]; have := i.2; have := h.nonneg; have := h.lt; omega
  have hG0 : ∀ j ∉ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ),
      crossTripleWeightG w_x w_y k j = 0 := by
    intro j hj; rw [crossTripleWeightG_def]
    refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun h ↦ hj ?_
    simp only [Finset.mem_Icc]; have := i.2; have := h.1.nonneg; have := h.1.lt; omega
  have hH0 : ∀ j ∉ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ),
      crossTripleWeightH w_x w_y k j = 0 := by
    intro j hj; rw [crossTripleWeightH_def]
    refine Finset.sum_eq_zero fun i _ ↦ dite_eq_right fun h ↦ hj ?_
    simp only [Finset.mem_Icc]; have := i.2; have := h.1.nonneg; have := h.1.lt; omega
  rw [h1, sum_Icc_div_mul_eq_fullRange K₁ K₂ _ hW0 hγ, sum_Icc_crossPairWeightSum_mul,
    sum_Icc_div_mul_eq_fullRange K₁ K₂ _ hG0 hγ, sum_Icc_crossTripleWeightG_mul,
    sum_Icc_div_mul_eq_fullRange K₁ K₂ _ hH0 hγ, sum_Icc_crossTripleWeightH_mul]

/-- Matrix-vector expectation identity `\mathbb{E}[\mathbf{C}_{xy}] =
\mathbf{A}_{xy}\boldsymbol{\gamma}_{xy}` on a lag window `[K_1, K_2]` containing the support of
`\gamma_{xy}` (Eqs. (40)–(43)). -/
theorem integral_gappyCrossCovariance_eq_matrix_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ)
    {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (Z_x : Fin N_x → Ω → ℝ)
    (w_y : Fin N_y → ℝ) (Z_y : Fin N_y → Ω → ℝ) (K₁ K₂ : ℤ)
    (hmask_x : ∀ ω (i : Fin N_x), w_x i * Z_x i ω = w_x i * X (i.1 : ℤ) ω)
    (hmask_y : ∀ ω (j : Fin N_y), w_y j * Z_y j ω = w_y j * Y (j.1 : ℤ) ω)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc K₁ K₂, crossPairWeightSum w_x w_y k ≠ 0)
    (hsupp : ∀ j : ℤ, j ∉ Finset.Icc K₁ K₂ → crossCov X Y μ j = 0)
    (k : Finset.Icc K₁ K₂) :
    ∫ ω, gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun j ↦ Z_y j ω) (k : ℤ) ∂μ =
      (crossBiasMatrix N_x N_y w_x w_y K₁ K₂).mulVec
        (fun j : Finset.Icc K₁ K₂ ↦ crossCov X Y μ (j : ℤ)) k := by
  rw [integral_gappyCrossCovariance_eq hXY w_x Z_x w_y Z_y (k : ℤ)
    hmask_x hmask_y hDx hDy (hWk (k : ℤ) k.2), Matrix.mulVec, dotProduct]
  simp only [crossBiasMatrix_apply]
  rw [Finset.sum_coe_sort (Finset.Icc K₁ K₂) fun j : ℤ ↦
    ((if (k : ℤ) = j then (1 : ℝ) else 0) +
      crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
      crossTripleWeightG w_x w_y (k : ℤ) j /
        (totalWeight w_y * crossPairWeightSum w_x w_y (k : ℤ)) -
      crossTripleWeightH w_x w_y (k : ℤ) j /
        (totalWeight w_x * crossPairWeightSum w_x w_y (k : ℤ))) * crossCov X Y μ j,
    sum_Icc_crossBias_entries_mul w_x w_y K₁ K₂ (crossCov X Y μ) hsupp (k : ℤ),
    ite_eq_left k.2, crossCovarianceBias_def]
  ring

/-- Bessel-corrected cross-covariance estimator `\hat{\mathbf{C}}_{xy} =
\mathbf{A}_{xy}^{-1} \mathbf{C}_{xy}` on `[K_1, K_2]` (Eq. (49)). -/
noncomputable def correctedCrossCovariance (N_x N_y : ℕ)
    (w_x : Fin N_x → ℝ) (z_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (z_y : Fin N_y → ℝ) (K₁ K₂ : ℤ) :
    Finset.Icc K₁ K₂ → ℝ :=
  (crossBiasMatrix N_x N_y w_x w_y K₁ K₂)⁻¹.mulVec
    (fun k : Finset.Icc K₁ K₂ ↦ gappyCrossCovariance w_x z_x w_y z_y (k : ℤ))

/-- Function-level definitional equality for `correctedCrossCovariance`. -/
lemma correctedCrossCovariance_def (N_x N_y : ℕ)
    (w_x : Fin N_x → ℝ) (z_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (z_y : Fin N_y → ℝ) (K₁ K₂ : ℤ) :
    correctedCrossCovariance N_x N_y w_x z_x w_y z_y K₁ K₂ =
      (crossBiasMatrix N_x N_y w_x w_y K₁ K₂)⁻¹.mulVec
        (fun k : Finset.Icc K₁ K₂ ↦ gappyCrossCovariance w_x z_x w_y z_y (k : ℤ)) := by
  unfold correctedCrossCovariance; rfl

/-- Pointwise evaluation of `correctedCrossCovariance` at lag `k ∈ [K_1, K_2]`. -/
lemma correctedCrossCovariance_apply (N_x N_y : ℕ)
    (w_x : Fin N_x → ℝ) (z_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (z_y : Fin N_y → ℝ)
    (K₁ K₂ : ℤ) (k : Finset.Icc K₁ K₂) :
    correctedCrossCovariance N_x N_y w_x z_x w_y z_y K₁ K₂ k =
      ((crossBiasMatrix N_x N_y w_x w_y K₁ K₂)⁻¹.mulVec
        (fun j : Finset.Icc K₁ K₂ ↦ gappyCrossCovariance w_x z_x w_y z_y (j : ℤ))) k := by
  unfold correctedCrossCovariance; rfl

/-- Unbiasedness of the Bessel-corrected cross-covariance estimator `\hat{\mathbf{C}}_{xy}` when
`\mathbf{A}_{xy}` is nonsingular and `\gamma_{xy}` vanishes outside `[K_1, K_2]` (Eq. (49)). -/
theorem integral_correctedCrossCovariance_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℤ → Ω → ℝ} (hXY : IsJointlyStationary X Y μ)
    {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (Z_x : Fin N_x → Ω → ℝ)
    (w_y : Fin N_y → ℝ) (Z_y : Fin N_y → Ω → ℝ) (K₁ K₂ : ℤ)
    (hmask_x : ∀ ω (i : Fin N_x), w_x i * Z_x i ω = w_x i * X (i.1 : ℤ) ω)
    (hmask_y : ∀ ω (j : Fin N_y), w_y j * Z_y j ω = w_y j * Y (j.1 : ℤ) ω)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc K₁ K₂, crossPairWeightSum w_x w_y k ≠ 0)
    (hsupp : ∀ j : ℤ, j ∉ Finset.Icc K₁ K₂ → crossCov X Y μ j = 0)
    (hdet : IsUnit (crossBiasMatrix N_x N_y w_x w_y K₁ K₂).det) (k : Finset.Icc K₁ K₂) :
    ∫ ω, correctedCrossCovariance N_x N_y w_x (fun i ↦ Z_x i ω)
      w_y (fun j ↦ Z_y j ω) K₁ K₂ k ∂μ = crossCov X Y μ (k : ℤ) := by
  set A := crossBiasMatrix N_x N_y w_x w_y K₁ K₂
  have hint : ∀ j : Finset.Icc K₁ K₂,
      Integrable (fun ω ↦ gappyCrossCovariance w_x (fun i ↦ Z_x i ω)
        w_y (fun m ↦ Z_y m ω) (j : ℤ)) μ := by
    intro j
    rw [show (fun ω ↦ gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun m ↦ Z_y m ω) (j : ℤ)) =
        fun ω ↦ gappyCrossCovariance w_x (fun i : Fin N_x ↦ X (i.1 : ℤ) ω)
          w_y (fun m : Fin N_y ↦ Y (m.1 : ℤ) ω) (j : ℤ) from
      funext fun ω ↦ gappyCrossCovariance_congr_masked (j : ℤ) (hmask_x ω) (hmask_y ω)]
    exact integrable_gappyCrossCovariance_underlying hXY w_x w_y (j : ℤ) hDx hDy (hWk (j : ℤ) j.2)
  have hlin :
      (∫ ω, correctedCrossCovariance N_x N_y w_x (fun i ↦ Z_x i ω)
        w_y (fun j ↦ Z_y j ω) K₁ K₂ k ∂μ) =
      (A⁻¹.mulVec (fun j : Finset.Icc K₁ K₂ ↦
        ∫ ω, gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun m ↦ Z_y m ω) (j : ℤ) ∂μ)) k := by
    simp only [correctedCrossCovariance_apply, Matrix.mulVec, dotProduct]
    rw [integral_sum_aux _ fun j _ ↦ (hint j).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hvec :
      (fun j : Finset.Icc K₁ K₂ ↦
        ∫ ω, gappyCrossCovariance w_x (fun i ↦ Z_x i ω) w_y (fun m ↦ Z_y m ω) (j : ℤ) ∂μ) =
      A.mulVec (fun j : Finset.Icc K₁ K₂ ↦ crossCov X Y μ (j : ℤ)) :=
    funext fun j ↦ integral_gappyCrossCovariance_eq_matrix_mul hXY w_x Z_x w_y Z_y K₁ K₂
      hmask_x hmask_y hDx hDy hWk hsupp j
  rw [hlin, hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- On the full lag range `[-(N_x - 1), N_y - 1]`, the all-ones vector lies in the kernel of
`\mathbf{A}_{xy}` (Section 3.3, lines 722–725). -/
theorem crossBiasMatrix_fullRange_mulVec_ones {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossPairWeightSum w_x w_y k ≠ 0) :
    (crossBiasMatrix N_x N_y w_x w_y (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)).mulVec
      (fun _ : Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) ↦ (1 : ℝ)) = 0 := by
  ext k
  let R := Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)
  let γ₁ : ℤ → ℝ := fun j ↦ if j ∈ R then 1 else 0
  have hγ₁ : ∀ j ∉ R, γ₁ j = 0 := fun _ hj ↦ ite_eq_right hj
  have hrow :
      (∑ j : ↥R, crossBiasMatrix N_x N_y w_x w_y (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) k j * 1) =
      ∑ j ∈ R,
        ((if (k : ℤ) = j then (1 : ℝ) else 0) +
          crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
          crossTripleWeightG w_x w_y (k : ℤ) j /
            (totalWeight w_y * crossPairWeightSum w_x w_y (k : ℤ)) -
          crossTripleWeightH w_x w_y (k : ℤ) j /
            (totalWeight w_x * crossPairWeightSum w_x w_y (k : ℤ))) * γ₁ j := by
    simp only [crossBiasMatrix_apply, mul_one]
    rw [Finset.sum_coe_sort R fun j : ℤ ↦
      (if (k : ℤ) = j then (1 : ℝ) else 0) +
        crossPairWeightSum w_x w_y j / (totalWeight w_x * totalWeight w_y) -
        crossTripleWeightG w_x w_y (k : ℤ) j /
          (totalWeight w_y * crossPairWeightSum w_x w_y (k : ℤ)) -
        crossTripleWeightH w_x w_y (k : ℤ) j /
          (totalWeight w_x * crossPairWeightSum w_x w_y (k : ℤ))]
    refine Finset.sum_congr rfl fun j hj ↦ by simp [γ₁, hj]
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, hrow,
    sum_Icc_crossBias_entries_mul w_x w_y (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) γ₁ hγ₁ (k : ℤ)]
  have h1 : (if (k : ℤ) ∈ R then γ₁ (k : ℤ) else 0) = 1 := by simp [γ₁]
  have h2 : (∑ i : Fin N_x, ∑ m : Fin N_y, w_x i * w_y m * γ₁ ((m.1 : ℤ) - (i.1 : ℤ))) =
      totalWeight w_x * totalWeight w_y := by
    rw [totalWeight_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : (m.1 : ℤ) - (i.1 : ℤ) ∈ R := by
      simp only [R, Finset.mem_Icc]; have := i.2; have := m.2; omega
    simp [γ₁, hm]
  have h3 :
      (∑ i : Fin N_x, ∑ m : Fin N_y, if h : validCrossLag N_x N_y (k : ℤ) i.1 then
        w_x i * w_y (shiftFin i.1 (k : ℤ) h.nonneg h.lt) * w_y m *
          γ₁ ((m.1 : ℤ) - (i.1 : ℤ)) else 0) =
      crossPairWeightSum w_x w_y (k : ℤ) * totalWeight w_y := by
    rw [crossPairWeightSum_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (m.1 : ℤ) - (i.1 : ℤ) ∈ R := by
        simp only [R, Finset.mem_Icc]; have := i.2; have := m.2; omega
      simp [γ₁, hm]
    · simp
  have h4 :
      (∑ i : Fin N_x, ∑ m : Fin N_x, if h : validCrossLag N_x N_y (k : ℤ) i.1 then
        w_x i * w_y (shiftFin i.1 (k : ℤ) h.nonneg h.lt) * w_x m *
          γ₁ ((i.1 : ℤ) + (k : ℤ) - (m.1 : ℤ)) else 0) =
      crossPairWeightSum w_x w_y (k : ℤ) * totalWeight w_x := by
    rw [crossPairWeightSum_def, totalWeight_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : (i.1 : ℤ) + (k : ℤ) - (m.1 : ℤ) ∈ R := by
        simp only [R, Finset.mem_Icc]; have := m.2; have := h.nonneg; have := h.lt; omega
      simp [γ₁, hm]
    · simp
  have hWk0 : crossPairWeightSum w_x w_y (k : ℤ) ≠ 0 := hWk (k : ℤ) k.2
  rw [h1, h2, h3, h4, inv_mul_cancel₀ (mul_ne_zero hDx hDy),
    mul_comm (crossPairWeightSum w_x w_y (k : ℤ)) (totalWeight w_y),
    inv_mul_cancel₀ (mul_ne_zero hDy hWk0),
    mul_comm (crossPairWeightSum w_x w_y (k : ℤ)) (totalWeight w_x),
    inv_mul_cancel₀ (mul_ne_zero hDx hWk0)]
  ring

/-- Singularity of the cross-covariance bias matrix `\mathbf{A}_{xy}` on the full lag range
`[-(N_x - 1), N_y - 1]` (Section 3.3, lines 722–725): `\det \mathbf{A}_{xy} = 0`. -/
theorem crossBiasMatrix_fullRange_det_eq_zero {N_x N_y : ℕ} (hNx : 1 ≤ N_x) (hNy : 1 ≤ N_y)
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : ∀ k ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ), crossPairWeightSum w_x w_y k ≠ 0) :
    (crossBiasMatrix N_x N_y w_x w_y (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)).det = 0 := by
  set A := crossBiasMatrix N_x N_y w_x w_y (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ)
  let ones : Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) → ℝ := fun _ ↦ 1
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(N_x - 1 : ℤ)) (N_y - 1 : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hones_ne : ones ≠ 0 := fun h ↦ by simpa [ones] using congr_fun h ⟨0, h0⟩
  have hnot_inj : ¬ Function.Injective A.mulVec := fun hinj ↦ hones_ne <| hinj <| by
    rw [crossBiasMatrix_fullRange_mulVec_ones w_x w_y hDx hDy hWk, Matrix.mulVec_zero]
  have hnot_unit : ¬ IsUnit A := mt Matrix.mulVec_injective_iff_isUnit.mpr hnot_inj
  have hnot_det : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hnot_unit
  simpa [isUnit_iff_ne_zero] using hnot_det

end BiasMatrix

end Papers.arxiv_2304_13997
