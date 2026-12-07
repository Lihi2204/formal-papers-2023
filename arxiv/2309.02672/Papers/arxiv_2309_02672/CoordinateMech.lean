module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Jun Wan, Srinivas Devadas,
   "Geometry of Sensitivity: Twice Sampling and Hybrid Clipping in Differential Privacy with
   Optimal Gaussian Noise and Application to Deep Learning", arXiv:2309.02672 (v2),
   https://arxiv.org/abs/2309.02672v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02672.Preliminaries
public import Papers.arxiv_2309_02672.CoordinateSampling
public import Papers.arxiv_2309_02672.MixtureHellinger
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Gaussian
import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Measure-Level Coordinate-Wise Poisson Sampling Mechanism and Privacy Amplification

Formalization of measure-theoretic Algorithm 1 (`coordMarginalMech`, `coordSamplingMech`),
Proposition 5.1 (unbiasedness and estimation variance), 1D subsampled Gaussian Hellinger/Rényi
bounds, Theorem 5.2 (`isRenyiDP_coordSamplingMech`), Remark 5.1 (convex-hull and fractional RDP
bounds), general subset-dependent sampling (`generalCoordSamplingMech`), and the
$\ell_\infty \circ \ell_2$ clipping sensitivity bridge from `arXiv:2309.02672v2` under standard
Lean axioms.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2309_02672

/-! ### 1. Measure-Level Coordinate-Wise Poisson Sampling and Subset Moments -/

/-- One-dimensional marginal output law of $q$-coordinate-wise Poisson sampling on `g : X → ℝ`:
the Poisson mixture over subsets `I ⊆ D` of $\mathcal{N}(\sum_{x \in I} g(x), v)$. -/
def coordMarginalMech {X : Type*} (g : X → ℝ) (q : ℝ) (v : ℝ≥0) (D : Finset X) : Measure ℝ :=
  ∑ I ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q D I) • gaussianReal (∑ x ∈ I, g x) v

/-- Definitional unfolding of `coordMarginalMech`. -/
theorem coordMarginalMech_def {X : Type*} (g : X → ℝ) (q : ℝ) (v : ℝ≥0) (D : Finset X) :
    coordMarginalMech g q v D = ∑ I ∈ D.powerset,
      ENNReal.ofReal (poissonSubsetWeight q D I) • gaussianReal (∑ x ∈ I, g x) v := by rfl

/-- Evaluation of `coordMarginalMech g q v D` on a set `s : Set ℝ`. -/
@[simp] theorem coordMarginalMech_apply {X : Type*} (g : X → ℝ) (q : ℝ) (v : ℝ≥0) (D : Finset X)
    (s : Set ℝ) :
    coordMarginalMech g q v D s = ∑ I ∈ D.powerset,
      ENNReal.ofReal (poissonSubsetWeight q D I) * gaussianReal (∑ x ∈ I, g x) v s := by
  simp [coordMarginalMech, sum_apply]

/-- For `q ∈ [0, 1]`, `coordMarginalMech g₁ q v D` is a probability measure. -/
theorem isProbabilityMeasure_coordMarginalMech {X : Type*} (g₁ : X → ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (v : ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (coordMarginalMech g₁ q v D) :=
  isProbabilityMeasure_finset_sum D.powerset (poissonSubsetWeight q D)
    (fun I _ ↦ poissonSubsetWeight_nonneg hq0 hq1 D I)
    (sum_poissonSubsetWeight_powerset q D) (fun I ↦ gaussianReal (∑ x ∈ I, g₁ x) v)

/-- Coordinate-wise $q$-Poisson Gaussian mechanism: independent product across `l : Fin d` of
`coordMarginalMech (fun x ↦ g x l) q v D`. -/
def coordSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ) (v : ℝ≥0)
    (D : Finset X) : Measure (Fin d → ℝ) :=
  Measure.pi (fun l ↦ coordMarginalMech (fun x ↦ g x l) q v D)

/-- Definitional unfolding of `coordSamplingMech`. -/
theorem coordSamplingMech_def {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) (q : ℝ) (v : ℝ≥0)
    (D : Finset X) : coordSamplingMech g q v D =
      Measure.pi (fun l ↦ coordMarginalMech (fun x ↦ g x l) q v D) := by rfl

/-- For `q ∈ [0, 1]`, `coordSamplingMech g q v D` is a probability measure. -/
theorem isProbabilityMeasure_coordSamplingMech {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (coordSamplingMech g q v D) := by
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun x ↦ g x l) hq0 hq1 v D
  rw [coordSamplingMech_def]; infer_instance

/-- First-order moment of the Poisson subset sum `∑ x ∈ I, a x` over `I ∈ D.powerset`. -/
theorem sum_poissonSubsetWeight_mul_sum {X : Type*} (q : ℝ) (D : Finset X) (a : X → ℝ) :
    ∑ I ∈ D.powerset, poissonSubsetWeight q D I * (∑ x ∈ I, a x) = q * ∑ x ∈ D, a x := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_powerset_insert hx, Finset.sum_insert hx, Finset.sum_congr rfl fun Y hY ↦ show _ =
        poissonSubsetWeight q D Y * ∑ y ∈ Y, a y + q * a x * poissonSubsetWeight q D Y by
      rw [Finset.mem_powerset] at hY
      rw [poissonSubsetWeight_insert_of_subset q hx hY,
        poissonSubsetWeight_insert_insert_of_subset q hx hY,
        Finset.sum_insert (fun h ↦ hx (hY h))]; ring,
      Finset.sum_add_distrib, ih, ← Finset.mul_sum, sum_poissonSubsetWeight_powerset]; ring

/-- Second-order moment of the Poisson subset sum `∑ x ∈ I, a x` over `I ∈ D.powerset`. -/
theorem sum_poissonSubsetWeight_mul_sum_sq {X : Type*} (q : ℝ) (D : Finset X) (a : X → ℝ) :
    ∑ I ∈ D.powerset, poissonSubsetWeight q D I * (∑ x ∈ I, a x) ^ 2 =
      q * (1 - q) * (∑ x ∈ D, (a x) ^ 2) + q ^ 2 * (∑ x ∈ D, a x) ^ 2 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    rw [sum_powerset_insert hx, Finset.sum_insert hx, Finset.sum_insert hx,
      Finset.sum_congr rfl fun Y hY ↦ show _ =
        poissonSubsetWeight q D Y * (∑ y ∈ Y, a y) ^ 2 +
          (2 * q * a x) * (poissonSubsetWeight q D Y * ∑ y ∈ Y, a y) +
          (q * a x ^ 2) * poissonSubsetWeight q D Y by
      rw [Finset.mem_powerset] at hY
      rw [poissonSubsetWeight_insert_of_subset q hx hY,
        poissonSubsetWeight_insert_insert_of_subset q hx hY,
        Finset.sum_insert (fun h ↦ hx (hY h))]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ih, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_poissonSubsetWeight_mul_sum, sum_poissonSubsetWeight_powerset]; ring

/-! ### 2. Unbiasedness and Estimation Variance (Proposition 5.1) -/

private theorem integrable_sub_div_sq_gaussianReal (c b m : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ ↦ (y / c - b) ^ 2) (gaussianReal m v) := by
  simpa [div_eq_inv_mul] using
    (((memLp_id_gaussianReal 2).const_mul c⁻¹).sub (memLp_const b)).integrable_sq

private theorem integral_sub_div_sq_gaussianReal (c b m : ℝ) (v : ℝ≥0) :
    ∫ y : ℝ, (y / c - b) ^ 2 ∂(gaussianReal m v) = c⁻¹ ^ 2 * (v : ℝ) + (c⁻¹ * m - b) ^ 2 := by
  have hid : Integrable (fun y : ℝ ↦ y) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : Integrable (fun y : ℝ ↦ c⁻¹ ^ 2 * (y - m) ^ 2) (gaussianReal m v) :=
    (((memLp_id_gaussianReal 2).sub (memLp_const m)).integrable_sq).const_mul _
  have h2 : Integrable (fun y : ℝ ↦ 2 * c⁻¹ * (c⁻¹ * m - b) * (y - m)) (gaussianReal m v) :=
    (hid.sub (integrable_const m)).const_mul _
  have hvar : ∫ y : ℝ, (y - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    rw [← variance_fun_id_gaussianReal (μ := m) (v := v),
      variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
  have h12 : Integrable (fun y : ℝ ↦
      c⁻¹ ^ 2 * (y - m) ^ 2 + 2 * c⁻¹ * (c⁻¹ * m - b) * (y - m)) (gaussianReal m v) := h1.add h2
  rw [show (fun y : ℝ ↦ (y / c - b) ^ 2) = fun y ↦
        (c⁻¹ ^ 2 * (y - m) ^ 2 + 2 * c⁻¹ * (c⁻¹ * m - b) * (y - m)) + (c⁻¹ * m - b) ^ 2 from
      funext fun y ↦ by rw [div_eq_inv_mul]; ring,
    integral_add h12 (integrable_const _), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hvar,
    integral_sub hid (integrable_const m), integral_id_gaussianReal, integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero, add_zero]

/-- Expectation of the identity coordinate under `coordMarginalMech g₁ q v D`. -/
theorem integral_coordMarginalMech_eval {X : Type*} (g₁ : X → ℝ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (v : ℝ≥0) (D : Finset X) :
    ∫ y : ℝ, y ∂(coordMarginalMech g₁ q v D) = q * ∑ x ∈ D, g₁ x := by
  rw [coordMarginalMech_def, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, smul_eq_mul, integral_id_gaussianReal,
      ENNReal.toReal_ofReal (poissonSubsetWeight_nonneg hq0 hq1 D _)]
    exact sum_poissonSubsetWeight_mul_sum q D g₁
  · exact fun _ _ ↦ ((memLp_id_gaussianReal 1).integrable le_rfl).smul_measure ENNReal.ofReal_ne_top

/-- Unbiasedness of `o ↦ o l / (|D| * q)` under `coordSamplingMech g q v D`. -/
theorem integral_coordSamplingMech_eval_div {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (v : ℝ≥0) {D : Finset X} (hD : 0 < D.card) (l : Fin d) :
    ∫ o : Fin d → ℝ, o l / ((D.card : ℝ) * q) ∂(coordSamplingMech g q v D) =
      (D.card : ℝ)⁻¹ * ∑ x ∈ D, g x l := by
  let _ (k : Fin d) := isProbabilityMeasure_coordMarginalMech (fun x ↦ g x k) hq0.le hq1 v D
  rw [coordSamplingMech_def, integral_comp_eval
    (μ := fun k : Fin d ↦ coordMarginalMech (fun x ↦ g x k) q v D) (i := l)
    (f := fun y : ℝ ↦ y / ((D.card : ℝ) * q)) (by fun_prop),
    integral_div, integral_coordMarginalMech_eval (fun x ↦ g x l) hq0.le hq1 v D]
  field_simp [Nat.cast_ne_zero.mpr hD.ne', hq0.ne']

private theorem integral_coordMarginalMech_sub_div_sq {X : Type*} (g₁ : X → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (v : ℝ≥0) {D : Finset X} (hD : 0 < D.card) :
    ∫ y : ℝ, (y / ((D.card : ℝ) * q) - (D.card : ℝ)⁻¹ * ∑ x ∈ D, g₁ x) ^ 2
        ∂(coordMarginalMech g₁ q v D) =
      ((1 - q) / ((D.card : ℝ) ^ 2 * q)) * (∑ x ∈ D, (g₁ x) ^ 2) +
        (v : ℝ) / ((D.card : ℝ) * q) ^ 2 := by
  set c := (D.card : ℝ) * q; set b := (D.card : ℝ)⁻¹ * ∑ x ∈ D, g₁ x
  rw [coordMarginalMech_def, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, smul_eq_mul, integral_sub_div_sq_gaussianReal,
      ENNReal.toReal_ofReal (poissonSubsetWeight_nonneg hq0.le hq1 D _)]
    rw [Finset.sum_congr rfl fun I _ ↦ show poissonSubsetWeight q D I *
          (c⁻¹ ^ 2 * (v : ℝ) + (c⁻¹ * ∑ x ∈ I, g₁ x - b) ^ 2) =
        c⁻¹ ^ 2 * (v : ℝ) * poissonSubsetWeight q D I +
          c⁻¹ ^ 2 * (poissonSubsetWeight q D I * (∑ x ∈ I, g₁ x) ^ 2) -
          (2 * c⁻¹ * b) * (poissonSubsetWeight q D I * ∑ x ∈ I, g₁ x) +
          b ^ 2 * poissonSubsetWeight q D I by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_poissonSubsetWeight_powerset,
      sum_poissonSubsetWeight_mul_sum_sq, sum_poissonSubsetWeight_mul_sum]
    dsimp [c, b]; field_simp [Nat.cast_ne_zero.mpr hD.ne', hq0.ne']; ring
  · exact fun _ _ ↦ (integrable_sub_div_sq_gaussianReal c b _ v).smul_measure ENNReal.ofReal_ne_top

/-- Mean-squared error identity for `coordSamplingMech g q v D` (`0 < D.card`, `0 < q ≤ 1`). -/
theorem integral_coordSamplingMech_mse {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (v : ℝ≥0) {D : Finset X} (hD : 0 < D.card) :
    ∫ o : Fin d → ℝ, ∑ l : Fin d,
        (o l / ((D.card : ℝ) * q) - (D.card : ℝ)⁻¹ * ∑ x ∈ D, g x l) ^ 2
        ∂(coordSamplingMech g q v D) =
      ((1 - q) / ((D.card : ℝ) ^ 2 * q)) * (∑ x ∈ D, ∑ l : Fin d, (g x l) ^ 2) +
        (d : ℝ) * (v : ℝ) / ((D.card : ℝ) * q) ^ 2 := by
  let μ₀ (k : Fin d) := coordMarginalMech (fun x ↦ g x k) q v D
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun x ↦ g x l) hq0.le hq1 v D
  let f (l : Fin d) (y : ℝ) := (y / ((D.card : ℝ) * q) - (D.card : ℝ)⁻¹ * ∑ x ∈ D, g x l) ^ 2
  have hcoord (l : Fin d) : ∫ o : Fin d → ℝ, f l (o l) ∂(Measure.pi μ₀) =
      ((1 - q) / ((D.card : ℝ) ^ 2 * q)) * (∑ x ∈ D, (g x l) ^ 2) +
        (v : ℝ) / ((D.card : ℝ) * q) ^ 2 := by
    rw [integral_comp_eval (μ := μ₀) (i := l) (f := f l) (by fun_prop)]
    exact integral_coordMarginalMech_sub_div_sq (fun x ↦ g x l) hq0 hq1 v hD
  rw [coordSamplingMech_def, integral_finsetSum _ fun l _ ↦ integrable_comp_eval (μ := μ₀)
    (i := l) (f := f l) (by
      dsimp [μ₀]; rw [coordMarginalMech_def, integrable_finsetSum_measure]
      exact fun _ _ ↦ (integrable_sub_div_sq_gaussianReal _ _ _ v).smul_measure
        ENNReal.ofReal_ne_top)]
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]; ring

/-- Noiseless (`v = 0`) MSE specialization for `coordSamplingMech g q 0 D`. -/
theorem integral_coordSamplingMech_zero_mse {X : Type*} {d : ℕ} (g : X → Fin d → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) {D : Finset X} (hD : 0 < D.card) :
    ∫ o : Fin d → ℝ, ∑ l : Fin d,
        (o l / ((D.card : ℝ) * q) - (D.card : ℝ)⁻¹ * ∑ x ∈ D, g x l) ^ 2
        ∂(coordSamplingMech g q 0 D) =
      ((1 - q) / ((D.card : ℝ) ^ 2 * q)) * (∑ x ∈ D, ∑ l : Fin d, (g x l) ^ 2) := by
  simpa using integral_coordSamplingMech_mse g hq0 hq1 0 hD

/-- On `Finset.univ : Finset (Fin n)` (`n > 0`), the noiseless MSE of `coordSamplingMech` equals
the input-wise Poisson MSE `inputSubsampleMSE q y`. -/
theorem integral_coordSamplingMech_zero_mse_eq_inputSubsampleMSE {n d : ℕ} (hn : 0 < n)
    (y : Fin n → Fin d → ℝ) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∫ o : Fin d → ℝ, ∑ l : Fin d, (o l / ((n : ℝ) * q) - empiricalMean y l) ^ 2
        ∂(coordSamplingMech y q 0 Finset.univ) = inputSubsampleMSE q y := by
  simpa [empiricalMean_apply, inputSubsampleMSE_eq_closed_form hn hq0.ne' y] using
    integral_coordSamplingMech_zero_mse y hq0 hq1
      (by simp [hn] : 0 < (Finset.univ : Finset (Fin n)).card)

/-! ### 3. 1D Subsampled Gaussian Hellinger and Rényi Divergence Bounds -/

/-- One-dimensional `q`-subsampled Gaussian mixture `(1 - q) N(κ, v) + q N(κ + s, v)`. -/
def subsampledGaussian1D (κ s : ℝ) (v : ℝ≥0) (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • gaussianReal κ v + ENNReal.ofReal q • gaussianReal (κ + s) v

/-- Definitional unfolding of `subsampledGaussian1D`. -/
theorem subsampledGaussian1D_def (κ s : ℝ) (v : ℝ≥0) (q : ℝ) :
    subsampledGaussian1D κ s v q = ENNReal.ofReal (1 - q) • gaussianReal κ v +
      ENNReal.ofReal q • gaussianReal (κ + s) v := by rfl

/-- Evaluation of `subsampledGaussian1D κ s v q` on a set `A : Set ℝ`. -/
@[simp] theorem subsampledGaussian1D_apply (κ s : ℝ) (v : ℝ≥0) (q : ℝ) (A : Set ℝ) :
    subsampledGaussian1D κ s v q A =
      ENNReal.ofReal (1 - q) * gaussianReal κ v A +
        ENNReal.ofReal q * gaussianReal (κ + s) v A := by simp [subsampledGaussian1D]

/-- For `q ∈ [0, 1]`, `subsampledGaussian1D κ s v q` is a probability measure. -/
theorem isProbabilityMeasure_subsampledGaussian1D (κ s : ℝ) (v : ℝ≥0) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : IsProbabilityMeasure (subsampledGaussian1D κ s v q) := ⟨by
  simp [subsampledGaussian1D, ← ENNReal.ofReal_add (sub_nonneg.mpr hq1) hq0]⟩

private theorem hellingerIntegral_map_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 1 < α) (e : X ≃ᵐ Y) :
    InformationTheory.hellingerIntegral α (μ.map e) (ν.map e) =
      InformationTheory.hellingerIntegral α μ ν := by
  refine le_antisymm (InformationTheory.hellingerIntegral_map_le hα e.measurable) ?_
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    InformationTheory.hellingerIntegral_map_le (μ := μ.map e) (ν := ν.map e) hα e.symm.measurable

private theorem subsampledGaussian1D_eq_withDensity_zero (s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    subsampledGaussian1D 0 s v q = (gaussianReal 0 v).withDensity (fun o ↦ ENNReal.ofReal
      (((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) /
        gaussianPDFReal 0 v o)) := by
  rw [gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul _ (measurable_gaussianPDF 0 v) (by fun_prop),
    subsampledGaussian1D_def, zero_add, gaussianReal_of_var_ne_zero 0 hv,
    gaussianReal_of_var_ne_zero s hv, ← withDensity_smul _ (measurable_gaussianPDF 0 v),
    ← withDensity_smul _ (measurable_gaussianPDF s v),
    ← withDensity_add_left ((measurable_gaussianPDF 0 v).const_smul _)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun o ↦ ?_)
  have hp0 := gaussianPDFReal_pos 0 v o hv; have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF]
  rw [← ENNReal.ofReal_mul hp0.le, mul_div_cancel₀ _ hp0.ne',
    ENNReal.ofReal_add (mul_nonneg h1q hp0.le) (mul_nonneg hq0 (gaussianPDFReal_nonneg s v o)),
    ← ENNReal.ofReal_mul h1q, ← ENNReal.ofReal_mul hq0]

private theorem integrable_subsampledRatio_pow (α : ℕ) (s : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun o : ℝ ↦ (((1 - q) * gaussianPDFReal 0 v o +
      q * gaussianPDFReal s v o) / gaussianPDFReal 0 v o) ^ α) (gaussianReal 0 v) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine ((integrable_const (1 : ℝ)).add ((integrable_exp_mul_gaussianReal
    ((α : ℝ) * s / (v : ℝ))).const_mul
    (Real.exp (-((α : ℝ) * s ^ 2 / (2 * (v : ℝ))))))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun o ↦ ?_)
  have hp0 := gaussianPDFReal_pos 0 v o hv
  set t : ℝ := gaussianPDFReal s v o / gaussianPDFReal 0 v o
  have ht_nn : 0 ≤ t := div_nonneg (gaussianPDFReal_nonneg s v o) hp0.le
  have hr_eq : ((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) /
      gaussianPDFReal 0 v o = (1 - q) + q * t := by
    dsimp [t]; rw [add_div, mul_div_cancel_right₀ _ hp0.ne', mul_div_assoc]
  have hr_nn : 0 ≤ (1 - q) + q * t := add_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq0 ht_nn)
  have hmax_le : (max 1 t) ^ α ≤ 1 + t ^ α := by
    rcases le_total 1 t with h | h <;>
      [rw [max_eq_right h]; rw [max_eq_left h, one_pow]] <;> linarith [pow_nonneg ht_nn α]
  have ht_pow : t ^ α = Real.exp (-((α : ℝ) * s ^ 2 / (2 * (v : ℝ)))) *
      Real.exp (((α : ℝ) * s / (v : ℝ)) * o) := by
    dsimp [t, gaussianPDFReal]
    rw [sub_zero, mul_div_mul_left _ _ (by positivity : (√(2 * π * (v : ℝ)))⁻¹ ≠ 0),
      ← Real.exp_sub, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp [hv_pos.ne']; ring
  dsimp only [Pi.add_apply]; rw [hr_eq, Real.norm_of_nonneg (pow_nonneg hr_nn α), ← ht_pow]
  exact (pow_le_pow_left₀ hr_nn (by nlinarith [le_max_left 1 t, le_max_right 1 t]) α).trans hmax_le

/-- Forward Hellinger moment identity for 1D subsampled Gaussians (`α ≥ 2`, `v = σ² ≠ 0`). -/
theorem hellingerIntegral_subsampledGaussian1D_forward {α : ℕ} (hα : 2 ≤ α) (κ s : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) :
    InformationTheory.hellingerIntegral (α : ℝ) (subsampledGaussian1D κ s v q)
        (gaussianReal κ v) = ENNReal.ofReal (subsampledGaussianMoment α q σ s) := by
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hα_pos : (0 : ℝ) < (α : ℝ) := zero_lt_one.trans hα_gt1
  let _ := isProbabilityMeasure_subsampledGaussian1D κ s v hq0 hq1
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft (-κ)
  have hmap (c : ℝ) : (gaussianReal c v).map e = gaussianReal (c - κ) v := by
    simpa [e, sub_eq_add_neg, add_comm] using gaussianReal_map_const_add (μ := c) (v := v) (-κ)
  have hmap1 : (gaussianReal κ v).map e = gaussianReal 0 v := by simpa using hmap κ
  have hmap2 : (gaussianReal (κ + s) v).map e = gaussianReal s v := by
    simpa [add_sub_cancel_left] using hmap (κ + s)
  rw [← hellingerIntegral_map_measurableEquiv hα_gt1 e, show (subsampledGaussian1D κ s v q).map e =
      subsampledGaussian1D 0 s v q by
      rw [subsampledGaussian1D_def, Measure.map_add _ _ e.measurable,
        Measure.map_smul _ e.measurable.aemeasurable, Measure.map_smul _ e.measurable.aemeasurable,
        hmap1, hmap2, subsampledGaussian1D_def, zero_add],
    hmap1, subsampledGaussian1D_eq_withDensity_zero s hv hq0 hq1,
    InformationTheory.hellingerIntegral_withDensity (by fun_prop) hα_pos]
  set r : ℝ → ℝ := fun o ↦
    ((1 - q) * gaussianPDFReal 0 v o + q * gaussianPDFReal s v o) / gaussianPDFReal 0 v o
  have hr_nn (o : ℝ) : 0 ≤ r o := div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hq1) (gaussianPDFReal_nonneg 0 v o))
    (mul_nonneg hq0 (gaussianPDFReal_nonneg s v o))) (gaussianPDFReal_nonneg 0 v o)
  rw [show (fun o ↦ ENNReal.ofReal (r o) ^ (α : ℝ)) = fun o ↦ ENNReal.ofReal (r o ^ α) from
      funext fun o ↦ by rw [ENNReal.ofReal_rpow_of_nonneg (hr_nn o) hα_pos.le, Real.rpow_natCast],
    ← ofReal_integral_eq_lintegral_ofReal (integrable_subsampledRatio_pow α s hv hq0 hq1)
      (Filter.Eventually.of_forall fun o ↦ pow_nonneg (hr_nn o) α),
    integral_gaussianReal_eq_integral_smul hv]
  simpa [r, smul_eq_mul] using
    congrArg ENNReal.ofReal (integral_subsampledGaussianPDFReal_eq_moment α q σ s v hv hσ)

private theorem renyiDiv_le_subsampledGaussianRDP_of_hellinger {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (σ s : ℝ)
    (hh : InformationTheory.hellingerIntegral (α : ℝ) μ ν ≤
      ENNReal.ofReal (subsampledGaussianMoment α q σ s)) :
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) μ ν ≤
      ENNReal.ofReal (subsampledGaussianRDP α q σ s) := by
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  rwa [renyiDiv_ofReal_le_ofReal_iff_hellingerIntegral_le hα_gt1
    (subsampledGaussianRDP_nonneg hα hq0 hq1 σ s), subsampledGaussianRDP_def,
    mul_inv_cancel_left₀ (sub_pos.mpr hα_gt1).ne',
    Real.exp_log (subsampledGaussianMoment_pos hα hq0 hq1 σ s)]

/-- Forward Rényi divergence bound for 1D subsampled Gaussians (`α ≥ 2`, `v = σ² ≠ 0`). -/
theorem renyiDiv_subsampledGaussian1D_forward {α : ℕ} (hα : 2 ≤ α) (κ s : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) :
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) (subsampledGaussian1D κ s v q)
        (gaussianReal κ v) ≤ ENNReal.ofReal (subsampledGaussianRDP α q σ s) := by
  let _ := isProbabilityMeasure_subsampledGaussian1D κ s v hq0 hq1
  exact renyiDiv_le_subsampledGaussianRDP_of_hellinger hα hq0 hq1 σ s
    (hellingerIntegral_subsampledGaussian1D_forward hα κ s hq0 hq1 hv hσ).le

/-- Reverse Hellinger moment bound for 1D subsampled Gaussians (`α ≥ 2`, `v = σ² ≠ 0`). -/
theorem hellingerIntegral_subsampledGaussian1D_reverse {α : ℕ} (hα : 2 ≤ α) (κ s : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) :
    InformationTheory.hellingerIntegral (α : ℝ) (gaussianReal κ v)
        (subsampledGaussian1D κ s v q) ≤ ENNReal.ofReal (subsampledGaussianMoment α q σ s) := by
  rw [subsampledGaussian1D_def]
  refine hellingerIntegral_reverse_subsampled_le_max (gaussianReal κ v) (gaussianReal (κ + s) v)
    hα hq0 hq1 ?_ ?_
  · rw [← subsampledGaussian1D_def,
      hellingerIntegral_subsampledGaussian1D_forward hα κ s hq0 hq1 hv hσ]
  · rw [show ENNReal.ofReal (1 - q) • gaussianReal (κ + s) v +
        ENNReal.ofReal q • gaussianReal κ v = subsampledGaussian1D (κ + s) (-s) v q by
        rw [subsampledGaussian1D_def, add_neg_cancel_right],
      hellingerIntegral_subsampledGaussian1D_forward hα (κ + s) (-s) hq0 hq1 hv hσ,
      subsampledGaussianMoment_neg]

/-- Reverse Rényi divergence bound for 1D subsampled Gaussians (`α ≥ 2`, `v = σ² ≠ 0`). -/
theorem renyiDiv_subsampledGaussian1D_reverse {α : ℕ} (hα : 2 ≤ α) (κ s : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) :
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) (gaussianReal κ v)
        (subsampledGaussian1D κ s v q) ≤ ENNReal.ofReal (subsampledGaussianRDP α q σ s) := by
  let _ := isProbabilityMeasure_subsampledGaussian1D κ s v hq0 hq1
  exact renyiDiv_le_subsampledGaussianRDP_of_hellinger hα hq0 hq1 σ s
    (hellingerIntegral_subsampledGaussian1D_reverse hα κ s hq0 hq1 hv hσ)

/-! ### 4. Privacy Amplification, Remark 5.1, General Sampling, and Clipping -/

private theorem subsampledGaussianMoment_mono_nonneg {α : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    subsampledGaussianMoment α q σ s₁ ≤ subsampledGaussianMoment α q σ s₂ := by
  rw [subsampledGaussianMoment_def, subsampledGaussianMoment_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun v hv ↦ ?_)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hv1 : 0 ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Icc.mp hv).1)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hs) (mul_nonneg (Nat.cast_nonneg v) hv1))
    (by positivity))) (by positivity)

private theorem subsampledGaussianRDP_mono_nonneg {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    subsampledGaussianRDP α q σ s₁ ≤ subsampledGaussianRDP α q σ s₂ := by
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  rw [subsampledGaussianRDP_def, subsampledGaussianRDP_def]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (subsampledGaussianMoment_pos hα hq0 hq1 σ s₁)
    (subsampledGaussianMoment_mono_nonneg hq0 hq1 σ hs₁ hs))
    (inv_nonneg.mpr (sub_pos.mpr hα_gt1).le)

private theorem renyiDiv_powerset_subsampledGaussian1D_le {X : Type*} (m s : Finset X → ℝ)
    {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2) (D : Finset X) {B : ℝ} (hs : ∀ Y ∈ D.powerset, |s Y| ≤ B) :
    let P := ∑ Y ∈ D.powerset,
      ENNReal.ofReal (poissonSubsetWeight q D Y) • subsampledGaussian1D (m Y) (s Y) v q
    let Q := ∑ Y ∈ D.powerset,
      ENNReal.ofReal (poissonSubsetWeight q D Y) • gaussianReal (m Y) v
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) P Q ≤
        ENNReal.ofReal (subsampledGaussianRDP α q σ B) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ)) Q P ≤
        ENNReal.ofReal (subsampledGaussianRDP α q σ B) := by
  intro P Q
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hne : D.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset D⟩
  have hw_nn : ∀ Y ∈ D.powerset, 0 ≤ poissonSubsetWeight q D Y :=
    fun Y _ ↦ poissonSubsetWeight_nonneg hq0 hq1 D Y
  let _ (Y : Finset X) := isProbabilityMeasure_subsampledGaussian1D (m Y) (s Y) v hq0 hq1
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_finset_sum D.powerset _ hw_nn
    (sum_poissonSubsetWeight_powerset q D) _
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_finset_sum D.powerset _ hw_nn
    (sum_poissonSubsetWeight_powerset q D) _
  have hsum_le (f : Finset X → ℝ≥0∞)
      (hf : ∀ Y ∈ D.powerset, f Y ≤ ENNReal.ofReal (subsampledGaussianMoment α q σ B)) :
      ∑ Y ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q D Y) * f Y ≤
        ENNReal.ofReal (subsampledGaussianMoment α q σ B) :=
    (Finset.sum_le_sum fun Y hY ↦ mul_le_mul_of_nonneg_left (hf Y hY) zero_le).trans_eq
      (by rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw_nn,
        sum_poissonSubsetWeight_powerset, ENNReal.ofReal_one, one_mul])
  have hmom_le (Y : Finset X) (hY : Y ∈ D.powerset) := ENNReal.ofReal_le_ofReal
    (subsampledGaussianMoment_abs α q σ (s Y) ▸
      subsampledGaussianMoment_mono_nonneg hq0 hq1 σ (abs_nonneg _) (hs Y hY))
  refine ⟨renyiDiv_le_subsampledGaussianRDP_of_hellinger hα hq0 hq1 σ B ?_,
    renyiDiv_le_subsampledGaussianRDP_of_hellinger hα hq0 hq1 σ B ?_⟩
  · refine (hellingerIntegral_finset_sum_le hα_gt1 D.powerset hne (poissonSubsetWeight q D)
      hw_nn (sum_poissonSubsetWeight_powerset q D) _ _).trans (hsum_le _ fun Y hY ↦ ?_)
    rw [hellingerIntegral_subsampledGaussian1D_forward hα _ _ hq0 hq1 hv hσ]; exact hmom_le Y hY
  · exact (hellingerIntegral_finset_sum_le hα_gt1 D.powerset hne (poissonSubsetWeight q D)
      hw_nn (sum_poissonSubsetWeight_powerset q D) _ _).trans (hsum_le _ fun Y hY ↦
        (hellingerIntegral_subsampledGaussian1D_reverse hα _ _ hq0 hq1 hv hσ).trans
          (hmom_le Y hY))

private theorem powerset_gaussian_insert_eq {X : Type*} [DecidableEq X] (F₁ : Finset X → ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : ℝ≥0) {D : Finset X} {x : X} (hx : x ∉ D) :
    ∑ I ∈ (insert x D).powerset,
        ENNReal.ofReal (poissonSubsetWeight q (insert x D) I) • gaussianReal (F₁ I) v =
      ∑ Y ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q D Y) •
        subsampledGaussian1D (F₁ Y) (F₁ (insert x Y) - F₁ Y) v q := by
  rw [sum_powerset_insert hx]; refine Finset.sum_congr rfl fun Y hY ↦ ?_
  rw [Finset.mem_powerset] at hY
  rw [poissonSubsetWeight_insert_of_subset q hx hY,
    poissonSubsetWeight_insert_insert_of_subset q hx hY, ENNReal.ofReal_mul (sub_nonneg.mpr hq1),
    ENNReal.ofReal_mul hq0, mul_comm (ENNReal.ofReal (1 - q)), mul_comm (ENNReal.ofReal q),
    ← smul_smul, ← smul_smul, ← smul_add, subsampledGaussian1D_def, add_sub_cancel]

/-- Inserting `x ∉ D` turns `coordMarginalMech g₁ q v (insert x D)` into a `D.powerset`-indexed
mixture of 1D subsampled Gaussians `subsampledGaussian1D`. -/
theorem coordMarginalMech_insert_eq {X : Type*} [DecidableEq X] (g₁ : X → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : ℝ≥0) {D : Finset X} {x : X} (hx : x ∉ D) :
    coordMarginalMech g₁ q v (insert x D) = ∑ Y ∈ D.powerset, ENNReal.ofReal
      (poissonSubsetWeight q D Y) • subsampledGaussian1D (∑ y ∈ Y, g₁ y) (g₁ x) v q := by
  rw [coordMarginalMech_def, powerset_gaussian_insert_eq (fun I ↦ ∑ y ∈ I, g₁ y) hq0 hq1 v hx]
  refine Finset.sum_congr rfl fun Y hY ↦ ?_
  rw [Finset.sum_insert (fun h ↦ hx (Finset.mem_powerset.mp hY h)), add_sub_cancel_right]

/-- Bidirectional Rényi divergence bound on each marginal coordinate when inserting `x ∉ D`. -/
theorem renyiDiv_coordMarginalMech_le {X : Type*} [DecidableEq X] (g₁ : X → ℝ) {α : ℕ}
    (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ}
    (hσ : (v : ℝ) = σ ^ 2) {D : Finset X} {x : X} (hx : x ∉ D) :
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
        (coordMarginalMech g₁ q v (insert x D)) (coordMarginalMech g₁ q v D) ≤
      ENNReal.ofReal (subsampledGaussianRDP α q σ (g₁ x)) ∧
    InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
        (coordMarginalMech g₁ q v D) (coordMarginalMech g₁ q v (insert x D)) ≤
      ENNReal.ofReal (subsampledGaussianRDP α q σ (g₁ x)) := by
  rw [coordMarginalMech_insert_eq g₁ hq0 hq1 v hx, coordMarginalMech_def,
    ← subsampledGaussianRDP_abs α q σ (g₁ x)]
  exact renyiDiv_powerset_subsampledGaussian1D_le (fun Y ↦ ∑ y ∈ Y, g₁ y) (fun _ ↦ g₁ x)
    hα hq0 hq1 hv hσ D (fun _ _ ↦ le_rfl)

/-- Pairwise Rényi divergence bound between `coordSamplingMech g q v D` and
`coordSamplingMech g q v D'` for adjacent datasets `D ~ D'`. -/
theorem renyiDiv_coordSamplingMech_le_loss {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    (g : X → Fin d → ℝ) {D D' : Finset X} (hD : IsAdjacentDataset D D') :
    ∃ x : X, ((x ∈ D ∧ x ∉ D') ∨ (x ∈ D' ∧ x ∉ D)) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (coordSamplingMech g q v D) (coordSamplingMech g q v D') ≤
        ENNReal.ofReal (coordSamplingLoss α q σ (g x)) := by
  classical
  have hα_ne : ENNReal.ofReal (α : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by exact_mod_cast (by omega : 0 < α))).ne'
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun y ↦ g y l) hq0 hq1 v D
  let _ (l : Fin d) := isProbabilityMeasure_coordMarginalMech (fun y ↦ g y l) hq0 hq1 v D'
  rcases isAdjacentDataset_iff.mp hD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    [refine ⟨x, Or.inl ⟨Finset.mem_insert_self x D', hx⟩, ?_⟩;
     refine ⟨x, Or.inr ⟨Finset.mem_insert_self x D, hx⟩, ?_⟩] <;>
    · rw [coordSamplingMech_def, coordSamplingMech_def, InformationTheory.renyiDiv_pi _ _ hα_ne,
        coordSamplingLoss_def, ENNReal.ofReal_sum_of_nonneg fun l _ ↦
          subsampledGaussianRDP_nonneg hα hq0 hq1 σ (g x l)]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      first
      | exact (renyiDiv_coordMarginalMech_le (fun y ↦ g y l) hα hq0 hq1 hv hσ hx).1
      | exact (renyiDiv_coordMarginalMech_le (fun y ↦ g y l) hα hq0 hq1 hv hσ hx).2

private theorem isRenyiDP_coordSamplingMech_of_loss_le {X : Type*} {d α : ℕ} (hα : 2 ≤ α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    (g : X → Fin d → ℝ) {ε : ℝ} (hε : ∀ x, coordSamplingLoss α q σ (g x) ≤ ε) :
    IsRenyiDP (coordSamplingMech g q v) (α : ℝ) ε := by
  rw [isRenyiDP_iff]; refine ⟨by exact_mod_cast (by omega : 1 < α), fun D D' hD ↦ ?_⟩
  obtain ⟨x, _, hdiv⟩ := renyiDiv_coordSamplingMech_le_loss hα hq0 hq1 hv hσ g hD
  exact hdiv.trans (ENNReal.ofReal_le_ofReal (hε x))

/-- General privacy amplification bound (without integrality constraint on `(c_p / c_∞)^p`)
for `coordSamplingMech g q v` over `lpLinfSensitivitySet p c_p c_inf` (`0 < p ≤ 2`). -/
theorem isRenyiDP_coordSamplingMech_general {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 ≤ c_p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (coordSamplingMech g q v) (α : ℝ)
      (coordSamplingBound α ((c_p / c_inf) ^ p) q σ c_inf) :=
  isRenyiDP_coordSamplingMech_of_loss_le hα hq0 hq1 hv hσ g fun x ↦
    coordSamplingLoss_le_coordSamplingBound_general hα hq0 hq1 σ hp0 hp2 hc_inf hc_p (hg x)

private theorem convexOn_subsampledGaussianRDP_rpow {α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Set.Ici (0 : ℝ))
      (fun y : ℝ ↦ subsampledGaussianRDP α q σ (y ^ (1 / p))) := by
  classical
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  let c : ℕ → ℝ := fun v ↦ (Nat.choose α v : ℝ) * (1 - q) ^ (α - v) * q ^ v
  let g : ℕ → ℝ → ℝ := fun v y ↦
    Real.exp (((v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2)) * y ^ (2 / p))
  let s' := (Finset.range (α + 1)).filter (fun v ↦ 0 < c v)
  have hs'_ne : s'.Nonempty := by
    rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [c]⟩⟩
    · exact ⟨α, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simp [c, hq_pos]⟩⟩
  have heq : ∀ y ∈ Set.Ici (0 : ℝ),
      subsampledGaussianMoment α q σ (y ^ (1 / p)) = ∑ v ∈ s', c v * g v y := fun y hy ↦ by
    rw [subsampledGaussianMoment_eq_sum_range, ← Finset.sum_subset
      (Finset.filter_subset _ (Finset.range (α + 1))) fun v hv hvs ↦ by
        have h0 : c v = 0 := le_antisymm (not_lt.mp fun hlt ↦
          hvs (Finset.mem_filter.mpr ⟨hv, hlt⟩)) (by dsimp [c]; positivity)
        simp only [c] at h0; simp [h0]]
    exact Finset.sum_congr rfl fun v _ ↦ by
      dsimp [c, g]; rw [show (y ^ (1 / p)) ^ 2 = y ^ (2 / p) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Set.mem_Ici.mp hy)]; congr 1; ring,
        mul_div_right_comm]
  have hconv_log : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun y ↦ Real.log (∑ v ∈ s', c v * g v y)) :=
    convexOn_log_sum hs'_ne (fun v hv _ _ ↦ mul_pos (Finset.mem_filter.mp hv).2 (Real.exp_pos _))
      fun v hv ↦ by
        have hlog_eq : (fun y : ℝ ↦ Real.log (c v * g v y)) = fun y : ℝ ↦ Real.log (c v) +
            (((v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2)) • y ^ (2 / p)) := by
          ext y; dsimp [g]
          rw [Real.log_mul (Finset.mem_filter.mp hv).2.ne' (Real.exp_pos _).ne', Real.log_exp]
        have h_coeff : 0 ≤ (v : ℝ) * ((v : ℝ) - 1) / (2 * σ ^ 2) := by
          rcases Nat.eq_zero_or_pos v with rfl | hv_pos; · simp
          · have : 0 ≤ (v : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hv_pos); positivity
        exact hlog_eq ▸ (convexOn_const (Real.log (c v)) (convex_Ici 0)).add
          ((convexOn_rpow ((one_le_div hp0).mpr hp2)).smul h_coeff)
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only; simp only [subsampledGaussianRDP_def, smul_eq_mul]
  rw [heq (a * x + b * y) ((convex_Ici 0) hx hy ha hb hab), heq x hx, heq y hy]
  simpa only [smul_eq_mul] using (hconv_log.smul (inv_nonneg.mpr
    (sub_pos.mpr (by exact_mod_cast (by omega : 1 < α) : (1 : ℝ) < α)).le)).2 hx hy ha hb hab

/-- Convexity of `coordSamplingLoss α q σ` on `Fin d → ℝ`. -/
theorem convexOn_coordSamplingLoss {d α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : ℝ) : ConvexOn ℝ (Set.univ : Set (Fin d → ℝ)) (coordSamplingLoss α q σ) := by
  have h1d : ConvexOn ℝ (Set.univ : Set ℝ) (fun s : ℝ ↦ subsampledGaussianRDP α q σ s) := by
    have hconv1 := convexOn_subsampledGaussianRDP_rpow hα hq0 hq1 σ zero_lt_one one_le_two
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hmono := subsampledGaussianRDP_mono_nonneg hα hq0 hq1 σ (abs_nonneg _) (by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y))
    have hc := hconv1.2 (abs_nonneg x) (abs_nonneg y) ha hb hab
    simp only [div_one, Real.rpow_one, smul_eq_mul, subsampledGaussianRDP_abs] at hc
    simpa only [subsampledGaussianRDP_abs, smul_eq_mul] using hmono.trans hc
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [coordSamplingLoss_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ ↦ h1d.2 (Set.mem_univ (x l)) (Set.mem_univ (y l)) ha hb hab

/-- Polytope / convex-hull vertex principle for `coordSamplingLoss α q σ`. -/
theorem coordSamplingLoss_le_of_mem_convexHull {d α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (σ : ℝ) (V : Set (Fin d → ℝ)) {ε : ℝ}
    (hV : ∀ u ∈ V, coordSamplingLoss α q σ u ≤ ε) {s : Fin d → ℝ}
    (hs : s ∈ convexHull ℝ V) : coordSamplingLoss α q σ s ≤ ε :=
  (convexHull_min (s := V) (t := {x ∈ Set.univ | coordSamplingLoss α q σ x ≤ ε})
    (fun _ hu ↦ ⟨Set.mem_univ _, hV _ hu⟩)
    ((convexOn_coordSamplingLoss hα hq0 hq1 σ).convex_le ε) hs).2

/-- Convex-hull RDP guarantee: if every `g x ∈ convexHull ℝ V` and
`coordSamplingLoss α q σ u ≤ ε` on `V`, then `coordSamplingMech g q v` is `(α, ε)`-RDP. -/
theorem isRenyiDP_coordSamplingMech_convexHull {X : Type*} {d α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    (V : Set (Fin d → ℝ)) {ε : ℝ} (hV : ∀ u ∈ V, coordSamplingLoss α q σ u ≤ ε)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ convexHull ℝ V) :
    IsRenyiDP (coordSamplingMech g q v) (α : ℝ) ε :=
  isRenyiDP_coordSamplingMech_of_loss_le hα hq0 hq1 hv hσ g fun x ↦
    coordSamplingLoss_le_of_mem_convexHull hα hq0 hq1 σ V hV (hg x)

private theorem convexOn_two_sum_le_endpoints {φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) φ)
    {a b u v : ℝ} (ha0 : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hav : a ≤ v) (hvb : v ≤ b)
    (hsum : u + v = a + b) : φ u + φ v ≤ φ a + φ b := by
  rcases eq_or_lt_of_le (hau.trans hub) with hab | hab
  · rw [le_antisymm (hub.trans_eq hab.symm) hau, le_antisymm (hvb.trans_eq hab.symm) hav, hab]
  · set t := (b - u) / (b - a); have hba : 0 < b - a := sub_pos.mpr hab
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hub) hba.le
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hba).mpr (sub_le_sub_left hau b))
    have ht_u : t * a + (1 - t) * b = u := by dsimp [t]; field_simp [hba.ne']; ring
    have h1 := hconv.2 ha0 (ha0.trans hab.le) ht0 h1t0 (add_sub_cancel t 1)
    have h2 := hconv.2 ha0 (ha0.trans hab.le) h1t0 ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ht_u, show (1 - t) * a + t * b = v by linarith] at h1 h2; linarith

private theorem convex_sum_le_vertex_of_box {d : ℕ} {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) φ) (hmono : MonotoneOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0)
    {Y y' : ℝ} (hY : 0 < Y) (hy'0 : 0 ≤ y') (hy'Y : y' < Y) {d₀ : ℕ} :
    ∀ k : ℕ, ∀ y : Fin d → ℝ,
      (Finset.univ.filter fun l : Fin d ↦ 0 < y l ∧ y l < Y).card ≤ k →
      (∀ l, 0 ≤ y l ∧ y l ≤ Y) → ∑ l : Fin d, y l ≤ (d₀ : ℝ) * Y + y' →
      ∑ l : Fin d, φ (y l) ≤ (d₀ : ℝ) * φ Y + φ y' := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hk hy_box hy_sum
    set S_int := Finset.univ.filter fun l : Fin d ↦ 0 < y l ∧ y l < Y
    rcases le_or_gt S_int.card 1 with hc1 | hc2
    · set S_Y := Finset.univ.filter fun l : Fin d ↦ y l = Y
      have hdisj : Disjoint S_Y S_int := Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ h2.2.ne h1
      have hzero : ∀ l ∉ S_Y ∪ S_int, y l = 0 := fun l hl ↦ by
        simp only [S_Y, S_int, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_and, not_lt] at hl
        exact (hy_box l).1.eq_or_lt.elim Eq.symm
          fun hp ↦ absurd (le_antisymm (hy_box l).2 (hl.2 hp)) hl.1
      have hsplit_sum (f : ℝ → ℝ) (hf0 : f 0 = 0) :
          ∑ l : Fin d, f (y l) = (S_Y.card : ℝ) * f Y + ∑ l ∈ S_int, f (y l) := by
        rw [← Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by rw [hzero l hl, hf0],
          Finset.sum_union hdisj, Finset.sum_congr rfl fun l hl ↦ by
            rw [(Finset.mem_filter.mp hl).2], Finset.sum_const, nsmul_eq_mul]
      have hsum_y : ∑ l : Fin d, y l = (S_Y.card : ℝ) * Y + ∑ l ∈ S_int, y l :=
        hsplit_sum id rfl
      set r : ℝ := ∑ l ∈ S_int, y l
      have hr : 0 ≤ r ∧ r < Y ∧ ∑ l ∈ S_int, φ (y l) = φ r := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with hc0 | hc1'
        · simp [r, Finset.card_eq_zero.mp hc0, hY, hφ0]
        · obtain ⟨l₀, hl₀⟩ := Finset.card_eq_one.mp hc1'
          have h0 := (Finset.mem_filter.mp (hl₀ ▸ Finset.mem_singleton_self l₀)).2
          simp [r, hl₀, h0.1.le, h0.2]
      have hm_le : S_Y.card ≤ d₀ := by_contra fun hm_gt ↦ by
        have : (d₀ : ℝ) + 1 ≤ (S_Y.card : ℝ) := by exact_mod_cast (by omega : d₀ + 1 ≤ S_Y.card)
        nlinarith
      rw [hsplit_sum φ hφ0, hr.2.2]
      rcases eq_or_lt_of_le hm_le with rfl | hmlt
      · exact add_le_add le_rfl (hmono hr.1 hy'0 (by linarith))
      · have : (S_Y.card : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (by omega : S_Y.card + 1 ≤ d₀)
        nlinarith [hφ0 ▸ hmono le_rfl hY.le hY.le, hφ0 ▸ hmono le_rfl hy'0 hy'0,
          hmono hr.1 hY.le hr.2.1.le]
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc2
      have hi_b := (Finset.mem_filter.mp hi).2; have hj_b := (Finset.mem_filter.mp hj).2
      let a' : ℝ := if y i + y j ≤ Y then 0 else y i + y j - Y
      let b' : ℝ := if y i + y j ≤ Y then y i + y j else Y
      let y'vec : Fin d → ℝ := fun l ↦ if l = j then b' else if l = i then a' else y l
      have hbox' : ∀ l, 0 ≤ y'vec l ∧ y'vec l ≤ Y := fun l ↦ by
        dsimp [y'vec, a', b']; split_ifs <;> first | exact hy_box l | constructor <;> linarith
      have hsum_diff (f : ℝ → ℝ) :
          ∑ l : Fin d, (f (y'vec l) - f (y l)) = (f a' - f (y i)) + (f b' - f (y j)) := by
        rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun l _ hl ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [y'vec, hl.1, hl.2], Finset.sum_pair hij]; simp [y'vec, hij]
      have hsum_vec : ∑ l : Fin d, y'vec l = ∑ l : Fin d, y l := by
        have h := hsum_diff id; simp only [id_eq, Finset.sum_sub_distrib] at h
        dsimp [a', b'] at h; split_ifs at h <;> linarith
      have hφ_pair : φ (y i) + φ (y j) ≤ φ a' + φ b' := by
        dsimp [a', b']; split_ifs with hsY
        · exact convexOn_two_sum_le_endpoints hconv le_rfl hi_b.1.le
            (le_add_of_nonneg_right hj_b.1.le) hj_b.1.le (le_add_of_nonneg_left hi_b.1.le)
            (zero_add _).symm
        · exact convexOn_two_sum_le_endpoints hconv (sub_nonneg.mpr (not_le.mp hsY).le)
            (by linarith [hj_b.2]) hi_b.2.le (by linarith [hi_b.2]) hj_b.2.le (by ring)
      let S_int' := Finset.univ.filter fun l : Fin d ↦ 0 < y'vec l ∧ y'vec l < Y
      have hsub : S_int' ⊆ S_int := fun l hl ↦ by
        by_cases hlj : l = j; · exact hlj ▸ hj
        by_cases hli : l = i; · exact hli ▸ hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ l, by
          simpa [S_int', y'vec, hli, hlj] using (Finset.mem_filter.mp hl).2⟩
      have hlt (k : Fin d) (hkS : k ∈ S_int) (hk' : k ∉ S_int') : S_int'.card < S_int.card :=
        (Finset.card_le_card fun l hl ↦ Finset.mem_erase.mpr
          ⟨by rintro rfl; exact hk' hl, hsub hl⟩).trans_lt (Finset.card_erase_lt_of_mem hkS)
      have hcard' : S_int'.card < S_int.card := by
        by_cases hsY : y i + y j ≤ Y
        · exact hlt i hi (by simp [S_int', y'vec, hij, a', hsY])
        · exact hlt j hj (by simp [S_int', y'vec, b', hsY])
      have hφ_sub := hsum_diff φ; rw [Finset.sum_sub_distrib] at hφ_sub
      exact (by linarith : ∑ l : Fin d, φ (y l) ≤ ∑ l : Fin d, φ (y'vec l)).trans
        (ih S_int'.card (hcard'.trans_le hk) y'vec le_rfl hbox' (hsum_vec ▸ hy_sum))

/-- Fractional coordinate-wise RDP loss bound (Remark 5.1) for `d₀ · c_∞^p + (c')^p = c_p^p`. -/
theorem coordSamplingLoss_le_frac {d α : ℕ} (hα : 2 ≤ α) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σ : ℝ) {p c_p c_inf c' : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf)
    (hc'_nn : 0 ≤ c') (hc'_le : c' ≤ c_inf)
    {d₀ : ℕ} (hrel : (d₀ : ℝ) * c_inf ^ p + c' ^ p = c_p ^ p)
    {s : Fin d → ℝ} (hs : s ∈ lpLinfSensitivitySet p c_p c_inf) :
    coordSamplingLoss α q σ s ≤
      (d₀ : ℝ) * subsampledGaussianRDP α q σ c_inf + subsampledGaussianRDP α q σ c' := by
  rw [mem_lpLinfSensitivitySet_iff] at hs
  let φ : ℝ → ℝ := fun y ↦ subsampledGaussianRDP α q σ (y ^ (1 / p))
  have hconv := convexOn_subsampledGaussianRDP_rpow hα hq0 hq1 σ hp0 hp2
  have hmono : MonotoneOn φ (Set.Ici 0) := fun y₁ hy₁ _ _ hy ↦
    subsampledGaussianRDP_mono_nonneg hα hq0 hq1 σ (Real.rpow_nonneg hy₁ _)
      (Real.rpow_le_rpow hy₁ hy (one_div_nonneg.mpr hp0.le))
  have hφ0 : φ 0 = 0 := by simp [φ, inv_ne_zero hp0.ne']
  have hφ_eval : ∀ t : ℝ, 0 ≤ t → φ (t ^ p) = subsampledGaussianRDP α q σ t := fun t ht ↦ by
    dsimp [φ]; rw [← Real.rpow_mul ht, mul_one_div_cancel hp0.ne', Real.rpow_one]
  let y : Fin d → ℝ := fun l ↦ |s l| ^ p
  have hy_box : ∀ l : Fin d, 0 ≤ y l ∧ y l ≤ c_inf ^ p := fun l ↦
    ⟨Real.rpow_nonneg (abs_nonneg _) p, Real.rpow_le_rpow (abs_nonneg _) (hs.1 l) hp0.le⟩
  rw [coordSamplingLoss_def, Finset.sum_congr rfl fun l _ ↦ by
      rw [← subsampledGaussianRDP_abs α q σ (s l), ← hφ_eval _ (abs_nonneg _)],
    ← hφ_eval c_inf hc_inf.le, ← hφ_eval c' hc'_nn]
  rcases eq_or_lt_of_le hc'_le with rfl | hc'_lt
  · have hstep := convex_sum_le_vertex_of_box hconv hmono hφ0 (Real.rpow_pos_of_pos hc_inf p)
      le_rfl (Real.rpow_pos_of_pos hc_inf p) (d₀ := d₀ + 1) _ y le_rfl hy_box
      (by push_cast; linarith [hs.2])
    change ∑ l : Fin d, φ (y l) ≤ ((d₀ + 1 : ℕ) : ℝ) * φ (c' ^ p) + φ 0 at hstep
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hφ0, add_zero] at hstep; exact hstep
  · exact convex_sum_le_vertex_of_box hconv hmono hφ0 (Real.rpow_pos_of_pos hc_inf p)
      (Real.rpow_nonneg hc'_nn p) (Real.rpow_lt_rpow hc'_nn hc'_lt hp0) _ y le_rfl hy_box
      (hrel ▸ hs.2)

/-- Measure-level fractional RDP guarantee under `d₀ · c_∞^p + (c')^p = c_p^p` (`0 ≤ c' ≤ c_∞`,
`0 < p ≤ 2`). -/
theorem isRenyiDP_coordSamplingMech_frac {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    {p c_p c_inf c' : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf)
    (hc'_nn : 0 ≤ c') (hc'_le : c' ≤ c_inf) (hrel : (d₀ : ℝ) * c_inf ^ p + c' ^ p = c_p ^ p)
    (g : X → Fin d → ℝ) (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (coordSamplingMech g q v) (α : ℝ)
      ((d₀ : ℝ) * subsampledGaussianRDP α q σ c_inf + subsampledGaussianRDP α q σ c') :=
  isRenyiDP_coordSamplingMech_of_loss_le hα hq0 hq1 hv hσ g fun x ↦
    coordSamplingLoss_le_frac hα hq0 hq1 σ hp0 hp2 hc_inf hc'_nn hc'_le hrel (hg x)

/-- Privacy amplification of coordinate-wise Poisson sampling (Theorem 5.2) under mixed
$\ell_\infty \cap \ell_p$ sensitivity (`p ∈ (0, 2]`, `d₀ · c_∞^p = c_p^p`). -/
theorem isRenyiDP_coordSamplingMech {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 < c_p)
    (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p) (g : X → Fin d → ℝ)
    (hg : ∀ x, g x ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (coordSamplingMech g q v) (α : ℝ) (coordSamplingBound α (d₀ : ℝ) q σ c_inf) := by
  have hd₀_eq : (c_p / c_inf) ^ p = (d₀ : ℝ) := by
    rw [Real.div_rpow hc_p.le hc_inf.le, ← hrel,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_inf p).ne']
  simpa [hd₀_eq] using
    isRenyiDP_coordSamplingMech_general hα hq0 hq1 hv hσ hp0 hp2 hc_inf hc_p.le g hg

/-- General coordinate-wise sampling marginal for a subset-dependent query `F₁ : Finset X → ℝ`. -/
def generalCoordMarginalMech {X : Type*} (F₁ : Finset X → ℝ) (q : ℝ) (v : ℝ≥0)
    (D : Finset X) : Measure ℝ :=
  ∑ I ∈ D.powerset, ENNReal.ofReal (poissonSubsetWeight q D I) • gaussianReal (F₁ I) v

/-- Definitional unfolding of `generalCoordMarginalMech`. -/
theorem generalCoordMarginalMech_def {X : Type*} (F₁ : Finset X → ℝ) (q : ℝ) (v : ℝ≥0)
    (D : Finset X) : generalCoordMarginalMech F₁ q v D = ∑ I ∈ D.powerset,
      ENNReal.ofReal (poissonSubsetWeight q D I) • gaussianReal (F₁ I) v := by rfl

/-- For `q ∈ [0, 1]`, `generalCoordMarginalMech F₁ q v D` is a probability measure. -/
theorem isProbabilityMeasure_generalCoordMarginalMech {X : Type*} (F₁ : Finset X → ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (generalCoordMarginalMech F₁ q v D) :=
  isProbabilityMeasure_finset_sum D.powerset (poissonSubsetWeight q D)
    (fun I _ ↦ poissonSubsetWeight_nonneg hq0 hq1 D I)
    (sum_poissonSubsetWeight_powerset q D) (fun I ↦ gaussianReal (F₁ I) v)

/-- General coordinate-wise sampling mechanism for `F : Finset X → Fin d → ℝ`. -/
def generalCoordSamplingMech {X : Type*} {d : ℕ} (F : Finset X → Fin d → ℝ) (q : ℝ) (v : ℝ≥0)
    (D : Finset X) : Measure (Fin d → ℝ) :=
  Measure.pi (fun l ↦ generalCoordMarginalMech (fun I ↦ F I l) q v D)

/-- Definitional unfolding of `generalCoordSamplingMech`. -/
theorem generalCoordSamplingMech_def {X : Type*} {d : ℕ} (F : Finset X → Fin d → ℝ) (q : ℝ)
    (v : ℝ≥0) (D : Finset X) : generalCoordSamplingMech F q v D =
      Measure.pi (fun l ↦ generalCoordMarginalMech (fun I ↦ F I l) q v D) := by rfl

/-- For `q ∈ [0, 1]`, `generalCoordSamplingMech F q v D` is a probability measure. -/
theorem isProbabilityMeasure_generalCoordSamplingMech {X : Type*} {d : ℕ}
    (F : Finset X → Fin d → ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (v : ℝ≥0) (D : Finset X) :
    IsProbabilityMeasure (generalCoordSamplingMech F q v D) := by
  let _ (l : Fin d) := isProbabilityMeasure_generalCoordMarginalMech (fun I ↦ F I l) hq0 hq1 v D
  rw [generalCoordSamplingMech_def]; infer_instance

/-- General privacy amplification beyond aggregation for `generalCoordSamplingMech F q v`. -/
theorem isRenyiDP_generalCoordSamplingMech {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    {p c_p c_inf : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (hc_inf : 0 < c_inf) (hc_p : 0 < c_p)
    (hrel : (d₀ : ℝ) * c_inf ^ p = c_p ^ p) (F : Finset X → Fin d → ℝ)
    (hF : ∀ [DecidableEq X] (D : Finset X) (x : X), x ∉ D →
      ∀ J : Fin d → Finset X, (∀ l, J l ⊆ D) →
        (fun l ↦ F (insert x (J l)) l - F (J l) l) ∈ lpLinfSensitivitySet p c_p c_inf) :
    IsRenyiDP (generalCoordSamplingMech F q v) (α : ℝ)
      (coordSamplingBound α (d₀ : ℝ) q σ c_inf) := by
  classical
  have hα_gt1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hα_ne : ENNReal.ofReal (α : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hα_gt1)).ne'
  have hd₀_eq : (c_p / c_inf) ^ p = (d₀ : ℝ) := by
    rw [Real.div_rpow hc_p.le hc_inf.le, ← hrel,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hc_inf p).ne']
  have haux (D₀ : Finset X) (x : X) (hx : x ∉ D₀) :
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (generalCoordSamplingMech F q v (insert x D₀)) (generalCoordSamplingMech F q v D₀) ≤
        ENNReal.ofReal (coordSamplingBound α (d₀ : ℝ) q σ c_inf) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal (α : ℝ))
          (generalCoordSamplingMech F q v D₀) (generalCoordSamplingMech F q v (insert x D₀)) ≤
        ENNReal.ofReal (coordSamplingBound α (d₀ : ℝ) q σ c_inf) := by
    choose J hJ_mem hJ_max using fun l : Fin d ↦ Finset.exists_max_image D₀.powerset
      (fun Y ↦ |F (insert x Y) l - F Y l|) ⟨∅, Finset.empty_mem_powerset D₀⟩
    have hloss := hd₀_eq ▸ coordSamplingLoss_le_coordSamplingBound_general hα hq0 hq1 σ hp0 hp2
      hc_inf hc_p.le (hF D₀ x hx J fun l ↦ Finset.mem_powerset.mp (hJ_mem l))
    let _ (l : Fin d) :=
      isProbabilityMeasure_generalCoordMarginalMech (fun I ↦ F I l) hq0 hq1 v (insert x D₀)
    let _ (l : Fin d) :=
      isProbabilityMeasure_generalCoordMarginalMech (fun I ↦ F I l) hq0 hq1 v D₀
    refine ⟨?_, ?_⟩ <;>
      · rw [generalCoordSamplingMech_def, generalCoordSamplingMech_def,
          InformationTheory.renyiDiv_pi _ _ hα_ne]
        refine (Finset.sum_le_sum fun l _ ↦ ?_).trans
          ((ENNReal.ofReal_sum_of_nonneg fun l _ ↦ subsampledGaussianRDP_nonneg hα hq0 hq1 σ
            (F (insert x (J l)) l - F (J l) l)).symm.le.trans (ENNReal.ofReal_le_ofReal ?_))
        · have hm := renyiDiv_powerset_subsampledGaussian1D_le (fun Y ↦ F Y l)
            (fun Y ↦ F (insert x Y) l - F Y l) hα hq0 hq1 hv hσ D₀ (hJ_max l)
          dsimp only at hm
          rw [← powerset_gaussian_insert_eq (fun I ↦ F I l) hq0 hq1 v hx,
            ← generalCoordMarginalMech_def, ← generalCoordMarginalMech_def,
            subsampledGaussianRDP_abs] at hm
          first | exact hm.1 | exact hm.2
        · simpa only [coordSamplingLoss_def] using hloss
  rw [isRenyiDP_iff]; refine ⟨hα_gt1, fun D D' hD ↦ ?_⟩
  rcases isAdjacentDataset_iff.mp hD with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [(haux D' x hx).1, (haux D x hx).2]

/-- Clipping sensitivity bridge: $\ell_\infty \circ \ell_2$ clipping places every `w : Fin d → ℝ`
into `lpLinfSensitivitySet 2 c₂ c_inf`. -/
theorem linfClip_l2Clip_mem_lpLinfSensitivitySet {d : ℕ} {c₂ c_inf : ℝ} (hc₂ : 0 ≤ c₂)
    (hc_inf : 0 ≤ c_inf) (w : Fin d → ℝ) :
    linfClip c_inf (WithLp.ofLp (l2Clip c₂ (WithLp.toLp 2 w))) ∈
      lpLinfSensitivitySet 2 c₂ c_inf := by
  rw [mem_lpLinfSensitivitySet_iff]
  refine ⟨fun l ↦ abs_linfClip_apply_le hc_inf _ l, ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := l2Clip c₂ (WithLp.toLp 2 w)
  calc ∑ l : Fin d, |linfClip c_inf (WithLp.ofLp u) l| ^ (2 : ℝ)
      ≤ ∑ l : Fin d, (u l) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [Real.rpow_two]; exact sq_le_sq.mpr (by
          rw [abs_abs]; exact abs_linfClip_apply_le_abs hc_inf (WithLp.ofLp u) l)
    _ = ‖u‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq u).symm
    _ ≤ c₂ ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg u) (norm_l2Clip_le hc₂ _) 2

/-- Privacy amplification for $\ell_\infty \circ \ell_2$-clipped coordinate-wise sampling when
`d₀ · c_∞² = c₂²`. -/
theorem isRenyiDP_coordSamplingMech_linfClip_l2Clip {X : Type*} {d d₀ α : ℕ} (hα : 2 ≤ α)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : (v : ℝ) = σ ^ 2)
    {c₂ c_inf : ℝ} (hc_inf : 0 < c_inf) (hc₂ : 0 < c₂) (hrel : (d₀ : ℝ) * c_inf ^ 2 = c₂ ^ 2)
    (f : X → Fin d → ℝ) :
    IsRenyiDP (coordSamplingMech
        (fun x ↦ linfClip c_inf (WithLp.ofLp (l2Clip c₂ (WithLp.toLp 2 (f x))))) q v)
      (α : ℝ) (coordSamplingBound α (d₀ : ℝ) q σ c_inf) :=
  isRenyiDP_coordSamplingMech hα hq0 hq1 hv hσ zero_lt_two le_rfl hc_inf hc₂
    (by simpa [Real.rpow_two] using hrel)
    (fun x ↦ linfClip c_inf (WithLp.ofLp (l2Clip c₂ (WithLp.toLp 2 (f x)))))
    (fun x ↦ linfClip_l2Clip_mem_lpLinfSensitivitySet hc₂.le hc_inf.le (f x))

end Papers.arxiv_2309_02672
