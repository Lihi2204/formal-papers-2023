module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v1), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_04283.Setup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Power Iteration Dynamics, Spherical Initialization, and Perturbation Alignment

This module formalizes the power iteration dynamics, unperturbed and perturbed power iteration
eigenvector alignment bounds, weighted geometric-power summation bounds, and uniform unit-sphere
initialization probability bounds for `arXiv:2310.04283v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04283.powerIterUnnorm`, `Papers.arxiv_2310_04283.powerIterStep`, and
  `Papers.arxiv_2310_04283.powerIter`: unnormalized and normalized power iteration sequences and
  their spectral expansion identities.
* `Papers.arxiv_2310_04283.abs_inner_powerIter_eigenvector_le`,
  `Papers.arxiv_2310_04283.powerIter_convergence_sq_le`,
  `Papers.arxiv_2310_04283.norm_powerIter_sub_alignedUnitVec_le`, and
  `Papers.arxiv_2310_04283.counterexample_pw_convergence_without_init_alignment`: componentwise
  and total `ℓ²` convergence bounds for power iteration with initial alignment `|x₀ᵀ a₁| ≥ c₀⁻¹`,
  together with a positive-alignment counterexample when the `c₀` factor is omitted.
* `Papers.arxiv_2310_04283.sum_geo_pow_le_of_ratio_le`,
  `Papers.arxiv_2310_04283.sum_geo_pow_le_two_mul_of_log_le`,
  `Papers.arxiv_2310_04283.sum_geo_pow_le_of_log_lt`, and
  `Papers.arxiv_2310_04283.counterexample_sum_geo_pow_swapped_log`: weighted geometric-power
  series bounds and a counterexample when the logarithmic denominator order is reversed.
* `Papers.arxiv_2310_04283.powerLaw_growth_constant_le`,
  `Papers.arxiv_2310_04283.unitSphere_coord_ratio_sum_le_iff`,
  `Papers.arxiv_2310_04283.uniformSphereMeasure_abs_inner_lt_le`,
  `Papers.arxiv_2310_04283.init_property_uniformSphere`, and
  `Papers.arxiv_2310_04283.init_property_uniformSphere_adapted`: power-law spectrum bound on the
  growth factor `𝒢_k` and unconditional probability bounds for uniform unit-sphere initialization
  under `TauCeti.Probability.uniformSphereMeasure`.
* `Papers.arxiv_2310_04283.inner_powerIterUnnorm_perturbed_eigenvector`,
  `Papers.arxiv_2310_04283.abs_inner_powerIter_perturbed_eigenvector_le`,
  `Papers.arxiv_2310_04283.abs_inner_powerIter_perturbed_eigenvector_le_of_one_le`, and
  `Papers.arxiv_2310_04283.counterexample_pw_mat_perturb_extra_sigmaStar_factor`: perturbed
  power iteration expansion, sharp alignment bound along eigenvectors of `MStar`, and a 3×3
  rational counterexample when an extra factor of `σ_j*` is inserted in the numerator for
  `σ_j* < 1`.

## Source correspondence

* Power iteration definition: `powerIterUnnorm`,
  `toEuclideanLin_mul_apply`, `powerIterStep`, `powerIter`,
  `powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos`, `powerIter_eq_norm_inv_smul_powerIterUnnorm`.
* Power iteration convergence and eigenvector alignment: `inner_powerIter_sub_eigenvector_eq`,
  `abs_inner_powerIter_eigenvector_le`, `powerIter_convergence_sq_le`,
  `norm_powerIter_sub_alignedUnitVec_le`,
  `counterexample_pw_convergence_without_init_alignment`.
* Weighted geometric-power series bound:
  `sum_geo_pow_le_of_ratio_le`, `sum_geo_pow_le_two_mul_of_ratio_le`,
  `sum_geo_pow_le_two_mul_of_log_le`, `sum_geo_pow_le_of_log_lt`,
  `counterexample_sum_geo_pow_swapped_log`.
* Power-law growth constant and random initialization alignment:
  `powerLaw_growth_constant_le`, `unitSphere_coord_ratio_sum_le_iff`,
  `uniformSphereMeasure_abs_inner_lt_le`, `init_property_uniformSphere`,
  `init_property_uniformSphere_adapted` (on `TauCeti.Probability.uniformSphereMeasure`).
* Perturbed power iteration alignment:
  `inner_powerIterUnnorm_perturbed_eigenvector`, `abs_inner_powerIter_perturbed_eigenvector_le`,
  `abs_inner_powerIter_perturbed_eigenvector_le_of_one_le`,
  `counterexample_pw_mat_perturb_extra_sigmaStar_factor`.

## Formalization Notes

* In Lemma C.2 (`arXiv:2310.04283v1`), bounding
  `min_{s ∈ {±1}} ‖s x_t - a_1‖_2^2` requires an initial alignment bound `|⟪x₀, a₁⟫| ≥ c₀⁻¹ > 0`
  (`norm_powerIter_sub_alignedUnitVec_le`); without the `c₀²` factor,
  `counterexample_pw_convergence_without_init_alignment` exhibits a unit vector with strictly
  positive top-eigenvector inner product violating both `2 (σ₂ / σ₁)^t` and `2 (σ₂ / σ₁)^{2 t}`.
* In Lemma C.5 (`arXiv:2310.04283v1`), the display condition writes the denominator
  as `log p_{k'} - log p_{k'+1}` whereas the proof uses `log p_{k'+1} - log p_{k'} > 0`
  (`sum_geo_pow_le_of_log_lt` vs. `counterexample_sum_geo_pow_swapped_log`).
* In Lemma 4.4 (`arXiv:2310.04283v1`), unrolling the recurrence shifts the
  exponent from `t - 1 - t'` to `t - t'`, introducing a factor `σ_j*` in the numerator of the
  perturbation term (`abs_inner_powerIter_perturbed_eigenvector_le` vs.
  `counterexample_pw_mat_perturb_extra_sigmaStar_factor`).
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators Pointwise

/-! ### Power Iteration Dynamics and Spectral Identities -/

/-- The unnormalized power iteration sequence `x̂_t = M^t x₀` defined recursively by `x̂₀ = x₀` and
`x̂_{t+1} = M x̂_t`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerIterUnnorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => M.toEuclideanLin (powerIterUnnorm M x₀ t)

@[simp]
theorem powerIterUnnorm_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : powerIterUnnorm M x₀ 0 = x₀ := by rfl

@[simp]
theorem powerIterUnnorm_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIterUnnorm M x₀ (t + 1) = M.toEuclideanLin (powerIterUnnorm M x₀ t) := by rfl

/-- Composition of `toEuclideanLin` corresponds to matrix multiplication. -/
theorem toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  PiLp.ext fun _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Unnormalized power iteration at step `t` equals `(M ^ t).toEuclideanLin x₀`. -/
theorem powerIterUnnorm_eq_pow_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIterUnnorm M x₀ t = (M ^ t).toEuclideanLin x₀ := by
  induction t with
  | zero => exact PiLp.ext fun _ ↦ by simp
  | succ t ih => rw [powerIterUnnorm_succ, ih, pow_succ', toEuclideanLin_mul_apply]

/-- A single normalized power iteration step `x ↦ ‖M x‖₂⁻¹ • (M x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerIterStep {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖M.toEuclideanLin x‖⁻¹ • M.toEuclideanLin x

theorem powerIterStep_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerIterStep M x = ‖M.toEuclideanLin x‖⁻¹ • M.toEuclideanLin x := by rfl

/-- Scaling the input of `powerIterStep` by `‖x‖⁻¹` leaves the output unchanged for every `x`. -/
theorem powerIterStep_norm_inv_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    powerIterStep M (‖x‖⁻¹ • x) = powerIterStep M x := by
  by_cases hx : x = 0
  · simp [hx, powerIterStep]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [powerIterStep, powerIterStep, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), mul_inv, inv_inv, smul_smul]
    congr 1; field_simp [hpos.ne']

/-- The normalized power iteration sequence `x_t` starting from `x₀`, defined by `x₀` at `t = 0`
and `x_{t+1} = ‖M x_t‖₂⁻¹ • (M x_t)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def powerIter {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => powerIterStep M (powerIter M x₀ t)

@[simp]
theorem powerIter_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : powerIter M x₀ 0 = x₀ := by rfl

@[simp]
theorem powerIter_succ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIter M x₀ (t + 1) = powerIterStep M (powerIter M x₀ t) := by rfl

/-- For every `t ≥ 1` and arbitrary initial vector `x₀`, the normalized power iterate `x_t` equals
`‖x̂_t‖₂⁻¹ • x̂_t` where `x̂_t = powerIterUnnorm M x₀ t`. -/
theorem powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    powerIter M x₀ t = ‖powerIterUnnorm M x₀ t‖⁻¹ • powerIterUnnorm M x₀ t := by
  rcases Nat.exists_eq_add_of_le' ht with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [powerIter_succ, ih (by omega), powerIterStep_norm_inv_smul]; rfl

/-- When `‖x₀‖ = 1`, the normalized power iterate `x_t` equals `‖x̂_t‖₂⁻¹ • x̂_t` for all `t`. -/
theorem powerIter_eq_norm_inv_smul_powerIterUnnorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1) (t : ℕ) :
    powerIter M x₀ t = ‖powerIterUnnorm M x₀ t‖⁻¹ • powerIterUnnorm M x₀ t := by
  rcases t with _ | t
  · simp [hx₀]
  · exact powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M x₀ (by omega)

/-- Whenever `powerIterUnnorm M x₀ t ≠ 0` and (`1 ≤ t` or `‖x₀‖ = 1`), the normalized power
iterate `powerIter M x₀ t` has unit Euclidean norm. -/
theorem norm_powerIter {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (h_ne : powerIterUnnorm M x₀ t ≠ 0) (ht : 1 ≤ t ∨ ‖x₀‖ = 1) :
    ‖powerIter M x₀ t‖ = 1 := by
  have heq : powerIter M x₀ t = ‖powerIterUnnorm M x₀ t‖⁻¹ • powerIterUnnorm M x₀ t :=
    ht.elim (powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M x₀)
      (fun h2 ↦ powerIter_eq_norm_inv_smul_powerIterUnnorm M h2 t)
  have hpos : 0 < ‖powerIterUnnorm M x₀ t‖ := norm_pos_iff.mpr h_ne
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- If `M` is symmetric (`IsHermitian`) and `a` is an eigenvector of `M` with eigenvalue `σ`, then
`⟪powerIterUnnorm M x₀ t, a⟫ = σ ^ t * ⟪x₀, a⟫` for all `t : ℕ`. -/
theorem inner_powerIterUnnorm_eigenvector {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (x₀ : EuclideanSpace ℝ (Fin d))
    {a : EuclideanSpace ℝ (Fin d)} {σ : ℝ} (ha : M.toEuclideanLin a = σ • a) (t : ℕ) :
    ⟪powerIterUnnorm M x₀ t, a⟫ = σ ^ t * ⟪x₀, a⟫ := by
  have hSymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  induction t with
  | zero => simp
  | succ t ih =>
    rw [powerIterUnnorm_succ, hSymm (powerIterUnnorm M x₀ t) a, ha, inner_smul_right, ih, pow_succ']
    ring

/-- Expansion of `powerIterUnnorm M x₀ t` in any orthonormal eigenbasis `a` with
eigenvalues `σ`: `powerIterUnnorm M x₀ t = ∑ j, (σ j ^ t * ⟪x₀, a j⟫) • a j`. -/
theorem powerIterUnnorm_eq_sum_of_eigenbasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    powerIterUnnorm M x₀ t = ∑ j : Fin d, (σ j ^ t * ⟪x₀, a j⟫) • a j := by
  induction t with
  | zero =>
    exact (a.sum_repr x₀).symm.trans (Finset.sum_congr rfl fun j _ ↦ by
      simp [a.repr_apply_apply, real_inner_comm])
  | succ t ih =>
    rw [powerIterUnnorm_succ, ih, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, heig j, smul_smul, pow_succ']; ring_nf

/-- Parseval identity for `powerIterUnnorm M x₀ t` in an orthonormal eigenbasis `a` with
eigenvalues `σ`: `‖powerIterUnnorm M x₀ t‖ ^ 2 = ∑ j, (σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2`. -/
theorem norm_sq_powerIterUnnorm_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖powerIterUnnorm M x₀ t‖ ^ 2 = ∑ j : Fin d, (σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2 := by
  have hinner : ∀ i : Fin d, ⟪a i, powerIterUnnorm M x₀ t⟫ = σ i ^ t * ⟪x₀, a i⟫ := fun i ↦ by
    rw [powerIterUnnorm_eq_sum_of_eigenbasis M a σ heig x₀ t, inner_sum, Finset.sum_eq_single i]
    · simp [inner_smul_right, a.orthonormal.1 i]
    · intro j _ hji; simp [inner_smul_right, a.orthonormal.2 hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [(a.sum_sq_norm_inner_right (powerIterUnnorm M x₀ t)).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, hinner i, mul_pow]

/-- Lower bound on `‖powerIterUnnorm M x₀ t‖` along any unit eigenvector `a₁` of symmetric `M` with
eigenvalue `σ₁ ≥ 0`: `σ₁ ^ t * |⟪x₀, a₁⟫| ≤ ‖powerIterUnnorm M x₀ t‖`. -/
theorem norm_powerIterUnnorm_ge_of_eigenvector {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (x₀ : EuclideanSpace ℝ (Fin d))
    {a₁ : EuclideanSpace ℝ (Fin d)} {σ₁ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (hnorm₁ : ‖a₁‖ = 1) (hσ₁ : 0 ≤ σ₁) (t : ℕ) :
    σ₁ ^ t * |⟪x₀, a₁⟫| ≤ ‖powerIterUnnorm M x₀ t‖ := by
  have hcs := abs_real_inner_le_norm (powerIterUnnorm M x₀ t) a₁
  rwa [hnorm₁, mul_one, inner_powerIterUnnorm_eigenvector hM x₀ ha₁ t, abs_mul,
    abs_of_nonneg (pow_nonneg hσ₁ t)] at hcs

/-- Upper bound on `‖powerIterUnnorm M x₀ t‖` via the spectral norm:
`‖powerIterUnnorm M x₀ t‖ ≤ spectralNorm M ^ t * ‖x₀‖`. -/
theorem norm_powerIterUnnorm_le_spectralNorm_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖powerIterUnnorm M x₀ t‖ ≤ spectralNorm M ^ t * ‖x₀‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [powerIterUnnorm_succ, pow_succ', mul_assoc]
    exact (norm_toEuclideanLin_le_spectralNorm M _).trans
      (mul_le_mul_of_nonneg_left ih (spectralNorm_nonneg M))

/-- If `a₁` is an eigenvector of `M` with eigenvalue `σ₁`, then
`powerIterUnnorm M a₁ t = σ₁ ^ t • a₁`. -/
theorem powerIterUnnorm_self_of_eigenvector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {a₁ : EuclideanSpace ℝ (Fin d)} {σ₁ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (t : ℕ) :
    powerIterUnnorm M a₁ t = σ₁ ^ t • a₁ := by
  induction t with
  | zero => simp
  | succ t ih => rw [powerIterUnnorm_succ, ih, map_smul, ha₁, smul_smul, pow_succ, mul_comm]

/-- If `a₁` is a unit eigenvector of `M` with strictly positive eigenvalue `σ₁ > 0`, then
`a₁` is a fixed point of normalized power iteration: `powerIter M a₁ t = a₁` for all `t : ℕ`. -/
theorem powerIter_self_of_eigenvector {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {a₁ : EuclideanSpace ℝ (Fin d)} {σ₁ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (hnorm₁ : ‖a₁‖ = 1) (hσ₁ : 0 < σ₁) (t : ℕ) :
    powerIter M a₁ t = a₁ := by
  rw [powerIter_eq_norm_inv_smul_powerIterUnnorm M hnorm₁ t,
    powerIterUnnorm_self_of_eigenvector M ha₁ t, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hσ₁ t), hnorm₁, mul_one, inv_smul_smul₀ (pow_ne_zero t hσ₁.ne')]

/-! ### Unperturbed Power Iteration Eigenvector Alignment and Convergence -/

/-- Orthogonal-component difference identity for power iteration: if `⟪a₁, a_j⟫ = 0`, then
`⟪powerIter M x₀ t - a₁, a_j⟫ = ⟪powerIter M x₀ t, a_j⟫`. -/
theorem inner_powerIter_sub_eigenvector_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {a₁ a_j : EuclideanSpace ℝ (Fin d)}
    (horth : ⟪a₁, a_j⟫ = 0) (t : ℕ) :
    ⟪powerIter M x₀ t - a₁, a_j⟫ = ⟪powerIter M x₀ t, a_j⟫ := by
  rw [inner_sub_left, horth, sub_zero]

/-- Componentwise alignment bound for power iteration along any non-leading eigenvector `a_j`
orthogonal to the leading unit eigenvector `a₁`: if `M` is symmetric (`IsHermitian`),
`M a₁ = σ₁ • a₁`, `M a_j = σ_j • a_j`, `‖a₁‖ = ‖a_j‖ = 1`, `⟪a₁, a_j⟫ = 0`, `0 < σ₁`, `0 ≤ σ_j`,
`0 < c₀`, `c₀⁻¹ ≤ |⟪x₀, a₁⟫|`, and `‖x₀‖ ≤ 1`, then
`|⟪powerIter M x₀ t - a₁, a_j⟫| = |⟪powerIter M x₀ t, a_j⟫|` and
`|⟪powerIter M x₀ t, a_j⟫| ≤ c₀ * (σ_j / σ₁) ^ t`. -/
theorem abs_inner_powerIter_eigenvector_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {x₀ a₁ a_j : EuclideanSpace ℝ (Fin d)} {σ₁ σ_j c₀ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (ha_j : M.toEuclideanLin a_j = σ_j • a_j)
    (hnorm₁ : ‖a₁‖ = 1) (hnorm_j : ‖a_j‖ = 1) (horth : ⟪a₁, a_j⟫ = 0)
    (hσ₁ : 0 < σ₁) (hσ_j : 0 ≤ σ_j) (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a₁⟫|)
    (hx₀ : ‖x₀‖ ≤ 1) (t : ℕ) :
    |⟪powerIter M x₀ t - a₁, a_j⟫| = |⟪powerIter M x₀ t, a_j⟫| ∧
      |⟪powerIter M x₀ t, a_j⟫| ≤ c₀ * (σ_j / σ₁) ^ t := by
  refine ⟨congrArg abs (inner_powerIter_sub_eigenvector_eq M x₀ horth t), ?_⟩
  have hinner_j : |⟪x₀, a_j⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm x₀ a_j; rw [hnorm_j, mul_one] at h; exact h.trans hx₀
  have hinner_1 : |⟪x₀, a₁⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm x₀ a₁; rw [hnorm₁, mul_one] at h; exact h.trans hx₀
  rcases t with _ | t
  · simp only [powerIter_zero, pow_zero, mul_one]
    exact hinner_j.trans (by simpa using (inv_le_comm₀ hc₀ zero_lt_one).mp (halign.trans hinner_1))
  · rw [powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M x₀ (by omega),
      inner_smul_left, RCLike.conj_to_real,
      inner_powerIterUnnorm_eigenvector hM x₀ ha_j (t + 1), abs_mul, abs_mul]
    have hnorm_ge : σ₁ ^ (t + 1) * c₀⁻¹ ≤ ‖powerIterUnnorm M x₀ (t + 1)‖ :=
      (mul_le_mul_of_nonneg_left halign (pow_nonneg hσ₁.le (t + 1))).trans
        (norm_powerIterUnnorm_ge_of_eigenvector hM x₀ ha₁ hnorm₁ hσ₁.le (t + 1))
    have hlow_pos : 0 < σ₁ ^ (t + 1) * c₀⁻¹ := mul_pos (pow_pos hσ₁ (t + 1)) (inv_pos.mpr hc₀)
    rw [abs_of_pos (inv_pos.mpr (hlow_pos.trans_le hnorm_ge)),
      abs_of_nonneg (pow_nonneg hσ_j (t + 1))]
    calc ‖powerIterUnnorm M x₀ (t + 1)‖⁻¹ * (σ_j ^ (t + 1) * |⟪x₀, a_j⟫|)
        ≤ (σ₁ ^ (t + 1) * c₀⁻¹)⁻¹ * (σ_j ^ (t + 1) * 1) :=
          mul_le_mul (inv_anti₀ hlow_pos hnorm_ge)
            (mul_le_mul_of_nonneg_left hinner_j (pow_nonneg hσ_j (t + 1)))
            (by positivity) (by positivity)
      _ = c₀ * (σ_j / σ₁) ^ (t + 1) := by rw [div_pow]; field_simp [hσ₁.ne', hc₀.ne']

private theorem norm_powerIter_of_eigenbasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j) {i₀ : Fin d} (hσ₀ : 0 < σ i₀)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : c₀⁻¹ ≤ |⟪x₀, a i₀⟫|) (t : ℕ) :
    (σ i₀ ^ t * c₀⁻¹) ^ 2 ≤ ‖powerIterUnnorm M x₀ t‖ ^ 2 ∧ ‖powerIter M x₀ t‖ = 1 := by
  have hge : (σ i₀ ^ t * c₀⁻¹) ^ 2 ≤ ‖powerIterUnnorm M x₀ t‖ ^ 2 := by
    rw [norm_sq_powerIterUnnorm_eq_sum M a σ heig x₀ t, mul_pow]
    have hsq : (c₀⁻¹) ^ 2 ≤ ⟪x₀, a i₀⟫ ^ 2 := by
      rw [← sq_abs ⟪x₀, a i₀⟫]; exact pow_le_pow_left₀ (by positivity) halign 2
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j : Fin d ↦ (σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2)
        (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
  have hpos : 0 < ‖powerIterUnnorm M x₀ t‖ := by
    nlinarith [norm_nonneg (powerIterUnnorm M x₀ t),
      sq_pos_of_pos (mul_pos (pow_pos hσ₀ t) (inv_pos.mpr hc₀))]
  exact ⟨hge, norm_powerIter M (norm_pos_iff.mp hpos) (Or.inr hx₀)⟩

/-- Squared `sin Θ` convergence bound for power iteration in an orthonormal eigenbasis `a` with
eigenvalues `σ`: if `0 < σ i₀`, `0 ≤ σ i₁`, `|σ j| ≤ σ i₁` for all `j ≠ i₀`, `‖x₀‖ = 1`, `0 < c₀`,
and `c₀⁻¹ ≤ |⟪x₀, a i₀⟫|`, then
`1 - ⟪powerIter M x₀ t, a i₀⟫ ^ 2 ≤ c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t)`. -/
theorem powerIter_convergence_sq_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j)
    (i₀ i₁ : Fin d) (hσ₀ : 0 < σ i₀) (hσ₁ : 0 ≤ σ i₁)
    (hbound : ∀ j : Fin d, j ≠ i₀ → |σ j| ≤ σ i₁)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a i₀⟫|) (t : ℕ) :
    1 - ⟪powerIter M x₀ t, a i₀⟫ ^ 2 ≤ c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) := by
  have hinner_unnorm : ∀ j : Fin d, ⟪powerIterUnnorm M x₀ t, a j⟫ = σ j ^ t * ⟪x₀, a j⟫ :=
    fun j ↦ by
      rw [powerIterUnnorm_eq_sum_of_eigenbasis M a σ heig x₀ t, sum_inner, Finset.sum_eq_single j]
      · simp [inner_smul_left, a.orthonormal.1 j]
      · intro k _ hkj; simp [inner_smul_left, a.orthonormal.2 hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  obtain ⟨hnorm_sq_ge, hnorm_unit⟩ :=
    norm_powerIter_of_eigenbasis M a σ heig hσ₀ hx₀ hc₀ halign t
  have hlow_pos : 0 < σ i₀ ^ t * c₀⁻¹ := mul_pos (pow_pos hσ₀ t) (inv_pos.mpr hc₀)
  have hparseval (v : EuclideanSpace ℝ (Fin d)) :
      ⟪v, a i₀⟫ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ⟪v, a j⟫ ^ 2 = ‖v‖ ^ 2 := by
    have h0 := a.sum_sq_norm_inner_right v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
    simpa [real_inner_comm, Real.norm_eq_abs, sq_abs] using h0
  have hparseval_xt :
      1 - ⟪powerIter M x₀ t, a i₀⟫ ^ 2 =
        ∑ j ∈ Finset.univ.erase i₀, ⟪powerIter M x₀ t, a j⟫ ^ 2 := by
    have h := hparseval (powerIter M x₀ t); rw [hnorm_unit, one_pow] at h; linarith
  have hparseval_x0 : ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 ≤ 1 := by
    have h := hparseval x₀; rw [hx₀, one_pow] at h; linarith [sq_nonneg ⟪x₀, a i₀⟫]
  rw [hparseval_xt]
  calc ∑ j ∈ Finset.univ.erase i₀, ⟪powerIter M x₀ t, a j⟫ ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i₀, c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) * ⟪x₀, a j⟫ ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [powerIter_eq_norm_inv_smul_powerIterUnnorm M hx₀ t, inner_smul_left,
          RCLike.conj_to_real, hinner_unnorm j]
        have hσj_sq : (σ j ^ t) ^ 2 ≤ (σ i₁ ^ t) ^ 2 := by
          rw [← sq_abs (σ j ^ t), abs_pow]
          exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) t)
            (pow_le_pow_left₀ (abs_nonneg _) (hbound j (Finset.ne_of_mem_erase hj)) t) 2
        have hinv_sq : (‖powerIterUnnorm M x₀ t‖⁻¹) ^ 2 ≤ ((σ i₀ ^ t * c₀⁻¹) ^ 2)⁻¹ := by
          rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hlow_pos) hnorm_sq_ge
        calc (‖powerIterUnnorm M x₀ t‖⁻¹ * (σ j ^ t * ⟪x₀, a j⟫)) ^ 2
            = (‖powerIterUnnorm M x₀ t‖⁻¹) ^ 2 * ((σ j ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2) := by ring
          _ ≤ ((σ i₀ ^ t * c₀⁻¹) ^ 2)⁻¹ * ((σ i₁ ^ t) ^ 2 * ⟪x₀, a j⟫ ^ 2) :=
              mul_le_mul hinv_sq (mul_le_mul_of_nonneg_right hσj_sq (sq_nonneg _))
                (by positivity) (by positivity)
          _ = c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) * ⟪x₀, a j⟫ ^ 2 := by
              rw [pow_mul', div_pow]; field_simp [hσ₀.ne', hc₀.ne']
    _ = c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) * ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) :=
        (mul_le_mul_of_nonneg_left hparseval_x0 (by positivity)).trans_eq (mul_one _)

/-- Symmetry of the distance between two sign-aligned vectors:
`‖v - alignedUnitVec u v‖ = ‖alignedUnitVec v u - u‖`. -/
theorem norm_sub_alignedUnitVec_comm {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    ‖v - alignedUnitVec u v‖ = ‖alignedUnitVec v u - u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_alignedUnitVec, norm_alignedUnitVec,
    real_inner_comm (alignedUnitVec u v) v, inner_alignedUnitVec_eq_abs,
    inner_alignedUnitVec_eq_abs, real_inner_comm v u]

/-- Squared Euclidean distance bound between `powerIter M x₀ t` and the sign-aligned leading
eigenvector `alignedUnitVec (a i₀) (powerIter M x₀ t)`, as well as Euclidean distance bounds with
constants `√2 * c₀` and `2 * c₀`. -/
theorem norm_powerIter_sub_alignedUnitVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (σ : Fin d → ℝ)
    (heig : ∀ j : Fin d, M.toEuclideanLin (a j) = σ j • a j)
    (i₀ i₁ : Fin d) (hσ₀ : 0 < σ i₀) (hσ₁ : 0 ≤ σ i₁)
    (hbound : ∀ j : Fin d, j ≠ i₀ → |σ j| ≤ σ i₁)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a i₀⟫|) (t : ℕ) :
    ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ^ 2 ≤
        2 * c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) ∧
      ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ≤
        Real.sqrt 2 * c₀ * (σ i₁ / σ i₀) ^ t ∧
      ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ≤
        2 * c₀ * (σ i₁ / σ i₀) ^ t := by
  have hnorm_xt := (norm_powerIter_of_eigenbasis M a σ heig hσ₀ hx₀ hc₀ halign t).2
  have hsq_le :
      ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ^ 2 ≤
        2 * c₀ ^ 2 * (σ i₁ / σ i₀) ^ (2 * t) := by
    rw [norm_sub_alignedUnitVec_comm]
    have hunit_align : ‖alignedUnitVec (powerIter M x₀ t) (a i₀)‖ = 1 := by
      rw [norm_alignedUnitVec, hnorm_xt]
    have h1 := (norm_sub_sq_le_two_mul_one_sub_inner_sq hunit_align (a.orthonormal.1 i₀)
      (inner_alignedUnitVec_nonneg (powerIter M x₀ t) (a i₀))).2
    rw [inner_alignedUnitVec_eq_abs, sq_abs] at h1
    linarith [powerIter_convergence_sq_le M a σ heig i₀ i₁ hσ₀ hσ₁ hbound hx₀ hc₀ halign t]
  have h_rhs_nonneg : 0 ≤ Real.sqrt 2 * c₀ * (σ i₁ / σ i₀) ^ t :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hc₀.le) (pow_nonneg (div_nonneg hσ₁ hσ₀.le) t)
  have hsqrt_le :
      ‖powerIter M x₀ t - alignedUnitVec (a i₀) (powerIter M x₀ t)‖ ≤
        Real.sqrt 2 * c₀ * (σ i₁ / σ i₀) ^ t := by
    refine (sq_le_sq₀ (norm_nonneg _) h_rhs_nonneg).mp (hsq_le.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul']
  refine ⟨hsq_le, hsqrt_le, hsqrt_le.trans ?_⟩
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2_le hc₀.le)
    (pow_nonneg (div_nonneg hσ₁ hσ₀.le) t)

/-- Counterexample showing that if the initial alignment factor `c₀²` (`|⟪x₀, a₁⟫| ≥ c₀⁻¹ > 0`) is
omitted, the literal power iteration convergence bounds
`min_{s ∈ {±1}} ‖s • x_t - a₁‖₂² ≤ 2 (σ₂ / σ₁)^t` and
`min_{s ∈ {±1}} ‖s • x_t - a₁‖₂² ≤ 2 (σ₂ / σ₁)^{2 t}` both fail on
`exampleSpectrumSetupFinThree.sigma` at `t = 2` even for a unit vector
`x₀ = (9 / 41) • uStar 0 + (40 / 41) • uStar 1` having strictly positive initial alignment
`⟪x₀, uStar 0⟫ = 9 / 41 > 0`. -/
theorem counterexample_pw_convergence_without_init_alignment :
    let S := exampleSpectrumSetupFinThree
    let x₀ := (9 / 41 : ℝ) • S.uStar 0 + (40 / 41 : ℝ) • S.uStar 1
    ‖x₀‖ = 1 ∧
      ⟪x₀, S.uStar 0⟫ = 9 / 41 ∧
      0 < ⟪x₀, S.uStar 0⟫ ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        2 * (S.lamStar 1 / S.lamStar 0) ^ 2 <
            ‖s • powerIter S.sigma x₀ 2 - S.uStar 0‖ ^ 2 ∧
          2 * (S.lamStar 1 / S.lamStar 0) ^ (2 * 2) <
            ‖s • powerIter S.sigma x₀ 2 - S.uStar 0‖ ^ 2 := by
  dsimp only
  let S := exampleSpectrumSetupFinThree
  let x₀ : EuclideanSpace ℝ (Fin 3) := (9 / 41 : ℝ) • S.uStar 0 + (40 / 41 : ℝ) • S.uStar 1
  have hu0 : ‖S.uStar 0‖ = 1 := S.uStar.orthonormal.1 0
  have hu1 : ‖S.uStar 1‖ = 1 := S.uStar.orthonormal.1 1
  have horth : ∀ {i j : Fin 3}, i ≠ j → ⟪S.uStar i, S.uStar j⟫ = 0 :=
    fun h ↦ S.uStar.orthonormal.2 h
  have hx₀_inner0 : ⟪x₀, S.uStar 0⟫ = 9 / 41 := by
    simp [x₀, inner_add_left, inner_smul_left, hu0, horth (by decide : (1 : Fin 3) ≠ 0)]
  have hx₀_inner1 : ⟪x₀, S.uStar 1⟫ = 40 / 41 := by
    simp [x₀, inner_add_left, inner_smul_left, hu1, horth (by decide : (0 : Fin 3) ≠ 1)]
  have hx₀_inner2 : ⟪x₀, S.uStar 2⟫ = 0 := by
    simp [x₀, inner_add_left, inner_smul_left, horth (by decide : (0 : Fin 3) ≠ 2),
      horth (by decide : (1 : Fin 3) ≠ 2)]
  have hx₀_norm : ‖x₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg x₀) zero_le_one).mp ?_
    have h := (S.uStar.sum_sq_norm_inner_right x₀).symm
    rw [Fin.sum_univ_three] at h
    have hcomm : ∀ j : Fin 3, ⟪S.uStar j, x₀⟫ = ⟪x₀, S.uStar j⟫ := fun _ ↦ real_inner_comm _ _
    simp only [hcomm, Real.norm_eq_abs, sq_abs, hx₀_inner0, hx₀_inner1, hx₀_inner2] at h
    linarith
  have hlam0 : S.lamStar 0 = 1 := S.lamStar_zero (by decide)
  have hlam1 : S.lamStar 1 = 1 / 2 := by rw [exampleSpectrumSetupFinThree_lamStar]; rfl
  have hnorm_sq_x2 : ‖powerIterUnnorm S.sigma x₀ 2‖ ^ 2 = 181 / 1681 := by
    rw [norm_sq_powerIterUnnorm_eq_sum S.sigma S.uStar S.lamStar S.toEuclideanLin_sigma_uStar x₀ 2,
      Fin.sum_univ_three, hlam0, hlam1, hx₀_inner0, hx₀_inner1, hx₀_inner2]
    norm_num
  have hnorm_gt : (13 / 41 : ℝ) < ‖powerIterUnnorm S.sigma x₀ 2‖ := by
    nlinarith [norm_nonneg (powerIterUnnorm S.sigma x₀ 2), hnorm_sq_x2]
  have hx2_unit : ‖powerIter S.sigma x₀ 2‖ = 1 :=
    norm_powerIter S.sigma (norm_pos_iff.mp (by linarith)) (Or.inr hx₀_norm)
  have hx2_eq : ⟪powerIter S.sigma x₀ 2, S.uStar 0⟫ =
      ‖powerIterUnnorm S.sigma x₀ 2‖⁻¹ * (9 / 41) := by
    rw [powerIter_eq_norm_inv_smul_powerIterUnnorm S.sigma hx₀_norm 2, inner_smul_left,
      RCLike.conj_to_real,
      inner_powerIterUnnorm_eigenvector S.isHermitian_sigma x₀ (S.toEuclideanLin_sigma_uStar 0) 2,
      hlam0, hx₀_inner0, one_pow, one_mul]
  have hx2_inner0 : ⟪powerIter S.sigma x₀ 2, S.uStar 0⟫ < 9 / 13 := by
    rw [hx2_eq]
    exact (mul_lt_mul_of_pos_right (inv_strictAnti₀ (by norm_num) hnorm_gt)
      (by norm_num)).trans_eq (by norm_num)
  have hx2_inner0_nonneg : 0 ≤ ⟪powerIter S.sigma x₀ 2, S.uStar 0⟫ := by rw [hx2_eq]; positivity
  refine ⟨hx₀_norm, hx₀_inner0, by rw [hx₀_inner0]; norm_num, fun s hs ↦ ?_⟩
  have hnorm_s : ‖s • powerIter S.sigma x₀ 2‖ = 1 := by
    rcases hs with rfl | rfl
    · simpa using hx2_unit
    · rw [neg_one_smul, norm_neg]; exact hx2_unit
  have hinner_s : ⟪s • powerIter S.sigma x₀ 2, S.uStar 0⟫ < 9 / 13 := by
    rcases hs with rfl | rfl
    · simpa using hx2_inner0
    · rw [neg_one_smul, inner_neg_left]; linarith
  have hdist_gt : (8 / 13 : ℝ) < ‖s • powerIter S.sigma x₀ 2 - S.uStar 0‖ ^ 2 := by
    rw [norm_sub_sq_of_unit hnorm_s hu0]; linarith
  rw [hlam0, hlam1]
  exact ⟨by linarith, by linarith⟩

/-! ### Weighted Geometric-Power Series Bound -/

private theorem geo_pow_term_le_of_ratio_le {p : ℕ → ℝ} {g γ : ℝ} {t k : ℕ}
    (hg : 0 < g) (hγ : 0 ≤ γ) (hp : ∀ j < k, 0 < p j)
    (hratio : ∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ γ) :
    ∀ m ≤ k - 1,
      p (k - 1 - m) ^ t / g ^ (k - 1 - m) ≤
        γ ^ m * (p (k - 1) ^ t / g ^ (k - 1)) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hsucc : k - 1 - (m + 1) + 1 = k - 1 - m := by omega
    have hp_next : 0 < p (k - 1 - m) := hp (k - 1 - m) (by omega)
    have hr := hratio (k - 1 - (m + 1)) (by omega)
    rw [hsucc] at hr
    have hid :
        p (k - 1 - (m + 1)) ^ t / g ^ (k - 1 - (m + 1)) =
          (g * (p (k - 1 - (m + 1)) / p (k - 1 - m)) ^ t) *
            (p (k - 1 - m) ^ t / g ^ (k - 1 - m)) := by
      have hgpow : g ^ (k - 1 - m) = g ^ (k - 1 - (m + 1)) * g := by rw [← pow_succ, hsucc]
      rw [div_pow, hgpow]; field_simp [hg.ne', hp_next.ne']
    have hstep := hid.le.trans (mul_le_mul_of_nonneg_right hr (by positivity))
    exact hstep.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hγ).trans_eq
      (by rw [pow_succ']; ring))

private theorem sum_geom_lt_one_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, γ ^ m ≤ (1 - γ)⁻¹ := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [← mul_le_mul_iff_right₀ h1, mul_inv_cancel₀ h1.ne']
  have htel : (1 - γ) * ∑ m ∈ Finset.range k, γ ^ m = 1 - γ ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  rw [htel]; linarith [pow_nonneg hγ0 k]

/-- Sharp weighted geometric-power series bound: if `1 ≤ k`, `0 < g`, `∀ j < k, 0 < p j`,
`0 ≤ γ < 1`, and `∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ γ`, then
`∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤ (1 - γ)⁻¹ * (p (k - 1) ^ t / g ^ (k - 1))`. -/
theorem sum_geo_pow_le_of_ratio_le {p : ℕ → ℝ} {g γ : ℝ} {t k : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hp : ∀ j < k, 0 < p j)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hratio : ∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ γ) :
    ∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤
      (1 - γ)⁻¹ * (p (k - 1) ^ t / g ^ (k - 1)) := by
  have hlast_pos : 0 ≤ p (k - 1) ^ t / g ^ (k - 1) := by
    have hpk : 0 < p (k - 1) := hp (k - 1) (by omega); positivity
  rw [← Finset.sum_range_reflect (fun k' ↦ p k' ^ t / g ^ k') k]
  exact ((Finset.sum_le_sum fun m hm ↦ geo_pow_term_le_of_ratio_le hg hγ0 hp hratio m
    (by have := Finset.mem_range.mp hm; omega)).trans_eq (Finset.sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (sum_geom_lt_one_le hγ0 hγ1 k) hlast_pos)

/-- Specialization of `sum_geo_pow_le_of_ratio_le` to `γ = 1 / 2`: if
`∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ 1 / 2`, then
`∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤ 2 * (p (k - 1) ^ t / g ^ (k - 1))`. -/
theorem sum_geo_pow_le_two_mul_of_ratio_le {p : ℕ → ℝ} {g : ℝ} {t k : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hp : ∀ j < k, 0 < p j)
    (hratio : ∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ 1 / 2) :
    ∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤
      2 * (p (k - 1) ^ t / g ^ (k - 1)) := by
  linarith [sum_geo_pow_le_of_ratio_le hk hg hp (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hratio]

/-- Logarithmic criterion for `g * (p₁ / p₂) ^ t ≤ 1 / 2`: if `0 < g`, `0 < p₁`, `0 < p₂`, and
`Real.log (2 * g) ≤ (t : ℝ) * (Real.log p₂ - Real.log p₁)`, then `g * (p₁ / p₂) ^ t ≤ 1 / 2`. -/
private theorem ratio_le_half_of_log_le {g p₁ p₂ : ℝ} {t : ℕ}
    (hg : 0 < g) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hlog : Real.log (2 * g) ≤ (t : ℝ) * (Real.log p₂ - Real.log p₁)) :
    g * (p₁ / p₂) ^ t ≤ 1 / 2 := by
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < 2 * g), ← Real.log_div hp₂.ne' hp₁.ne', Real.exp_nat_mul,
    Real.exp_log (div_pos hp₂ hp₁)] at hexp
  have hmul := mul_le_mul_of_nonneg_right hexp (pow_pos (div_pos hp₁ hp₂) t).le
  have hprod : p₂ / p₁ * (p₁ / p₂) = 1 := by field_simp [hp₁.ne', hp₂.ne']
  rw [← mul_pow, hprod, one_pow] at hmul; linarith

/-- Weighted geometric-power series bound with factor `2` under the logarithmic lower bound
`Real.log (2 * g) ≤ (t : ℝ) * (Real.log (p (k' + 1)) - Real.log (p k'))`. -/
theorem sum_geo_pow_le_two_mul_of_log_le {p : ℕ → ℝ} {g : ℝ} {t k : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hp : ∀ j < k, 0 < p j)
    (hlog : ∀ k' < k - 1,
      Real.log (2 * g) ≤ (t : ℝ) * (Real.log (p (k' + 1)) - Real.log (p k'))) :
    ∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤
      2 * (p (k - 1) ^ t / g ^ (k - 1)) :=
  sum_geo_pow_le_two_mul_of_ratio_le hk hg hp fun k' hk' ↦
    ratio_le_half_of_log_le hg (hp k' (by omega)) (hp (k' + 1) (by omega)) (hlog k' hk')

/-- Strict logarithmic criterion `Real.log g < (t : ℝ) * (Real.log (p (k' + 1)) - Real.log (p k'))`
implies `g * (p k' / p (k' + 1)) ^ t < 1` for every `k' < k - 1` and hence yields the geometric
series bound with ratio `γ < 1`. -/
theorem sum_geo_pow_le_of_log_lt {p : ℕ → ℝ} {g : ℝ} {t k : ℕ}
    (hk : 1 ≤ k) (hg : 0 < g) (hp : ∀ j < k, 0 < p j)
    (hlog : ∀ k' < k - 1,
      Real.log g < (t : ℝ) * (Real.log (p (k' + 1)) - Real.log (p k'))) :
    (∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t < 1) ∧
      ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
        (∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ γ) ∧
        ∑ k' ∈ Finset.range k, p k' ^ t / g ^ k' ≤
          (1 - γ)⁻¹ * (p (k - 1) ^ t / g ^ (k - 1)) := by
  have hlt : ∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t < 1 := fun k' hk' ↦ by
    have hp1 : 0 < p k' := hp k' (by omega)
    have hp2 : 0 < p (k' + 1) := hp (k' + 1) (by omega)
    have hexp := Real.exp_lt_exp.mpr (hlog k' hk')
    rw [Real.exp_log hg, ← Real.log_div hp2.ne' hp1.ne', Real.exp_nat_mul,
      Real.exp_log (div_pos hp2 hp1)] at hexp
    have hmul := mul_lt_mul_of_pos_right hexp (pow_pos (div_pos hp1 hp2) t)
    have hprod : p (k' + 1) / p k' * (p k' / p (k' + 1)) = 1 := by field_simp [hp1.ne', hp2.ne']
    rwa [← mul_pow, hprod, one_pow] at hmul
  refine ⟨hlt, ?_⟩
  by_cases h1 : k - 1 = 0
  · exact ⟨0, le_rfl, zero_lt_one, fun _ hk' ↦ by omega,
      sum_geo_pow_le_of_ratio_le hk hg hp le_rfl zero_lt_one fun _ hk' ↦ by omega⟩
  · have hne : (Finset.range (k - 1)).Nonempty := Finset.nonempty_range_iff.mpr h1
    let γ := (Finset.range (k - 1)).sup' hne fun k' ↦ g * (p k' / p (k' + 1)) ^ t
    have hγ0 : 0 ≤ γ := by
      have hp0 : 0 < p 0 := hp 0 (by omega)
      have hp1 : 0 < p 1 := hp 1 (by omega)
      exact (by positivity : 0 ≤ g * (p 0 / p 1) ^ t).trans (Finset.le_sup'
        (fun k' ↦ g * (p k' / p (k' + 1)) ^ t) (Finset.mem_range.mpr (Nat.pos_of_ne_zero h1)))
    have hγ1 : γ < 1 :=
      (Finset.sup'_lt_iff (H := hne)).mpr fun k' hk' ↦ hlt k' (Finset.mem_range.mp hk')
    have hγ_ge : ∀ k' < k - 1, g * (p k' / p (k' + 1)) ^ t ≤ γ := fun k' hk' ↦
      Finset.le_sup' (fun j ↦ g * (p j / p (j + 1)) ^ t) (Finset.mem_range.mpr hk')
    exact ⟨γ, hγ0, hγ1, hγ_ge, sum_geo_pow_le_of_ratio_le hk hg hp hγ0 hγ1 hγ_ge⟩

/-- Counterexample showing that if the denominator in the logarithmic condition is written with
reversed order `Real.log (p k') - Real.log (p (k' + 1)) < 0` for a strictly increasing positive
sequence `p k' = k' + 1`, then `(t : ℝ) > Real.log g / (Real.log (p 0) - Real.log (p 1))` holds
trivially for `g = 4, t = 1` while the geometric series bound fails (`3 / 2 > -1 / 2`). -/
theorem counterexample_sum_geo_pow_swapped_log :
    let p : ℕ → ℝ := fun k' ↦ (k' + 1 : ℝ)
    let g : ℝ := 4
    let t : ℕ := 1
    0 < p 0 ∧ p 0 < p 1 ∧
      Real.log g / (Real.log (p 0) - Real.log (p 1)) < (t : ℝ) ∧
      (1 - g * (p 0 / p 1) ^ t)⁻¹ * (p 1 ^ t / g ^ 1) <
        ∑ k' ∈ Finset.range 2, p k' ^ t / g ^ k' := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [show ((0 : ℕ) + 1 : ℝ) = 1 by norm_num, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num,
      Real.log_one, zero_sub, div_neg]
    linarith [neg_lt_zero.mpr (div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4))
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num

/-! ### Power-Law Growth Constant and Random Unit-Sphere Initialization -/

private theorem rpow_add_one_le_add_one_rpow {x γ : ℝ} (hx : 0 < x) (hγ : 1 ≤ γ) :
    x ^ γ + 1 ≤ (x + 1) ^ γ := by
  have hx1 : 0 < x + 1 := by linarith
  have hu_le : (x / (x + 1)) ^ γ ≤ x / (x + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hx hx1)
      (div_le_one_of_le₀ (by linarith) hx1.le) hγ
  have hv_le : (1 / (x + 1)) ^ γ ≤ 1 / (x + 1) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos zero_lt_one hx1)
      (div_le_one_of_le₀ (by linarith) hx1.le) hγ
  rw [Real.div_rpow hx.le hx1.le] at hu_le
  rw [Real.div_rpow zero_le_one hx1.le, Real.one_rpow] at hv_le
  have hsum : (x ^ γ + 1) / (x + 1) ^ γ ≤ 1 := by
    rw [add_div]; exact (add_le_add hu_le hv_le).trans_eq (by rw [← add_div, div_self hx1.ne'])
  exact (div_le_one (Real.rpow_pos_of_pos hx1 γ)).mp hsum

/-- Power-law eigenvalue bound on the deflation growth constant `𝒢_k`: if `0 ≤ c₀`, `1 ≤ γ`, and
`λ_k = ((k + 1) ^ γ)⁻¹`, `λ_{k+1} = ((k + 2) ^ γ)⁻¹`, then `1 ≤ λ_{k+1}⁻¹ - λ_k⁻¹` and
`1 + c₀ * (λ_k * λ_{k+1}) / (λ_k - λ_{k+1}) ≤ 1 + c₀`. -/
theorem powerLaw_growth_constant_le {c₀ γ : ℝ} (hc₀ : 0 ≤ c₀) (hγ : 1 ≤ γ) (k : ℕ) :
    let lam_k := (((k + 1 : ℝ)) ^ γ)⁻¹
    let lam_k1 := (((k + 2 : ℝ)) ^ γ)⁻¹
    1 ≤ lam_k1⁻¹ - lam_k⁻¹ ∧
      1 + c₀ * (lam_k * lam_k1) / (lam_k - lam_k1) ≤ 1 + c₀ := by
  dsimp only
  have hk1 : 0 < (k + 1 : ℝ) := by positivity
  have hrpow : (k + 1 : ℝ) ^ γ + 1 ≤ (k + 2 : ℝ) ^ γ := by
    rw [show (k + 2 : ℝ) = (k + 1 : ℝ) + 1 by ring]; exact rpow_add_one_le_add_one_rpow hk1 hγ
  refine ⟨by simp only [inv_inv]; linarith, ?_⟩
  have hp1 : 0 < (k + 1 : ℝ) ^ γ := Real.rpow_pos_of_pos hk1 γ
  have hp2 : 0 < (k + 2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  have hsub_pos : 0 < (k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ := by linarith
  have hquot_eq : (((k + 1 : ℝ) ^ γ)⁻¹ * ((k + 2 : ℝ) ^ γ)⁻¹) /
      (((k + 1 : ℝ) ^ γ)⁻¹ - ((k + 2 : ℝ) ^ γ)⁻¹) =
      1 / ((k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ) := by
    field_simp [hp1.ne', hp2.ne', hsub_pos.ne']
  have hdiv_le : 1 / ((k + 2 : ℝ) ^ γ - (k + 1 : ℝ) ^ γ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) hsub_pos.le
  rw [mul_div_assoc, hquot_eq]
  linarith [mul_le_of_le_one_right hc₀ hdiv_le]

/-- Coordinate-ratio identity and threshold equivalence on the unit sphere: for any orthonormal
basis `a`, index `i₀ : Fin d`, and unit vector `x₀` (`‖x₀‖ = 1`) with `⟪x₀, a i₀⟫ ≠ 0`,
`∑ j ∈ Finset.univ.erase i₀, (⟪x₀, a j⟫ / ⟪x₀, a i₀⟫) ^ 2 = 1 / ⟪x₀, a i₀⟫ ^ 2 - 1` and
`∑ j ∈ Finset.univ.erase i₀, (⟪x₀, a j⟫ / ⟪x₀, a i₀⟫) ^ 2 ≤ 2 * (d : ℝ) ^ 3 ↔
  (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤ |⟪x₀, a i₀⟫|`. -/
theorem unitSphere_coord_ratio_sum_le_iff {d : ℕ}
    (a : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i₀ : Fin d)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ = 1) (hne : ⟪x₀, a i₀⟫ ≠ 0) :
    ∑ j ∈ Finset.univ.erase i₀, (⟪x₀, a j⟫ / ⟪x₀, a i₀⟫) ^ 2 = 1 / ⟪x₀, a i₀⟫ ^ 2 - 1 ∧
      (∑ j ∈ Finset.univ.erase i₀, (⟪x₀, a j⟫ / ⟪x₀, a i₀⟫) ^ 2 ≤ 2 * (d : ℝ) ^ 3 ↔
        (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤ |⟪x₀, a i₀⟫|) := by
  have hparseval : ⟪x₀, a i₀⟫ ^ 2 + ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 = 1 := by
    have h0 := (a.sum_sq_norm_inner_right x₀).symm
    rw [hx₀, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
    have hcomm : ∀ j : Fin d, ⟪a j, x₀⟫ = ⟪x₀, a j⟫ := fun _ ↦ real_inner_comm _ _
    simp only [hcomm, Real.norm_eq_abs, sq_abs] at h0
    linarith
  have hsq_pos : 0 < ⟪x₀, a i₀⟫ ^ 2 := sq_pos_of_ne_zero hne
  have hid :
      ∑ j ∈ Finset.univ.erase i₀, (⟪x₀, a j⟫ / ⟪x₀, a i₀⟫) ^ 2 = 1 / ⟪x₀, a i₀⟫ ^ 2 - 1 := by
    simp_rw [div_pow]
    rw [← Finset.sum_div, show ∑ j ∈ Finset.univ.erase i₀, ⟪x₀, a j⟫ ^ 2 = 1 - ⟪x₀, a i₀⟫ ^ 2 by
      linarith, sub_div, div_self hsq_pos.ne']
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1d : 0 < 1 + 2 * (d : ℝ) ^ 3 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + 2 * (d : ℝ) ^ 3) := Real.sqrt_pos.mpr h1d
  calc 1 / ⟪x₀, a i₀⟫ ^ 2 - 1 ≤ 2 * (d : ℝ) ^ 3
      ↔ 1 / ⟪x₀, a i₀⟫ ^ 2 ≤ 1 + 2 * (d : ℝ) ^ 3 := sub_le_iff_le_add'
    _ ↔ (1 + 2 * (d : ℝ) ^ 3)⁻¹ ≤ ⟪x₀, a i₀⟫ ^ 2 := by rw [one_div, inv_le_comm₀ hsq_pos h1d]
    _ ↔ ((Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹) ^ 2 ≤ |⟪x₀, a i₀⟫| ^ 2 := by
        rw [inv_pow, Real.sq_sqrt h1d.le, sq_abs]
    _ ↔ (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤ |⟪x₀, a i₀⟫| :=
        sq_le_sq₀ (inv_nonneg.mpr hsqrt_pos.le) (abs_nonneg _)

private theorem init_property_union_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (d K : ℕ) (u x₀ : Fin K → Ω → EuclideanSpace ℝ (Fin d))
    (hsingle : ∀ k : Fin K,
      μ.real {ω | |⟪x₀ k ω, u k ω⟫| < (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹} ≤
        2 / (3 * (d : ℝ))) :
    1 - (2 * (K : ℝ)) / (3 * (d : ℝ)) ≤
      μ.real {ω | ∀ k : Fin K, (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤ |⟪x₀ k ω, u k ω⟫|} := by
  let c : ℝ := (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹
  let A : Set Ω := {ω | ∀ k : Fin K, c ≤ |⟪x₀ k ω, u k ω⟫|}
  let F : Fin K → Set Ω := fun k ↦ {ω | |⟪x₀ k ω, u k ω⟫| < c}
  have hcov : (Set.univ : Set Ω) ⊆ A ∪ ⋃ k : Fin K, F k := fun ω _ ↦ by
    by_cases h : ∀ k : Fin K, c ≤ |⟪x₀ k ω, u k ω⟫|
    · exact Or.inl h
    · push Not at h; rcases h with ⟨k, hk⟩; exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)
  have h1 : (1 : ℝ) ≤ μ.real A + μ.real (⋃ k : Fin K, F k) := by
    rw [← (MeasureTheory.probReal_univ : μ.real (Set.univ : Set Ω) = 1)]
    exact (MeasureTheory.measureReal_mono hcov).trans (MeasureTheory.measureReal_union_le A _)
  have h2 : μ.real (⋃ k : Fin K, F k) ≤ (2 * (K : ℝ)) / (3 * (d : ℝ)) := by
    calc μ.real (⋃ k : Fin K, F k)
        ≤ ∑ k : Fin K, μ.real (F k) := MeasureTheory.measureReal_iUnion_fintype_le F
      _ ≤ ∑ _k : Fin K, 2 / (3 * (d : ℝ)) := Finset.sum_le_sum fun k _ ↦ hsingle k
      _ = (2 * (K : ℝ)) / (3 * (d : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

private theorem volumeReal_unitBall_eq {m : ℕ} (hm : 1 ≤ m) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).real
        (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hpos : 0 < Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) m) (Real.Gamma_pos_of_pos (by positivity))
  rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball]
  simp [ENNReal.toReal_ofReal hpos.le]

private theorem volumeReal_unitBall_ratio_le {n : ℕ} (hn : 1 ≤ n) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).real
        (Metric.ball 0 1) /
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
        (Metric.ball 0 1) ≤
      Real.sqrt (((n : ℝ) + 2) / (2 * Real.pi)) := by
  rw [volumeReal_unitBall_eq hn, volumeReal_unitBall_eq (by omega)]
  let x : ℝ := (n : ℝ) / 2 + 1
  have hx : 0 < x := by positivity
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlogconv : Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) ≤ Real.sqrt x * Real.Gamma x := by
    rw [show ((n + 1 : ℕ) : ℝ) / 2 + 1 = (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) by
      push_cast; dsimp [x]; ring]
    refine (Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (by positivity)
      (by norm_num) (by norm_num) (by norm_num)).trans_eq ?_
    rw [Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le hGx.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
    calc Real.sqrt (Real.Gamma x) * (Real.sqrt x * Real.sqrt (Real.Gamma x))
        = Real.sqrt x * (Real.sqrt (Real.Gamma x) * Real.sqrt (Real.Gamma x)) := by ring
      _ = Real.sqrt x * Real.Gamma x := by rw [Real.mul_self_sqrt hGx.le]
  have hGn1 : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hquot : (Real.sqrt Real.pi ^ n / Real.Gamma x) /
      (Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)) =
      Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma x) := by
    rw [pow_succ]; field_simp [pow_ne_zero n hspi.ne', hspi.ne', hGx.ne', hGn1.ne']
  change (Real.sqrt Real.pi ^ n / Real.Gamma x) /
      (Real.sqrt Real.pi ^ (n + 1) / Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1)) ≤ _
  rw [hquot]
  calc Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) / (Real.sqrt Real.pi * Real.Gamma x)
      ≤ (Real.sqrt x * Real.Gamma x) / (Real.sqrt Real.pi * Real.Gamma x) :=
        div_le_div_of_nonneg_right hlogconv (by positivity)
    _ = Real.sqrt (((n : ℝ) + 2) / (2 * Real.pi)) := by
        rw [mul_div_mul_right (Real.sqrt x) (Real.sqrt Real.pi) hGx.ne', ← Real.sqrt_div hx.le]
        congr 1; dsimp [x]; field_simp [Real.pi_pos.ne']

private theorem uniformSphereMeasure_abs_inner_lt_le_slab (n : ℕ)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).real
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
          |⟪(x : EuclideanSpace ℝ (Fin (n + 1))), u⟫| < c} ≤
      2 * c *
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).real
            (Metric.ball 0 1) /
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))).real
            (Metric.ball 0 1)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let EN := EuclideanSpace ℝ (Fin n)
  let volE : MeasureTheory.Measure E := MeasureTheory.volume
  let volN : MeasureTheory.Measure EN := MeasureTheory.volume
  let S := Metric.sphere (0 : E) 1
  let F : Set S := {x : S | |⟪(x : E), u⟫| < c}
  have hF_meas : MeasurableSet F :=
    (isOpen_lt (continuous_abs.comp (continuous_subtype_val.inner continuous_const))
      continuous_const).measurableSet
  have hv_orth : Orthonormal ℝ
      (({(0 : Fin (n + 1))} : Set (Fin (n + 1))).domRestrict (fun _ ↦ u)) :=
    ⟨fun ⟨_, _⟩ ↦ by simpa using hu,
      fun ⟨_, hi⟩ ⟨_, hj⟩ hij ↦ absurd (Subtype.ext (hi.trans hj.symm)) hij⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (n + 1)) (E := E) (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (n + 1))) hv_orth
  have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
  let Φ : E → ℝ × EN :=
    Prod.map id (@WithLp.toLp 2 (Fin n → ℝ)) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 ∘
      @WithLp.ofLp 2 (Fin (n + 1) → ℝ) ∘ b.repr
  have hmp : MeasureTheory.MeasurePreserving Φ volE MeasureTheory.volume :=
    ((((MeasureTheory.MeasurePreserving.id MeasureTheory.volume).prod
      (PiLp.volume_preserving_toLp (Fin n))).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)).comp
      (PiLp.volume_preserving_ofLp (Fin (n + 1)))).comp b.measurePreserving_repr
  let B : Set (ℝ × EN) := Metric.ball (0 : ℝ) c ×ˢ Metric.ball (0 : EN) 1
  have hB_meas : MeasurableSet B :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' F) ⊆ Φ ⁻¹' B := by
    intro z hz
    rcases Set.mem_smul.mp hz with ⟨r, ⟨hr0, hr1⟩, _, ⟨x, hxF, rfl⟩, rfl⟩
    have hΦ1 : (Φ (r • (x : E))).1 = ⟪r • (x : E), u⟫ := by
      change (b.repr (r • (x : E))).ofLp 0 = ⟪r • (x : E), u⟫
      rw [b.repr_apply_apply, hb0, real_inner_comm]
    have h1_lt : |(Φ (r • (x : E))).1| < c := by
      rw [hΦ1, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hr0]
      exact (mul_lt_mul'' hr1 hxF hr0.le (abs_nonneg _)).trans_eq (one_mul c)
    have hnorm_split : ((Φ (r • (x : E))).1) ^ 2 + ‖(Φ (r • (x : E))).2‖ ^ 2 = r ^ 2 := by
      have hrepr_norm : ‖b.repr (r • (x : E))‖ ^ 2 = r ^ 2 := by
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr0,
          mem_sphere_zero_iff_norm.mp x.2, mul_one]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at hrepr_norm
      rw [← hrepr_norm, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Φ, Function.comp_apply]; rfl
    have h2_lt : ‖(Φ (r • (x : E))).2‖ < 1 := by
      have hsq_lt : ‖(Φ (r • (x : E))).2‖ ^ 2 < 1 ^ 2 := by
        nlinarith [sq_nonneg ((Φ (r • (x : E))).1), hr0, hr1]
      nlinarith [norm_nonneg (Φ (r • (x : E))).2]
    exact ⟨by simpa [Real.dist_eq] using h1_lt, by simpa using h2_lt⟩
  have hvol_slab : volE (Set.Ioo (0 : ℝ) 1 • ((↑) '' F)) ≤
      ENNReal.ofReal (2 * c) * volN (Metric.ball 0 1) := by
    calc volE (Set.Ioo (0 : ℝ) 1 • ((↑) '' F))
        ≤ volE (Φ ⁻¹' B) := MeasureTheory.measure_mono hsub
      _ = (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod volN B :=
          hmp.measure_preimage hB_meas.nullMeasurableSet
      _ = ENNReal.ofReal (2 * c) * volN (Metric.ball 0 1) := by
          rw [MeasureTheory.Measure.prod_prod, Real.volume_ball]
  have hreal_slab : volE.real (Set.Ioo (0 : ℝ) 1 • ((↑) '' F)) ≤
      2 * c * volN.real (Metric.ball 0 1) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * c), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top MeasureTheory.measure_ball_lt_top.ne) hvol_slab
  let ν := volE.toSphere
  have hdim : Module.finrank ℝ E = n + 1 :=
    finrank_euclideanSpace.trans (Fintype.card_fin (n + 1))
  have hVn1_pos : 0 < volE.real (Metric.ball 0 1) := by
    rw [volumeReal_unitBall_eq (by omega : 1 ≤ n + 1)]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) (n + 1))
      (Real.Gamma_pos_of_pos (by positivity))
  have hν_univ_real : ν.real Set.univ = (n + 1 : ℝ) * volE.real (Metric.ball 0 1) := by
    rw [MeasureTheory.Measure.toSphere_real_apply_univ, hdim, Nat.cast_add, Nat.cast_one]
  have hν_F_real :
      ν.real F = (n + 1 : ℝ) * volE.real (Set.Ioo (0 : ℝ) 1 • ((↑) '' F)) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.toSphere_apply' _ hF_meas, hdim,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one,
      MeasureTheory.measureReal_def]
  have hunif_real :
      (TauCeti.Probability.uniformSphereMeasure E).real F = ν.real F / ν.real Set.univ := by
    rw [TauCeti.Probability.uniformSphereMeasure_def E, MeasureTheory.measureReal_def,
      smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rfl
  rw [hunif_real, hν_F_real, hν_univ_real,
    mul_div_mul_left _ _ (by positivity : (n + 1 : ℝ) ≠ 0)]
  exact (div_le_div_of_nonneg_right hreal_slab hVn1_pos.le).trans_eq (mul_div_assoc _ _ _)

/-- Single-draw spherical cap tail bound on
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`: for every ambient dimension
`1 ≤ d` and every unit vector `u : EuclideanSpace ℝ (Fin d)` (`‖u‖ = 1`), the probability under
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` that
`|⟪x, u⟫| < (√(1 + 2 d³))⁻¹` is at most `2 / (3 d)`. -/
theorem uniformSphereMeasure_abs_inner_lt_le {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        |⟪(x : EuclideanSpace ℝ (Fin d)), u⟫| <
          (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹} ≤
      2 / (3 * (d : ℝ)) := by
  rcases d with _ | n
  · omega
  rcases n with _ | m
  · suffices hemp : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        |⟪(x : EuclideanSpace ℝ (Fin 1)), u⟫| <
          (Real.sqrt (1 + 2 * ((1 : ℕ) : ℝ) ^ 3))⁻¹} = ∅ by
      rw [hemp, MeasureTheory.measureReal_empty]; norm_num
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx_lt : |⟪(x : EuclideanSpace ℝ (Fin 1)), u⟫| <
        (Real.sqrt (1 + 2 * ((1 : ℕ) : ℝ) ^ 3))⁻¹ := hx
    have hx_sq := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin 1))
    have hu_sq := EuclideanSpace.norm_sq_eq u
    rw [mem_sphere_zero_iff_norm.mp x.2, Fin.sum_univ_one, Real.norm_eq_abs] at hx_sq
    rw [hu, Fin.sum_univ_one, Real.norm_eq_abs] at hu_sq
    have hx_abs : |((x : EuclideanSpace ℝ (Fin 1)).ofLp 0)| = 1 := by
      nlinarith [abs_nonneg ((x : EuclideanSpace ℝ (Fin 1)).ofLp 0)]
    have hu_abs : |u.ofLp 0| = 1 := by nlinarith [abs_nonneg (u.ofLp 0)]
    have hinner_abs : |⟪(x : EuclideanSpace ℝ (Fin 1)), u⟫| = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, abs_mul,
        hx_abs, hu_abs, one_mul]
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (1 + 2 * ((1 : ℕ) : ℝ) ^ 3) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith [inv_le_one_of_one_le₀ hsqrt_ge]
  · let c : ℝ := (Real.sqrt (1 + 2 * ((m + 2 : ℕ) : ℝ) ^ 3))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    refine (uniformSphereMeasure_abs_inner_lt_le_slab (m + 1) hu hc_pos).trans ?_
    rcases m with _ | k
    · have hV1 : (MeasureTheory.volume :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1) = 2 := by
        rw [volumeReal_unitBall_eq (by omega : 1 ≤ 1), pow_one]
        have hG : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
          push_cast; rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        rw [hG]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      have hV2 : (MeasureTheory.volume :
          MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2))).real (Metric.ball 0 1) = Real.pi := by
        rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two]
        simp [ENNReal.toReal_ofReal Real.pi_pos.le]
      rw [hV1, hV2]
      have hdiv_le : (2 : ℝ) / Real.pi ≤ 2 / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
      have hc_le : 2 * c * (2 / 3) ≤ 2 / (3 * ((2 : ℕ) : ℝ)) := by
        dsimp [c]
        have h17 : (4 : ℝ) ≤ Real.sqrt (1 + 2 * ((2 : ℕ) : ℝ) ^ 3) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
        have hinv17 : (Real.sqrt (1 + 2 * ((2 : ℕ) : ℝ) ^ 3))⁻¹ ≤ (1 / 4 : ℝ) := by
          rw [one_div]; exact inv_anti₀ (by norm_num) h17
        nlinarith
      exact (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans hc_le
    · have hrat := volumeReal_unitBall_ratio_le (by omega : 1 ≤ k + 2)
      refine (mul_le_mul_of_nonneg_left hrat (by positivity)).trans ?_
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      have h1d : 0 < 1 + 2 * ((k + 3 : ℕ) : ℝ) ^ 3 := by positivity
      have harg_le : ((((k + 2 : ℕ) : ℝ) + 2) / (2 * Real.pi)) ≤
          (((k + 2 : ℕ) : ℝ) + 2) / 6 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num)
          (by linarith [Real.pi_gt_three])
      dsimp [c]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt h1d.le, Real.sq_sqrt (by positivity)]
      calc 2 ^ 2 * (1 + 2 * ((k + 3 : ℕ) : ℝ) ^ 3)⁻¹ *
            ((((k + 2 : ℕ) : ℝ) + 2) / (2 * Real.pi))
          ≤ 2 ^ 2 * (1 + 2 * ((k + 3 : ℕ) : ℝ) ^ 3)⁻¹ * ((((k + 2 : ℕ) : ℝ) + 2) / 6) :=
            mul_le_mul_of_nonneg_left harg_le (by positivity)
        _ = (2 * (((k + 2 : ℕ) : ℝ) + 2)) / (3 * (1 + 2 * ((k + 3 : ℕ) : ℝ) ^ 3)) := by
            field_simp [h1d.ne']; ring
        _ ≤ (2 / (3 * ((k + 3 : ℕ) : ℝ))) ^ 2 := by
            rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg ((k : ℝ) + 3)]

/-- Unconditional adapted `K`-step random unit-sphere initialization bound: if `ω 0, …, ω (K - 1)`
are independent uniform draws on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`) modeled
by `MeasureTheory.Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure _)`, and at
each step `k : Fin K` the target unit vector `u k` depends measurably only on `(ω 0, …, ω (k - 1))`,
then with probability at least `1 - 2 K / (3 d)` we have
`(√(1 + 2 d³))⁻¹ ≤ |⟪ω k, u k (prefix k ω)⟫|` simultaneously for all `k : Fin K`. -/
theorem init_property_uniformSphere_adapted {d K : ℕ} (hd : 1 ≤ d)
    (u : (k : Fin K) →
      (Fin k.1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) → EuclideanSpace ℝ (Fin d))
    (hu_meas : ∀ k : Fin K, Measurable (u k))
    (hu_norm : ∀ (k : Fin K)
      (hist : Fin k.1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1), ‖u k hist‖ = 1) :
    1 - (2 * (K : ℝ)) / (3 * (d : ℝ)) ≤
      (MeasureTheory.Measure.pi fun _ : Fin K ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {ω | ∀ k : Fin K,
          (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤
            |⟪(ω k : EuclideanSpace ℝ (Fin d)),
              u k (fun j : Fin k.1 ↦ ω ⟨j.1, j.2.trans k.2⟩)⟫|} := by
  let Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  let v1 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  let _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, v1, fun h ↦ (zero_ne_one (α := ℝ))
      (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, by omega⟩) h)⟩
  let _ : MeasureTheory.IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  refine init_property_union_bound (MeasureTheory.Measure.pi fun _ : Fin K ↦ μ) d K
    (fun k ω ↦ u k (fun j : Fin k.1 ↦ ω ⟨j.1, j.2.trans k.2⟩))
    (fun k ω ↦ (ω k : EuclideanSpace ℝ (Fin d))) fun k ↦ ?_
  rcases K with _ | m
  · exact k.elim0
  let c : ℝ := (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹
  let Q := MeasureTheory.Measure.pi fun _ : Fin m ↦ μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Sphere) k
  let g : (Fin m → Sphere) → EuclideanSpace ℝ (Fin d) :=
    fun rest ↦ u k (fun j : Fin k.1 ↦ rest ⟨j.1, by omega⟩)
  have hg_meas : Measurable g :=
    (hu_meas k).comp (Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.1, by omega⟩ : Fin m))
  let E : Set (Sphere × (Fin m → Sphere)) :=
    {p | |⟪(p.1 : EuclideanSpace ℝ (Fin d)), g p.2⟫| < c}
  have hE_meas : MeasurableSet E := by
    refine measurableSet_lt (continuous_abs.measurable.comp ?_) measurable_const
    exact (continuous_fst.inner continuous_snd).measurable.comp
      ((continuous_subtype_val.measurable.comp measurable_fst).prodMk
        (hg_meas.comp measurable_snd))
  have hpre :
      {ω : Fin (m + 1) → Sphere |
          |⟪(ω k : EuclideanSpace ℝ (Fin d)),
            u k (fun j : Fin k.1 ↦ ω ⟨j.1, j.2.trans k.2⟩)⟫| < c} =
        e ⁻¹' E := by
    ext ω
    change |⟪(ω k : EuclideanSpace ℝ (Fin d)),
        u k (fun j : Fin k.1 ↦ ω ⟨j.1, j.2.trans k.2⟩)⟫| < c ↔
      |⟪((e ω).1 : EuclideanSpace ℝ (Fin d)), g (e ω).2⟫| < c
    simp only [e, g, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    have hpref : (fun j : Fin k.1 ↦ ω ⟨j.1, j.2.trans k.2⟩) =
        (fun j : Fin k.1 ↦ ω (k.succAbove ⟨j.1, by omega⟩)) := by
      funext j; congr 1
      exact (Fin.succAbove_of_castSucc_lt k ⟨j.1, by omega⟩ (Fin.mk_lt_mk.mpr j.2)).symm
    rw [hpref]; rfl
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) k
  have hmeas_le :
      (MeasureTheory.Measure.pi fun _ : Fin (m + 1) ↦ μ) (e ⁻¹' E) ≤
        ENNReal.ofReal (2 / (3 * (d : ℝ))) := by
    rw [hmp.measure_preimage hE_meas.nullMeasurableSet,
      MeasureTheory.Measure.prod_apply_symm hE_meas]
    have hsec : ∀ rest : Fin m → Sphere,
        μ ((fun x : Sphere ↦ (x, rest)) ⁻¹' E) ≤ ENNReal.ofReal (2 / (3 * (d : ℝ))) :=
      fun rest ↦ by
        have hsingle := uniformSphereMeasure_abs_inner_lt_le hd
          (hu_norm k (fun j : Fin k.1 ↦ rest ⟨j.1, by omega⟩))
        rw [MeasureTheory.measureReal_def] at hsingle
        exact (ENNReal.le_ofReal_iff_toReal_le (MeasureTheory.measure_ne_top _ _)
          (by positivity)).mpr hsingle
    calc ∫⁻ rest, μ ((fun x : Sphere ↦ (x, rest)) ⁻¹' E) ∂Q
        ≤ ∫⁻ _rest, ENNReal.ofReal (2 / (3 * (d : ℝ))) ∂Q := MeasureTheory.lintegral_mono hsec
      _ = ENNReal.ofReal (2 / (3 * (d : ℝ))) * Q Set.univ := MeasureTheory.lintegral_const _
      _ = ENNReal.ofReal (2 / (3 * (d : ℝ))) := by simp
  change (MeasureTheory.Measure.pi fun _ : Fin (m + 1) ↦ μ).real _ ≤ _
  rw [hpre, MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Unconditional `K`-step random unit-sphere initialization bound: for `1 ≤ d`, `K : ℕ`, and any
family of unit vectors `u : Fin K → EuclideanSpace ℝ (Fin d)` (`∀ k, ‖u k‖ = 1`), if
`ω : Fin K → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` is drawn from the `K`-fold product
measure
`MeasureTheory.Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.uniformSphereMeasure _)`, then with
probability at least `1 - 2 K / (3 d)` we have `(√(1 + 2 d³))⁻¹ ≤ |⟪ω k, u k⟫|` for all
`k : Fin K`. -/
theorem init_property_uniformSphere {d K : ℕ} (hd : 1 ≤ d)
    {u : Fin K → EuclideanSpace ℝ (Fin d)} (hu : ∀ k : Fin K, ‖u k‖ = 1) :
    1 - (2 * (K : ℝ)) / (3 * (d : ℝ)) ≤
      (MeasureTheory.Measure.pi fun _ : Fin K ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real
        {ω | ∀ k : Fin K,
          (Real.sqrt (1 + 2 * (d : ℝ) ^ 3))⁻¹ ≤
            |⟪(ω k : EuclideanSpace ℝ (Fin d)), u k⟫|} :=
  init_property_uniformSphere_adapted hd (fun k _ ↦ u k)
    (fun _ ↦ measurable_const) (fun k _ ↦ hu k)

/-! ### Perturbed Power Iteration Eigenvector Alignment -/

private theorem mul_sum_pow_sub_mul_pow (a b : ℝ) (n : ℕ) :
    (b - a) * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k = b ^ n - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ k ∈ Finset.range n, a ^ (n - k) * b ^ k =
        a * ∑ k ∈ Finset.range n, a ^ (n - 1 - k) * b ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [show n - k = n - 1 - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [hshift, mul_add, ← mul_assoc, mul_comm (b - a) a, mul_assoc, ih]; ring

/-- Exact unrolled recurrence for the inner product of `powerIterUnnorm M x₀ t` with an eigenvector
`aStar` of `MStar` when `M = MStar + H` and both `M` and `MStar` are symmetric (`IsHermitian`):
`⟪powerIterUnnorm M x₀ t, aStar⟫ = σStar ^ t * ⟪x₀, aStar⟫ +
  ∑ t' ∈ Finset.range t, σStar ^ (t - 1 - t') * ⟪powerIterUnnorm M x₀ t', H aStar⟫`. -/
theorem inner_powerIterUnnorm_perturbed_eigenvector {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hMStar : MStar.IsHermitian) (hdecomp : M = MStar + H)
    (x₀ : EuclideanSpace ℝ (Fin d)) {aStar : EuclideanSpace ℝ (Fin d)} {σStar : ℝ}
    (haStar : MStar.toEuclideanLin aStar = σStar • aStar) (t : ℕ) :
    ⟪powerIterUnnorm M x₀ t, aStar⟫ =
      σStar ^ t * ⟪x₀, aStar⟫ +
        ∑ t' ∈ Finset.range t,
          σStar ^ (t - 1 - t') * ⟪powerIterUnnorm M x₀ t', H.toEuclideanLin aStar⟫ := by
  have hH : H.IsHermitian := by rw [eq_sub_of_add_eq' hdecomp.symm]; exact hM.sub hMStar
  have hSymmMStar : MStar.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hMStar
  have hSymmH : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hlin : M.toEuclideanLin = MStar.toEuclideanLin + H.toEuclideanLin := by
    rw [hdecomp, map_add]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [powerIterUnnorm_succ, hlin, LinearMap.add_apply, inner_add_left,
      hSymmMStar _ aStar, haStar, inner_smul_right, hSymmH _ aStar, ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsum_mul :
        σStar * (∑ t' ∈ Finset.range t,
          σStar ^ (t - 1 - t') * ⟪powerIterUnnorm M x₀ t', H.toEuclideanLin aStar⟫) =
          ∑ t' ∈ Finset.range t,
            σStar ^ (t - t') * ⟪powerIterUnnorm M x₀ t', H.toEuclideanLin aStar⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t' ht' ↦ by
        rw [show t - t' = t - 1 - t' + 1 by have := Finset.mem_range.mp ht'; omega, pow_succ']; ring
    rw [mul_add, hsum_mul, ← mul_assoc, ← pow_succ']; ring

/-- Perturbed power iteration alignment bound along a unit eigenvector `aStar` of `MStar`: if
`M = MStar + H` with both `M` and `MStar` symmetric, `a₁` is a unit eigenvector of `M` with
eigenvalue `σ₁` satisfying `spectralNorm M ≤ σ₁`, `MStar aStar = σStar • aStar` with `‖aStar‖ = 1`,
`0 ≤ σStar`, `σStar < σ₁`, `0 < c₀`, `c₀⁻¹ ≤ |⟪x₀, a₁⟫|`, and `‖x₀‖ ≤ 1`, then
`|⟪powerIter M x₀ t, aStar⟫| ≤ c₀ * ((σStar / σ₁) ^ t + (1 / (σ₁ - σStar)) * ‖H aStar‖)`. -/
theorem abs_inner_powerIter_perturbed_eigenvector_le {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hMStar : MStar.IsHermitian) (hdecomp : M = MStar + H)
    {x₀ a₁ aStar : EuclideanSpace ℝ (Fin d)} {σ₁ σStar c₀ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (hnorm₁ : ‖a₁‖ = 1) (hspec : spectralNorm M ≤ σ₁)
    (haStar : MStar.toEuclideanLin aStar = σStar • aStar) (hnormStar : ‖aStar‖ = 1)
    (hσStar : 0 ≤ σStar) (hlt : σStar < σ₁)
    (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a₁⟫|) (hx₀ : ‖x₀‖ ≤ 1) (t : ℕ) :
    |⟪powerIter M x₀ t, aStar⟫| ≤
      c₀ * ((σStar / σ₁) ^ t + (1 / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖) := by
  have hσ₁ : 0 < σ₁ := hσStar.trans_lt hlt
  have hsub_pos : 0 < σ₁ - σStar := sub_pos.mpr hlt
  have hinner_star : |⟪x₀, aStar⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm x₀ aStar; rw [hnormStar, mul_one] at h; exact h.trans hx₀
  have hinner_1 : |⟪x₀, a₁⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm x₀ a₁; rw [hnorm₁, mul_one] at h; exact h.trans hx₀
  rcases t with _ | t
  · simp only [powerIter_zero, pow_zero]
    have hc₀_ge_one : 1 ≤ c₀ := by
      simpa using (inv_le_comm₀ hc₀ zero_lt_one).mp (halign.trans hinner_1)
    have hnonneg : 0 ≤ (1 / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖ := by positivity
    nlinarith
  · rw [powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos M x₀ (by omega), inner_smul_left,
      RCLike.conj_to_real, abs_mul]
    have hnorm_ge : σ₁ ^ (t + 1) * c₀⁻¹ ≤ ‖powerIterUnnorm M x₀ (t + 1)‖ :=
      (mul_le_mul_of_nonneg_left halign (pow_nonneg hσ₁.le (t + 1))).trans
        (norm_powerIterUnnorm_ge_of_eigenvector hM x₀ ha₁ hnorm₁ hσ₁.le (t + 1))
    have hlow_pos : 0 < σ₁ ^ (t + 1) * c₀⁻¹ := mul_pos (pow_pos hσ₁ (t + 1)) (inv_pos.mpr hc₀)
    rw [abs_of_pos (inv_pos.mpr (hlow_pos.trans_le hnorm_ge))]
    have hsum_geom :
        ∑ t' ∈ Finset.range (t + 1), σStar ^ (t - t') * σ₁ ^ t' ≤
          σ₁ ^ (t + 1) / (σ₁ - σStar) := by
      rw [le_div_iff₀ hsub_pos, mul_comm]
      have htel := mul_sum_pow_sub_mul_pow σStar σ₁ (t + 1)
      simp only [Nat.add_sub_cancel] at htel
      linarith [pow_nonneg hσStar (t + 1)]
    have hnum_le :
        |⟪powerIterUnnorm M x₀ (t + 1), aStar⟫| ≤
          σStar ^ (t + 1) + (σ₁ ^ (t + 1) / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖ := by
      rw [inner_powerIterUnnorm_perturbed_eigenvector hM hMStar hdecomp x₀ haStar (t + 1)]
      simp only [Nat.add_sub_cancel]
      have hhead : |σStar ^ (t + 1) * ⟪x₀, aStar⟫| ≤ σStar ^ (t + 1) := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hσStar (t + 1))]
        exact mul_le_of_le_one_right (pow_nonneg hσStar (t + 1)) hinner_star
      have htail :
          |∑ t' ∈ Finset.range (t + 1),
              σStar ^ (t - t') * ⟪powerIterUnnorm M x₀ t', H.toEuclideanLin aStar⟫| ≤
            (∑ t' ∈ Finset.range (t + 1), σStar ^ (t - t') * σ₁ ^ t') *
              ‖H.toEuclideanLin aStar‖ := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t' _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hσStar (t - t')), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hσStar (t - t'))
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_powerIterUnnorm_le_spectralNorm_pow M x₀ t').trans
          ((mul_le_mul (pow_le_pow_left₀ (spectralNorm_nonneg M) hspec t') hx₀
            (norm_nonneg x₀) (pow_nonneg hσ₁.le t')).trans_eq (mul_one _))
      exact (abs_add_le _ _).trans (add_le_add hhead
        (htail.trans (mul_le_mul_of_nonneg_right hsum_geom (norm_nonneg _))))
    calc ‖powerIterUnnorm M x₀ (t + 1)‖⁻¹ * |⟪powerIterUnnorm M x₀ (t + 1), aStar⟫|
        ≤ (σ₁ ^ (t + 1) * c₀⁻¹)⁻¹ *
            (σStar ^ (t + 1) + (σ₁ ^ (t + 1) / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖) :=
          mul_le_mul (inv_anti₀ hlow_pos hnorm_ge) hnum_le (abs_nonneg _) (by positivity)
      _ = c₀ * ((σStar / σ₁) ^ (t + 1) + (1 / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖) := by
          rw [div_pow]; field_simp [hσ₁.ne', hc₀.ne', hsub_pos.ne']

/-- When additionally `1 ≤ σStar`, the perturbed power iteration bound also holds with `σStar` in
the numerator of the perturbation fraction `(σStar / (σ₁ - σStar)) * ‖H aStar‖`. -/
theorem abs_inner_powerIter_perturbed_eigenvector_le_of_one_le {d : ℕ}
    {M MStar H : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (hMStar : MStar.IsHermitian) (hdecomp : M = MStar + H)
    {x₀ a₁ aStar : EuclideanSpace ℝ (Fin d)} {σ₁ σStar c₀ : ℝ}
    (ha₁ : M.toEuclideanLin a₁ = σ₁ • a₁) (hnorm₁ : ‖a₁‖ = 1) (hspec : spectralNorm M ≤ σ₁)
    (haStar : MStar.toEuclideanLin aStar = σStar • aStar) (hnormStar : ‖aStar‖ = 1)
    (hσStar_one : 1 ≤ σStar) (hlt : σStar < σ₁)
    (hc₀ : 0 < c₀) (halign : c₀⁻¹ ≤ |⟪x₀, a₁⟫|) (hx₀ : ‖x₀‖ ≤ 1) (t : ℕ) :
    |⟪powerIter M x₀ t, aStar⟫| ≤
      c₀ * ((σStar / σ₁) ^ t + (σStar / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖) := by
  refine (abs_inner_powerIter_perturbed_eigenvector_le hM hMStar hdecomp ha₁ hnorm₁ hspec haStar
    hnormStar (zero_le_one.trans hσStar_one) hlt hc₀ halign hx₀ t).trans ?_
  have hterm : (1 / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖ ≤
      (σStar / (σ₁ - σStar)) * ‖H.toEuclideanLin aStar‖ :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hσStar_one (sub_pos.mpr hlt).le) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) hc₀.le

/-- Rational `3 × 3` counterexample showing that when `0 < σ_j* < 1` (as holds for every non-top
eigenvalue `j ≥ 2` under `SpectrumSetup`), inserting an extra factor of `σ_j*` in the numerator of
the perturbation term `(σ_j* / (σ₁ - σ_j*)) * ‖H a_j*‖` violates the perturbed power iteration bound
at `t = 1`. -/
theorem counterexample_pw_mat_perturb_extra_sigmaStar_factor :
    ∃ (S : SpectrumSetup 3) (M H : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian)
      (a : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
      (σ : Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3)) (c₀ : ℝ),
      M = S.sigma + H ∧
        StrictAnti σ ∧
        (∀ j : Fin 3, 0 < σ j) ∧
        (∀ j : Fin 3, M.toEuclideanLin (a j) = σ j • a j) ∧
        sortedEigenvalue hM = σ ∧
        spectralNorm M ≤ σ 0 ∧
        S.lamStar 1 < σ 0 ∧
        S.lamStar 1 = 1 / 100 ∧
        ‖x₀‖ = 1 ∧
        0 < c₀ ∧
        c₀⁻¹ ≤ |⟪x₀, a 0⟫| ∧
        c₀ * ((S.lamStar 1 / σ 0) ^ 1 +
            (S.lamStar 1 / (σ 0 - S.lamStar 1)) * ‖H.toEuclideanLin (S.uStar 1)‖) <
          |⟪powerIter M x₀ 1, S.uStar 1⟫| := by
  let e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  let lamStar : Fin 3 → ℝ := ![1, (1 / 100 : ℝ), (1 / 200 : ℝ)]
  let S : SpectrumSetup 3 :=
    { sigma := ∑ j : Fin 3, lamStar j • rankOne (e j) (e j)
      isHermitian_sigma := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, transpose_rankOne]
      lamStar := lamStar
      uStar := e
      sigma_eq_sum := rfl
      lamStar_zero := fun _ ↦ rfl
      strictAnti_lamStar := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [lamStar]
      lamStar_pos := fun j ↦ by fin_cases j <;> norm_num [lamStar] }
  let u₀ : EuclideanSpace ℝ (Fin 3) := (12 / 13 : ℝ) • e 0 + (5 / 13 : ℝ) • e 1
  let u₁ : EuclideanSpace ℝ (Fin 3) := (-5 / 13 : ℝ) • e 0 + (12 / 13 : ℝ) • e 1
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₀, u₁, e 2]
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := e.orthonormal.1
  have he_orth : ∀ {i j : Fin 3}, i ≠ j → ⟪e i, e j⟫ = 0 := fun h ↦ e.orthonormal.2 h
  have hinner_lc (a b : ℝ) (j : Fin 3) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
      ⟪a • e 0 + b • e 1, e j⟫ = 0 := by
    simp [inner_add_left, inner_smul_left, he_orth hj0.symm, he_orth hj1.symm]
  have hunit_lc {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • e 0 + b • e 1‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_norm 0, he_norm 1,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
    nlinarith [sq_abs a, sq_abs b]
  have hu₀₁ : ⟪u₀, u₁⟫ = 0 := by
    simp [u₀, u₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      he_norm 0, he_norm 1, he_orth (by decide : (0 : Fin 3) ≠ 1),
      he_orth (by decide : (1 : Fin 3) ≠ 0)]
    norm_num
  have hu₀₂ := hinner_lc (12 / 13) (5 / 13) 2 (by decide) (by decide)
  have hu₁₂ := hinner_lc (-5 / 13) (12 / 13) 2 (by decide) (by decide)
  have hv_orth : Orthonormal ℝ ((Set.univ : Set (Fin 3)).domRestrict v) := by
    refine ⟨fun ⟨i, _⟩ ↦ ?_, fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ ?_⟩
    · match i with
      | ⟨0, _⟩ => exact hunit_lc (by norm_num)
      | ⟨1, _⟩ => exact hunit_lc (by norm_num)
      | ⟨2, _⟩ => exact he_norm 2
    · have hij' : i ≠ j := fun h ↦ hij (Subtype.ext h)
      match i, j with
      | ⟨0, _⟩, ⟨1, _⟩ => exact hu₀₁
      | ⟨1, _⟩, ⟨0, _⟩ => exact (real_inner_comm u₀ u₁).trans hu₀₁
      | ⟨0, _⟩, ⟨2, _⟩ => exact hu₀₂
      | ⟨2, _⟩, ⟨0, _⟩ => exact (real_inner_comm u₀ (e 2)).trans hu₀₂
      | ⟨1, _⟩, ⟨2, _⟩ => exact hu₁₂
      | ⟨2, _⟩, ⟨1, _⟩ => exact (real_inner_comm u₁ (e 2)).trans hu₁₂
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hij'
  obtain ⟨a, ha⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (ι := Fin 3)
    (E := EuclideanSpace ℝ (Fin 3)) (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin 3)) hv_orth
  have ha0 : a 0 = u₀ := ha 0 (Set.mem_univ 0)
  have ha1 : a 1 = u₁ := ha 1 (Set.mem_univ 1)
  have ha2 : a 2 = e 2 := ha 2 (Set.mem_univ 2)
  let σ : Fin 3 → ℝ := ![1, (1 / 10 : ℝ), (1 / 20 : ℝ)]
  let M : Matrix (Fin 3) (Fin 3) ℝ := ∑ j : Fin 3, σ j • rankOne (a j) (a j)
  let H : Matrix (Fin 3) (Fin 3) ℝ := M - S.sigma
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, transpose_rankOne]
  have hσ_anti : StrictAnti σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [σ]
  have hσ_pos : ∀ j : Fin 3, 0 < σ j := fun j ↦ by fin_cases j <;> norm_num [σ]
  have heig : ∀ j : Fin 3, M.toEuclideanLin (a j) = σ j • a j := fun j ↦ by
    rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [a.orthonormal.1 j]
    · intro i _ hij; simp [a.orthonormal.2 hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsorted : sortedEigenvalue hM = σ :=
    sortedEigenvalue_eq_of_eigenbasis hM a hσ_anti.antitone heig
  have hspec : spectralNorm M ≤ σ 0 := by
    refine spectralNorm_le_of_forall_norm_toEuclideanLin_le (hσ_pos 0).le fun w ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hσ_pos 0).le (norm_nonneg w))).mp ?_
    have hw_sq := norm_sq_powerIterUnnorm_eq_sum M a σ heig w 1
    simp only [powerIterUnnorm_succ, powerIterUnnorm_zero, pow_one] at hw_sq
    rw [hw_sq, mul_pow, ← a.sum_sq_norm_inner_right w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hσ_pos j).le (hσ_anti.antitone (Fin.zero_le j)) 2) (sq_nonneg _)
  let x₀ : EuclideanSpace ℝ (Fin 3) := e 0
  let c₀ : ℝ := 13 / 12
  have hx₀_norm : ‖x₀‖ = 1 := he_norm 0
  have hx₀_a0 : ⟪x₀, a 0⟫ = 12 / 13 := by
    simp [x₀, ha0, u₀, inner_add_right, inner_smul_right, he_norm 0,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
  have hx₀_a1 : ⟪x₀, a 1⟫ = -5 / 13 := by
    simp [x₀, ha1, u₁, inner_add_right, inner_smul_right, he_norm 0,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
  have hx₀_a2 : ⟪x₀, a 2⟫ = 0 := by simp [x₀, ha2, he_orth (by decide : (0 : Fin 3) ≠ 2)]
  have halign : c₀⁻¹ ≤ |⟪x₀, a 0⟫| := by rw [hx₀_a0]; norm_num [c₀]
  have hnorm_x1_le : ‖powerIterUnnorm M x₀ 1‖ ≤ 1 := by
    have h := (norm_powerIterUnnorm_le_spectralNorm_pow M x₀ 1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (spectralNorm_nonneg M) hspec 1)
        (norm_nonneg x₀))
    rwa [pow_one, hx₀_norm, mul_one, show σ 0 = 1 by rfl] at h
  have hnorm_x1_pos : 0 < ‖powerIterUnnorm M x₀ 1‖ := by
    have h := norm_powerIterUnnorm_ge_of_eigenvector hM x₀ (heig 0) (a.orthonormal.1 0)
      (hσ_pos 0).le 1
    rw [hx₀_a0] at h; exact (by norm_num [σ] : 0 < σ 0 ^ 1 * |(12 / 13 : ℝ)|).trans_le h
  have hinner_x1_e1 : ⟪powerIterUnnorm M x₀ 1, e 1⟫ = 54 / 169 := by
    rw [powerIterUnnorm_eq_sum_of_eigenbasis M a σ heig x₀ 1, Fin.sum_univ_three,
      hx₀_a0, hx₀_a1, hx₀_a2]
    simp [σ, ha0, ha1, u₀, u₁, inner_add_left, inner_smul_left, he_norm 1,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  have hp1_ge : (54 / 169 : ℝ) ≤ |⟪powerIter M x₀ 1, S.uStar 1⟫| := by
    change (54 / 169 : ℝ) ≤ |⟪powerIter M x₀ 1, e 1⟫|
    rw [powerIter_eq_norm_inv_smul_powerIterUnnorm M hx₀_norm 1, inner_smul_left,
      RCLike.conj_to_real, hinner_x1_e1, abs_mul, abs_of_pos (inv_pos.mpr hnorm_x1_pos)]
    have hinv_ge : (1 : ℝ) ≤ ‖powerIterUnnorm M x₀ 1‖⁻¹ :=
      (one_le_inv₀ hnorm_x1_pos).mpr hnorm_x1_le
    rw [show |(54 / 169 : ℝ)| = 54 / 169 by norm_num]; nlinarith
  have hHe1_le : ‖H.toEuclideanLin (S.uStar 1)‖ ≤ 101 / 100 := by
    change ‖(M - S.sigma).toEuclideanLin (e 1)‖ ≤ 101 / 100
    rw [map_sub, LinearMap.sub_apply]
    have hMe1 : ‖M.toEuclideanLin (e 1)‖ ≤ 1 := by
      have h := (norm_toEuclideanLin_le_spectralNorm M (e 1)).trans
        (mul_le_mul_of_nonneg_right hspec (norm_nonneg _))
      rwa [he_norm 1, mul_one, show σ 0 = 1 by rfl] at h
    have hSe1 : ‖S.sigma.toEuclideanLin (e 1)‖ = 1 / 100 := by
      rw [S.toEuclideanLin_sigma_uStar 1, norm_smul, Real.norm_eq_abs, he_norm 1]
      norm_num [S, lamStar]
    linarith [norm_sub_le (M.toEuclideanLin (e 1)) (S.sigma.toEuclideanLin (e 1))]
  refine ⟨S, M, H, hM, a, σ, x₀, c₀, (add_sub_cancel S.sigma M).symm, hσ_anti, hσ_pos, heig,
    hsorted, hspec, by norm_num [S, lamStar, σ], by norm_num [S, lamStar],
    hx₀_norm, by norm_num [c₀], halign, ?_⟩
  change c₀ * (((1 / 100 : ℝ) / 1) ^ 1 +
      ((1 / 100 : ℝ) / (1 - 1 / 100)) * ‖H.toEuclideanLin (S.uStar 1)‖) < _
  nlinarith

end Papers.arxiv_2310_04283
