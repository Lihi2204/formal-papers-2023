module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v3), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Algebraic Resolvent, Spectral Norm, and Eigenvalue Perturbation Bounds

Algebraic resolvent identities, pointwise `condLmmse - mapVaeEstimator` decompositions,
Weyl eigenvalue perturbation bounds, and exact spectral operator norms for regularized PSD
covariances in `arXiv:2307.05352v3`.

## Main declarations

- `Papers.arxiv_2307_05352.posDef_add_sq_smul_one`,
  `Papers.arxiv_2307_05352.push_through_cov_resolvent`,
  `Papers.arxiv_2307_05352.resolvent_diff_identity`,
  `Papers.arxiv_2307_05352.wienerGain_decomposition`,
  `Papers.arxiv_2307_05352.condLmmse_sub_mapVaeEstimator_eq`,
  `Papers.arxiv_2307_05352.residual_condLmmse_eq`: algebraic resolvent, Wiener-gain
  decomposition, and pointwise MAP-VAE error identities.
- `Papers.arxiv_2307_05352.smallestEigenvalue_nonneg`,
  `Papers.arxiv_2307_05352.smallestEigenvalue_lipschitz`,
  `Papers.arxiv_2307_05352.l2_opNorm_gamma_inv_eq`,
  `Papers.arxiv_2307_05352.l2_opNorm_gamma_inv_le`,
  `Papers.arxiv_2307_05352.l2_opNorm_one_sub_gamma_inv_mul`: eigenvalue bounds and exact
  spectral operator norms for regularized positive semidefinite covariances.

## Source correspondence

- `content/app.tex` (`\label{eq:push_through}`–`\label{eq:bound_spectral_norm}`, lines 180–250).
- `content/model.tex`, `arXiv:2307.05352v3`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open TauCeti
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### 1. Algebraic Resolvent and Pointwise Error Identities -/

/-- Regularizing a positive semidefinite complex matrix by `(ς ^ 2 : ℂ) • 1` with `0 < ς` yields a
strictly positive definite matrix. -/
theorem posDef_add_sq_smul_one {ι : Type*} [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
  have hsmul : (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) = (ς ^ 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul]
  exact Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul (sq_pos_of_pos hς))

/-- Push-through identity `C * (C + ς² 1)⁻¹ = (C + ς² 1)⁻¹ * C` for positive semidefinite `C` and
`0 < ς` (`eq:push_through`). -/
theorem push_through_cov_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    C * (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * C := by
  set M : Matrix ι ι ℂ := C + (ς ^ 2 : ℂ) • 1
  have hM : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (posDef_add_sq_smul_one hC hς).isUnit
  have hcomm : C * M = M * C := by
    simp [M, mul_add, add_mul]
  calc
    C * M⁻¹ = M⁻¹ * M * (C * M⁻¹) := by rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
    _ = M⁻¹ * (M * C) * M⁻¹ := by simp [Matrix.mul_assoc]
    _ = M⁻¹ * (C * M) * M⁻¹ := by rw [hcomm]
    _ = M⁻¹ * C * (M * M⁻¹) := by simp [Matrix.mul_assoc]
    _ = M⁻¹ * C := by rw [Matrix.mul_nonsing_inv _ hM, Matrix.mul_one]

/-- Second resolvent / matrix-inversion difference identity
`(Γ + Ψ)⁻¹ = Γ⁻¹ - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹` for `Γ = C₀ + ς² 1` and `Ψ = C - C₀`
(`eq:matrix_inversion_lemma`). -/
theorem resolvent_diff_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C C₀ : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC₀ : C₀.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    let Γ : Matrix ι ι ℂ := C₀ + (ς ^ 2 : ℂ) • 1
    let Ψ : Matrix ι ι ℂ := C - C₀
    (Γ + Ψ)⁻¹ = Γ⁻¹ - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹ := by
  intro Γ Ψ
  have hΓ : IsUnit Γ.det :=
    (Matrix.isUnit_iff_isUnit_det Γ).mp (posDef_add_sq_smul_one hC₀ hς).isUnit
  have hΓΨ_eq : Γ + Ψ = C + (ς ^ 2 : ℂ) • 1 := by
    dsimp [Γ, Ψ]
    abel
  have hΓΨ : IsUnit (Γ + Ψ).det :=
    (Matrix.isUnit_iff_isUnit_det (Γ + Ψ)).mp (hΓΨ_eq ▸ (posDef_add_sq_smul_one hC hς).isUnit)
  calc
    (Γ + Ψ)⁻¹ = Γ⁻¹ * Γ * (Γ + Ψ)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hΓ, Matrix.one_mul]
    _ = Γ⁻¹ * ((Γ + Ψ) - Ψ) * (Γ + Ψ)⁻¹ := by rw [add_sub_cancel_right]
    _ = Γ⁻¹ * ((Γ + Ψ) * (Γ + Ψ)⁻¹) - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹ := by
      rw [mul_sub, sub_mul, Matrix.mul_assoc]
    _ = Γ⁻¹ - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hΓΨ, Matrix.mul_one]

/-- Algebraic decomposition of the decorrelated Wiener gain `C (C + ς² 1)⁻¹` around a reference
covariance `C₀` with `Γ = C₀ + ς² 1` and `Ψ = C - C₀` (`content/app.tex:208`). -/
theorem wienerGain_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C C₀ : Matrix ι ι ℂ} (hC : C.PosSemidef) (hC₀ : C₀.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    let Γ : Matrix ι ι ℂ := C₀ + (ς ^ 2 : ℂ) • 1
    let Ψ : Matrix ι ι ℂ := C - C₀
    C * (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ =
      Γ⁻¹ * C₀ + Γ⁻¹ * Ψ * (1 - (Γ + Ψ)⁻¹ * C) := by
  intro Γ Ψ
  have hΓΨ_eq : Γ + Ψ = C + (ς ^ 2 : ℂ) • 1 := by
    dsimp [Γ, Ψ]
    abel
  have hC_eq : C = C₀ + Ψ := (add_sub_cancel C₀ C).symm
  have hres : (Γ + Ψ)⁻¹ = Γ⁻¹ - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹ := resolvent_diff_identity hC hC₀ hς
  calc
    C * (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = (Γ + Ψ)⁻¹ * C := by
      rw [push_through_cov_resolvent hC hς, hΓΨ_eq]
    _ = (Γ⁻¹ - Γ⁻¹ * Ψ * (Γ + Ψ)⁻¹) * C := by conv_lhs => rw [hres]
    _ = Γ⁻¹ * C - (Γ⁻¹ * Ψ) * ((Γ + Ψ)⁻¹ * C) := by rw [sub_mul, Matrix.mul_assoc]
    _ = Γ⁻¹ * C₀ + Γ⁻¹ * Ψ - (Γ⁻¹ * Ψ) * ((Γ + Ψ)⁻¹ * C) := by
      nth_rw 1 [hC_eq]
      rw [mul_add]
    _ = Γ⁻¹ * C₀ + Γ⁻¹ * Ψ * (1 - (Γ + Ψ)⁻¹ * C) := by
      conv_rhs => rw [Matrix.mul_sub, Matrix.mul_one, ← add_sub_assoc]

/-- Pointwise decomposition of `condLmmse - mapVaeEstimator` for `A = 1` and isotropic noise
covariance `(ς ^ 2 : ℂ) • 1` (`eq:cme_in_vae`). -/
theorem condLmmse_sub_mapVaeEstimator_eq {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ)
    {ς : ℝ} (hς : 0 < ς) (hf₂ : ∀ a, (f₂ a).PosSemidef)
    (z : EuclideanSpace ℝ κ) (y : EuclideanSpace ℂ ι) :
    let Γ : Matrix ι ι ℂ := f₂ (μ_φ y) + (ς ^ 2 : ℂ) • 1
    let Ψ : Matrix ι ι ℂ := f₂ z - f₂ (μ_φ y)
    condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) z y - mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) y =
      WithLp.toLp 2 (((1 - Γ⁻¹ * f₂ (μ_φ y)) *ᵥ ((f₁ z).ofLp - (f₁ (μ_φ y)).ofLp)) +
        (Γ⁻¹ * Ψ * (1 - (Γ + Ψ)⁻¹ * f₂ z)) *ᵥ (y.ofLp - (f₁ z).ofLp)) := by
  intro Γ Ψ
  apply (EuclideanSpace.equiv ι ℂ).injective
  change (condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) z y -
      mapVaeEstimator f₁ f₂ μ_φ 1 ((ς ^ 2 : ℂ) • 1) y).ofLp =
    ((1 - Γ⁻¹ * f₂ (μ_φ y)) *ᵥ ((f₁ z).ofLp - (f₁ (μ_φ y)).ofLp)) +
      (Γ⁻¹ * Ψ * (1 - (Γ + Ψ)⁻¹ * f₂ z)) *ᵥ (y.ofLp - (f₁ z).ofLp)
  have hw : f₂ z * (f₂ z + (ς ^ 2 : ℂ) • 1)⁻¹ =
      Γ⁻¹ * f₂ (μ_φ y) + Γ⁻¹ * Ψ * (1 - (Γ + Ψ)⁻¹ * f₂ z) :=
    wienerGain_decomposition (hf₂ z) (hf₂ (μ_φ y)) hς
  have hp : f₂ (μ_φ y) * Γ⁻¹ = Γ⁻¹ * f₂ (μ_φ y) :=
    push_through_cov_resolvent (hf₂ (μ_φ y)) hς
  rw [WithLp.ofLp_sub, condLmmse_ofLp, mapVaeEstimator_ofLp, condLmmseGain_def, condLmmseGain_def]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mulVec]
  change (f₁ z).ofLp + (f₂ z * (f₂ z + (ς ^ 2 : ℂ) • 1)⁻¹) *ᵥ (y.ofLp - (f₁ z).ofLp) -
      ((f₁ (μ_φ y)).ofLp + (f₂ (μ_φ y) * Γ⁻¹) *ᵥ (y.ofLp - (f₁ (μ_φ y)).ofLp)) = _
  rw [hw, hp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_sub (Γ⁻¹ * f₂ (μ_φ y)), Matrix.mulVec_sub (Γ⁻¹ * f₂ (μ_φ y)),
    Matrix.mulVec_sub (Γ⁻¹ * f₂ (μ_φ y))]
  abel

/-- Pointwise residual identity `(1 - (Γ + Ψ)⁻¹ * f₂ z) *ᵥ (y - f₁ z) = y - condLmmse ...`
(`eq:bound_exp_sigma`). -/
theorem residual_condLmmse_eq {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ι → EuclideanSpace ℝ κ)
    {ς : ℝ} (hς : 0 < ς) (hf₂ : ∀ a, (f₂ a).PosSemidef)
    (z : EuclideanSpace ℝ κ) (y : EuclideanSpace ℂ ι) :
    let Γ : Matrix ι ι ℂ := f₂ (μ_φ y) + (ς ^ 2 : ℂ) • 1
    let Ψ : Matrix ι ι ℂ := f₂ z - f₂ (μ_φ y)
    WithLp.toLp 2 ((1 - (Γ + Ψ)⁻¹ * f₂ z) *ᵥ (y.ofLp - (f₁ z).ofLp)) =
      y - condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) z y := by
  intro Γ Ψ
  have hΓΨ : Γ + Ψ = f₂ z + (ς ^ 2 : ℂ) • 1 := by
    dsimp [Γ, Ψ]
    abel
  apply (EuclideanSpace.equiv ι ℂ).injective
  change (1 - (Γ + Ψ)⁻¹ * f₂ z) *ᵥ (y.ofLp - (f₁ z).ofLp) =
    (y - condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) z y).ofLp
  rw [WithLp.ofLp_sub, condLmmse_ofLp, condLmmseGain_def]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mulVec]
  rw [hΓΨ, ← push_through_cov_resolvent (hf₂ z) hς, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-! ### 2. Spectral Norm and Eigenvalue Bounds -/

/-- The smallest eigenvalue of a positive semidefinite Hermitian matrix is nonnegative. -/
theorem smallestEigenvalue_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosSemidef) :
    0 ≤ smallestEigenvalue C₀ hC₀.isHermitian := by
  rw [smallestEigenvalue_def]
  exact hC₀.eigenvalues₀_nonneg _

/-- Weyl perturbation inequality for `smallestEigenvalue` in the spectral operator norm. -/
theorem smallestEigenvalue_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |smallestEigenvalue A hA - smallestEigenvalue B hB| ≤ ‖A - B‖ := by
  rw [smallestEigenvalue_def, smallestEigenvalue_def]
  exact hA.abs_eigenvalues₀_sub_le_norm hB _

/-- Exact spectral operator norm of `(C₀ + (ς ^ 2 : ℂ) • 1)⁻¹` for positive semidefinite `C₀`
and `0 < ς` (`eq:bound_spectral_norm`). -/
theorem l2_opNorm_gamma_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    ‖(C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹‖ =
      1 / (smallestEigenvalue C₀ hC₀.isHermitian + ς ^ 2) := by
  let hH : C₀.IsHermitian := hC₀.isHermitian
  have hsub : C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) = C₀ - (-(ς ^ 2 : ℂ)) • 1 := by
    rw [neg_smul, sub_neg_eq_add]
  have hz : (-(ς ^ 2 : ℂ)) ∉ spectrum ℂ C₀ := by
    rw [spectrum.notMem_iff]
    have heq : algebraMap ℂ (Matrix ι ι ℂ) (-(ς ^ 2 : ℂ)) - C₀ =
        -(C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_smul]
      abel
    rw [heq]
    exact (posDef_add_sq_smul_one hC₀ hς).isUnit.neg
  rw [hsub, hH.l2_opNorm_inv_sub_smul_one hz]
  let kLast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hξ_pos : 0 < smallestEigenvalue C₀ hH + ς ^ 2 :=
    add_pos_of_nonneg_of_pos (smallestEigenvalue_nonneg hC₀) (sq_pos_of_pos hς)
  let g : ι → ℂ := fun j ↦ ((hH.eigenvalues j : ℂ) - -(ς ^ 2 : ℂ))⁻¹
  change ‖g‖ = 1 / (smallestEigenvalue C₀ hH + ς ^ 2)
  have hentry : ∀ j : ι, ‖g j‖ = 1 / (hH.eigenvalues j + ς ^ 2) := by
    intro j
    have hpos : 0 < hH.eigenvalues j + ς ^ 2 :=
      add_pos_of_nonneg_of_pos (hC₀.eigenvalues_nonneg j) (sq_pos_of_pos hς)
    have hcast : (hH.eigenvalues j : ℂ) - -(ς ^ 2 : ℂ) =
        ((hH.eigenvalues j + ς ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp [g]
    rw [hcast, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (div_nonneg zero_le_one hξ_pos.le)]
    intro j
    rw [hentry j]
    apply one_div_le_one_div_of_le hξ_pos
    apply add_le_add_left
    have hle_idx : e.symm j ≤ kLast := Nat.le_sub_one_of_lt (e.symm j).isLt
    calc
      smallestEigenvalue C₀ hH = hH.eigenvalues₀ kLast := smallestEigenvalue_def C₀ hH
      _ ≤ hH.eigenvalues₀ (e.symm j) := hH.eigenvalues₀_antitone hle_idx
      _ = hH.eigenvalues (e (e.symm j)) := (hH.eigenvalues_apply_equivOfCardEq (e.symm j)).symm
      _ = hH.eigenvalues j := by rw [e.apply_symm_apply]
  · calc
      1 / (smallestEigenvalue C₀ hH + ς ^ 2)
        = 1 / (hH.eigenvalues (e kLast) + ς ^ 2) := by
          rw [smallestEigenvalue_def, ← hH.eigenvalues_apply_equivOfCardEq kLast]
      _ = ‖g (e kLast)‖ := (hentry (e kLast)).symm
      _ ≤ ‖g‖ := norm_le_pi_norm g (e kLast)

/-- Spectral norm upper bound `‖(C₀ + (ς ^ 2 : ℂ) • 1)⁻¹‖ ≤ 1 / ς ^ 2` for positive semidefinite
`C₀` and `0 < ς` (`eq:bound_spectral_norm`). -/
theorem l2_opNorm_gamma_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    ‖(C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ 1 / ς ^ 2 := by
  rw [l2_opNorm_gamma_inv_eq hC₀ hς]
  exact one_div_le_one_div_of_le (sq_pos_of_pos hς)
    (le_add_of_nonneg_left (smallestEigenvalue_nonneg hC₀))

/-- Exact spectral operator norm `‖1 - (C₀ + ς² 1)⁻¹ * C₀‖ = ς² / (ξ_min(C₀) + ς²)` for positive
semidefinite `C₀` and `0 < ς` (`eq:bound_spectral_norm`). -/
theorem l2_opNorm_one_sub_gamma_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C₀ : Matrix ι ι ℂ} (hC₀ : C₀.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    ‖(1 : Matrix ι ι ℂ) - (C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ * C₀‖ =
      ς ^ 2 / (smallestEigenvalue C₀ hC₀.isHermitian + ς ^ 2) := by
  set Γ : Matrix ι ι ℂ := C₀ + (ς ^ 2 : ℂ) • 1
  have hΓ : IsUnit Γ.det :=
    (Matrix.isUnit_iff_isUnit_det Γ).mp (posDef_add_sq_smul_one hC₀ hς).isUnit
  have hid : (1 : Matrix ι ι ℂ) - Γ⁻¹ * C₀ = (ς ^ 2 : ℂ) • Γ⁻¹ := by
    have hmul : Γ⁻¹ * (C₀ + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) = 1 :=
      Matrix.nonsing_inv_mul Γ hΓ
    rw [mul_add, Matrix.mul_smul, Matrix.mul_one] at hmul
    exact sub_eq_of_eq_add' hmul.symm
  rw [hid, norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hς.le,
    l2_opNorm_gamma_inv_eq hC₀ hς, mul_one_div]

/-- Wiener gain spectral norm bound `‖C * (C + (ς ^ 2 : ℂ) • 1)⁻¹‖ ≤ 2`. -/
theorem l2_opNorm_wienerGain_le_two {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) {ς : ℝ} (hς : 0 < ς) :
    ‖C * (C + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ 2 := by
  set Γ : Matrix ι ι ℂ := C + (ς ^ 2 : ℂ) • 1
  rw [push_through_cov_resolvent hC hς]
  have hid : Γ⁻¹ * C = (1 : Matrix ι ι ℂ) - ((1 : Matrix ι ι ℂ) - Γ⁻¹ * C) := by abel
  rw [hid]
  have hle1 : ‖(1 : Matrix ι ι ℂ) - Γ⁻¹ * C‖ ≤ 1 := by
    rw [l2_opNorm_one_sub_gamma_inv_mul hC hς]
    have hξ : 0 ≤ smallestEigenvalue C hC.isHermitian := smallestEigenvalue_nonneg hC
    have hden : 0 < smallestEigenvalue C hC.isHermitian + ς ^ 2 :=
      add_pos_of_nonneg_of_pos hξ (sq_pos_of_pos hς)
    exact (div_le_one hden).mpr (le_add_of_nonneg_left hξ)
  exact (norm_sub_le _ _).trans (by linarith [Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℂ)])

/-- Linear growth bound on `condLmmse` for `A = 1` and isotropic noise `(ς ^ 2 : ℂ) • 1`. -/
theorem norm_condLmmse_one_le {κ ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f₁ : EuclideanSpace ℝ κ → EuclideanSpace ℂ ι)
    (f₂ : EuclideanSpace ℝ κ → Matrix ι ι ℂ)
    {ς : ℝ} (hς : 0 < ς) (hf₂ : ∀ a, (f₂ a).PosSemidef)
    (a : EuclideanSpace ℝ κ) (b : EuclideanSpace ℂ ι) :
    ‖condLmmse f₁ f₂ 1 ((ς ^ 2 : ℂ) • 1) a b‖ ≤ 3 * ‖f₁ a‖ + 2 * ‖b‖ := by
  rw [condLmmse_def, condLmmseGain_def]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mulVec]
  have hgain : ‖f₂ a * (f₂ a + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹‖ ≤ 2 :=
    l2_opNorm_wienerGain_le_two (hf₂ a) hς
  have hmv : ‖WithLp.toLp 2
      ((f₂ a * (f₂ a + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) *ᵥ (b.ofLp - (f₁ a).ofLp))‖ ≤
      2 * (‖b‖ + ‖f₁ a‖) := by
    have h1 := Matrix.l2_opNorm_mulVec
      (f₂ a * (f₂ a + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) (b - f₁ a)
    change ‖WithLp.toLp 2 ((f₂ a * (f₂ a + (ς ^ 2 : ℂ) • 1)⁻¹) *ᵥ (b - f₁ a).ofLp)‖ ≤ _ at h1
    rw [WithLp.ofLp_sub] at h1
    exact h1.trans (mul_le_mul hgain (norm_sub_le b (f₁ a)) (norm_nonneg _) (by positivity))
  calc
    ‖f₁ a + WithLp.toLp 2 ((f₂ a * (f₂ a + (ς ^ 2 : ℂ) • 1)⁻¹) *ᵥ (b.ofLp - (f₁ a).ofLp))‖
      ≤ ‖f₁ a‖ + ‖WithLp.toLp 2
          ((f₂ a * (f₂ a + (ς ^ 2 : ℂ) • 1)⁻¹) *ᵥ (b.ofLp - (f₁ a).ofLp))‖ := norm_add_le _ _
    _ ≤ ‖f₁ a‖ + 2 * (‖b‖ + ‖f₁ a‖) := add_le_add_right hmv _
    _ = 3 * ‖f₁ a‖ + 2 * ‖b‖ := by ring

/-- Hermitian symmetrization `(1/2) (M + Mᴴ)` used for continuous extension of `smallestEigenvalue`
to arbitrary complex square matrices. -/
def hermitianPart {ι : Type*} (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2⁻¹ : ℝ) • (M + Mᴴ)

theorem isHermitian_hermitianPart {ι : Type*} (M : Matrix ι ι ℂ) :
    (hermitianPart M).IsHermitian := by
  ext i j
  simp [hermitianPart, add_comm]

theorem hermitianPart_eq_self {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    hermitianPart M = M := by
  rw [hermitianPart, hM.eq, ← two_smul ℝ M, smul_smul]
  norm_num

/-- Continuity of `smallestEigenvalue (hermitianPart M)` on `Matrix ι ι ℂ`. -/
theorem continuous_smallestEigenvalue_hermitianPart {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Continuous (fun M : Matrix ι ι ℂ ↦
      smallestEigenvalue (hermitianPart M) (isHermitian_hermitianPart M)) := by
  refine continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {N} hMN ↦ ?_⟩
  rw [Real.dist_eq]
  have hlip := smallestEigenvalue_lipschitz (isHermitian_hermitianPart N)
    (isHermitian_hermitianPart M)
  have hnorm : ‖hermitianPart N - hermitianPart M‖ ≤ ‖N - M‖ := by
    have hsub : hermitianPart N - hermitianPart M =
        (2⁻¹ : ℝ) • ((N - M) + star (N - M)) := by
      dsimp [hermitianPart]
      rw [← smul_sub]
      congr 1
      ext i j
      simp [Matrix.star_apply]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (2⁻¹ : ℝ) * ‖(N - M) + star (N - M)‖
        ≤ (2⁻¹ : ℝ) * (‖N - M‖ + ‖star (N - M)‖) := by
          gcongr
          exact norm_add_le _ _
      _ = ‖N - M‖ := by
          rw [norm_star]
          ring
  exact (hlip.trans hnorm).trans_lt (by simpa [dist_eq_norm] using hMN)

end Papers.arxiv_2307_05352
