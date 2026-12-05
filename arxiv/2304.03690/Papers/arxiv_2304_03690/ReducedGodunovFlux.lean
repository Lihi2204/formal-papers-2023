module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.SpectralSplitting

/-!
# Reduced Godunov Numerical Fluxes for Two-Field Friedrichs' Systems

This module formalizes the block-structured Godunov numerical flux reduction for two-field
Friedrichs' PDE systems, the stabilization matrix formulas under both `(F.1)` and `(F.2)`, the
Appendix derivation eliminating the auxiliary Riemann state `σ*`, the closed-form specializations
to the elliptic and convection-diffusion models, and a counterexample showing non-invertibility
of the Schur Gram matrix under the literal range-intersection condition in dimension `d = 3`.

## Main declarations

### Block operators and numerical fluxes
* `twoFieldNormalOp`: block boundary flux matrix `[[0, B], [Bᵀ, C]]`, with
  `isHermitian_twoFieldNormalOp`, `twoFieldNormalOp_eq_sum`,
  `twoFieldNormalOp_ellipticBoundaryOp`, and `twoFieldNormalOp_convDiffBoundaryOp`.
* `twoFieldGodunovFlux`: full two-field Godunov upwind flux
  `twoFieldNormalOp B C *ᵥ (σ, u) + Mabs *ᵥ (σ - σ*, u - u*)` (with `_fromBlocks` evaluation).
* `twoFieldReducedFlux`: reduced two-field numerical flux depending only on `u*`.

### Stabilization matrices and Schur Gram invertibility
* `stabParamF1`: reduced stabilization matrix
  `-((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) + Muu` under `(F.1)`.
* `stabParamF2`: reduced stabilization matrix `Muu` under `(F.2)`.
* `posDef_conj_gram_of_mulVec_injective`,
  `isUnit_conj_gram_of_mulVec_injective`, and
  `nonsing_inv_mul_conj_gram_of_mulVec_injective`: positive definiteness and
  invertibility of `Φᵀ * Bᵀ * B * Φ` when `Function.Injective B.mulVec` and `IsUnit Φ`.

### Elimination of `σ*` and reduced flux equivalence
* `abs_uSigma_mulVec_sub_of_F1`: elimination of `Mus *ᵥ (σ - σ*)` in terms of
  `u - u*` under `(F1.a)`–`(F1.b)` and injectivity of `B`.
* `twoFieldReducedFlux_eq_godunovFlux_of_F1` and
  `twoFieldReducedFlux_eq_godunovFlux_of_F1_cfc_abs`: equivalence of the
  Godunov and reduced fluxes under `(F.1)`.
* `twoFieldReducedFlux_eq_godunovFlux_of_F2`,
  `twoFieldReducedFlux_eq_godunovFlux_of_F2_isHermitian`, and
  `twoFieldReducedFlux_eq_godunovFlux_of_F2_cfc_abs`: equivalence of the
  Godunov and reduced fluxes under `(F.2)`.

### Model specializations and non-invertibility witness
* `stabParamF2_elliptic`,
  `posDef_half_add_stabParamF2_elliptic`,
  `twoFieldReducedFlux_eq_godunovFlux_elliptic`,
  `ellipticRiemannAux`, `ellipticBoundaryOp_mulVec_riemannAux`,
  and `ellipticBoundaryOp_mulVec_riemannAux_eq_reduced`: verification of `(F.2)`,
  `τ = 1`, and explicit Riemann state `σ*` for the elliptic system on unit normals.
* `convDiffPhi`, `convDiffPsi`,
  `isUnit_convDiffPhi`,
  `mulVec_injective_replicateCol_of_dotProduct_eq_one`,
  `convDiff_F1a`, `convDiff_F1b`,
  `stabParamF1_convDiff`,
  `half_convDiff_add_stabParamF1_convDiff`,
  `posDef_half_convDiff_add_stabParamF1_convDiff`,
  `twoFieldReducedFlux_eq_godunovFlux_convDiff`,
  `convDiffRiemannAux`,
  `convDiffBoundaryOp_mulVec_riemannAux`,
  and `convDiffBoundaryOp_mulVec_riemannAux_eq_reduced`: verification of `(F.1)`,
  the closed-form identity `τ = (1 / 2) * (√(βn^2 + 4) - βn) • 1`, positivity `(1 / 2) C + τ > 0`,
  and explicit Riemann state `σ*` for convection-diffusion.
* `exists_not_isUnit_schurGram_of_inter_range_eq_bot`: counterexample in `d = 3`
  showing `Φᵀ * Bᵀ * B * Φ` need not be invertible under the literal range-intersection condition.

## Source correspondence

Corresponds to `arXiv:2304.03690`:
* `eq:Fds_two_upwind_flux`, `eq:Godunov_flux_eq`, `eq:Godunov_flux`, `lem:flux`,
  `eq:Fds_two_upwind_flux_reduced`, `itm:F1`, `itm:F1a`–`itm:F1c`, `itm:F2`,
  `eq:stabPar_F1`, `eq:stabPar_F2`: two-field Godunov flux reduction and stabilization formulas.
* Appendix `sec:proof_reduced_upwind` (`eq:flux1`–`eq:flux5`): algebraic elimination of `σ*`.
* Numerical model proofs (`eq:Fds_block_mat_elliptic`, `eq:Fds_block_mat_mixed`): elliptic `(F.2)`
  stabilization `τ = 1` and convection-diffusion `(F.1)` stabilization
  `τ = (1 / 2) (√(|β·n|^2 + 4) - β·n)`.

## Formalization Notes

* In `itm:F1c` and Appendix `sec:proof_reduced_upwind`, the paper assumes
  $\bigcap_{k=1}^d \mathrm{Range}(B_k) = \emptyset$ and $\mathcal{N}(B_k) = \{0\}$ for every $k$,
  asserting that this implies $\mathcal{N}(B) = \{0\}$ for $B = \sum_{k=1}^d n_k B_k$ and hence
  invertibility of $\Phi^T B^T B \Phi$. As recorded in `SpectralSplitting`, $\{0\}$ is intended
  instead of $\emptyset$, and for $d \ge 3$ even $\bigcap_{k=1}^d \mathrm{Range}(B_k) = \{0\}$
  with $\mathcal{N}(B_k) = \{0\}$ allows $B = 0$ for nonzero $n$, making $\Phi^T B^T B \Phi = 0$
  singular (`exists_not_isUnit_schurGram_of_inter_range_eq_bot`). Requiring
  `Function.Injective B.mulVec` (guaranteed by `JointlyInjectiveCol` via
  `ker_sum_smul_eq_bot_of_jointlyInjectiveCol`) restores positive definiteness and invertibility.
* In Appendix `sec:proof_reduced_upwind` (`eq:flux5`), the display prints
  $\mathcal{A}^{\sigma\sigma}(\sigma - \sigma^*) =
  -(\Phi^T B^T B \Phi)^{-1} \Phi^T B^T B (\Psi + I)$:
  the left-hand matrix block should be $\mathcal{A}^{u\sigma}$ (which multiplies $\sigma - \sigma^*$
  in the second block row of `eq:flux3`), and the right-hand side omits the vector factor
  $(u - u^*)$. Theorem `abs_uSigma_mulVec_sub_of_F1` formalizes the corrected identity.
-/

@[expose] public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### Block Operators and Numerical Fluxes -/

section BlockOperatorsAndFluxes

/-- Two-field normal boundary flux matrix `[[0, B], [Bᵀ, C]]` on `Fin mSigma ⊕ Fin mU`. -/
def twoFieldNormalOp {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ :=
  Matrix.fromBlocks 0 B Bᵀ C

/-- Definitional equation for `twoFieldNormalOp`. -/
theorem twoFieldNormalOp_def {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) :
    twoFieldNormalOp B C = Matrix.fromBlocks 0 B Bᵀ C :=
  rfl

@[simp]
theorem twoFieldNormalOp_toBlocks₁₁ {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) :
    (twoFieldNormalOp B C).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem twoFieldNormalOp_toBlocks₁₂ {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) :
    (twoFieldNormalOp B C).toBlocks₁₂ = B :=
  rfl

@[simp]
theorem twoFieldNormalOp_toBlocks₂₁ {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) :
    (twoFieldNormalOp B C).toBlocks₂₁ = Bᵀ :=
  rfl

@[simp]
theorem twoFieldNormalOp_toBlocks₂₂ {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) :
    (twoFieldNormalOp B C).toBlocks₂₂ = C :=
  rfl

@[simp]
theorem twoFieldNormalOp_mulVec {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    twoFieldNormalOp B C *ᵥ Sum.elim σ u = Sum.elim (B *ᵥ u) (Bᵀ *ᵥ σ + C *ᵥ u) := by
  rw [twoFieldNormalOp_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add]

/-- `twoFieldNormalOp B C` is Hermitian whenever `C` is Hermitian. -/
theorem isHermitian_twoFieldNormalOp {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    {C : Matrix (Fin mU) (Fin mU) ℝ} (hC : C.IsHermitian) :
    (twoFieldNormalOp B C).IsHermitian := by
  rw [Matrix.IsHermitian, twoFieldNormalOp_def, Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_zero,
    Matrix.transpose_transpose]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial C, hC.eq]

/-- Normal linear combination identity for `twoFieldNormalOp`. -/
theorem twoFieldNormalOp_eq_sum {d mSigma mU : ℕ} (n : Fin d → ℝ)
    (B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Fin d → Matrix (Fin mU) (Fin mU) ℝ) :
    twoFieldNormalOp (∑ k, n k • B k) (∑ k, n k • C k) =
      ∑ k, n k • Matrix.fromBlocks 0 (B k) (B k)ᵀ (C k) := by
  ext (i | i) (j | j)
  · simp [twoFieldNormalOp, Matrix.sum_apply]
  · simp [twoFieldNormalOp, Matrix.sum_apply]
  · simp [twoFieldNormalOp, Matrix.sum_apply]
  · simp [twoFieldNormalOp, Matrix.sum_apply]

/-- Identification of `ellipticBoundaryOp n` with `twoFieldNormalOp`. -/
theorem twoFieldNormalOp_ellipticBoundaryOp {d : ℕ} (n : Fin d → ℝ) :
    twoFieldNormalOp (Matrix.replicateCol (Fin 1) n) 0 = ellipticBoundaryOp n := by
  rw [twoFieldNormalOp_def, ellipticBoundaryOp_def, Matrix.transpose_replicateCol]

/-- Identification of `convDiffBoundaryOp n βn` with `twoFieldNormalOp`. -/
theorem twoFieldNormalOp_convDiffBoundaryOp {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    twoFieldNormalOp (Matrix.replicateCol (Fin 1) n) (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      convDiffBoundaryOp n βn := by
  rw [twoFieldNormalOp_def, convDiffBoundaryOp_def, Matrix.transpose_replicateCol]

/-- Full two-field Godunov upwind numerical flux `A *ᵥ (σ, u) + Mabs *ᵥ (σ - σ*, u - u*)`. -/
def twoFieldGodunovFlux {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (Mabs : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ)
    (σStar : Fin mSigma → ℝ) (uStar : Fin mU → ℝ) : Fin mSigma ⊕ Fin mU → ℝ :=
  twoFieldNormalOp B C *ᵥ Sum.elim σ u + Mabs *ᵥ Sum.elim (σ - σStar) (u - uStar)

/-- Definitional equation for `twoFieldGodunovFlux`. -/
theorem twoFieldGodunovFlux_def {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (Mabs : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ)
    (σStar : Fin mSigma → ℝ) (uStar : Fin mU → ℝ) :
    twoFieldGodunovFlux B C Mabs σ u σStar uStar =
      twoFieldNormalOp B C *ᵥ Sum.elim σ u + Mabs *ᵥ Sum.elim (σ - σStar) (u - uStar) :=
  rfl

@[simp]
theorem twoFieldGodunovFlux_inl {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (Mabs : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ)
    (σStar : Fin mSigma → ℝ) (uStar : Fin mU → ℝ) (i : Fin mSigma) :
    twoFieldGodunovFlux B C Mabs σ u σStar uStar (Sum.inl i) =
      (B *ᵥ u + Mabs.toBlocks₁₁ *ᵥ (σ - σStar) + Mabs.toBlocks₁₂ *ᵥ (u - uStar)) i := by
  rw [twoFieldGodunovFlux_def, Pi.add_apply, twoFieldNormalOp_mulVec, Sum.elim_inl]
  conv_lhs => rhs; rw [← Matrix.fromBlocks_toBlocks Mabs]
  rw [Matrix.fromBlocks_mulVec]
  simp [add_assoc]

@[simp]
theorem twoFieldGodunovFlux_inr {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (Mabs : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ)
    (σStar : Fin mSigma → ℝ) (uStar : Fin mU → ℝ) (j : Fin mU) :
    twoFieldGodunovFlux B C Mabs σ u σStar uStar (Sum.inr j) =
      (Bᵀ *ᵥ σ + C *ᵥ u + Mabs.toBlocks₂₁ *ᵥ (σ - σStar) + Mabs.toBlocks₂₂ *ᵥ (u - uStar)) j := by
  rw [twoFieldGodunovFlux_def, Pi.add_apply, twoFieldNormalOp_mulVec, Sum.elim_inr]
  conv_lhs => rhs; rw [← Matrix.fromBlocks_toBlocks Mabs]
  rw [Matrix.fromBlocks_mulVec]
  simp [add_assoc]

/-- Block-matrix evaluation of `twoFieldGodunovFlux`. -/
theorem twoFieldGodunovFlux_fromBlocks {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (Mss : Matrix (Fin mSigma) (Fin mSigma) ℝ) (Msu : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Mus : Matrix (Fin mU) (Fin mSigma) ℝ) (Muu : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ)
    (σStar : Fin mSigma → ℝ) (uStar : Fin mU → ℝ) :
    twoFieldGodunovFlux B C (Matrix.fromBlocks Mss Msu Mus Muu) σ u σStar uStar =
      Sum.elim (B *ᵥ u + Mss *ᵥ (σ - σStar) + Msu *ᵥ (u - uStar))
        (Bᵀ *ᵥ σ + C *ᵥ u + Mus *ᵥ (σ - σStar) + Muu *ᵥ (u - uStar)) := by
  ext (i | j)
  · simp
  · simp

/-- Reduced two-field upwind numerical flux depending only on `u*`. -/
def twoFieldReducedFlux {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (τ : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uStar : Fin mU → ℝ) : Fin mSigma ⊕ Fin mU → ℝ :=
  Sum.elim (B *ᵥ uStar) (Bᵀ *ᵥ σ + C *ᵥ u + τ *ᵥ (u - uStar))

/-- Definitional equation for `twoFieldReducedFlux`. -/
theorem twoFieldReducedFlux_def {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (τ : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uStar : Fin mU → ℝ) :
    twoFieldReducedFlux B C τ σ u uStar =
      Sum.elim (B *ᵥ uStar) (Bᵀ *ᵥ σ + C *ᵥ u + τ *ᵥ (u - uStar)) :=
  rfl

@[simp]
theorem twoFieldReducedFlux_inl {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (τ : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uStar : Fin mU → ℝ) (i : Fin mSigma) :
    twoFieldReducedFlux B C τ σ u uStar (Sum.inl i) = (B *ᵥ uStar) i :=
  rfl

@[simp]
theorem twoFieldReducedFlux_inr {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (C : Matrix (Fin mU) (Fin mU) ℝ) (τ : Matrix (Fin mU) (Fin mU) ℝ)
    (σ : Fin mSigma → ℝ) (u uStar : Fin mU → ℝ) (j : Fin mU) :
    twoFieldReducedFlux B C τ σ u uStar (Sum.inr j) =
      (Bᵀ *ᵥ σ + C *ᵥ u + τ *ᵥ (u - uStar)) j :=
  rfl

end BlockOperatorsAndFluxes

/-! ### Stabilization Matrices and Schur Gram Invertibility -/

section StabilizationAndSchur

/-- Stabilization parameter `T` for a two-field Friedrichs' system under assumption `(F.1)`:
`T = -((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) + Muu`. -/
def stabParamF1 {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (MabsUU Φ Ψ : Matrix (Fin mU) (Fin mU) ℝ) : Matrix (Fin mU) (Fin mU) ℝ :=
  -((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) + MabsUU

/-- Definitional equation for `stabParamF1`. -/
theorem stabParamF1_def {mSigma mU : ℕ} (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (MabsUU Φ Ψ : Matrix (Fin mU) (Fin mU) ℝ) :
    stabParamF1 B MabsUU Φ Ψ = -((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) + MabsUU :=
  rfl

/-- Stabilization parameter `T = Muu` for a two-field Friedrichs' system under `(F.2)`. -/
def stabParamF2 {mU : ℕ} (MabsUU : Matrix (Fin mU) (Fin mU) ℝ) : Matrix (Fin mU) (Fin mU) ℝ :=
  MabsUU

/-- Definitional equation for `stabParamF2`. -/
theorem stabParamF2_def {mU : ℕ} (MabsUU : Matrix (Fin mU) (Fin mU) ℝ) :
    stabParamF2 MabsUU = MabsUU :=
  rfl

/-- If `B` has injective `mulVec` and `Φ` is invertible, then the Schur Gram matrix
`Φᵀ * Bᵀ * B * Φ` is positive definite. -/
theorem posDef_conj_gram_of_mulVec_injective {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {Φ : Matrix (Fin mU) (Fin mU) ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ) :
    (Φᵀ * Bᵀ * B * Φ).PosDef := by
  have hΦ_inj : Function.Injective Φ.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hΦ
  have hBF_inj : Function.Injective (B * Φ).mulVec := by
    intro x y hxy
    apply hΦ_inj
    apply hB
    simpa only [Matrix.mulVec_mulVec] using hxy
  have hgram : (B * Φ)ᴴ * (B * Φ) = Φᵀ * Bᵀ * B * Φ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simpa only [hgram] using Matrix.PosDef.conjTranspose_mul_self (B * Φ) hBF_inj

/-- If `B` has injective `mulVec` and `Φ` is invertible, then `Φᵀ * Bᵀ * B * Φ` is a unit. -/
theorem isUnit_conj_gram_of_mulVec_injective {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {Φ : Matrix (Fin mU) (Fin mU) ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ) :
    IsUnit (Φᵀ * Bᵀ * B * Φ) :=
  (posDef_conj_gram_of_mulVec_injective hB hΦ).isUnit

/-- Left-inverse cancellation for `Φᵀ * Bᵀ * B * Φ` when `B` has injective `mulVec` and `Φ` is
invertible. -/
theorem nonsing_inv_mul_conj_gram_of_mulVec_injective {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {Φ : Matrix (Fin mU) (Fin mU) ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ) :
    (Φᵀ * Bᵀ * B * Φ)⁻¹ * (Φᵀ * Bᵀ * B * Φ) = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conj_gram_of_mulVec_injective hB hΦ))

end StabilizationAndSchur

/-! ### Elimination of `σ*` and Reduced Flux Equivalence -/

section ReducedFluxReduction

/-- Elimination of `Mus *ᵥ (σ - σ*)` from the first block row of the Godunov condition under
assumptions `(F1.a)` and `(F1.b)` together with injectivity of `B` and invertibility of `Φ`. -/
theorem abs_uSigma_mulVec_sub_of_F1 {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ}
    {Mss : Matrix (Fin mSigma) (Fin mSigma) ℝ} {Msu : Matrix (Fin mSigma) (Fin mU) ℝ}
    {Mus : Matrix (Fin mU) (Fin mSigma) ℝ} {Φ Ψ : Matrix (Fin mU) (Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ)
    (hF1a : B * Φ * Mus = Mss) (hF1b : Msu = B * Ψ)
    (hflux4 : B *ᵥ uStar = B *ᵥ u + Mss *ᵥ (σ - σStar) + Msu *ᵥ (u - uStar)) :
    Mus *ᵥ (σ - σStar) =
      -((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) *ᵥ (u - uStar) := by
  have h1 : Mss *ᵥ (σ - σStar) = -(B * (Ψ + 1)) *ᵥ (u - uStar) := by
    have hsub : Mss *ᵥ (σ - σStar) = B *ᵥ uStar - B *ᵥ u - Msu *ᵥ (u - uStar) := by
      rw [hflux4]
      abel
    simp only [hsub, hF1b, Matrix.neg_mulVec, Matrix.mul_add, Matrix.mul_one, Matrix.add_mulVec,
      Matrix.mulVec_sub]
    abel
  have h2 : (Φᵀ * Bᵀ * B * Φ) *ᵥ (Mus *ᵥ (σ - σStar)) =
      -(Φᵀ * Bᵀ * B * (Ψ + 1)) *ᵥ (u - uStar) := by
    calc
      (Φᵀ * Bᵀ * B * Φ) *ᵥ (Mus *ᵥ (σ - σStar))
          = (Φᵀ * Bᵀ) *ᵥ ((B * Φ * Mus) *ᵥ (σ - σStar)) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (Φᵀ * Bᵀ) *ᵥ (-(B * (Ψ + 1)) *ᵥ (u - uStar)) := by
              rw [hF1a, h1]
      _ = -(Φᵀ * Bᵀ * B * (Ψ + 1)) *ᵥ (u - uStar) := by
              rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
                ← Matrix.neg_mulVec]
              simp only [Matrix.mul_assoc]
  have hGinv := nonsing_inv_mul_conj_gram_of_mulVec_injective hB hΦ
  calc
    Mus *ᵥ (σ - σStar)
        = (1 : Matrix (Fin mU) (Fin mU) ℝ) *ᵥ (Mus *ᵥ (σ - σStar)) := by
            rw [Matrix.one_mulVec]
    _ = ((Φᵀ * Bᵀ * B * Φ)⁻¹ * (Φᵀ * Bᵀ * B * Φ)) *ᵥ (Mus *ᵥ (σ - σStar)) := by
            rw [hGinv]
    _ = (Φᵀ * Bᵀ * B * Φ)⁻¹ *ᵥ ((Φᵀ * Bᵀ * B * Φ) *ᵥ (Mus *ᵥ (σ - σStar))) := by
            rw [← Matrix.mulVec_mulVec]
    _ = -((Φᵀ * Bᵀ * B * Φ)⁻¹ * Φᵀ * Bᵀ * B * (Ψ + 1)) *ᵥ (u - uStar) := by
            rw [h2, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
              ← Matrix.neg_mulVec]
            simp only [Matrix.mul_assoc]

/-- Equivalence of the Godunov upwind flux and the reduced flux under assumption `(F.1)` with
stabilization matrix `stabParamF1`. -/
theorem twoFieldReducedFlux_eq_godunovFlux_of_F1 {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {C : Matrix (Fin mU) (Fin mU) ℝ}
    {Mss : Matrix (Fin mSigma) (Fin mSigma) ℝ} {Msu : Matrix (Fin mSigma) (Fin mU) ℝ}
    {Mus : Matrix (Fin mU) (Fin mSigma) ℝ} {Muu Φ Ψ : Matrix (Fin mU) (Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ)
    (hF1a : B * Φ * Mus = Mss) (hF1b : Msu = B * Ψ)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C (Matrix.fromBlocks Mss Msu Mus Muu) σ u σStar uStar) :
    twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux B C (stabParamF1 B Muu Φ Ψ) σ u uStar := by
  have hflux4 : B *ᵥ uStar = B *ᵥ u + Mss *ᵥ (σ - σStar) + Msu *ᵥ (u - uStar) := by
    ext i
    have hi := congr_fun hGod (Sum.inl i)
    simpa [twoFieldGodunovFlux_fromBlocks] using hi
  have hMus := abs_uSigma_mulVec_sub_of_F1 hB hΦ hF1a hF1b hflux4
  ext (i | j)
  · simp
  · have hj := congr_fun hGod (Sum.inr j)
    simp only [twoFieldNormalOp_mulVec, Sum.elim_inr, twoFieldGodunovFlux_fromBlocks,
      twoFieldReducedFlux_inr] at hj ⊢
    rw [hj, hMus, stabParamF1_def, Matrix.add_mulVec]
    simp only [Pi.add_apply]
    ring

/-- Corollary of `twoFieldReducedFlux_eq_godunovFlux_of_F1` directly using the blocks of
`CFC.abs (twoFieldNormalOp B C)`. -/
theorem twoFieldReducedFlux_eq_godunovFlux_of_F1_cfc_abs {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {C : Matrix (Fin mU) (Fin mU) ℝ}
    {Φ Ψ : Matrix (Fin mU) (Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hB : Function.Injective B.mulVec) (hΦ : IsUnit Φ)
    (hF1a : B * Φ * (CFC.abs (twoFieldNormalOp B C)).toBlocks₂₁ =
      (CFC.abs (twoFieldNormalOp B C)).toBlocks₁₁)
    (hF1b : (CFC.abs (twoFieldNormalOp B C)).toBlocks₁₂ = B * Ψ)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C (CFC.abs (twoFieldNormalOp B C)) σ u σStar uStar) :
    twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux B C
        (stabParamF1 B (CFC.abs (twoFieldNormalOp B C)).toBlocks₂₂ Φ Ψ) σ u uStar := by
  have hGod' : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C
        (Matrix.fromBlocks (CFC.abs (twoFieldNormalOp B C)).toBlocks₁₁
          (CFC.abs (twoFieldNormalOp B C)).toBlocks₁₂
          (CFC.abs (twoFieldNormalOp B C)).toBlocks₂₁
          (CFC.abs (twoFieldNormalOp B C)).toBlocks₂₂) σ u σStar uStar := by
    simpa only [Matrix.fromBlocks_toBlocks] using hGod
  exact twoFieldReducedFlux_eq_godunovFlux_of_F1 hB hΦ hF1a hF1b hGod'

/-- Equivalence of the Godunov upwind flux and the reduced flux under assumption `(F.2)` with
stabilization matrix `stabParamF2`. -/
theorem twoFieldReducedFlux_eq_godunovFlux_of_F2 {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {C : Matrix (Fin mU) (Fin mU) ℝ}
    {Mss : Matrix (Fin mSigma) (Fin mSigma) ℝ} {Msu : Matrix (Fin mSigma) (Fin mU) ℝ}
    {Mus : Matrix (Fin mU) (Fin mSigma) ℝ} {Muu : Matrix (Fin mU) (Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hMsu : Msu = 0) (hSym : Mus = Msuᵀ)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C (Matrix.fromBlocks Mss Msu Mus Muu) σ u σStar uStar) :
    twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux B C (stabParamF2 Muu) σ u uStar := by
  have hMus : Mus = 0 := by rw [hSym, hMsu, Matrix.transpose_zero]
  ext (i | j)
  · simp
  · have hj := congr_fun hGod (Sum.inr j)
    simp only [twoFieldNormalOp_mulVec, Sum.elim_inr, twoFieldGodunovFlux_fromBlocks,
      twoFieldReducedFlux_inr, stabParamF2_def, hMus, Matrix.zero_mulVec, add_zero] at hj ⊢
    exact hj

/-- Hermitian block-matrix specialization of `twoFieldReducedFlux_eq_godunovFlux_of_F2`. -/
theorem twoFieldReducedFlux_eq_godunovFlux_of_F2_isHermitian {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {C : Matrix (Fin mU) (Fin mU) ℝ}
    {Mabs : Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hHerm : Mabs.IsHermitian) (hMsu : Mabs.toBlocks₁₂ = 0)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C Mabs σ u σStar uStar) :
    twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux B C (stabParamF2 Mabs.toBlocks₂₂) σ u uStar := by
  have hSym : Mabs.toBlocks₂₁ = Mabs.toBlocks₁₂ᵀ := by
    have hblk := congrArg Matrix.toBlocks₂₁ hHerm.eq
    rw [← Matrix.fromBlocks_toBlocks Mabs, Matrix.fromBlocks_conjTranspose,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hblk
    exact hblk.symm
  have hGod' : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C
        (Matrix.fromBlocks Mabs.toBlocks₁₁ Mabs.toBlocks₁₂ Mabs.toBlocks₂₁ Mabs.toBlocks₂₂)
        σ u σStar uStar := by
    simpa only [Matrix.fromBlocks_toBlocks] using hGod
  exact twoFieldReducedFlux_eq_godunovFlux_of_F2 hMsu hSym hGod'

/-- Corollary of `twoFieldReducedFlux_eq_godunovFlux_of_F2` for `CFC.abs (twoFieldNormalOp B C)`,
where Hermiticity of `CFC.abs` is automatic. -/
theorem twoFieldReducedFlux_eq_godunovFlux_of_F2_cfc_abs {mSigma mU : ℕ}
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} {C : Matrix (Fin mU) (Fin mU) ℝ}
    {σ σStar : Fin mSigma → ℝ} {u uStar : Fin mU → ℝ}
    (hMsu : (CFC.abs (twoFieldNormalOp B C)).toBlocks₁₂ = 0)
    (hGod : twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux B C (CFC.abs (twoFieldNormalOp B C)) σ u σStar uStar) :
    twoFieldNormalOp B C *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux B C
        (stabParamF2 (CFC.abs (twoFieldNormalOp B C)).toBlocks₂₂) σ u uStar := by
  classical
  have hHerm : (CFC.abs (twoFieldNormalOp B C)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg (twoFieldNormalOp B C))).isHermitian
  exact twoFieldReducedFlux_eq_godunovFlux_of_F2_isHermitian hHerm hMsu hGod

end ReducedFluxReduction

/-! ### Model Specializations and Exact Formulas -/

section ModelSpecializations

section EllipticModel

/-- Under unit normal `n ⬝ᵥ n = 1`, the `(1,2)` block of `CFC.abs (ellipticBoundaryOp n)` is `0`,
verifying `(F.2)`. -/
@[simp]
theorem cfc_abs_ellipticBoundaryOp_toBlocks₁₂ {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    (CFC.abs (ellipticBoundaryOp n)).toBlocks₁₂ = 0 := by
  rw [cfc_abs_ellipticBoundaryOp hn, Matrix.toBlocks_fromBlocks₁₂]

/-- Under unit normal `n ⬝ᵥ n = 1`, the `(2,2)` block of `CFC.abs (ellipticBoundaryOp n)` is `1`. -/
@[simp]
theorem cfc_abs_ellipticBoundaryOp_toBlocks₂₂ {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    (CFC.abs (ellipticBoundaryOp n)).toBlocks₂₂ = 1 := by
  rw [cfc_abs_ellipticBoundaryOp hn, Matrix.toBlocks_fromBlocks₂₂]

/-- For the elliptic boundary operator on a unit normal, the `(F.2)` stabilization parameter is `1`.
-/
theorem stabParamF2_elliptic {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    stabParamF2 (CFC.abs (ellipticBoundaryOp n)).toBlocks₂₂ = 1 := by
  rw [stabParamF2_def, cfc_abs_ellipticBoundaryOp_toBlocks₂₂ hn]

/-- Positivity `(1 / 2) C + τ > 0` for the elliptic stabilization parameter `τ = 1` (`C = 0`). -/
theorem posDef_half_add_stabParamF2_elliptic {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    ((1 / 2 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ) +
      stabParamF2 (CFC.abs (ellipticBoundaryOp n)).toBlocks₂₂).PosDef := by
  rw [stabParamF2_elliptic hn, smul_zero, zero_add]
  exact Matrix.PosDef.one

/-- Godunov-to-reduced equivalence for the elliptic boundary operator on a unit normal. -/
theorem twoFieldReducedFlux_eq_godunovFlux_elliptic {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    {σ σStar : Fin d → ℝ} {u uStar : Fin 1 → ℝ}
    (hGod : ellipticBoundaryOp n *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux (Matrix.replicateCol (Fin 1) n) 0
        (CFC.abs (ellipticBoundaryOp n)) σ u σStar uStar) :
    ellipticBoundaryOp n *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux (Matrix.replicateCol (Fin 1) n) 0 1 σ u uStar := by
  rw [← twoFieldNormalOp_ellipticBoundaryOp n] at hGod ⊢
  have hred := twoFieldReducedFlux_eq_godunovFlux_of_F2_cfc_abs
    (by rw [twoFieldNormalOp_ellipticBoundaryOp]; exact cfc_abs_ellipticBoundaryOp_toBlocks₁₂ hn)
    hGod
  simpa only [twoFieldNormalOp_ellipticBoundaryOp, stabParamF2_elliptic hn] using hred

/-- Explicit Riemann auxiliary vector `σ*` solving the elliptic Godunov relation for any
`(σ, u, u*)`. -/
def ellipticRiemannAux {d : ℕ} (n : Fin d → ℝ) (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    Fin d → ℝ :=
  σ - (uStar 0 - u 0) • n

/-- Definitional equation for `ellipticRiemannAux`. -/
theorem ellipticRiemannAux_def {d : ℕ} (n : Fin d → ℝ) (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    ellipticRiemannAux n σ u uStar = σ - (uStar 0 - u 0) • n :=
  rfl

/-- `ellipticRiemannAux` solves the elliptic Godunov relation on every unit normal `n ⬝ᵥ n = 1`. -/
theorem ellipticBoundaryOp_mulVec_riemannAux {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    ellipticBoundaryOp n *ᵥ Sum.elim (ellipticRiemannAux n σ u uStar) uStar =
      twoFieldGodunovFlux (Matrix.replicateCol (Fin 1) n) 0
        (CFC.abs (ellipticBoundaryOp n)) σ u (ellipticRiemannAux n σ u uStar) uStar := by
  rw [cfc_abs_ellipticBoundaryOp hn, ← twoFieldNormalOp_ellipticBoundaryOp n,
    twoFieldGodunovFlux_fromBlocks, twoFieldNormalOp_mulVec]
  have hsub : σ - ellipticRiemannAux n σ u uStar = (uStar 0 - u 0) • n := by
    rw [ellipticRiemannAux_def, sub_sub_cancel]
  have hvecMul : Matrix.vecMulVec n n *ᵥ ((uStar 0 - u 0) • n) = (uStar 0 - u 0) • n := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    have hsum : ∑ j : Fin d, n i * n j * ((uStar 0 - u 0) * n j) =
        (uStar 0 - u 0) * n i * (n ⬝ᵥ n) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, hn, mul_one]
  ext (i | j)
  · simp only [Sum.elim_inl, hsub, hvecMul, Matrix.zero_mulVec, add_zero, Matrix.mulVec,
      Matrix.replicateCol_apply, Fintype.sum_unique, Fin.default_eq_zero, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.one_mulVec,
      Matrix.transpose_replicateCol, Matrix.mulVec, Matrix.replicateRow_apply, dotProduct,
      ellipticRiemannAux_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ k : Fin d, n k * (σ k - (uStar 0 - u 0) * n k) =
        (n ⬝ᵥ σ) - (uStar 0 - u 0) * (n ⬝ᵥ n) := by
      simp only [dotProduct, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsplit, hn]
    simp only [dotProduct]
    ring

/-- Combining `ellipticBoundaryOp_mulVec_riemannAux` with
`twoFieldReducedFlux_eq_godunovFlux_elliptic`, `ellipticRiemannAux` realizes the reduced flux
with `τ = 1`. -/
theorem ellipticBoundaryOp_mulVec_riemannAux_eq_reduced {d : ℕ} {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    ellipticBoundaryOp n *ᵥ Sum.elim (ellipticRiemannAux n σ u uStar) uStar =
      twoFieldReducedFlux (Matrix.replicateCol (Fin 1) n) 0 1 σ u uStar :=
  twoFieldReducedFlux_eq_godunovFlux_elliptic hn
    (ellipticBoundaryOp_mulVec_riemannAux hn σ u uStar)

end EllipticModel

section ConvDiffModel

/-- Matrix parameter `Φ = (2 / βn) • 1` for the convection-diffusion `(F.1)` verification. -/
def convDiffPhi (βn : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (2 / βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional equation for `convDiffPhi`. -/
theorem convDiffPhi_def (βn : ℝ) :
    convDiffPhi βn = (2 / βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

/-- Matrix parameter `Ψ = (βn / √(βn^2 + 4)) • 1` for the convection-diffusion `(F.1)`
verification. -/
def convDiffPsi (βn : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (βn / Real.sqrt (βn ^ 2 + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

/-- Definitional equation for `convDiffPsi`. -/
theorem convDiffPsi_def (βn : ℝ) :
    convDiffPsi βn = (βn / Real.sqrt (βn ^ 2 + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

/-- When `βn ≠ 0`, `convDiffPhi βn` is invertible. -/
theorem isUnit_convDiffPhi {βn : ℝ} (hβ : βn ≠ 0) : IsUnit (convDiffPhi βn) := by
  refine ⟨⟨convDiffPhi βn, (βn / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_, ?_⟩, rfl⟩
  · rw [convDiffPhi_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      div_mul_div_cancel₀ hβ, div_self (by norm_num), one_smul]
  · rw [convDiffPhi_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), div_self hβ, one_smul]

/-- A unit-norm column vector `Matrix.replicateCol (Fin 1) n` has injective `mulVec`. -/
theorem mulVec_injective_replicateCol_of_dotProduct_eq_one {d : ℕ} {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) : Function.Injective (Matrix.replicateCol (Fin 1) n).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.replicateCol (Fin 1) n).mulVecLin).mpr fun u hu ↦ ?_
  have h1 : Matrix.replicateRow (Fin 1) n * Matrix.replicateCol (Fin 1) n =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hn]
  have hmul : Matrix.replicateRow (Fin 1) n *ᵥ (Matrix.replicateCol (Fin 1) n *ᵥ u) = 0 := by
    simpa [Matrix.mulVecLin_apply] using congrArg (Matrix.replicateRow (Fin 1) n).mulVec hu
  rwa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hmul

/-- Assumption `(F1.a)` holds for `convDiffBoundaryOp n βn` when `n ⬝ᵥ n = 1` and `βn ≠ 0`. -/
theorem convDiff_F1a {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {βn : ℝ} (hβ : βn ≠ 0) :
    Matrix.replicateCol (Fin 1) n * convDiffPhi βn *
        (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₂₁ =
      (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₁₁ := by
  rw [cfc_abs_convDiffBoundaryOp hn βn, Matrix.fromBlocks_smul,
    Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₁₁, convDiffPhi_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
  have hrep : Matrix.replicateCol (Fin 1) n * Matrix.replicateRow (Fin 1) n =
      Matrix.vecMulVec n n :=
    (Matrix.vecMulVec_eq (Fin 1) n n).symm
  rw [hrep]
  congr 1
  field_simp [hβ]

/-- Assumption `(F1.b)` holds for `convDiffBoundaryOp n βn` when `n ⬝ᵥ n = 1`. -/
theorem convDiff_F1b {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) (βn : ℝ) :
    (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₁₂ =
      Matrix.replicateCol (Fin 1) n * convDiffPsi βn := by
  rw [cfc_abs_convDiffBoundaryOp hn βn, Matrix.fromBlocks_smul,
    Matrix.toBlocks_fromBlocks₁₂, convDiffPsi_def]
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  ring

/-- Exact closed-form stabilization parameter `τ = (1 / 2) * (√(βn^2 + 4) - βn) • 1` for
convection-diffusion on unit normals. -/
theorem stabParamF1_convDiff {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    {βn : ℝ} (hβ : βn ≠ 0) :
    stabParamF1 (Matrix.replicateCol (Fin 1) n)
        (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₂₂ (convDiffPhi βn) (convDiffPsi βn) =
      ((1 / 2 : ℝ) * (Real.sqrt (βn ^ 2 + 4) - βn)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  set r : ℝ := Real.sqrt (βn ^ 2 + 4)
  have hpos : 0 < βn ^ 2 + 4 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = βn ^ 2 + 4 := Real.sq_sqrt hpos.le
  have hBtB : (Matrix.replicateCol (Fin 1) n)ᵀ * Matrix.replicateCol (Fin 1) n =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [hn]
  have hG : (convDiffPhi βn)ᵀ * (Matrix.replicateCol (Fin 1) n)ᵀ *
      Matrix.replicateCol (Fin 1) n * convDiffPhi βn =
      (4 / βn ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.mul_assoc (convDiffPhi βn)ᵀ, hBtB, Matrix.mul_one, convDiffPhi_def,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    ring
  have hGinv : ((convDiffPhi βn)ᵀ * (Matrix.replicateCol (Fin 1) n)ᵀ *
      Matrix.replicateCol (Fin 1) n * convDiffPhi βn)⁻¹ =
      (βn ^ 2 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hG]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      div_mul_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
      div_self (pow_ne_zero 2 hβ), one_smul]
  rw [stabParamF1_def, cfc_abs_convDiffBoundaryOp hn βn, Matrix.fromBlocks_smul,
    Matrix.toBlocks_fromBlocks₂₂, hGinv]
  have hmid : (βn ^ 2 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ) * (convDiffPhi βn)ᵀ *
      (Matrix.replicateCol (Fin 1) n)ᵀ * Matrix.replicateCol (Fin 1) n * (convDiffPsi βn + 1) =
      ((βn / 2) * (βn / r + 1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.mul_assoc _ (Matrix.replicateCol (Fin 1) n)ᵀ, hBtB, Matrix.mul_one,
      convDiffPhi_def, Matrix.transpose_smul, Matrix.transpose_one, convDiffPsi_def]
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, smul_smul]
    rw [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), ← add_smul, smul_smul, one_smul]
    congr 1
    field_simp [hβ]
    ring
  rw [hmid, ← neg_smul, smul_smul, ← add_smul]
  congr 1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  calc
    -(βn / 2 * (βn / r + 1)) + 1 / r * (βn ^ 2 + 2)
        = (βn ^ 2 + 4) / (2 * r) - βn / 2 := by
            field_simp [hr_ne]
            ring
    _ = r ^ 2 / (2 * r) - βn / 2 := by rw [hr_sq]
    _ = 1 / 2 * (r - βn) := by
            field_simp [hr_ne]

/-- Exact sum `(1 / 2) • C + τ = (1 / 2) * √(βn^2 + 4) • 1` for convection-diffusion. -/
theorem half_convDiff_add_stabParamF1_convDiff {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    {βn : ℝ} (hβ : βn ≠ 0) :
    (1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
        stabParamF1 (Matrix.replicateCol (Fin 1) n)
          (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₂₂ (convDiffPhi βn) (convDiffPsi βn) =
      ((1 / 2 : ℝ) * Real.sqrt (βn ^ 2 + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [stabParamF1_convDiff hn hβ, smul_smul, ← add_smul]
  congr 1
  ring

/-- Positivity `(1 / 2) C + τ > 0` for the convection-diffusion stabilization parameter. -/
theorem posDef_half_convDiff_add_stabParamF1_convDiff {d : ℕ} {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) {βn : ℝ} (hβ : βn ≠ 0) :
    ((1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
      stabParamF1 (Matrix.replicateCol (Fin 1) n)
        (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₂₂
        (convDiffPhi βn) (convDiffPsi βn)).PosDef := by
  rw [half_convDiff_add_stabParamF1_convDiff hn hβ]
  have hpos : 0 < (1 / 2 : ℝ) * Real.sqrt (βn ^ 2 + 4) := by positivity
  exact Matrix.PosDef.one.smul hpos

/-- Godunov-to-reduced equivalence for the convection-diffusion boundary operator on a unit normal
when `βn ≠ 0`. -/
theorem twoFieldReducedFlux_eq_godunovFlux_convDiff {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    {βn : ℝ} (hβ : βn ≠ 0) {σ σStar : Fin d → ℝ} {u uStar : Fin 1 → ℝ}
    (hGod : convDiffBoundaryOp n βn *ᵥ Sum.elim σStar uStar =
      twoFieldGodunovFlux (Matrix.replicateCol (Fin 1) n)
        (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (CFC.abs (convDiffBoundaryOp n βn)) σ u σStar uStar) :
    convDiffBoundaryOp n βn *ᵥ Sum.elim σStar uStar =
      twoFieldReducedFlux (Matrix.replicateCol (Fin 1) n)
        (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (((1 / 2 : ℝ) * (Real.sqrt (βn ^ 2 + 4) - βn)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        σ u uStar := by
  rw [← twoFieldNormalOp_convDiffBoundaryOp n βn] at hGod ⊢
  have hF1a := convDiff_F1a hn hβ
  have hF1b := convDiff_F1b hn βn
  rw [← twoFieldNormalOp_convDiffBoundaryOp n βn] at hF1a hF1b
  have hred := twoFieldReducedFlux_eq_godunovFlux_of_F1_cfc_abs
    (mulVec_injective_replicateCol_of_dotProduct_eq_one hn) (isUnit_convDiffPhi hβ)
    hF1a hF1b hGod
  simpa only [twoFieldNormalOp_convDiffBoundaryOp, stabParamF1_convDiff hn hβ] using hred

/-- Explicit Riemann auxiliary vector `σ*` solving the convection-diffusion Godunov relation for
any `(σ, u, u*)`. -/
def convDiffRiemannAux {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) (σ : Fin d → ℝ)
    (u uStar : Fin 1 → ℝ) : Fin d → ℝ :=
  σ - (((Real.sqrt (βn ^ 2 + 4) + βn) / 2) * (uStar 0 - u 0)) • n

/-- Definitional equation for `convDiffRiemannAux`. -/
theorem convDiffRiemannAux_def {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) (σ : Fin d → ℝ)
    (u uStar : Fin 1 → ℝ) :
    convDiffRiemannAux n βn σ u uStar =
      σ - (((Real.sqrt (βn ^ 2 + 4) + βn) / 2) * (uStar 0 - u 0)) • n :=
  rfl

/-- `convDiffRiemannAux` solves the convection-diffusion Godunov relation for every unit normal
`n ⬝ᵥ n = 1` and every `βn : ℝ`. -/
theorem convDiffBoundaryOp_mulVec_riemannAux {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1)
    (βn : ℝ) (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    convDiffBoundaryOp n βn *ᵥ Sum.elim (convDiffRiemannAux n βn σ u uStar) uStar =
      twoFieldGodunovFlux (Matrix.replicateCol (Fin 1) n)
        (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (CFC.abs (convDiffBoundaryOp n βn)) σ u
        (convDiffRiemannAux n βn σ u uStar) uStar := by
  set r : ℝ := Real.sqrt (βn ^ 2 + 4)
  have hpos : 0 < βn ^ 2 + 4 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = βn ^ 2 + 4 := Real.sq_sqrt hpos.le
  have hr_ne : r ≠ 0 := hr_pos.ne'
  set c : ℝ := ((r + βn) / 2) * (uStar 0 - u 0)
  have hsub : σ - convDiffRiemannAux n βn σ u uStar = c • n := by
    rw [convDiffRiemannAux_def, sub_sub_cancel]
  have hvecMul : Matrix.vecMulVec n n *ᵥ (c • n) = c • n := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin d, n i * n j * (c * n j) = c * n i * (n ⬝ᵥ n) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, hn, mul_one]
  have hdot_sub : n ⬝ᵥ (σ - convDiffRiemannAux n βn σ u uStar) = c := by
    rw [hsub, dotProduct_smul, hn, smul_eq_mul, mul_one]
  have hdot_aux : n ⬝ᵥ convDiffRiemannAux n βn σ u uStar = n ⬝ᵥ σ - c := by
    rw [convDiffRiemannAux_def, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one]
  rw [cfc_abs_convDiffBoundaryOp hn βn, ← twoFieldNormalOp_convDiffBoundaryOp n βn,
    Matrix.fromBlocks_smul, twoFieldGodunovFlux_fromBlocks, twoFieldNormalOp_mulVec]
  ext (i | j)
  · simp only [Sum.elim_inl, hsub, Matrix.smul_mulVec, hvecMul, Matrix.mulVec, dotProduct,
      Matrix.replicateCol_apply, Fintype.sum_unique, Fin.default_eq_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    have hid : 1 / r * (2 * c) + 1 / r * (βn * (u 0 - uStar 0)) = uStar 0 - u 0 := by
      dsimp [c]
      field_simp [hr_ne]
      ring
    calc
      n i * uStar 0 = (u 0 + (uStar 0 - u 0)) * n i := by ring
      _ = u 0 * n i + (1 / r * (2 * c) + 1 / r * (βn * (u 0 - uStar 0))) * n i := by
            rw [hid]
            ring
      _ = n i * u 0 + 1 / r * (2 * (c * n i)) + 1 / r * (βn * (n i * (u 0 - uStar 0))) := by
            ring
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.transpose_replicateCol, Matrix.mulVec, Matrix.replicateRow_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    change n ⬝ᵥ convDiffRiemannAux n βn σ u uStar + βn * uStar 0 =
      n ⬝ᵥ σ + βn * u 0 + 1 / r * (βn * (n ⬝ᵥ (σ - convDiffRiemannAux n βn σ u uStar))) +
        1 / r * ((βn ^ 2 + 2) * (u 0 - uStar 0))
    rw [hdot_aux, hdot_sub]
    dsimp [c]
    field_simp [hr_ne]
    linear_combination (u 0 - uStar 0) * hr_sq

/-- Combining `convDiffBoundaryOp_mulVec_riemannAux` with
`twoFieldReducedFlux_eq_godunovFlux_convDiff`, the explicit state `convDiffRiemannAux` realizes
the reduced flux with `τ = (1 / 2) * (√(βn^2 + 4) - βn) • 1`. -/
theorem convDiffBoundaryOp_mulVec_riemannAux_eq_reduced {d : ℕ} {n : Fin d → ℝ}
    (hn : n ⬝ᵥ n = 1) {βn : ℝ} (hβ : βn ≠ 0) (σ : Fin d → ℝ) (u uStar : Fin 1 → ℝ) :
    convDiffBoundaryOp n βn *ᵥ Sum.elim (convDiffRiemannAux n βn σ u uStar) uStar =
      twoFieldReducedFlux (Matrix.replicateCol (Fin 1) n)
        (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (((1 / 2 : ℝ) * (Real.sqrt (βn ^ 2 + 4) - βn)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        σ u uStar :=
  twoFieldReducedFlux_eq_godunovFlux_convDiff hn hβ
    (convDiffBoundaryOp_mulVec_riemannAux hn βn σ u uStar)

end ConvDiffModel

end ModelSpecializations

/-! ### Non-Invertibility Witness Under Range Intersection in Dimension 3 -/

section ErratumWitness

/-- Counterexample in dimension `d = 3` connecting directly to
`exists_not_ker_sum_smul_eq_bot_fin_three`: the family `B : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ`
satisfies `∀ k, Null(B k) = {0}` and `⨅ k, range(B k) = ⊥`, yet there exists `n ≠ 0` such that
`∑ k, n k • B k = 0`, so `Φᵀ * (∑ k, n k • B k)ᵀ * (∑ k, n k • B k) * Φ = 0` is singular for
every `Φ`. -/
theorem exists_not_isUnit_schurGram_of_inter_range_eq_bot :
    ∃ (B : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ) (n : Fin 3 → ℝ),
      (∀ k : Fin 3, ∀ u : Fin 1 → ℝ, B k *ᵥ u = 0 → u = 0) ∧
      (⨅ k : Fin 3, LinearMap.range (B k).mulVecLin) = ⊥ ∧
      n ≠ 0 ∧
      ∑ k, n k • B k = 0 ∧
      ∀ Φ : Matrix (Fin 1) (Fin 1) ℝ,
        Φᵀ * (∑ k, n k • B k)ᵀ * (∑ k, n k • B k) * Φ = 0 ∧
        ¬ IsUnit (Φᵀ * (∑ k, n k • B k)ᵀ * (∑ k, n k • B k) * Φ) := by
  obtain ⟨B, hker, hinter, _, n, hn, u, hu, hBu⟩ := exists_not_ker_sum_smul_eq_bot_fin_three
  have hsum0 : ∑ k, n k • B k = 0 := by
    have hu0 : u 0 ≠ 0 := by
      intro hz
      apply hu
      ext j
      fin_cases j
      exact hz
    ext i j
    fin_cases j
    have hi := congr_fun hBu i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Fin.default_eq_zero,
      Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_right hu0
  refine ⟨B, n, hker, hinter, hn, hsum0, fun Φ ↦ ?_⟩
  have hzero : Φᵀ * (∑ k, n k • B k)ᵀ * (∑ k, n k • B k) * Φ = 0 := by
    simp [hsum0]
  refine ⟨hzero, ?_⟩
  rw [hzero]
  exact not_isUnit_zero

end ErratumWitness

end Papers.arxiv_2304_03690
