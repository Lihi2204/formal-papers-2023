module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v1),
   https://arxiv.org/abs/2306.09199v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.Defs
public import PaperLib.Optimization.ConsensusBased.LaplacePrinciple

/-!
# Genetic Kinetic-Based Optimization (GKBO): Binary Interactions, Diffusion, and Gibbs Bounds

This module formalizes the Section 1–2.1 binary interaction rules, diffusion trace/basis
identities, and Gibbs–Boltzmann partition and consensus bounds of Giacomo Albi, Federica
Ferrarese, and Claudia Totzeck, *Kinetic based optimization enhanced by genetic dynamics*
(`arXiv:2306.09199v1`), building on the shared carriers in `Papers.arxiv_2306_09199.Defs`
and `PaperLib.Optimization.ConsensusBased`.

## Main declarations

- `IsNormalizedTwoSpecies.*`: normalization, integrability, and probability-measure lemmas for
  two-species densities `(f₀, f₁)` and normalized species densities `f₀ / ρ₀`, `f₁ / ρ₁`.
- `trace_diffusionMatrix_sq_eq`, `sum_basis_norm_sq_diffusionMatrix`: exact trace and orthonormal
  basis squared-norm identities for isotropic (`k = d`) and anisotropic (`k = 1`) diffusion.
- `kboBinaryStep`, `gaJumpStep`, `gaMutationStep`, `gaModifiedMutationStep`, `gkboBinaryStep`,
  `gkboBinaryStepWith`, and Figure 1 specialization/limit identities (`gkboBinaryStep_to_ga`,
  `gkboBinaryStepWith_to_ga`, `gkboBinaryStepWith_to_ga_mod`, `gkboBinaryStep_to_kbo`).
- `weightedConsensusPoint_eq_meanFieldSoftmin`, `gibbsPartition_eq_optimization`,
  `weightedConsensusPoint_eq_optimization`, `tendsto_weightedConsensusPoint_atTop_of_unique_min`,
  `gibbsPartition_bounds`, `norm_weightedConsensusPoint_sub_sq_le`,
  `norm_weightedConsensusPoint_sub_le`: Gibbs partition, Laplace principle limit, and $L^1$/$L^2$
  consensus deviation bounds.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2306_09199

/-! ### Two-species population densities and species fractions -/

theorem IsNormalizedTwoSpecies.ρ₀_lt_one {d : ℕ} {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ ρ₁ : ℝ} (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    ρ₀ < 1 := by
  linarith [h.ρ₁_pos, h.sum_eq_one]

theorem IsNormalizedTwoSpecies.ρ₁_lt_one {d : ℕ} {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ ρ₁ : ℝ} (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    ρ₁ < 1 := by
  linarith [h.ρ₀_pos, h.sum_eq_one]

theorem IsNormalizedTwoSpecies.totalDensity_nonneg {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ totalDensity f₀ f₁ x :=
  add_nonneg (h.f₀_nonneg x) (h.f₁_nonneg x)

theorem IsNormalizedTwoSpecies.f₀_le_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) (x : EuclideanSpace ℝ (Fin d)) :
    f₀ x ≤ totalDensity f₀ f₁ x :=
  le_add_of_nonneg_right (h.f₁_nonneg x)

theorem IsNormalizedTwoSpecies.f₁_le_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) (x : EuclideanSpace ℝ (Fin d)) :
    f₁ x ≤ totalDensity f₀ f₁ x :=
  le_add_of_nonneg_left (h.f₀_nonneg x)

theorem IsNormalizedTwoSpecies.integrable_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    Integrable (totalDensity f₀ f₁) volume :=
  h.integrable_f₀.add h.integrable_f₁

theorem IsNormalizedTwoSpecies.mass_totalDensity_eq_one {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    speciesMass (totalDensity f₀ f₁) = 1 := by
  rw [speciesMass_def]
  have heq : totalDensity f₀ f₁ = fun x ↦ f₀ x + f₁ x := rfl
  rw [heq, integral_add h.integrable_f₀ h.integrable_f₁, ← speciesMass_def, ← speciesMass_def,
    h.mass_f₀_eq, h.mass_f₁_eq, h.sum_eq_one]

/-- The Lebesgue measure weighted by `totalDensity f₀ f₁` is a probability measure on `ℝ^d`. -/
theorem IsNormalizedTwoSpecies.isProbabilityMeasure_totalDensity {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (totalDensity f₀ f₁ x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_totalDensity
      (ae_of_all _ h.totalDensity_nonneg)]
  have hmass : ∫ x, totalDensity f₀ f₁ x ∂volume = 1 := h.mass_totalDensity_eq_one
  rw [hmass, ENNReal.ofReal_one]

/-- The Lebesgue measure weighted by the normalized follower density `f₀ / ρ₀` is a probability
measure on `ℝ^d`. -/
theorem IsNormalizedTwoSpecies.isProbabilityMeasure_div_f₀ {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x / ρ₀)) := by
  refine ⟨?_⟩
  have hint : Integrable (fun x ↦ f₀ x / ρ₀) volume := h.integrable_f₀.div_const ρ₀
  have hnonneg : ∀ x, 0 ≤ f₀ x / ρ₀ := fun x ↦ div_nonneg (h.f₀_nonneg x) h.ρ₀_pos.le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), integral_div,
    ← speciesMass_def, h.mass_f₀_eq, div_self h.ρ₀_pos.ne', ENNReal.ofReal_one]

/-- The Lebesgue measure weighted by the normalized leader density `f₁ / ρ₁` is a probability
measure on `ℝ^d`. -/
theorem IsNormalizedTwoSpecies.isProbabilityMeasure_div_f₁ {d : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ ρ₁ : ℝ}
    (h : IsNormalizedTwoSpecies f₀ f₁ ρ₀ ρ₁) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x / ρ₁)) := by
  refine ⟨?_⟩
  have hint : Integrable (fun x ↦ f₁ x / ρ₁) volume := h.integrable_f₁.div_const ρ₁
  have hnonneg : ∀ x, 0 ≤ f₁ x / ρ₁ := fun x ↦ div_nonneg (h.f₁_nonneg x) h.ρ₁_pos.le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), integral_div,
    ← speciesMass_def, h.mass_f₁_eq, div_self h.ρ₁_pos.ne', ENNReal.ofReal_one]

/-! ### Isotropic and anisotropic diffusion matrices -/

@[simp]
lemma diffusionMatrix_zero {d : ℕ} (kind : DiffusionKind) :
    diffusionMatrix kind (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  cases kind <;> simp

theorem diffusionDimFactor_nonneg (kind : DiffusionKind) (d : ℕ) :
    0 ≤ diffusionDimFactor kind d := by
  cases kind <;> simp

theorem diffusionDimFactor_pos_of_anisotropic (d : ℕ) :
    0 < diffusionDimFactor .anisotropic d :=
  zero_lt_one

theorem diffusionDimFactor_pos_of_pos {d : ℕ} (hd : 0 < d) (kind : DiffusionKind) :
    0 < diffusionDimFactor kind d := by
  cases kind with
  | isotropic => exact Nat.cast_pos.mpr hd
  | anisotropic => exact zero_lt_one

/-- Exact trace identity `tr(D(y)^2) = k ‖y‖^2` unifying isotropic (`k = d`) and anisotropic
(`k = 1`) diffusion matrices. -/
theorem trace_diffusionMatrix_sq_eq {d : ℕ} (kind : DiffusionKind)
    (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.trace (diffusionMatrix kind y * diffusionMatrix kind y) =
      diffusionDimFactor kind d * ‖y‖ ^ 2 := by
  cases kind with
  | isotropic =>
      simp only [diffusionMatrix_isotropic, ConsensusBased.isotropicDiffusionMatrix_def,
        diffusionDimFactor_isotropic, Matrix.smul_mul, Matrix.mul_smul, one_mul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      ring
  | anisotropic =>
      rw [EuclideanSpace.norm_sq_eq]
      simp [diffusionMatrix_anisotropic, ConsensusBased.anisotropicDiffusionMatrix_def,
        diffusionDimFactor_anisotropic, Matrix.diagonal_mul_diagonal, sq]

/-- Summing `‖D(y) e_i‖^2` over the canonical orthonormal basis `e_i` of `EuclideanSpace ℝ (Fin d)`
equals `diffusionDimFactor kind d * ‖y‖^2`. -/
theorem sum_basis_norm_sq_diffusionMatrix {d : ℕ} (kind : DiffusionKind)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d,
      ‖WithLp.toLp 2 (diffusionMatrix kind y *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)‖ ^ 2 =
        diffusionDimFactor kind d * ‖y‖ ^ 2 := by
  cases kind with
  | isotropic =>
      have hvec (i : Fin d) :
          WithLp.toLp 2
              (ConsensusBased.isotropicDiffusionMatrix y *ᵥ
                (EuclideanSpace.single i (1 : ℝ)).ofLp) =
            ‖y‖ • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [Matrix.mulVec]
      simp_rw [diffusionMatrix_isotropic, hvec, norm_smul, Real.norm_eq_abs, abs_norm,
        PiLp.norm_single, norm_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, diffusionDimFactor_isotropic]
  | anisotropic =>
      rw [diffusionDimFactor_anisotropic, one_mul, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (j : Fin d) :
          ‖(WithLp.toLp 2 (diffusionMatrix .anisotropic y *ᵥ
            (EuclideanSpace.single i (1 : ℝ)).ofLp)).ofLp j‖ ^ 2 =
            if j = i then ‖y.ofLp i‖ ^ 2 else 0 := by
        simp only [diffusionMatrix_anisotropic, ConsensusBased.anisotropicDiffusionMatrix_def,
          Matrix.mulVec_diagonal, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        split_ifs with hji
        · subst hji; simp
        · simp
      simp_rw [hterm]
      simp

/-! ### Binary interaction rules for KBO, continuous GA, and GKBO -/

/-- One-population kinetic-based optimization (KBO) binary update `x' = x + ν_F (xHat - x) +
σ_F D(xHat - x) ξ`. -/
noncomputable def kboBinaryStep {d : ℕ} (ν_F σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (xHat x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + ν_F • (xHat - x) + σ_F • WithLp.toLp 2 (D (xHat - x) *ᵥ ξ.ofLp)

/-- Continuous genetic algorithm (GA) expected selection step `x' = (1 - ν_F) x + ν_F xStar`
toward a selected parent `xStar`. -/
noncomputable def gaJumpStep {d : ℕ} (ν_F : ℝ)
    (x xStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - ν_F) • x + ν_F • xStar

/-- Standard continuous GA additive mutation `x' = x + σ_F ξ`. -/
noncomputable def gaMutationStep {d : ℕ} (σ_F : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + σ_F • ξ

/-- Modified continuous GA multiplicative mutation `x' = x + σ_F D(x) ξ`. -/
noncomputable def gaModifiedMutationStep {d : ℕ} (σ_F : ℝ)
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + σ_F • WithLp.toLp 2 (D x *ᵥ ξ.ofLp)

/-- Two-species GKBO binary interaction `(x, λ), (x_*, λ_*) ↦ (x', x_*')` where `0` denotes a
follower and `1` denotes a leader. -/
noncomputable def gkboBinaryStep {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lam lamStar : Fin 2) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + ((lamStar : ℝ) * (1 - (lam : ℝ))) •
      (ν_F • (xStar - x) + σ_F • WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)) +
    ((lam : ℝ) * ν_L) • (xHat - x), xStar)

/-- Definitional expansion of `gkboBinaryStep`. -/
lemma gkboBinaryStep_def {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lam lamStar : Fin 2) :
    gkboBinaryStep kind ν_F ν_L σ_F xHat x xStar ξ lam lamStar =
      (x + ((lamStar : ℝ) * (1 - (lam : ℝ))) •
          (ν_F • (xStar - x) +
            σ_F • WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)) +
        ((lam : ℝ) * ν_L) • (xHat - x), xStar) :=
  rfl

/-- Follower–leader interaction (`λ = 0`, `λ_* = 1`): the follower moves toward the leader `x_*`
and explores via `σ_F D(xHat - x) ξ`, while the leader retains `x_*`. -/
@[simp]
theorem gkboBinaryStep_follower_leader {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    gkboBinaryStep kind ν_F ν_L σ_F xHat x xStar ξ 0 1 =
      (x + ν_F • (xStar - x) +
        σ_F • WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp), xStar) := by
  simp [gkboBinaryStep_def, add_assoc]

/-- Leader interaction (`λ = 1`, any `λ_*`): the leader relaxes directly toward `xHat` without
exploration noise, regardless of whether the partner is a follower or a leader. -/
@[simp]
theorem gkboBinaryStep_leader {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lamStar : Fin 2) :
    gkboBinaryStep kind ν_F ν_L σ_F xHat x xStar ξ 1 lamStar =
      (x + ν_L • (xHat - x), xStar) := by
  simp [gkboBinaryStep_def]

/-- Follower–follower interaction (`λ = 0`, `λ_* = 0`): neither agent updates its position. -/
@[simp]
theorem gkboBinaryStep_follower_follower {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    gkboBinaryStep kind ν_F ν_L σ_F xHat x xStar ξ 0 0 = (x, xStar) := by
  simp [gkboBinaryStep_def]

/-- Diagram link (GKBO → continuous GA): setting `ν_L = 0` and unit diffusion `1` on a
follower–leader pair `(λ = 0, λ_* = 1)` recovers continuous GA selection followed by mutation. -/
theorem gkboBinaryStep_to_ga {d : ℕ} (ν_F σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    (x + ((1 : ℝ) * (1 - (0 : ℝ))) •
        (ν_F • (xStar - x) + σ_F • WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp)) +
      ((0 : ℝ) * (0 : ℝ)) • (xHat - x)) =
      gaMutationStep σ_F (gaJumpStep ν_F x xStar) ξ := by
  have hone : WithLp.toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ ξ.ofLp) = ξ := by
    ext i
    simp [Matrix.mulVec, Matrix.one_apply, dotProduct]
  rw [hone]
  simp only [mul_one, sub_zero, one_smul, zero_mul, zero_smul, add_zero, gaMutationStep,
    gaJumpStep, sub_smul, smul_sub]
  abel

/-- General two-species GKBO binary interaction parameterized by an arbitrary diffusion matrix
field `D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def gkboBinaryStepWith {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lam lamStar : Fin 2) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (x + ((lamStar : ℝ) * (1 - (lam : ℝ))) •
      (ν_F • (xStar - x) + σ_F • WithLp.toLp 2 (D (xHat - x) *ᵥ ξ.ofLp)) +
    ((lam : ℝ) * ν_L) • (xHat - x), xStar)

/-- Definitional expansion of `gkboBinaryStepWith`. -/
lemma gkboBinaryStepWith_def {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lam lamStar : Fin 2) :
    gkboBinaryStepWith D ν_F ν_L σ_F xHat x xStar ξ lam lamStar =
      (x + ((lamStar : ℝ) * (1 - (lam : ℝ))) •
          (ν_F • (xStar - x) + σ_F • WithLp.toLp 2 (D (xHat - x) *ᵥ ξ.ofLp)) +
        ((lam : ℝ) * ν_L) • (xHat - x), xStar) :=
  rfl

/-- `gkboBinaryStep` specializes `gkboBinaryStepWith` to `diffusionMatrix kind`. -/
theorem gkboBinaryStep_eq_with {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) (lam lamStar : Fin 2) :
    gkboBinaryStep kind ν_F ν_L σ_F xHat x xStar ξ lam lamStar =
      gkboBinaryStepWith (diffusionMatrix kind) ν_F ν_L σ_F xHat x xStar ξ lam lamStar :=
  rfl

/-- Figure 1 arrow (`GKBO → Continuous GA`): setting `ν_L = 0` and identity diffusion on a
follower–leader pair `(λ = 0, λ_* = 1)` yields continuous GA selection followed by additive
mutation. -/
theorem gkboBinaryStepWith_to_ga {d : ℕ} (ν_F σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    gkboBinaryStepWith (fun _ ↦ 1) ν_F 0 σ_F xHat x xStar ξ 0 1 =
      (gaMutationStep σ_F (gaJumpStep ν_F x xStar) ξ, xStar) := by
  simp only [gkboBinaryStepWith_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  exact Prod.ext (gkboBinaryStep_to_ga ν_F σ_F xHat x xStar ξ) rfl

/-- Figure 1 arrow (`GKBO → Modified Continuous GA`): setting `ν_L = 0` and diffusion
`D (gaJumpStep ν_F x xStar)` on a follower–leader pair `(λ = 0, λ_* = 1)` recovers continuous GA
selection followed by multiplicative mutation. -/
theorem gkboBinaryStepWith_to_ga_mod {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (ν_F σ_F : ℝ)
    (xHat x xStar ξ : EuclideanSpace ℝ (Fin d)) :
    gkboBinaryStepWith (fun _ ↦ D (gaJumpStep ν_F x xStar)) ν_F 0 σ_F xHat x xStar ξ 0 1 =
      (gaModifiedMutationStep σ_F D (gaJumpStep ν_F x xStar) ξ, xStar) := by
  simp only [gkboBinaryStepWith_def, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    mul_one, sub_zero, one_smul, zero_mul, zero_smul, add_zero, gaModifiedMutationStep,
    gaJumpStep, sub_smul, smul_sub]
  ext i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Figure 1 arrow (`GKBO → KBO`): evaluating a follower–leader interaction `(λ = 0, λ_* = 1)`
at `x_* = xHat` recovers the one-population KBO binary update. -/
theorem gkboBinaryStep_to_kbo {d : ℕ} (kind : DiffusionKind) (ν_F ν_L σ_F : ℝ)
    (xHat x ξ : EuclideanSpace ℝ (Fin d)) :
    (gkboBinaryStep kind ν_F ν_L σ_F xHat x xHat ξ 0 1).1 =
      kboBinaryStep ν_F σ_F (diffusionMatrix kind) xHat x ξ := by
  simp [gkboBinaryStep_follower_leader, kboBinaryStep]

/-! ### Gibbs–Boltzmann partition function and weighted consensus estimator -/

/-- Bridge theorem identifying `weightedConsensusPoint E α g` with the canonical
`ConsensusBased.meanFieldSoftmin` of the density-weighted Lebesgue measure. -/
theorem weightedConsensusPoint_eq_meanFieldSoftmin {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x) :
    weightedConsensusPoint E α g =
      ConsensusBased.meanFieldSoftmin E α
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) := by
  have hmeas_ofReal : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_meas
  rw [weightedConsensusPoint_def, ConsensusBased.meanFieldSoftmin_def, gibbsPartition_def,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_ofReal (ae_of_all _ fun _ ↦ by simp),
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_ofReal (ae_of_all _ fun _ ↦ by simp)]
  congr 1
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nonneg x), smul_eq_mul, mul_comm, neg_mul]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nonneg x), smul_smul, mul_comm (g x), neg_mul]

/-- Bridge theorem identifying `gibbsPartition E α g` with `Optimization.gibbsPartition` over
`Set.univ` for the density-weighted Lebesgue measure. -/
theorem gibbsPartition_eq_optimization {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x) :
    gibbsPartition E α g =
      Optimization.gibbsPartition (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
        Set.univ α E := by
  rw [Optimization.gibbsPartition_withDensity_eq MeasurableSet.univ (by simpa using hg_meas)
    (fun x _ ↦ hg_nonneg x), Measure.restrict_univ, gibbsPartition_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Optimization.gibbsWeight_def]

/-- Bridge theorem identifying `weightedConsensusPoint E α g` with `Optimization.consensusPoint`
over `Set.univ` for the density-weighted Lebesgue measure. -/
theorem weightedConsensusPoint_eq_optimization {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x) :
    weightedConsensusPoint E α g =
      Optimization.consensusPoint (volume.withDensity fun x ↦ ENNReal.ofReal (g x))
        Set.univ α E := by
  rw [Optimization.consensusPoint_def, ← gibbsPartition_eq_optimization E α g hg_meas hg_nonneg,
    weightedConsensusPoint_def]
  congr 1
  have hmeas_ofReal : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_meas
  rw [Measure.restrict_univ,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas_ofReal (ae_of_all _ fun _ ↦ by simp)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hg_nonneg x), Optimization.gibbsWeight_def, smul_smul, mul_comm (g x)]

/-- Asymptotic convergence of the weighted consensus estimator `weightedConsensusPoint E α g` as
`α → ∞` to the unique global minimizer `xStar` on `closure S` via the Laplace principle. -/
theorem tendsto_weightedConsensusPoint_atTop_of_unique_min {d : ℕ}
    {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hS : MeasurableSet S) (hK : IsCompact (closure S))
    (hg_meas : AEMeasurable g volume) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_supp : ∀ x, x ∉ S → g x = 0)
    (hcont : ContinuousOn E (closure S)) (hxStar : xStar ∈ S)
    (huniq : ∀ x ∈ closure S, x ≠ xStar → E xStar < E x)
    (hball : ∀ δ > 0, 0 < ∫ x in Metric.ball xStar δ ∩ S, g x ∂volume) :
    Filter.Tendsto (fun α : ℝ ↦ weightedConsensusPoint E α g) Filter.atTop (nhds xStar) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμS : μ S ≠ ⊤ := by
    rw [withDensity_apply _ hS]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono_set (subset_univ S))
    rw [Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hball_μ : ∀ δ > 0, 0 < μ (Metric.ball xStar δ ∩ S) := by
    intro δ hδ
    have hset : MeasurableSet (Metric.ball xStar δ ∩ S) :=
      measurableSet_ball.inter hS
    rw [withDensity_apply _ hset]
    have hint_on : IntegrableOn g (Metric.ball xStar δ ∩ S) volume :=
      hg_int.integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_pos.mpr (hball δ hδ)
  have htend :
      Filter.Tendsto (fun α : ℝ ↦ Optimization.consensusPoint μ S α E)
        Filter.atTop (nhds xStar) :=
    Optimization.tendsto_consensusPoint_atTop_of_unique_min
      hS hK hμS hcont hxStar huniq hball_μ
  have hcongr : ∀ α : ℝ,
      weightedConsensusPoint E α g = Optimization.consensusPoint μ S α E := by
    intro α
    rw [weightedConsensusPoint_def, gibbsPartition_def,
      Optimization.consensusPoint_withDensity_eq hS hg_meas.restrict
        (fun x _ ↦ hg_nonneg x)]
    have hpart :
        (∫ x in S, Optimization.gibbsWeight α E x * g x ∂volume) =
          ∫ x, Real.exp (-α * E x) * g x ∂volume := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
      · rw [hg_supp x hx, mul_zero]
      · simp_rw [Optimization.gibbsWeight_def]
    have hvec :
        (∫ x in S, (Optimization.gibbsWeight α E x * g x) • x ∂volume) =
          ∫ x, (Real.exp (-α * E x) * g x) • x ∂volume := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).trans ?_
      · rw [hg_supp x hx, mul_zero, zero_smul]
      · simp_rw [Optimization.gibbsWeight_def]
    rw [hpart, hvec]
  simp_rw [hcongr]
  exact htend

/-- Bridge theorem identifying `followerConsensusPoint E α f₀` (`(\ref{eq:x_tot_F})`) with the
canonical `ConsensusBased.meanFieldSoftmin` of the follower density-weighted Lebesgue measure. -/
theorem followerConsensusPoint_eq_meanFieldSoftmin {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₀_meas : AEMeasurable f₀ volume) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) :
    followerConsensusPoint E α f₀ =
      ConsensusBased.meanFieldSoftmin E α
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :=
  weightedConsensusPoint_eq_meanFieldSoftmin E α f₀ hf₀_meas hf₀_nonneg

/-- Bridge theorem identifying `leaderConsensusPoint E α f₁` (`(\ref{eq:x_tot_F})`) with the
canonical `ConsensusBased.meanFieldSoftmin` of the leader density-weighted Lebesgue measure. -/
theorem leaderConsensusPoint_eq_meanFieldSoftmin {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₁_meas : AEMeasurable f₁ volume) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) :
    leaderConsensusPoint E α f₁ =
      ConsensusBased.meanFieldSoftmin E α
        (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x)) :=
  weightedConsensusPoint_eq_meanFieldSoftmin E α f₁ hf₁_meas hf₁_nonneg

/-- Bridge theorem identifying `followerConsensusPoint E α f₀` (`(\ref{eq:x_tot_F})`) with
`Optimization.consensusPoint` over `Set.univ` for the follower density-weighted Lebesgue
measure. -/
theorem followerConsensusPoint_eq_optimization {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₀_meas : AEMeasurable f₀ volume) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) :
    followerConsensusPoint E α f₀ =
      Optimization.consensusPoint (volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
        Set.univ α E :=
  weightedConsensusPoint_eq_optimization E α f₀ hf₀_meas hf₀_nonneg

/-- Bridge theorem identifying `leaderConsensusPoint E α f₁` (`(\ref{eq:x_tot_F})`) with
`Optimization.consensusPoint` over `Set.univ` for the leader density-weighted Lebesgue measure. -/
theorem leaderConsensusPoint_eq_optimization {d : ℕ}
    (E : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) (f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf₁_meas : AEMeasurable f₁ volume) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x) :
    leaderConsensusPoint E α f₁ =
      Optimization.consensusPoint (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        Set.univ α E :=
  weightedConsensusPoint_eq_optimization E α f₁ hf₁_meas hf₁_nonneg

/-- For a constant energy `E(x) = c`, the weighted consensus point reduces to the normalized
first moment `normFirstMoment ρ g`. -/
theorem weightedConsensusPoint_const_energy {d : ℕ} (c α : ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    (hmass : speciesMass g = ρ) :
    weightedConsensusPoint (fun _ ↦ c) α g = normFirstMoment ρ g := by
  have hZ : gibbsPartition (fun _ ↦ c) α g = Real.exp (-α * c) * ρ := by
    rw [gibbsPartition_def, integral_const_mul, ← speciesMass_def, hmass]
  have hnum : (∫ x, (Real.exp (-α * c) * g x) • x ∂volume) =
      Real.exp (-α * c) • firstMoment g := by
    have h1 : (fun x ↦ (Real.exp (-α * c) * g x) • x) =
        fun x ↦ Real.exp (-α * c) • (g x • x) :=
      funext fun x ↦ mul_smul _ _ _
    rw [h1, integral_smul, firstMoment_def]
  rw [weightedConsensusPoint_def, hZ, hnum, smul_smul, normFirstMoment_def]
  congr 1
  rw [mul_inv, mul_comm (Real.exp (-α * c))⁻¹, mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _),
    mul_one]

/-- For a constant energy `E(x) = c`, the follower consensus estimator `followerConsensusPoint`
reduces to the normalized follower center of mass `normFirstMoment ρ₀ f₀`. -/
theorem followerConsensusPoint_const_energy {d : ℕ} (c α : ℝ)
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₀ : ℝ}
    (hmass : speciesMass f₀ = ρ₀) :
    followerConsensusPoint (fun _ ↦ c) α f₀ = normFirstMoment ρ₀ f₀ :=
  weightedConsensusPoint_const_energy c α hmass

/-- For a constant energy `E(x) = c`, the leader consensus estimator `leaderConsensusPoint`
reduces to the normalized leader center of mass `normFirstMoment ρ₁ f₁`. -/
theorem leaderConsensusPoint_const_energy {d : ℕ} (c α : ℝ)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ₁ : ℝ}
    (hmass : speciesMass f₁ = ρ₁) :
    leaderConsensusPoint (fun _ ↦ c) α f₁ = normFirstMoment ρ₁ f₁ :=
  weightedConsensusPoint_const_energy c α hmass

/-- Asymptotic convergence of the follower consensus estimator `followerConsensusPoint E α f₀`
as `α → ∞` to the unique global minimizer `xStar` on `closure S` via the Laplace principle. -/
theorem tendsto_followerConsensusPoint_atTop_of_unique_min {d : ℕ}
    {E f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hS : MeasurableSet S) (hK : IsCompact (closure S))
    (hf₀_meas : AEMeasurable f₀ volume) (hf₀_nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₀_int : Integrable f₀ volume) (hf₀_supp : ∀ x, x ∉ S → f₀ x = 0)
    (hcont : ContinuousOn E (closure S)) (hxStar : xStar ∈ S)
    (huniq : ∀ x ∈ closure S, x ≠ xStar → E xStar < E x)
    (hball : ∀ δ > 0, 0 < ∫ x in Metric.ball xStar δ ∩ S, f₀ x ∂volume) :
    Filter.Tendsto (fun α : ℝ ↦ followerConsensusPoint E α f₀) Filter.atTop (nhds xStar) :=
  tendsto_weightedConsensusPoint_atTop_of_unique_min
    hS hK hf₀_meas hf₀_nonneg hf₀_int hf₀_supp hcont hxStar huniq hball

/-- Asymptotic convergence of the leader consensus estimator `leaderConsensusPoint E α f₁`
as `α → ∞` to the unique global minimizer `xStar` on `closure S` via the Laplace principle. -/
theorem tendsto_leaderConsensusPoint_atTop_of_unique_min {d : ℕ}
    {E f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {xStar : EuclideanSpace ℝ (Fin d)}
    (hS : MeasurableSet S) (hK : IsCompact (closure S))
    (hf₁_meas : AEMeasurable f₁ volume) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₁_int : Integrable f₁ volume) (hf₁_supp : ∀ x, x ∉ S → f₁ x = 0)
    (hcont : ContinuousOn E (closure S)) (hxStar : xStar ∈ S)
    (huniq : ∀ x ∈ closure S, x ≠ xStar → E xStar < E x)
    (hball : ∀ δ > 0, 0 < ∫ x in Metric.ball xStar δ ∩ S, f₁ x ∂volume) :
    Filter.Tendsto (fun α : ℝ ↦ leaderConsensusPoint E α f₁) Filter.atTop (nhds xStar) :=
  tendsto_weightedConsensusPoint_atTop_of_unique_min
    hS hK hf₁_meas hf₁_nonneg hf₁_int hf₁_supp hcont hxStar huniq hball

lemma gibbsUpperFactor_pos (α eMin eMax : ℝ) : 0 < gibbsUpperFactor α eMin eMax :=
  Real.exp_pos _

lemma gibbsLowerFactor_pos (α eMin eMax : ℝ) : 0 < gibbsLowerFactor α eMin eMax :=
  Real.exp_pos _

theorem gibbsUpperFactor_mul_gibbsLowerFactor (α eMin eMax : ℝ) :
    gibbsUpperFactor α eMin eMax * gibbsLowerFactor α eMin eMax = 1 := by
  rw [gibbsUpperFactor_def, gibbsLowerFactor_def, ← Real.exp_add]
  have h0 : α * (eMax - eMin) + α * (eMin - eMax) = 0 := by ring
  rw [h0, Real.exp_zero]

/-- Integrability of the Gibbs-weighted density `x ↦ exp(-α E(x)) g(x)` when `E` is Borel
measurable and bounded below by `eMin` (`0 ≤ α`). -/
theorem integrable_gibbsWeight {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hE_low : ∀ x, eMin ≤ E x) :
    Integrable (fun x ↦ Real.exp (-α * E x) * g x) volume := by
  have hw_meas : AEStronglyMeasurable (fun x ↦ Real.exp (-α * E x) * g x) volume :=
    ((Real.measurable_exp.comp (measurable_const.mul hE_meas)).aestronglyMeasurable).mul
      hg_int.aestronglyMeasurable
  refine (hg_int.const_mul (Real.exp (-α * eMin))).mono' hw_meas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hg_nonneg x))]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg x)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hα))

/-- Two-sided exponential bounds on `gibbsPartition E α g` for a normalized nonnegative density
`g` when `eMin ≤ E x ≤ eMax` and `0 ≤ α`. -/
theorem gibbsPartition_bounds {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax) :
    Real.exp (-α * eMax) ≤ gibbsPartition E α g ∧
      gibbsPartition E α g ≤ Real.exp (-α * eMin) := by
  have hw_int := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-α * eMax) = Real.exp (-α * eMax) * ∫ x, g x ∂volume := by rw [hg_mass, mul_one]
      _ = ∫ x, Real.exp (-α * eMax) * g x ∂volume := (integral_const_mul _ _).symm
      _ ≤ gibbsPartition E α g := by
            refine integral_mono (hg_int.const_mul _) hw_int fun x ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg x)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_high x) (neg_nonpos.mpr hα))
  · calc
      gibbsPartition E α g ≤ ∫ x, Real.exp (-α * eMin) * g x ∂volume := by
            refine integral_mono hw_int (hg_int.const_mul _) fun x ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg x)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low x) (neg_nonpos.mpr hα))
      _ = Real.exp (-α * eMin) * ∫ x, g x ∂volume := integral_const_mul _ _
      _ = Real.exp (-α * eMin) := by rw [hg_mass, mul_one]

/-- Strict positivity of `gibbsPartition E α g` under boundedness of `E` and unit mass of `g`. -/
theorem gibbsPartition_pos {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax) :
    0 < gibbsPartition E α g :=
  (Real.exp_pos _).trans_le
    (gibbsPartition_bounds hα hE_meas hg_nonneg hg_int hg_mass hE_low hE_high).1

/-- Jensen-$L^2$ deviation bound for the Gibbs consensus estimator
`xHat = weightedConsensusPoint E α g`:
`‖xHat - x‖^2 ≤ exp(α(E_max - E_min)) ∫ ‖y - x‖^2 g(y) dy`. -/
theorem norm_weightedConsensusPoint_sub_sq_le {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume)
    (hm2 : Integrable (fun y ↦ ‖y‖ ^ 2 * g y) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖weightedConsensusPoint E α g - x‖ ^ 2 ≤
      gibbsUpperFactor α eMin eMax * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by
  set Z := gibbsPartition E α g
  obtain ⟨hZ_low, _⟩ := gibbsPartition_bounds hα hE_meas hg_nonneg hg_int hg_mass hE_low hE_high
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_low
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-α * E y) * g y
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ w y :=
    mul_nonneg (Real.exp_nonneg _) (hg_nonneg y)
  have hw_int : Integrable w volume := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  have hw_le (y : EuclideanSpace ℝ (Fin d)) : w y ≤ Real.exp (-α * eMin) * g y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα)))
      (hg_nonneg y)
  have hsub_m1 : Integrable (fun y ↦ ‖y - x‖ * g y) volume := by
    refine (hm1.add (hg_int.const_mul ‖x‖)).mono'
      (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nonneg y))]
    have htri : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    have := mul_le_mul_of_nonneg_right htri (hg_nonneg y)
    linarith [mul_comm ‖x‖ (g y)]
  have hsub_m2 : Integrable (fun y ↦ ‖y - x‖ ^ 2 * g y) volume := by
    refine ((hm2.const_mul 2).add (hg_int.const_mul (2 * ‖x‖ ^ 2))).mono'
      ((((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg_nonneg y))]
    have htri : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    have hsq : ‖y - x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
      nlinarith [norm_nonneg (y - x), sq_nonneg (‖y‖ - ‖x‖)]
    have := mul_le_mul_of_nonneg_right hsq (hg_nonneg y)
    linarith [mul_comm (2 * ‖x‖ ^ 2) (g y)]
  have hw_vec : Integrable (fun y ↦ w y • y) volume := by
    refine (hm1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y), mul_comm ‖y‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg y)
  have hw_norm1 : Integrable (fun y ↦ w y * ‖y - x‖) volume := by
    refine (hsub_m1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (norm_nonneg _)),
      mul_comm ‖y - x‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
  have hw_norm2 : Integrable (fun y ↦ w y * ‖y - x‖ ^ 2) volume := by
    refine (hsub_m2.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (sq_nonneg _)),
      mul_comm (‖y - x‖ ^ 2) (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg _)
  have hdiff : weightedConsensusPoint E α g - x = Z⁻¹ • ∫ y, w y • (y - x) ∂volume := by
    have hrew : (fun y ↦ w y • (y - x)) = fun y ↦ w y • y - w y • x := funext fun y ↦ smul_sub _ _ _
    have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
    rw [weightedConsensusPoint_def, hrew, integral_sub hw_vec (hw_int.smul_const x),
      integral_smul_const, smul_sub, smul_smul, hZ_eq, inv_mul_cancel₀ hZ_pos.ne', one_smul]
  have hnorm1 : ‖weightedConsensusPoint E α g - x‖ ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y)]
  -- Cauchy–Schwarz on `√(w y)` and `√(w y) * ‖y - x‖`
  have hcs : (∫ y, w y * ‖y - x‖ ∂volume) ^ 2 ≤ Z * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
    have hnonneg : ∀ t : ℝ,
        0 ≤ ∫ y, w y * (t + ‖y - x‖) ^ 2 ∂volume := fun t ↦
      integral_nonneg fun y ↦ mul_nonneg (hw_nonneg y) (sq_nonneg _)
    have hexp (t : ℝ) :
        ∫ y, w y * (t + ‖y - x‖) ^ 2 ∂volume =
          Z * t ^ 2 + (2 * ∫ y, w y * ‖y - x‖ ∂volume) * t +
            ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
      have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
      calc
        ∫ y, w y * (t + ‖y - x‖) ^ 2 ∂volume
          = ∫ y, ((t ^ 2 * w y + 2 * t * (w y * ‖y - x‖)) + w y * ‖y - x‖ ^ 2) ∂volume := by
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              ring
        _ = (∫ y, (t ^ 2 * w y + 2 * t * (w y * ‖y - x‖)) ∂volume) +
              ∫ y, w y * ‖y - x‖ ^ 2 ∂volume :=
              integral_add ((hw_int.const_mul (t ^ 2)).add (hw_norm1.const_mul (2 * t))) hw_norm2
        _ = (∫ y, t ^ 2 * w y ∂volume) + (∫ y, 2 * t * (w y * ‖y - x‖) ∂volume) +
              ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
              rw [integral_add (hw_int.const_mul (t ^ 2)) (hw_norm1.const_mul (2 * t))]
        _ = Z * t ^ 2 + (2 * ∫ y, w y * ‖y - x‖ ∂volume) * t +
              ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
              rw [integral_const_mul, integral_const_mul, hZ_eq]
              ring
    set B := ∫ y, w y * ‖y - x‖ ∂volume
    set C := ∫ y, w y * ‖y - x‖ ^ 2 ∂volume
    have hquad := hnonneg (-B / Z)
    rw [hexp (-B / Z)] at hquad
    have halg : Z * (-B / Z) ^ 2 + (2 * B) * (-B / Z) + C = C - B ^ 2 / Z := by
      field_simp [hZ_pos.ne']
      ring
    rw [halg] at hquad
    rw [sub_nonneg, div_le_iff₀ hZ_pos] at hquad
    linarith [mul_comm C Z]
  have hsq1 :
      ‖weightedConsensusPoint E α g - x‖ ^ 2 ≤
        (Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
  have hsq2 :
      (Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume) ^ 2 ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by
    calc
      (Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume) ^ 2
        = Z⁻¹ ^ 2 * (∫ y, w y * ‖y - x‖ ∂volume) ^ 2 := by ring
      _ ≤ Z⁻¹ ^ 2 * (Z * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = Z⁻¹ * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := by field_simp [hZ_pos.ne']
  have hnum_le :
      ∫ y, w y * ‖y - x‖ ^ 2 ∂volume ≤
        Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by
    calc
      ∫ y, w y * ‖y - x‖ ^ 2 ∂volume
        ≤ ∫ y, Real.exp (-α * eMin) * (‖y - x‖ ^ 2 * g y) ∂volume := by
            refine integral_mono hw_norm2 (hsub_m2.const_mul _) fun y ↦ ?_
            have : Real.exp (-α * eMin) * (‖y - x‖ ^ 2 * g y) =
                (Real.exp (-α * eMin) * g y) * ‖y - x‖ ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (hw_le y) (sq_nonneg _)
      _ = Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := integral_const_mul _ _
  have hdiv_le : Z⁻¹ * Real.exp (-α * eMin) ≤ gibbsUpperFactor α eMin eMax := by
    calc
      Z⁻¹ * Real.exp (-α * eMin) = Real.exp (-α * eMin) / Z := inv_mul_eq_div _ _
      _ ≤ Real.exp (-α * eMin) / Real.exp (-α * eMax) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hZ_low
      _ = gibbsUpperFactor α eMin eMax := by
            rw [← Real.exp_sub, gibbsUpperFactor_def]
            congr 1; ring
  have hint_nonneg : 0 ≤ ∫ y, ‖y - x‖ ^ 2 * g y ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hg_nonneg y)
  calc
    ‖weightedConsensusPoint E α g - x‖ ^ 2
      ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ^ 2 ∂volume := hsq1.trans hsq2
    _ ≤ Z⁻¹ * (Real.exp (-α * eMin) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZ_pos.le)
    _ = (Z⁻¹ * Real.exp (-α * eMin)) * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume := by ring
    _ ≤ gibbsUpperFactor α eMin eMax * ∫ y, ‖y - x‖ ^ 2 * g y ∂volume :=
          mul_le_mul_of_nonneg_right hdiv_le hint_nonneg

/-- First-order $L^1$ deviation bound for `weightedConsensusPoint E α g`:
`‖xHat - x‖ ≤ exp(α(E_max - E_min)) ∫ ‖y - x‖ g(y) dy`. -/
theorem norm_weightedConsensusPoint_sub_le {d : ℕ} {E g : EuclideanSpace ℝ (Fin d) → ℝ}
    {α eMin eMax : ℝ} (hα : 0 ≤ α) (hE_meas : Measurable E) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g volume) (hg_mass : ∫ x, g x ∂volume = 1)
    (hE_low : ∀ x, eMin ≤ E x) (hE_high : ∀ x, E x ≤ eMax)
    (hm1 : Integrable (fun y ↦ ‖y‖ * g y) volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖weightedConsensusPoint E α g - x‖ ≤
      gibbsUpperFactor α eMin eMax * ∫ y, ‖y - x‖ * g y ∂volume := by
  set Z := gibbsPartition E α g
  obtain ⟨hZ_low, _⟩ := gibbsPartition_bounds hα hE_meas hg_nonneg hg_int hg_mass hE_low hE_high
  have hZ_pos : 0 < Z := (Real.exp_pos _).trans_le hZ_low
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-α * E y) * g y
  have hw_nonneg (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ w y :=
    mul_nonneg (Real.exp_nonneg _) (hg_nonneg y)
  have hw_int : Integrable w volume := integrable_gibbsWeight hα hE_meas hg_nonneg hg_int hE_low
  have hw_le (y : EuclideanSpace ℝ (Fin d)) : w y ≤ Real.exp (-α * eMin) * g y :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE_low y) (neg_nonpos.mpr hα)))
      (hg_nonneg y)
  have hsub_m1 : Integrable (fun y ↦ ‖y - x‖ * g y) volume := by
    refine (hm1.add (hg_int.const_mul ‖x‖)).mono'
      (((continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
        hg_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hg_nonneg y))]
    have htri : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
    have := mul_le_mul_of_nonneg_right htri (hg_nonneg y)
    linarith [mul_comm ‖x‖ (g y)]
  have hw_vec : Integrable (fun y ↦ w y • y) volume := by
    refine (hm1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.smul aestronglyMeasurable_id) (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y), mul_comm ‖y‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg y)
  have hw_norm1 : Integrable (fun y ↦ w y * ‖y - x‖) volume := by
    refine (hsub_m1.const_mul (Real.exp (-α * eMin))).mono'
      (hw_int.aestronglyMeasurable.mul
        (continuous_norm.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nonneg y) (norm_nonneg _)),
      mul_comm ‖y - x‖ (g y), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
  have hdiff : weightedConsensusPoint E α g - x = Z⁻¹ • ∫ y, w y • (y - x) ∂volume := by
    have hrew : (fun y ↦ w y • (y - x)) = fun y ↦ w y • y - w y • x := funext fun y ↦ smul_sub _ _ _
    have hZ_eq : (∫ y, w y ∂volume) = Z := rfl
    rw [weightedConsensusPoint_def, hrew, integral_sub hw_vec (hw_int.smul_const x),
      integral_smul_const, smul_sub, smul_smul, hZ_eq, inv_mul_cancel₀ hZ_pos.ne', one_smul]
  have hnorm1 : ‖weightedConsensusPoint E α g - x‖ ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg y)]
  have hnum_le :
      ∫ y, w y * ‖y - x‖ ∂volume ≤ Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume := by
    calc
      ∫ y, w y * ‖y - x‖ ∂volume
        ≤ ∫ y, Real.exp (-α * eMin) * (‖y - x‖ * g y) ∂volume := by
            refine integral_mono hw_norm1 (hsub_m1.const_mul _) fun y ↦ ?_
            have : Real.exp (-α * eMin) * (‖y - x‖ * g y) =
                (Real.exp (-α * eMin) * g y) * ‖y - x‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (hw_le y) (norm_nonneg _)
      _ = Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume := integral_const_mul _ _
  have hdiv_le : Z⁻¹ * Real.exp (-α * eMin) ≤ gibbsUpperFactor α eMin eMax := by
    calc
      Z⁻¹ * Real.exp (-α * eMin) = Real.exp (-α * eMin) / Z := inv_mul_eq_div _ _
      _ ≤ Real.exp (-α * eMin) / Real.exp (-α * eMax) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hZ_low
      _ = gibbsUpperFactor α eMin eMax := by
            rw [← Real.exp_sub, gibbsUpperFactor_def]
            congr 1; ring
  have hint_nonneg : 0 ≤ ∫ y, ‖y - x‖ * g y ∂volume :=
    integral_nonneg fun y ↦ mul_nonneg (norm_nonneg _) (hg_nonneg y)
  calc
    ‖weightedConsensusPoint E α g - x‖
      ≤ Z⁻¹ * ∫ y, w y * ‖y - x‖ ∂volume := hnorm1
    _ ≤ Z⁻¹ * (Real.exp (-α * eMin) * ∫ y, ‖y - x‖ * g y ∂volume) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZ_pos.le)
    _ = (Z⁻¹ * Real.exp (-α * eMin)) * ∫ y, ‖y - x‖ * g y ∂volume := by ring
    _ ≤ gibbsUpperFactor α eMin eMax * ∫ y, ‖y - x‖ * g y ∂volume :=
          mul_le_mul_of_nonneg_right hdiv_le hint_nonneg

end Papers.arxiv_2306_09199
