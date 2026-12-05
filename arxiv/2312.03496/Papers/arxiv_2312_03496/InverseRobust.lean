module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kent-Andre Mardal, Jarle Sogn, Marius
   Zeinhofer, "Variational Formulations of the Strong Formulation -- Forward and Inverse
   Modeling using Isogeometric Analysis and Physics-Informed Networks", arXiv:2312.03496,
   https://arxiv.org/abs/2312.03496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03496.InverseProblem

/-!
# Parameter-Robust Well-Posedness of the Inverse Problem (`arXiv:2312.03496`, Remark 1)

This module formalizes Remark 1 of Section 3 in Mardal–Sogn–Zeinhofer (`arXiv:2312.03496`,
`main.tex`, lines 267–273), establishing unconditional parameter-robust well-posedness and a priori
stability of the penalized Lagrangian saddle-point system for all `0 < β` and `0 < γ` (without
requiring `β ≤ γ`):

- Parameter-robust weight `\hat{β} = (1 / β² + 1 / γ²)^{-1/2}` (`robustWeight β γ`) identities and
  bounds (`robustWeight_sq`, `robustWeight_div_gamma_lt_one`, `robustWeight_le_left`,
  `robustWeight_le_right`).
- Parameter-robust spaces `V_{\hat{β}} = WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)`,
  `G_β = ControlSpace Ω β`, and `M_{\hat{β}} = RobustMultiplierSpace Ω β γ`, with saddle-point
  system `IsRobustInverseSaddleSolution` and bilinear form `robustInverseSaddleForm`.
- Direct parameter-uniform inf–sup stability `robustInverseSaddleForm_satisfiesInfSupWith` with
  constant `1 / 14` across all `0 < β, 0 < γ`, unconditional well-posedness
  `existsUnique_robustInverseSaddle`, and uniform a priori estimates `norm_robustInverseSaddle_le`
  and `norm_robustInverseSaddle_le_data`.

## Main declarations

- `robustWeight_sq`, `robustWeight_div_gamma_sq`, `robustWeight_div_gamma_lt_one`,
  `abs_robustWeight_div_gamma_le_one`, `robustWeight_div_beta_sq`, `robustWeight_le_left`,
  `robustWeight_le_right`.
- `IsRobustInverseSaddleSolution`, `RobustInversePrimalSpace`, `robustInversePrimalForm`,
  `robustInverseConstraintForm`, `robustInversePrimalRhs`, `robustInverseSaddleForm`.
- `robustInversePrimalForm_coercive_on_ker`, `robustInverseSaddleForm_satisfiesInfSupWith`,
  `robustInverseSaddleForm_isAdjointNondegenerate`, `existsUnique_robustInverseSaddle`,
  `norm_robustInversePrimalRhs_le`, `norm_robustInverseSaddle_le`,
  `norm_robustInverseSaddle_le_data`.

## Source correspondence

- `main.tex` (Section 3, Remark 1, lines 267–273):
  - Penalty ratio and weight bounds: `robustWeight_div_gamma_lt_one`, `robustWeight_le_left`,
    `robustWeight_le_right`.
  - Parameter-robust saddle-point system and well-posedness: `IsRobustInverseSaddleSolution`,
    `robustInverseSaddleForm`, `robustInverseSaddleForm_satisfiesInfSupWith`,
    `existsUnique_robustInverseSaddle`, `norm_robustInversePrimalRhs_le`,
    `norm_robustInverseSaddle_le`, `norm_robustInverseSaddle_le_data`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2312_03496

/-! ### Parameter-Robust Spaces (`Remark 1`, lines 267–273) -/

section ParameterRobust

variable {d : ℕ}

/-- Exact square of `\hat{β} = (1/β² + 1/γ²)^{-1/2}`: `\hat{β}² = β² γ² / (β² + γ²)`. -/
theorem robustWeight_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    robustWeight β γ ^ 2 = (β ^ 2 * γ ^ 2) / (β ^ 2 + γ ^ 2) := by
  have h1 : (robustWeight β γ)⁻¹ ^ 2 = (β ^ 2 + γ ^ 2) / (β ^ 2 * γ ^ 2) := by
    rw [robustWeight_inv_sq hβ hγ]; field_simp; ring
  have h2 : robustWeight β γ ^ 2 = ((robustWeight β γ)⁻¹ ^ 2)⁻¹ := by rw [inv_pow, inv_inv]
  rw [h2, h1, inv_div]

/-- Exact penalty ratio `(\hat{β} / γ)² = β² / (β² + γ²)` (`main.tex`, Remark 1). -/
theorem robustWeight_div_gamma_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (robustWeight β γ / γ) ^ 2 = β ^ 2 / (β ^ 2 + γ ^ 2) := by
  rw [div_pow, robustWeight_sq hβ hγ]
  have hγne : γ ≠ 0 := hγ.ne'
  field_simp

/-- Unconditional strict penalty bound `(\hat{β} / γ)² < 1` for all `0 < β, 0 < γ`
(`main.tex`, Remark 1, lines 269–272). -/
theorem robustWeight_div_gamma_lt_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (robustWeight β γ / γ) ^ 2 < 1 := by
  rw [robustWeight_div_gamma_sq hβ hγ,
    div_lt_one (add_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hγ))]
  linarith [sq_pos_of_pos hγ]

/-- Unconditional unit penalty bound `|\hat{β} / γ| ≤ 1` for all `0 < β, 0 < γ`. -/
theorem abs_robustWeight_div_gamma_le_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    |robustWeight β γ / γ| ≤ 1 := by
  have hpos : 0 < robustWeight β γ / γ := div_pos (robustWeight_pos hβ hγ) hγ
  rw [abs_of_pos hpos]
  have hsq : (robustWeight β γ / γ) ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]; exact (robustWeight_div_gamma_lt_one hβ hγ).le
  exact (sq_le_sq₀ hpos.le zero_le_one).mp hsq

/-- Exact inf–sup weight ratio `(\hat{β} / β)² = γ² / (β² + γ²)`. -/
theorem robustWeight_div_beta_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    (robustWeight β γ / β) ^ 2 = γ ^ 2 / (β ^ 2 + γ ^ 2) := by
  rw [div_pow, robustWeight_sq hβ hγ]
  have hβne : β ≠ 0 := hβ.ne'
  field_simp

/-- Comparison `\hat{β} ≤ β` for all `0 < β, 0 < γ`. -/
theorem robustWeight_le_left {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    robustWeight β γ ≤ β := by
  have hpos := robustWeight_pos hβ hγ
  have hsq : robustWeight β γ ^ 2 ≤ β ^ 2 := by
    rw [robustWeight_sq hβ hγ,
      div_le_iff₀ (add_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hγ))]
    nlinarith [sq_pos_of_pos hβ]
  exact (sq_le_sq₀ hpos.le hβ.le).mp hsq

/-- Comparison `\hat{β} ≤ γ` for all `0 < β, 0 < γ`. -/
theorem robustWeight_le_right {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    robustWeight β γ ≤ γ := by
  have hpos := robustWeight_pos hβ hγ
  have hsq : robustWeight β γ ^ 2 ≤ γ ^ 2 := by
    rw [robustWeight_sq hβ hγ,
      div_le_iff₀ (add_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hγ))]
    nlinarith [sq_pos_of_pos hγ]
  exact (sq_le_sq₀ hpos.le hγ.le).mp hsq

/-- Penalized Lagrangian saddle-point system posed on the parameter-robust spaces
`V_{\hat{β}} = WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)`, `G_β = ControlSpace Ω β`, and
`M_{\hat{β}} = RobustMultiplierSpace Ω β γ` (`main.tex`, Remark 1, lines 270–272). -/
def IsRobustInverseSaddleSolution (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < robustWeight β γ)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)) (f : ControlSpace Ω β)
    (lam : RobustMultiplierSpace Ω β γ) : Prop :=
  (∀ v : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ),
    ⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL v⟫_ℝ +
      ⟪lam.toLp, -WeightedH20Space.weakLaplacianL v⟫_ℝ =
      ⟪ud, WeightedH20Space.restrGammaL v⟫_ℝ) ∧
  (∀ g : ControlSpace Ω β,
    β ^ 2 * ⟪f.toLp, g.toLp⟫_ℝ + ⟪lam.toLp, -g.toLp⟫_ℝ = β ^ 2 * ⟪fp, g.toLp⟫_ℝ) ∧
  (∀ mu : RobustMultiplierSpace Ω β γ,
    ⟪-WeightedH20Space.weakLaplacianL u - f.toLp, mu.toLp⟫_ℝ -
      (1 / γ ^ 2) * ⟪lam.toLp, mu.toLp⟫_ℝ = 0)

/-- Parameter-robust primal product Hilbert space `V_{\hat{β}} × G_β`. -/
abbrev RobustInversePrimalSpace (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ) :=
  WithLp 2 (WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ) × ControlSpace Ω β)

/-- Continuous first coordinate projection
`RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ] V_{\hat{β}}`. -/
@[expose]
def robustPrimalFst (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] :
    RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ]
      WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ) :=
  (ContinuousLinearMap.fst ℝ (WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ))
    (ControlSpace Ω β)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ))
      (ControlSpace Ω β)).toContinuousLinearMap

/-- Continuous second coordinate projection `RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ] G_β`.
-/
@[expose]
def robustPrimalSnd (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] :
    RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ] ControlSpace Ω β :=
  (ContinuousLinearMap.snd ℝ (WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ))
    (ControlSpace Ω β)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ))
      (ControlSpace Ω β)).toContinuousLinearMap

/-- Primal bilinear form on `RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ`. -/
@[expose]
def robustInversePrimalForm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] :
    RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ]
      RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ] ℝ :=
  let rΓ := WeightedH20Space.restrGammaL.comp (robustPrimalFst Ω Γ hΓΩ hreg β γ)
  let innΓ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  let innG := (innerSL ℝ : ControlSpace Ω β →L[ℝ] ControlSpace Ω β →L[ℝ] ℝ)
  innΓ.bilinearComp rΓ rΓ +
    innG.bilinearComp (robustPrimalSnd Ω Γ hΓΩ hreg β γ) (robustPrimalSnd Ω Γ hΓΩ hreg β γ)

@[simp]
theorem robustInversePrimalForm_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)]
    (p q : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) :
    robustInversePrimalForm Ω Γ hΓΩ hreg β γ p q =
      ⟪WeightedH20Space.restrGammaL p.ofLp.1, WeightedH20Space.restrGammaL q.ofLp.1⟫_ℝ +
        β ^ 2 * ⟪p.ofLp.2.toLp, q.ofLp.2.toLp⟫_ℝ :=
  rfl

/-- Parameter-uniform bilinear Cauchy–Schwarz bound on `RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ`.
-/
theorem abs_robustInversePrimalForm_le
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)]
    (p q : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) :
    |robustInversePrimalForm Ω Γ hΓΩ hreg β γ p q| ≤ ‖p‖ * ‖q‖ :=
  abs_primalForm_le_aux p q

/-- Constraint bilinear form between `RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ` and
`RobustMultiplierSpace Ω β γ`. -/
@[expose]
def robustInverseConstraintForm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)] :
    RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ →L[ℝ] RobustMultiplierSpace Ω β γ →L[ℝ] ℝ :=
  let lhsL := (-WeightedH20Space.weakLaplacianL).comp (robustPrimalFst Ω Γ hΓΩ hreg β γ) -
    WeightedLpSpace.toLpL.comp (robustPrimalSnd Ω Γ hΓΩ hreg β γ)
  let innΩ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  innΩ.bilinearComp lhsL WeightedLpSpace.toLpL

@[simp]
theorem robustInverseConstraintForm_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (p : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) (mu : RobustMultiplierSpace Ω β γ) :
    robustInverseConstraintForm Ω Γ hΓΩ hreg β γ p mu =
      ⟪-WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp, mu.toLp⟫_ℝ :=
  rfl

/-- Right-hand side functional on `RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ`. -/
@[expose]
def robustInversePrimalRhs (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) :=
  let innΓ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  let innΩ := (innerSL ℝ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] ℝ)
  (innΓ ud).comp (WeightedH20Space.restrGammaL.comp (robustPrimalFst Ω Γ hΓΩ hreg β γ)) +
    (β ^ 2) • ((innΩ fp).comp (WeightedLpSpace.toLpL.comp (robustPrimalSnd Ω Γ hΓΩ hreg β γ)))

@[simp]
theorem robustInversePrimalRhs_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (y : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) :
    robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp y =
      ⟪ud, WeightedH20Space.restrGammaL y.ofLp.1⟫_ℝ + β ^ 2 * ⟪fp, y.ofLp.2.toLp⟫_ℝ :=
  rfl

/-- Operator norm bound `‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp‖ ≤ ‖ud‖ + β * ‖fp‖`. -/
theorem norm_robustInversePrimalRhs_le (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < robustWeight β γ)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp‖ ≤ ‖ud‖ + β * ‖fp‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (mul_nonneg hβ.out.le (norm_nonneg _))) fun y ↦ by
      rw [robustInversePrimalRhs_apply, Real.norm_eq_abs]; exact abs_primalRhs_le_aux ud fp y

theorem robustInversePrimalForm_coercive_on_ker
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (hγ : 0 < γ)
    (p : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
    (hp : p ∈ (robustInverseConstraintForm Ω Γ hΓΩ hreg β γ).ker) :
    (1 / 2) * ‖p‖ ^ 2 ≤ robustInversePrimalForm Ω Γ hΓΩ hreg β γ p p := by
  have hker_eq : -WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hk := congrArg (fun φ : RobustMultiplierSpace Ω β γ →L[ℝ] ℝ ↦
      φ ⟨-WeightedH20Space.weakLaplacianL p.ofLp.1 - p.ofLp.2.toLp⟩) hp
    simpa [robustInverseConstraintForm_apply] using hk
  have hf_norm : ‖p.ofLp.2.toLp‖ ^ 2 = ‖WeightedH20Space.weakLaplacianL p.ofLp.1‖ ^ 2 := by
    rw [(sub_eq_zero.mp hker_eq).symm, norm_neg]
  have hβhat_le : robustWeight β γ ^ 2 ≤ β ^ 2 :=
    (sq_le_sq₀ (robustWeight_pos hβ.out hγ).le hβ.out.le).mpr (robustWeight_le_left hβ.out hγ)
  have hp_sq : ‖p‖ ^ 2 =
      ‖WeightedH20Space.restrGammaL p.ofLp.1‖ ^ 2 +
        robustWeight β γ ^ 2 * ‖WeightedH20Space.weakLaplacianL p.ofLp.1‖ ^ 2 +
        β ^ 2 * ‖p.ofLp.2.toLp‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = _
    rw [WeightedH20Space.norm_sq_eq, WeightedLpSpace.norm_sq_eq]
  have ha_eq : robustInversePrimalForm Ω Γ hΓΩ hreg β γ p p =
      ‖WeightedH20Space.restrGammaL p.ofLp.1‖ ^ 2 + β ^ 2 * ‖p.ofLp.2.toLp‖ ^ 2 := by
    rw [robustInversePrimalForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [hp_sq, ← hf_norm, ha_eq]
  nlinarith [sq_nonneg ‖WeightedH20Space.restrGammaL p.ofLp.1‖,
    sq_nonneg ‖WeightedH20Space.weakLaplacianL p.ofLp.1‖]

/-- Full symmetric penalized saddle-point bilinear form on
`WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ × RobustMultiplierSpace Ω β γ)`
(`main.tex`, Remark 1, lines 267–273). -/
def robustInverseSaddleForm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)] :
    WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ × RobustMultiplierSpace Ω β γ) →L[ℝ]
      WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ × RobustMultiplierSpace Ω β γ) →L[ℝ]
        ℝ :=
  ContinuousLinearMap.penalizedSaddleForm
    (robustInversePrimalForm Ω Γ hΓΩ hreg β γ)
    (robustInverseConstraintForm Ω Γ hΓΩ hreg β γ)
    (robustWeight β γ / γ)

/-- Definitional unfolding of `robustInverseSaddleForm`. -/
theorem robustInverseSaddleForm_def (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)] :
    robustInverseSaddleForm Ω Γ hΓΩ hreg β γ =
      ContinuousLinearMap.penalizedSaddleForm
        (robustInversePrimalForm Ω Γ hΓΩ hreg β γ)
        (robustInverseConstraintForm Ω Γ hΓΩ hreg β γ)
        (robustWeight β γ / γ) := by
  rw [robustInverseSaddleForm]

/-- Pointwise evaluation of `robustInverseSaddleForm`. -/
theorem robustInverseSaddleForm_apply (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (z w : WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ ×
      RobustMultiplierSpace Ω β γ)) :
    robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z w =
      robustInversePrimalForm Ω Γ hΓΩ hreg β γ z.ofLp.1 w.ofLp.1 +
        robustInverseConstraintForm Ω Γ hΓΩ hreg β γ w.ofLp.1 z.ofLp.2 +
        robustInverseConstraintForm Ω Γ hΓΩ hreg β γ z.ofLp.1 w.ofLp.2 -
        (robustWeight β γ / γ) ^ 2 * ⟪z.ofLp.2, w.ofLp.2⟫_ℝ :=
  ContinuousLinearMap.penalizedSaddleForm_apply _ _ _ z w

/-- Symmetry of `robustInverseSaddleForm`. -/
theorem robustInverseSaddleForm_symm (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (z w : WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ ×
      RobustMultiplierSpace Ω β γ)) :
    robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z w =
      robustInverseSaddleForm Ω Γ hΓΩ hreg β γ w z :=
  ContinuousLinearMap.penalizedSaddleForm_symm
    (fun x y ↦ by simp only [robustInversePrimalForm_apply, real_inner_comm]) _ _ z w

private def robustInverseTestVec {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ) [Fact (0 < robustWeight β γ)]
    (u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)) (f : ControlSpace Ω β)
    (lam : RobustMultiplierSpace Ω β γ) :
    WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ × RobustMultiplierSpace Ω β γ) :=
  WithLp.toLp 2 (WithLp.toLp 2 (u, ⟨f.toLp - (1 / (2 * β ^ 2)) • lam.toLp⟩),
    ⟨-lam.toLp - ((1 / 4) * robustWeight β γ ^ 2) • WeightedH20Space.weakLaplacianL u⟩)

private lemma robust_infsup_algebra {β γ βhat a b c r c_bc c_ba c_ca : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hβ_le : βhat ^ 2 ≤ β ^ 2) (hγ_le : βhat ^ 2 ≤ γ ^ 2)
    (hbc : c_bc ≤ b * c) (hba : -(b * a) ≤ c_ba) (hca : -(c * a) ≤ c_ca) :
    (1 / 8) * (r ^ 2 + βhat ^ 2 * a ^ 2 + β ^ 2 * b ^ 2 + (1 / β ^ 2 + 1 / γ ^ 2) * c ^ 2) ≤
      r ^ 2 + β ^ 2 * b ^ 2 + (1 / 4) * βhat ^ 2 * a ^ 2 +
        (1 / (2 * β ^ 2) + 1 / γ ^ 2) * c ^ 2 -
        (1 / 2) * c_bc + (1 / 4) * βhat ^ 2 * c_ba + (βhat ^ 2 / (4 * γ ^ 2)) * c_ca := by
  have hβne : β ≠ 0 := hβ.ne'
  have hγne : γ ≠ 0 := hγ.ne'
  have h1 : -(1 / 4) * β ^ 2 * b ^ 2 - (1 / (4 * β ^ 2)) * c ^ 2 ≤ -(1 / 2) * c_bc := by
    have hsq : 0 ≤ ((1 / 2) * β * b - (1 / (2 * β)) * c) ^ 2 := sq_nonneg _
    have hid : ((1 / 2) * β * b - (1 / (2 * β)) * c) ^ 2 =
        (1 / 4) * β ^ 2 * b ^ 2 - (1 / 2) * (b * c) + (1 / (4 * β ^ 2)) * c ^ 2 := by
      field_simp; ring
    linarith
  have h2 : -(1 / 16) * βhat ^ 2 * a ^ 2 - (1 / 4) * β ^ 2 * b ^ 2 ≤
      (1 / 4) * βhat ^ 2 * c_ba := by
    have ham : -(1 / 4) * b ^ 2 - (1 / 16) * a ^ 2 ≤ (1 / 4) * c_ba := by
      nlinarith [sq_nonneg ((1 / 2) * b - (1 / 4) * a)]
    have hmul := mul_le_mul_of_nonneg_left ham (sq_nonneg βhat)
    have hble := mul_le_mul_of_nonneg_right hβ_le (sq_nonneg b)
    linarith
  have h3 : -(1 / 16) * βhat ^ 2 * a ^ 2 - (1 / (4 * γ ^ 2)) * c ^ 2 ≤
      (βhat ^ 2 / (4 * γ ^ 2)) * c_ca := by
    have ham : -(1 / (4 * γ ^ 4)) * c ^ 2 - (1 / 16) * a ^ 2 ≤ (1 / (4 * γ ^ 2)) * c_ca := by
      have hmul_cs := mul_le_mul_of_nonneg_left hca (by positivity : (0 : ℝ) ≤ 1 / (4 * γ ^ 2))
      have hsq : 0 ≤ ((1 / (2 * γ ^ 2)) * c - (1 / 4) * a) ^ 2 := sq_nonneg _
      have hid : ((1 / (2 * γ ^ 2)) * c - (1 / 4) * a) ^ 2 =
          (1 / (4 * γ ^ 4)) * c ^ 2 - (1 / (4 * γ ^ 2)) * (c * a) + (1 / 16) * a ^ 2 := by
        field_simp; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left ham (sq_nonneg βhat)
    have hγle : βhat ^ 2 * (1 / (4 * γ ^ 4)) ≤ 1 / (4 * γ ^ 2) :=
      (mul_le_mul_of_nonneg_right hγ_le (by positivity)).trans_eq (by field_simp)
    have hcle := mul_le_mul_of_nonneg_right hγle (sq_nonneg c)
    have hrew : βhat ^ 2 * ((1 / (4 * γ ^ 2)) * c_ca) = (βhat ^ 2 / (4 * γ ^ 2)) * c_ca := by ring
    linarith
  have hsplit : (1 / (2 * β ^ 2) + 1 / γ ^ 2) * c ^ 2 -
      (1 / (4 * β ^ 2)) * c ^ 2 - (1 / (4 * γ ^ 2)) * c ^ 2 =
      (1 / 4) * ((1 / β ^ 2) * c ^ 2) + (3 / 4) * ((1 / γ ^ 2) * c ^ 2) := by
    field_simp; ring
  have hr0 : 0 ≤ r ^ 2 := sq_nonneg _
  have hb0 : 0 ≤ β ^ 2 * b ^ 2 := by positivity
  have hcβ0 : 0 ≤ (1 / β ^ 2) * c ^ 2 := by positivity
  have hcγ0 : 0 ≤ (1 / γ ^ 2) * c ^ 2 := by positivity
  linarith

private lemma robustInverseSaddleForm_test_lower
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [hβhat : Fact (0 < robustWeight β γ)]
    [Fact (0 < (robustWeight β γ)⁻¹)] (hγ : 0 < γ)
    (u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)) (f : ControlSpace Ω β)
    (lam : RobustMultiplierSpace Ω β γ) :
    (1 / 8) * ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ ^ 2 ≤
      robustInverseSaddleForm Ω Γ hΓΩ hreg β γ
        (WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
          RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam))
        (robustInverseTestVec β γ u f lam) := by
  set uΓ := WeightedH20Space.restrGammaL u
  set Δu := WeightedH20Space.weakLaplacianL u
  have hβne : β ≠ 0 := hβ.out.ne'
  have hγne : γ ≠ 0 := hγ.ne'
  have hβhat_ne : robustWeight β γ ≠ 0 := hβhat.out.ne'
  have hexpand :
      robustInverseSaddleForm Ω Γ hΓΩ hreg β γ
          (WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
            RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam))
          (robustInverseTestVec β γ u f lam) =
        ‖uΓ‖ ^ 2 + β ^ 2 * ‖f.toLp‖ ^ 2 + (1 / 4) * robustWeight β γ ^ 2 * ‖Δu‖ ^ 2 +
          (1 / (2 * β ^ 2) + 1 / γ ^ 2) * ‖lam.toLp‖ ^ 2 -
          (1 / 2) * ⟪f.toLp, lam.toLp⟫_ℝ +
          (1 / 4) * robustWeight β γ ^ 2 * ⟪f.toLp, Δu⟫_ℝ +
          (robustWeight β γ ^ 2 / (4 * γ ^ 2)) * ⟪lam.toLp, Δu⟫_ℝ := by
    rw [robustInverseSaddleForm_apply, robustInversePrimalForm_apply,
      robustInverseConstraintForm_apply, robustInverseConstraintForm_apply,
      WeightedLpSpace.inner_eq]
    change ⟪uΓ, uΓ⟫_ℝ + β ^ 2 * ⟪f.toLp, f.toLp - (1 / (2 * β ^ 2)) • lam.toLp⟫_ℝ +
        ⟪-Δu - (f.toLp - (1 / (2 * β ^ 2)) • lam.toLp), lam.toLp⟫_ℝ +
        ⟪-Δu - f.toLp, -lam.toLp - ((1 / 4) * robustWeight β γ ^ 2) • Δu⟫_ℝ -
        (robustWeight β γ / γ) ^ 2 * ((robustWeight β γ)⁻¹ ^ 2 *
          ⟪lam.toLp, -lam.toLp - ((1 / 4) * robustWeight β γ ^ 2) • Δu⟫_ℝ) = _
    have hsub : -Δu - (f.toLp - (1 / (2 * β ^ 2)) • lam.toLp) =
        (-Δu - f.toLp) + (1 / (2 * β ^ 2)) • lam.toLp := by abel
    rw [hsub, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_sub_right, inner_smul_right, inner_sub_right, inner_neg_right, inner_smul_right,
      inner_sub_right, inner_neg_right, inner_smul_right, inner_sub_left (-Δu) f.toLp Δu,
      inner_neg_left Δu Δu, real_inner_self_eq_norm_sq uΓ, real_inner_self_eq_norm_sq f.toLp,
      real_inner_self_eq_norm_sq lam.toLp, real_inner_self_eq_norm_sq Δu]
    have hc1 : β ^ 2 * (1 / (2 * β ^ 2)) = 1 / 2 := by field_simp
    have hc2 : (robustWeight β γ / γ) ^ 2 * (robustWeight β γ)⁻¹ ^ 2 = 1 / γ ^ 2 := by field_simp
    have hc3 : (robustWeight β γ / γ) ^ 2 *
        ((robustWeight β γ)⁻¹ ^ 2 * ((1 / 4) * robustWeight β γ ^ 2)) =
        robustWeight β γ ^ 2 / (4 * γ ^ 2) := by field_simp
    linear_combination
      -⟪f.toLp, lam.toLp⟫_ℝ * hc1 + ‖lam.toLp‖ ^ 2 * hc2 + ⟪lam.toLp, Δu⟫_ℝ * hc3
  have hz_sq : ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ ^ 2 =
      ‖uΓ‖ ^ 2 + robustWeight β γ ^ 2 * ‖Δu‖ ^ 2 + β ^ 2 * ‖f.toLp‖ ^ 2 +
        (1 / β ^ 2 + 1 / γ ^ 2) * ‖lam.toLp‖ ^ 2 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam))
    have h2 := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
    change ‖_‖ ^ 2 = ‖(WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)‖ ^ 2 +
      ‖lam‖ ^ 2 at h1
    change ‖_‖ ^ 2 = ‖u‖ ^ 2 + ‖f‖ ^ 2 at h2
    rw [h1, h2, WeightedH20Space.norm_sq_eq, WeightedLpSpace.norm_sq_eq,
      WeightedLpSpace.norm_sq_eq, robustWeight_inv_sq hβ.out hγ]
  rw [hexpand, hz_sq]
  exact robust_infsup_algebra hβ.out hγ
    ((sq_le_sq₀ hβhat.out.le hβ.out.le).mpr (robustWeight_le_left hβ.out hγ))
    ((sq_le_sq₀ hβhat.out.le hγ.le).mpr (robustWeight_le_right hβ.out hγ))
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    ((neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _))
    ((neg_le_neg (abs_real_inner_le_norm _ _)).trans (neg_abs_le _))

private lemma robustInverseSaddleForm_test_norm_le
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [hβ : Fact (0 < β)] [hβhat : Fact (0 < robustWeight β γ)]
    [Fact (0 < (robustWeight β γ)⁻¹)] (hγ : 0 < γ)
    (u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)) (f : ControlSpace Ω β)
    (lam : RobustMultiplierSpace Ω β γ) :
    ‖robustInverseTestVec β γ u f lam‖ ≤
      (7 / 4) * ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ := by
  set g : ControlSpace Ω β := ⟨f.toLp - (1 / (2 * β ^ 2)) • lam.toLp⟩
  set mu : RobustMultiplierSpace Ω β γ :=
    ⟨-lam.toLp - ((1 / 4) * robustWeight β γ ^ 2) • WeightedH20Space.weakLaplacianL u⟩
  have hβpos : 0 < β := hβ.out
  have hβhat_pos : 0 < robustWeight β γ := hβhat.out
  have hlam_β : (1 / β) * ‖lam.toLp‖ ≤ ‖lam‖ := by
    have hsq : ((1 / β) * ‖lam.toLp‖) ^ 2 ≤ ‖lam‖ ^ 2 := by
      rw [WeightedLpSpace.norm_sq_eq, robustWeight_inv_sq hβpos hγ, mul_pow, div_pow, one_pow]
      have hγnn : 0 ≤ (1 / γ ^ 2) * ‖lam.toLp‖ ^ 2 := by positivity
      linarith
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hlap_u : robustWeight β γ * ‖WeightedH20Space.weakLaplacianL u‖ ≤ ‖u‖ := by
    have hsq : (robustWeight β γ * ‖WeightedH20Space.weakLaplacianL u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [WeightedH20Space.norm_sq_eq, mul_pow]
      linarith [sq_nonneg ‖WeightedH20Space.restrGammaL u‖]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hg_le : ‖g‖ ≤ ‖f‖ + (1 / 2) * ‖lam‖ := by
    rw [WeightedLpSpace.norm_eq]
    calc β * ‖f.toLp - (1 / (2 * β ^ 2)) • lam.toLp‖
        ≤ β * (‖f.toLp‖ + ‖(1 / (2 * β ^ 2)) • lam.toLp‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβpos.le
      _ = β * ‖f.toLp‖ + (1 / 2) * ((1 / β) * ‖lam.toLp‖) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
      _ ≤ ‖f‖ + (1 / 2) * ‖lam‖ := by rw [WeightedLpSpace.norm_eq]; linarith
  have hmu_le : ‖mu‖ ≤ ‖lam‖ + (1 / 4) * ‖u‖ := by
    rw [WeightedLpSpace.norm_eq]
    calc (robustWeight β γ)⁻¹ * ‖-lam.toLp - ((1 / 4) * robustWeight β γ ^ 2) •
            WeightedH20Space.weakLaplacianL u‖
        ≤ (robustWeight β γ)⁻¹ * (‖-lam.toLp‖ +
            ‖((1 / 4) * robustWeight β γ ^ 2) • WeightedH20Space.weakLaplacianL u‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hβhat_pos.le)
      _ = (robustWeight β γ)⁻¹ * ‖lam.toLp‖ +
            (1 / 4) * (robustWeight β γ * ‖WeightedH20Space.weakLaplacianL u‖) := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hne : robustWeight β γ ≠ 0 := hβhat_pos.ne'
          field_simp
      _ ≤ ‖lam‖ + (1 / 4) * ‖u‖ := by rw [WeightedLpSpace.norm_eq]; linarith
  have hw_sq : ‖robustInverseTestVec β γ u f lam‖ ^ 2 = ‖u‖ ^ 2 + ‖g‖ ^ 2 + ‖mu‖ ^ 2 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (robustInverseTestVec β γ u f lam)
    have h2 := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (u, g) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
    change ‖_‖ ^ 2 = ‖(WithLp.toLp 2 (u, g) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)‖ ^ 2 +
      ‖mu‖ ^ 2 at h1
    change ‖_‖ ^ 2 = ‖u‖ ^ 2 + ‖g‖ ^ 2 at h2
    rw [h1, h2]
  have hz_sq : ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ ^ 2 =
      ‖u‖ ^ 2 + ‖f‖ ^ 2 + ‖lam‖ ^ 2 := by
    have h1 := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam))
    have h2 := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
    change ‖_‖ ^ 2 = ‖(WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)‖ ^ 2 +
      ‖lam‖ ^ 2 at h1
    change ‖_‖ ^ 2 = ‖u‖ ^ 2 + ‖f‖ ^ 2 at h2
    rw [h1, h2]
  have hg_sq : ‖g‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + (1 / 2) * ‖lam‖ ^ 2 := by
    have h1 : ‖g‖ ^ 2 ≤ (‖f‖ + (1 / 2) * ‖lam‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hg_le
    nlinarith [sq_nonneg (‖f‖ - (1 / 2) * ‖lam‖)]
  have hmu_sq : ‖mu‖ ^ 2 ≤ 2 * ‖lam‖ ^ 2 + (1 / 8) * ‖u‖ ^ 2 := by
    have h1 : ‖mu‖ ^ 2 ≤ (‖lam‖ + (1 / 4) * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hmu_le
    nlinarith [sq_nonneg (‖lam‖ - (1 / 4) * ‖u‖)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, hw_sq, hz_sq]
  linarith [sq_nonneg ‖u‖, sq_nonneg ‖f‖, sq_nonneg ‖lam‖]

/-- **Parameter-Uniform Inf–Sup Stability on Parameter-Robust Spaces (`Remark 1`, `main.tex`,
lines 267–273)**: for **all** `0 < β` and `0 < γ` (without any `β ≤ γ` restriction), the full
penalized saddle-point bilinear form `robustInverseSaddleForm` satisfies the inf–sup condition with
explicit parameter-independent constant `1 / 14`. -/
theorem robustInverseSaddleForm_satisfiesInfSupWith
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)] (hγ : 0 < γ) :
    (robustInverseSaddleForm Ω Γ hΓΩ hreg β γ).SatisfiesInfSupWith (1 / 14) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨by norm_num, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hz_eq : WithLp.toLp 2 ((WithLp.toLp 2 (z.ofLp.1.ofLp.1, z.ofLp.1.ofLp.2) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), z.ofLp.2) = z := by
      rw [WithLp.toLp_ofLp 2 z.ofLp.1, WithLp.toLp_ofLp 2 z]
    let w := robustInverseTestVec β γ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 z.ofLp.2
    have hlow : (1 / 8) * ‖z‖ ^ 2 ≤ robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z w := by
      have h := robustInverseSaddleForm_test_lower β γ hγ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 z.ofLp.2
      rwa [hz_eq] at h
    have hnorm : ‖w‖ ≤ (7 / 4) * ‖z‖ := by
      have h := robustInverseSaddleForm_test_norm_le β γ hγ z.ofLp.1.ofLp.1 z.ofLp.1.ofLp.2 z.ofLp.2
      rwa [hz_eq] at h
    have hchain : (1 / 8) * ‖z‖ ^ 2 ≤
        ‖robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z‖ * ((7 / 4) * ‖z‖) :=
      calc (1 / 8) * ‖z‖ ^ 2
          ≤ robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z w := hlow
        _ ≤ ‖robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z w‖ := Real.le_norm_self _
        _ ≤ ‖robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z‖ * ‖w‖ :=
            (robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z).le_opNorm _
        _ ≤ ‖robustInverseSaddleForm Ω Γ hΓΩ hreg β γ z‖ * ((7 / 4) * ‖z‖) :=
            mul_le_mul_of_nonneg_left hnorm (ContinuousLinearMap.opNorm_nonneg _)
    nlinarith

/-- Adjoint nondegeneracy of `robustInverseSaddleForm`, immediate from symmetry and
`robustInverseSaddleForm_satisfiesInfSupWith`. -/
theorem robustInverseSaddleForm_isAdjointNondegenerate
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)] (hγ : 0 < γ) :
    (robustInverseSaddleForm Ω Γ hΓΩ hreg β γ).IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
  intro w hw
  have hinf := robustInverseSaddleForm_satisfiesInfSupWith Ω Γ hΓΩ hreg β γ hγ
  have hzero : robustInverseSaddleForm Ω Γ hΓΩ hreg β γ w = 0 := by
    ext z; rw [robustInverseSaddleForm_symm, hw z, zero_apply]
  have hle := hinf.mul_norm_le w
  rw [hzero, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg w))

private def robustInverseSaddleRhs {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    StrongDual ℝ
      (WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ × RobustMultiplierSpace Ω β γ)) :=
  (robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp).comp
    ((ContinuousLinearMap.fst ℝ (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
      (RobustMultiplierSpace Ω β γ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ)
        (RobustMultiplierSpace Ω β γ)).toContinuousLinearMap)

private lemma norm_robustInverseSaddleRhs_le {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖robustInverseSaddleRhs (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp‖ ≤
      ‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun w ↦ ?_
  change ‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp w.ofLp.1‖ ≤ _
  have hw_sq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
  have hw1 : ‖w.ofLp.1‖ ≤ ‖w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖w.ofLp.2‖])
  exact ((robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp).le_opNorm w.ofLp.1).trans
    (mul_le_mul_of_nonneg_left hw1 (ContinuousLinearMap.opNorm_nonneg _))

private lemma isRobustInverseSaddleSolution_iff_saddleForm
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} {β γ : ℝ}
    [Fact (0 < β)] [hβhat : Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)) (f : ControlSpace Ω β)
    (lam : RobustMultiplierSpace Ω β γ) :
    IsRobustInverseSaddleSolution Ω Γ β γ ud fp u f lam ↔
      ∀ w : WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ ×
          RobustMultiplierSpace Ω β γ),
        robustInverseSaddleForm Ω Γ hΓΩ hreg β γ
            (WithLp.toLp 2 ((WithLp.toLp 2 (u, f) :
              RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)) w =
          robustInverseSaddleRhs (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp w := by
  have hβhat_ne : robustWeight β γ ≠ 0 := hβhat.out.ne'
  have hpen (mu : RobustMultiplierSpace Ω β γ) :
      (robustWeight β γ / γ) ^ 2 * ⟪lam, mu⟫_ℝ = (1 / γ ^ 2) * ⟪lam.toLp, mu.toLp⟫_ℝ := by
    rw [WeightedLpSpace.inner_eq]; field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩ w
    rw [robustInverseSaddleForm_apply]
    simp only [robustInversePrimalForm_apply, robustInverseConstraintForm_apply]
    change (⟪WeightedH20Space.restrGammaL u, WeightedH20Space.restrGammaL w.ofLp.1.ofLp.1⟫_ℝ +
        β ^ 2 * ⟪f.toLp, w.ofLp.1.ofLp.2.toLp⟫_ℝ) +
      ⟪-WeightedH20Space.weakLaplacianL w.ofLp.1.ofLp.1 - w.ofLp.1.ofLp.2.toLp, lam.toLp⟫_ℝ +
      ⟪-WeightedH20Space.weakLaplacianL u - f.toLp, w.ofLp.2.toLp⟫_ℝ -
      (robustWeight β γ / γ) ^ 2 * ⟪lam, w.ofLp.2⟫_ℝ =
      ⟪ud, WeightedH20Space.restrGammaL w.ofLp.1.ofLp.1⟫_ℝ + β ^ 2 * ⟪fp, w.ofLp.1.ofLp.2.toLp⟫_ℝ
    have hv := h1 w.ofLp.1.ofLp.1
    have hg := h2 w.ofLp.1.ofLp.2
    have hmu := h3 w.ofLp.2
    simp only [inner_neg_right] at hg
    rw [real_inner_comm lam.toLp (-WeightedH20Space.weakLaplacianL _ - _), inner_sub_right,
      hpen w.ofLp.2]
    linarith
  · intro h
    refine ⟨fun v ↦ ?_, fun g ↦ ?_, fun mu ↦ ?_⟩
    · have hw := h (WithLp.toLp 2 (WithLp.toLp 2 (v, 0), 0))
      rw [robustInverseSaddleForm_apply] at hw
      simp only [robustInversePrimalForm_apply, robustInverseConstraintForm_apply,
        WeightedLpSpace.zero_toLp, inner_zero_right, mul_zero, add_zero, sub_zero] at hw
      simpa [robustInverseSaddleRhs, real_inner_comm lam.toLp] using hw
    · have hw := h (WithLp.toLp 2 (WithLp.toLp 2 (0, g), 0))
      rw [robustInverseSaddleForm_apply] at hw
      simp only [robustInversePrimalForm_apply, robustInverseConstraintForm_apply, map_zero,
        inner_zero_right, mul_zero, zero_add, add_zero, sub_zero, neg_zero, zero_sub] at hw
      simpa [robustInverseSaddleRhs, real_inner_comm lam.toLp] using hw
    · have hw := h (WithLp.toLp 2 (0, mu))
      rw [robustInverseSaddleForm_apply] at hw
      simp only [map_zero, zero_apply, zero_add] at hw
      rw [robustInverseConstraintForm_apply, hpen mu] at hw
      simpa [robustInverseSaddleRhs] using hw

/-- **Unconditional Well-Posedness on Parameter-Robust Spaces (`Remark 1`, `main.tex`,
lines 267–273)**: for **all** `0 < β` and `0 < γ` (without requiring `β ≤ γ`), the penalized
saddle-point system on `V_{\hat{β}} × G_β × M_{\hat{β}}` admits a unique solution via the
parameter-uniform Nečas–Babuška inf–sup bound `robustInverseSaddleForm_satisfiesInfSupWith`. -/
theorem existsUnique_robustInverseSaddle {d : ℕ}
    (Ω Γ : Opens (EuclideanSpace ℝ (Fin d)))
    (hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
    (hreg : ∃ C, EllipticH2Regularity Ω C) (β γ : ℝ)
    [Fact (0 < β)] [hβhat : Fact (0 < robustWeight β γ)]
    (hγ : 0 < γ)
    (ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d)))))
    (fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! uflam : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ) × ControlSpace Ω β ×
        RobustMultiplierSpace Ω β γ,
      IsRobustInverseSaddleSolution Ω Γ β γ ud fp uflam.1 uflam.2.1 uflam.2.2 := by
  have : Fact (0 < (robustWeight β γ)⁻¹) := ⟨inv_pos.mpr hβhat.out⟩
  obtain ⟨z, hsol, huniq⟩ := ContinuousLinearMap.existsUnique_of_satisfiesInfSupWith
    (robustInverseSaddleForm_satisfiesInfSupWith Ω Γ hΓΩ hreg β γ hγ)
    (robustInverseSaddleForm_isAdjointNondegenerate Ω Γ hΓΩ hreg β γ hγ)
    (robustInverseSaddleRhs (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp)
  have hz_eta :
      (WithLp.toLp 2 ((WithLp.toLp 2 (z.ofLp.1.ofLp.1, z.ofLp.1.ofLp.2) :
        RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), z.ofLp.2)) = z := by
    rw [WithLp.toLp_ofLp 2 z.ofLp.1, WithLp.toLp_ofLp 2 z]
  refine ⟨(z.ofLp.1.ofLp.1, z.ofLp.1.ofLp.2, z.ofLp.2), ?_, ?_⟩
  · refine (isRobustInverseSaddleSolution_iff_saddleForm ud fp _ _ _).mpr ?_
    rw [hz_eta]; exact hsol
  · rintro ⟨u', f', lam'⟩ h'
    have heq := huniq _ ((isRobustInverseSaddleSolution_iff_saddleForm ud fp u' f' lam').mp h')
    have hp_eq : (WithLp.toLp 2 (u', f') : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ) =
        z.ofLp.1 := congrArg (fun x ↦ x.ofLp.1) heq
    have hlam_eq : lam' = z.ofLp.2 := congrArg (fun x ↦ x.ofLp.2) heq
    have hpair : (u', f') = z.ofLp.1.ofLp := congrArg WithLp.ofLp hp_eq
    have hu_eq : u' = z.ofLp.1.ofLp.1 := congrArg Prod.fst hpair
    have hf_eq : f' = z.ofLp.1.ofLp.2 := congrArg Prod.snd hpair
    exact Prod.ext hu_eq (Prod.ext hf_eq hlam_eq)

/-- **Parameter-Uniform Stability Across All `0 < β, 0 < γ` (`Remark 1`, `main.tex`,
lines 267–273)**: the solution `(u, f, λ)` on `V_{\hat{β}} × G_β × M_{\hat{β}}` satisfies the
parameter-independent a priori estimate
`‖((u, f), λ)‖ ≤ 14 * ‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp‖` for all `0 < β` and
`0 < γ` (without requiring `β ≤ γ`). -/
theorem norm_robustInverseSaddle_le {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (hγ : 0 < γ)
    {ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d))))}
    {fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)} {f : ControlSpace Ω β}
    {lam : RobustMultiplierSpace Ω β γ}
    (hsol : IsRobustInverseSaddleSolution Ω Γ β γ ud fp u f lam) :
    ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ ≤
      14 * ‖robustInversePrimalRhs Ω Γ hΓΩ hreg β γ ud fp‖ := by
  let z : WithLp 2 (RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ ×
      RobustMultiplierSpace Ω β γ) :=
    WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)
  have hinf := robustInverseSaddleForm_satisfiesInfSupWith Ω Γ hΓΩ hreg β γ hγ
  have hnd := robustInverseSaddleForm_isAdjointNondegenerate Ω Γ hΓΩ hreg β γ hγ
  have hz_eq : z =
      ((robustInverseSaddleForm Ω Γ hΓΩ hreg β γ).necasBabuskaEquiv hinf hnd).symm
        (robustInverseSaddleRhs (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp) :=
    ContinuousLinearMap.eq_necasBabuskaEquiv_symm hinf hnd
      ((isRobustInverseSaddleSolution_iff_saddleForm ud fp u f lam).mp hsol)
  have hbound := ContinuousLinearMap.norm_necasBabuskaEquiv_symm_apply_le hinf hnd
    (robustInverseSaddleRhs (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp)
  have hrhs := norm_robustInverseSaddleRhs_le (hΓΩ := hΓΩ) (hreg := hreg) β γ ud fp
  rw [← hz_eq] at hbound
  linarith

/-- **Parameter-Uniform Stability in Terms of Data Norms (`Remark 1`, `main.tex`,
lines 267–273)**: for all `0 < β` and `0 < γ` (without requiring `β ≤ γ`),
`‖((u, f), λ)‖ ≤ 14 * (‖u_d‖_{L²(Γ)} + β ‖f_p‖_{L²(Ω)})`. -/
theorem norm_robustInverseSaddle_le_data {d : ℕ}
    {Ω Γ : Opens (EuclideanSpace ℝ (Fin d))}
    {hΓΩ : (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω}
    {hreg : ∃ C, EllipticH2Regularity Ω C} (β γ : ℝ)
    [Fact (0 < β)] [Fact (0 < robustWeight β γ)] [Fact (0 < (robustWeight β γ)⁻¹)]
    (hγ : 0 < γ)
    {ud : Lp ℝ 2 (volume.restrict (Γ : Set (EuclideanSpace ℝ (Fin d))))}
    {fp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {u : WeightedH20Space Ω Γ hΓΩ hreg (robustWeight β γ)} {f : ControlSpace Ω β}
    {lam : RobustMultiplierSpace Ω β γ}
    (hsol : IsRobustInverseSaddleSolution Ω Γ β γ ud fp u f lam) :
    ‖WithLp.toLp 2 ((WithLp.toLp 2 (u, f) : RobustInversePrimalSpace Ω Γ hΓΩ hreg β γ), lam)‖ ≤
      14 * (‖ud‖ + β * ‖fp‖) :=
  (norm_robustInverseSaddle_le β γ hγ hsol).trans
    (mul_le_mul_of_nonneg_left (norm_robustInversePrimalRhs_le Ω Γ hΓΩ hreg β γ ud fp)
      (by norm_num))

end ParameterRobust

end Papers.arxiv_2312_03496

end
