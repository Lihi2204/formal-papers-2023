module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound
public import Papers.arxiv_2306_09199.QuasiInvariant

/-!
# Quasi-Invariant Follower Boltzmann Limit (Basis and Rademacher Averages)

This module formalizes the follower–leader quasi-invariant Boltzmann collision limit in Section 3
of Giacomo Albi, Federica Ferrarese, and Claudia Totzeck, *Kinetic based optimization enhanced by
genetic dynamics* (`arXiv:2306.09199v2`), completing the weak-form Fokker–Planck derivation in
`Papers.arxiv_2306_09199.QuasiInvariant`:

1. **Symmetrized increment and diffusion operator estimates**: `norm_symm_follower_increment_le`,
   `continuous_diffusionMatrix_mulVec`, `norm_diffusionMatrix_mulVec_le`, and Bochner product
   integrability lemmas (`integrable_follower_collision_pair`, `integrable_fderiv_drift_pair`,
   `integrable_fderiv_hessian_pair`).
2. **Coordinate-basis follower limit**: `tendsto_weakCollisionPair_follower_avg`, summing the
   `±e_i` symmetrized collision pairings over the canonical orthonormal basis `i : Fin d`.
3. **Symmetric Rademacher-averaged follower limit**: unit covariance `rademacher_cov_eq` and
   `tendsto_weakCollisionPair_follower_rademacher` (reusing `ProbabilityTheory.rademacherSign`
   from `PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound`), proving convergence as
   `ε → 0⁺` to the exact normalized weak follower Fokker–Planck operator
   `(\ref{eq:weak_formulation_foll})` with unit drift weight `(ν_F / ρ₁)` and diffusion weight
   `(σ_F ^ 2 / (2 * ρ₁))`.

## Main declarations

- `Papers.arxiv_2306_09199.rademacher_cov_eq`: unit covariance `E[ξ_i ξ_j] = δ_{ij}` for
  uniform Rademacher configurations (reusing `ProbabilityTheory.rademacherSign` from
  `PaperLib.Probability.Decision.OnlineRegret.MinimaxLowerBound`).
- `Papers.arxiv_2306_09199.tendsto_weakCollisionPair_follower_avg`: canonical orthonormal basis
  `±e_i` sum limit as `ε → 0⁺`.
- `Papers.arxiv_2306_09199.tendsto_weakCollisionPair_follower_rademacher`: uniform Rademacher
  average weak collision limit as `ε → 0⁺` matching `(\ref{eq:weak_formulation_foll})`.

## Source correspondence

- Equations `(\ref{weak_formulation})`–`(\ref{eq:weak_formulation_foll})`
  (`AFT_arxiv.tex`, Section 3, lines 312–334).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Symmetrized increment, diffusion operator, and product integrability estimates -/

/-- Uniform-in-`ε ∈ (0, 1)` bound on the `±`-symmetrized scaled second-order increment
`(1/2) (ε⁻¹ (φ(x + ε u + √ε w) - φ(x)) + ε⁻¹ (φ(x + ε u - √ε w) - φ(x)))`. -/
lemma norm_symm_follower_increment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {M₁ M₂ : ℝ} (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (fderiv ℝ φ))
    (hbound₁ : ∀ z : E, ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x u w : E) :
    ‖(1 / 2 : ℝ) *
        (ε⁻¹ * (φ (x + ε • u + Real.sqrt ε • w) - φ x) +
          ε⁻¹ * (φ (x + ε • u - Real.sqrt ε • w) - φ x))‖ ≤
      M₁ * ‖u‖ + 2 * M₂ * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let hp : E := ε • u + Real.sqrt ε • w
  let hm : E := ε • u - Real.sqrt ε • w
  have htp := norm_taylor_sub_fderiv_le hM₂_nn hφ₁ hφ₂ hbound₂ x hp
  have htm := norm_taylor_sub_fderiv_le hM₂_nn hφ₁ hφ₂ hbound₂ x hm
  have hlin : fderiv ℝ φ x hp + fderiv ℝ φ x hm = 2 * ε * fderiv ℝ φ x u := by
    dsimp only [hp, hm]
    rw [map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hlin_bound : |fderiv ℝ φ x u| ≤ M₁ * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (hbound₁ x) (norm_nonneg u))
  have hsq_ε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hstep_sq (z : E) (hz : ‖z‖ ≤ ‖ε • u‖ + ‖Real.sqrt ε • w‖) :
      ‖z‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u‖ ^ 2 + 2 * ε * ‖w‖ ^ 2 := by
    have hn : ‖z‖ ≤ ε * ‖u‖ + Real.sqrt ε * ‖w‖ := by
      calc
        ‖z‖ ≤ ‖ε • u‖ + ‖Real.sqrt ε • w‖ := hz
        _ = ε * ‖u‖ + Real.sqrt ε * ‖w‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hε0, abs_of_nonneg (Real.sqrt_nonneg ε)]
    calc
      ‖z‖ ^ 2 ≤ (ε * ‖u‖ + Real.sqrt ε * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ 2 * (ε * ‖u‖) ^ 2 + 2 * (Real.sqrt ε * ‖w‖) ^ 2 := by
            nlinarith [sq_nonneg (ε * ‖u‖ - Real.sqrt ε * ‖w‖)]
      _ = 2 * ε ^ 2 * ‖u‖ ^ 2 + 2 * Real.sqrt ε ^ 2 * ‖w‖ ^ 2 := by ring
      _ = 2 * ε ^ 2 * ‖u‖ ^ 2 + 2 * ε * ‖w‖ ^ 2 := by rw [hsq_ε]
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hsq_sum : ‖hp‖ ^ 2 + ‖hm‖ ^ 2 ≤ 4 * ε * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 : 2 * ε ^ 2 * ‖u‖ ^ 2 ≤ 2 * ε * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_sq_le zero_le_two) (sq_nonneg _)
    linarith [hstep_sq hp (norm_add_le _ _), hstep_sq hm (norm_sub_le _ _)]
  have hsplit :
      (1 / 2 : ℝ) *
          (ε⁻¹ * (φ (x + ε • u + Real.sqrt ε • w) - φ x) +
            ε⁻¹ * (φ (x + ε • u - Real.sqrt ε • w) - φ x)) =
        fderiv ℝ φ x u +
          (1 / 2 : ℝ) * ε⁻¹ *
            ((φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm)) := by
    have hhp_eq : x + ε • u + Real.sqrt ε • w = x + hp := by dsimp only [hp]; rw [add_assoc]
    have hhm_eq : x + ε • u - Real.sqrt ε • w = x + hm := by
      dsimp only [hm]; rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    rw [hhp_eq, hhm_eq]
    have hcomb :
        (1 / 2 : ℝ) * (ε⁻¹ * (φ (x + hp) - φ x) + ε⁻¹ * (φ (x + hm) - φ x)) =
          (1 / 2 : ℝ) * ε⁻¹ * (fderiv ℝ φ x hp + fderiv ℝ φ x hm) +
            (1 / 2 : ℝ) * ε⁻¹ *
              ((φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm)) := by
      ring
    rw [hcomb, hlin]
    have hc : (1 / 2 : ℝ) * ε⁻¹ * (2 * ε * fderiv ℝ φ x u) = fderiv ℝ φ x u := by
      field_simp [hε0.ne']
    rw [hc]
  rw [hsplit]
  have hrem_abs :
      |(1 / 2 : ℝ) * ε⁻¹ *
          ((φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm))| ≤
        2 * M₂ * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (inv_pos.mpr hε0)]
    have htri :
        |(φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm)| ≤
          M₂ * (4 * ε * (‖u‖ ^ 2 + ‖w‖ ^ 2)) :=
      (abs_add_le _ _).trans ((add_le_add htp htm).trans (by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left hsq_sum hM₂_nn))
    calc
      (1 / 2 : ℝ) * ε⁻¹ *
          |(φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm)|
        ≤ (1 / 2 : ℝ) * ε⁻¹ * (M₂ * (4 * ε * (‖u‖ ^ 2 + ‖w‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = 2 * M₂ * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by field_simp [hε0.ne']; ring
  calc
    ‖fderiv ℝ φ x u +
        (1 / 2 : ℝ) * ε⁻¹ *
          ((φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm))‖
      ≤ |fderiv ℝ φ x u| +
          |(1 / 2 : ℝ) * ε⁻¹ *
            ((φ (x + hp) - φ x - fderiv ℝ φ x hp) + (φ (x + hm) - φ x - fderiv ℝ φ x hm))| :=
          Real.norm_eq_abs _ ▸ abs_add_le _ _
    _ ≤ M₁ * ‖u‖ + 2 * M₂ * (‖u‖ ^ 2 + ‖w‖ ^ 2) := add_le_add hlin_bound hrem_abs

/-- Continuity of `x ↦ D(xHat - x) ξ` for `diffusionMatrix kind`. -/
lemma continuous_diffusionMatrix_mulVec {d : ℕ} (kind : DiffusionKind)
    (xHat ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)) := by
  cases kind with
  | isotropic =>
      have heq :
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            WithLp.toLp 2 (diffusionMatrix .isotropic (xHat - x) *ᵥ ξ.ofLp)) =
            fun x : EuclideanSpace ℝ (Fin d) ↦ ‖xHat - x‖ • ξ := by
        funext x; ext j
        simp [Matrix.mulVec, dotProduct]
      rw [heq]
      exact (continuous_norm.comp (continuous_const.sub continuous_id)).smul continuous_const
  | anisotropic =>
      have heq :
          (fun x : EuclideanSpace ℝ (Fin d) ↦
            WithLp.toLp 2 (diffusionMatrix .anisotropic (xHat - x) *ᵥ ξ.ofLp)) =
            fun x : EuclideanSpace ℝ (Fin d) ↦
              WithLp.toLp 2 (fun j : Fin d ↦ (xHat - x).ofLp j * ξ.ofLp j) := by
        funext x; ext j
        simp [ConsensusBased.anisotropicDiffusionMatrix_def, Matrix.mulVec_diagonal]
      rw [heq]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
        (continuous_const.sub continuous_id)).mul continuous_const

/-- Operator norm bound `‖D(y) ξ‖ ≤ ‖y‖ ‖ξ‖` for `diffusionMatrix kind`. -/
lemma norm_diffusionMatrix_mulVec_le {d : ℕ} (kind : DiffusionKind)
    (y ξ : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (diffusionMatrix kind y *ᵥ ξ.ofLp)‖ ≤ ‖y‖ * ‖ξ‖ := by
  cases kind with
  | isotropic =>
      have heq : WithLp.toLp 2 (diffusionMatrix .isotropic y *ᵥ ξ.ofLp) = ‖y‖ • ξ := by
        ext j; simp [Matrix.mulVec, dotProduct]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_norm]
  | anisotropic =>
      let w : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (diffusionMatrix .anisotropic y *ᵥ ξ.ofLp)
      have hsq : ‖w‖ ^ 2 ≤ (‖y‖ * ‖ξ‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq (x := ξ)]
        calc
          ∑ i : Fin d, ‖w i‖ ^ 2
            = ∑ i : Fin d, ‖y i‖ ^ 2 * ‖ξ i‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [w, ConsensusBased.anisotropicDiffusionMatrix_def, Matrix.mulVec_diagonal,
                  Real.norm_eq_abs, mul_pow]
          _ ≤ ∑ i : Fin d, ‖y‖ ^ 2 * ‖ξ i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le y i) 2
          _ = ‖y‖ ^ 2 * ∑ i : Fin d, ‖ξ i‖ ^ 2 := by rw [← Finset.mul_sum]
      have hle : |‖w‖| ≤ |‖y‖ * ‖ξ‖| := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg w), abs_of_nonneg (by positivity)] at hle

/-- Product-measure integrability of a single follower–leader collision increment
`(φ(x') - φ(x)) f₀(x) f₁(x_*)` for a `C^1` function `φ` with globally bounded derivative. -/
lemma integrable_follower_collision_pair {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (hφ₁ : Differentiable ℝ φ)
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (ν_F ν_L σ_F : ℝ) (xHat ξ : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
          f₀ p.1 * f₁ p.2)
      (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hcont_D : Continuous (fun p : E × E ↦
      WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp)) :=
    (continuous_diffusionMatrix_mulVec kind xHat ξ).comp continuous_fst
  have hcont_step : Continuous (fun p : E × E ↦
      (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1) := by
    simp_rw [gkboBinaryStep_follower_leader]
    exact (continuous_fst.add
      ((continuous_snd.sub continuous_fst).const_smul ν_F)).add
      (hcont_D.const_smul σ_F)
  have hmeas : AEStronglyMeasurable (fun p : E × E ↦
      (φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
        f₀ p.1 * f₁ p.2) (volume.prod volume) := by
    rw [show (fun p : E × E ↦
          (φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
            f₀ p.1 * f₁ p.2) =
          fun p : E × E ↦
            (φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
              (f₀ p.1 * f₁ p.2) from funext fun p ↦ by ring]
    exact ((hφ₁.continuous.comp hcont_step).sub
      (hφ₁.continuous.comp continuous_fst)).aestronglyMeasurable.mul
      (hf₀_int.aestronglyMeasurable.comp_fst.mul hf₁_int.aestronglyMeasurable.comp_snd)
  let A : ℝ := M₁ * |ν_F|
  let B : ℝ := M₁ * |σ_F| * ‖ξ‖
  let dom : E × E → ℝ := fun p ↦
    (A * (‖p.1‖ + ‖p.2‖) + B * (‖xHat‖ + ‖p.1‖)) * f₀ p.1 * f₁ p.2
  have hdom_int : Integrable dom (volume.prod volume) := by
    have h1 : Integrable (fun x : E ↦ ((A + B) * ‖x‖ + B * ‖xHat‖) * f₀ x) volume := by
      rw [show (fun x : E ↦ ((A + B) * ‖x‖ + B * ‖xHat‖) * f₀ x) =
          fun x : E ↦ (A + B) * (‖x‖ * f₀ x) + (B * ‖xHat‖) * f₀ x from
        funext fun x ↦ by ring]
      exact (hm1₀.const_mul (A + B)).add (hf₀_int.const_mul (B * ‖xHat‖))
    rw [show dom = fun p : E × E ↦
        (((A + B) * ‖p.1‖ + B * ‖xHat‖) * f₀ p.1) * f₁ p.2 +
          f₀ p.1 * (A * (‖p.2‖ * f₁ p.2)) from funext fun p ↦ by dsimp only [dom]; ring]
    exact (h1.mul_prod hf₁_int).add (hf₀_int.mul_prod (hm1₁.const_mul A))
  refine hdom_int.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  have hmv :
      |φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1| ≤
        M₁ * ‖(gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - p.1‖ := by
    simpa using norm_sub_le_of_norm_fderiv_le hφ₁ hbound₁ p.1
      (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1
  have hstep_le :
      ‖(gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - p.1‖ ≤
        |ν_F| * (‖p.1‖ + ‖p.2‖) + |σ_F| * ‖ξ‖ * (‖xHat‖ + ‖p.1‖) := by
    rw [gkboBinaryStep_follower_leader, add_assoc, add_sub_cancel_left]
    calc
      ‖ν_F • (p.2 - p.1) + σ_F • WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp)‖
        ≤ ‖ν_F • (p.2 - p.1)‖ +
            ‖σ_F • WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp)‖ :=
            norm_add_le _ _
      _ = |ν_F| * ‖p.2 - p.1‖ +
            |σ_F| * ‖WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |ν_F| * (‖p.2‖ + ‖p.1‖) + |σ_F| * (‖xHat - p.1‖ * ‖ξ‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le p.2 p.1) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (norm_diffusionMatrix_mulVec_le kind (xHat - p.1) ξ)
                (abs_nonneg _))
      _ ≤ |ν_F| * (‖p.1‖ + ‖p.2‖) + |σ_F| * ((‖xHat‖ + ‖p.1‖) * ‖ξ‖) := by
            rw [add_comm ‖p.2‖ ‖p.1‖]
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_sub_le xHat p.1) (norm_nonneg ξ))
                (abs_nonneg _)) _
      _ = |ν_F| * (‖p.1‖ + ‖p.2‖) + |σ_F| * ‖ξ‖ * (‖xHat‖ + ‖p.1‖) := by ring
  dsimp only [dom, A, B]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf₀_nonneg p.1),
    abs_of_nonneg (hf₁_nonneg p.2)]
  have h1 :
      |φ (gkboBinaryStep kind ν_F ν_L σ_F xHat p.1 p.2 ξ 0 1).1 - φ p.1| ≤
        M₁ * |ν_F| * (‖p.1‖ + ‖p.2‖) + M₁ * |σ_F| * ‖ξ‖ * (‖xHat‖ + ‖p.1‖) :=
    (hmv.trans (mul_le_mul_of_nonneg_left hstep_le hM₁_nn)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (hf₀_nonneg p.1)) (hf₁_nonneg p.2)

/-- Product-measure integrability of `Dφ(x)(x_* - x) f₀(x) f₁(x_*)`. -/
lemma integrable_fderiv_drift_pair {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ}
    (hφ₂ : Differentiable ℝ (fderiv ℝ φ))
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2)
      (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hdom_d :
      Integrable (fun p : E × E ↦ (M₁ * (‖p.1‖ * f₀ p.1)) * f₁ p.2 +
        (M₁ * f₀ p.1) * (‖p.2‖ * f₁ p.2)) (volume.prod volume) :=
    ((hm1₀.const_mul M₁).mul_prod hf₁_int).add ((hf₀_int.const_mul M₁).mul_prod hm1₁)
  refine hdom_d.mono' ?_ ?_
  · have hcont_d : Continuous (fun p : E × E ↦ fderiv ℝ φ p.1 (p.2 - p.1)) :=
      (hφ₂.continuous.comp continuous_fst).clm_apply (continuous_snd.sub continuous_fst)
    rw [show (fun p : E × E ↦ fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2) =
          fun p : E × E ↦ fderiv ℝ φ p.1 (p.2 -
            p.1) * (f₀ p.1 * f₁ p.2) from funext fun p ↦ by ring]
    exact hcont_d.aestronglyMeasurable.mul
      (hf₀_int.aestronglyMeasurable.comp_fst.mul hf₁_int.aestronglyMeasurable.comp_snd)
  · refine ae_of_all _ fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf₀_nonneg p.1),
      abs_of_nonneg (hf₁_nonneg p.2)]
    have h1 : |fderiv ℝ φ p.1 (p.2 - p.1)| ≤ M₁ * (‖p.1‖ + ‖p.2‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hbound₁ p.1) ((norm_sub_le p.2 p.1).trans_eq (add_comm _ _))
          (norm_nonneg _) hM₁_nn)
    rw [show (M₁ * (‖p.1‖ * f₀ p.1)) * f₁ p.2 + (M₁ * f₀ p.1) * (‖p.2‖ * f₁ p.2) =
        M₁ * (‖p.1‖ + ‖p.2‖) * f₀ p.1 * f₁ p.2 from by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (hf₀_nonneg p.1)) (hf₁_nonneg p.2)

/-- Product-measure integrability of `D^2φ(x)(D(xHat - x) ξ, D(xHat - x) ξ) f₀(x) f₁(x_*)`. -/
private lemma integrable_fderiv_hessian_pair_dir {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ}
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (xHat ξ : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    {Cdir : ℝ} (hCdir : 0 ≤ Cdir)
    (hdir : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)‖ ^ 2 ≤
        Cdir * ‖xHat - x‖ ^ 2) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fderiv ℝ φ) p.1
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp))
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ ξ.ofLp)) *
          f₀ p.1 * f₁ p.2)
      (volume.prod volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  let col : E → E := fun x ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let K : ℝ := 2 * M₂ * Cdir
  have hdom_k :
      Integrable
        (fun p : E × E ↦ (K * ‖xHat‖ ^ 2 * f₀ p.1) * f₁ p.2 +
          (K * (‖p.1‖ ^ 2 * f₀ p.1)) * f₁ p.2)
        (volume.prod volume) :=
    ((hf₀_int.const_mul (K * ‖xHat‖ ^ 2)).mul_prod hf₁_int).add
      ((hm2₀.const_mul K).mul_prod hf₁_int)
  refine hdom_k.mono' ?_ ?_
  · have hcont_col : Continuous (fun p : E × E ↦ col p.1) :=
      (continuous_diffusionMatrix_mulVec kind xHat ξ).comp continuous_fst
    have hcont_b2 : Continuous (fun p : E × E ↦
        fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1)) :=
      ((hcont₂.comp continuous_fst).clm_apply hcont_col).clm_apply hcont_col
    rw [show (fun p : E × E ↦ fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1) * f₀ p.1 * f₁ p.2) =
          fun p : E × E ↦
            fderiv ℝ (fderiv ℝ φ) p.1 (col p.1)
              (col p.1) * (f₀ p.1 * f₁ p.2) from funext fun p ↦ by ring]
    exact hcont_b2.aestronglyMeasurable.mul
      (hf₀_int.aestronglyMeasurable.comp_fst.mul hf₁_int.aestronglyMeasurable.comp_snd)
  · refine ae_of_all _ fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf₀_nonneg p.1),
      abs_of_nonneg (hf₁_nonneg p.2)]
    have hcol_sq : ‖col p.1‖ ^ 2 ≤ Cdir * ‖xHat - p.1‖ ^ 2 := hdir p.1
    have hsub_sq : ‖xHat - p.1‖ ^ 2 ≤ 2 * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
      have htri := norm_sub_le xHat p.1
      nlinarith [norm_nonneg (xHat - p.1), sq_nonneg (‖xHat‖ - ‖p.1‖)]
    have hop1 : ‖fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1)‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) p.1 (col p.1)‖ * ‖col p.1‖ := ContinuousLinearMap.le_opNorm _ _
    have hop2 : ‖fderiv ℝ (fderiv ℝ φ) p.1 (col p.1)‖ ≤
        ‖fderiv ℝ (fderiv ℝ φ) p.1‖ * ‖col p.1‖ := ContinuousLinearMap.le_opNorm _ _
    have h1 : |fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1)| ≤
        K * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
      have h3 : ‖fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1)‖ ≤ M₂ * ‖col p.1‖ ^ 2 := by
        nlinarith [hbound₂ p.1, norm_nonneg (col p.1)]
      dsimp only [K]
      calc
        |fderiv ℝ (fderiv ℝ φ) p.1 (col p.1) (col p.1)|
          ≤ M₂ * ‖col p.1‖ ^ 2 := h3
        _ ≤ M₂ * (Cdir * (2 * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (hcol_sq.trans (mul_le_mul_of_nonneg_left hsub_sq hCdir)) hM₂_nn
        _ = 2 * M₂ * Cdir * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by ring
    rw [show (K * ‖xHat‖ ^ 2 * f₀ p.1) * f₁ p.2 + (K * (‖p.1‖ ^ 2 * f₀ p.1)) * f₁ p.2 =
        K * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) * f₀ p.1 * f₁ p.2 from by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (hf₀_nonneg p.1)) (hf₁_nonneg p.2)

/-- Product-measure integrability of `D^2φ(x)(D(xHat - x) e_i, D(xHat - x) e_i) f₀(x) f₁(x_*)`. -/
lemma integrable_fderiv_hessian_pair {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₂ : ℝ}
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (i : Fin d) :
    Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fderiv ℝ φ) p.1
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
            (EuclideanSpace.single i (1 : ℝ)).ofLp))
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
            (EuclideanSpace.single i (1 : ℝ)).ofLp)) *
          f₀ p.1 * f₁ p.2)
      (volume.prod volume) := by
  refine integrable_fderiv_hessian_pair_dir kind hcont₂ hbound₂ xHat
    (EuclideanSpace.single i (1 : ℝ)) hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int hm2₀
    (diffusionDimFactor_nonneg kind d) fun x ↦ ?_
  have hsum :
      ‖WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
          (EuclideanSpace.single i (1 : ℝ)).ofLp)‖ ^ 2 ≤
        ∑ j : Fin d,
          ‖WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
            (EuclideanSpace.single j (1 : ℝ)).ofLp)‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun j : Fin d ↦
        ‖WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
          (EuclideanSpace.single j (1 : ℝ)).ofLp)‖ ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact hsum.trans_eq (sum_basis_norm_sq_diffusionMatrix kind (xHat - x))

/-! ### Coordinate-basis follower weak Boltzmann limit -/

/-- Pointwise sum of finitely many integrable functions is integrable. -/
private lemma integrable_finsetSum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Bochner integral commutes with finite pointwise sums of integrable functions. -/
private lemma integral_finsetSum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Weak Boltzmann quasi-invariant follower limit (`λ = 0`, `λ_* = 1`): summing the `±e_i`
symmetrized weak collision pairings over the canonical orthonormal basis `e_i` (`i : Fin d`)
yields the directional drift pairing against `f₁(x_*)` plus the trace-type Hessian diffusion
pairing as `ε → 0⁺`. -/
theorem tendsto_weakCollisionPair_follower_avg {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (fderiv ℝ φ))
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ν_F ν_L σ_F : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    Tendsto
      (fun ε : ℝ ↦
        ∑ i : Fin d,
          (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (EuclideanSpace.single i (1 : ℝ)) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-EuclideanSpace.single i (1 : ℝ))))
      (𝓝[>] 0)
      (𝓝 ((d : ℝ) * (ν_F / ρ₁) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
        (σ_F ^ 2 / (2 * ρ₁)) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d,
              fderiv ℝ (fderiv ℝ φ) p.1
                (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                  (EuclideanSpace.single i (1 : ℝ)).ofLp))
                (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                  (EuclideanSpace.single i (1 : ℝ)).ofLp))) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let col : Fin d → E → E := fun i x ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let C₀ : ℝ := M₁ * |ν_F / ρ₁|
  let C₁ : ℝ := 4 * M₂ * (ν_F / ρ₁) ^ 2
  let C₂ : ℝ := 4 * M₂ * (σ_F ^ 2 / ρ₁) * diffusionDimFactor kind d
  let bound : E × E → ℝ := fun p ↦
    (C₀ * (‖p.1‖ + ‖p.2‖) + C₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
      C₂ * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2)) * f₀ p.1 * f₁ p.2
  have hbound_int : Integrable bound (volume.prod volume) := by
    have hb₁ : Integrable (fun x : E ↦
        (C₀ * ‖x‖ + (C₁ + C₂) * ‖x‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ x) volume := by
      have h1 : (fun x : E ↦ (C₀ * ‖x‖ + (C₁ + C₂) * ‖x‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ x) =
          fun x : E ↦ C₀ * (‖x‖ * f₀ x) + (C₁ + C₂) * (‖x‖ ^ 2 * f₀ x) +
            (C₂ * ‖xHat‖ ^ 2) * f₀ x := by funext x; ring
      rw [h1]
      exact ((hm1₀.const_mul C₀).add (hm2₀.const_mul (C₁ + C₂))).add (hf₀_int.const_mul _)
    have hb₂ : Integrable (fun y : E ↦ (C₀ * ‖y‖ + C₁ * ‖y‖ ^ 2) * f₁ y) volume := by
      have h2 : (fun y : E ↦ (C₀ * ‖y‖ + C₁ * ‖y‖ ^ 2) * f₁ y) =
          fun y : E ↦ C₀ * (‖y‖ * f₁ y) + C₁ * (‖y‖ ^ 2 * f₁ y) := by funext y; ring
      rw [h2]
      exact (hm1₁.const_mul C₀).add (hm2₁.const_mul C₁)
    have hrew_b : bound = fun p : E × E ↦
        ((C₀ * ‖p.1‖ + (C₁ + C₂) * ‖p.1‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ p.1) * f₁ p.2 +
          f₀ p.1 * ((C₀ * ‖p.2‖ + C₁ * ‖p.2‖ ^ 2) * f₁ p.2) := by
      funext p; dsimp only [bound]; ring
    rw [hrew_b]
    exact (hb₁.mul_prod hf₁_int).add (hf₀_int.mul_prod hb₂)
  have hterm (i : Fin d) :
      Tendsto
        (fun ε : ℝ ↦
          (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (EuclideanSpace.single i (1 : ℝ)) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-EuclideanSpace.single i (1 : ℝ))))
        (𝓝[>] 0)
        (𝓝 (∫ p : E × E,
          ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
            (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
    let eᵢ : E := EuclideanSpace.single i (1 : ℝ)
    let Fᵢ : ℝ → E × E → ℝ := fun ε p ↦
      (1 / 2 : ℝ) *
        (ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 eᵢ 0 1).1 - φ p.1) +
          ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-eᵢ) 0 1).1 - φ p.1)) *
        f₀ p.1 * f₁ p.2
    let Flimᵢ : E × E → ℝ := fun p ↦
      ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
        (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
        f₀ p.1 * f₁ p.2
    have hint_dir (ε : ℝ) (ξ' : E) := integrable_follower_collision_pair kind hφ₁ hbound₁
      ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε) ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε)
      xHat ξ' hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int hm1₀ hm1₁
    have hrewᵢ (ε : ℝ) :
        (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (EuclideanSpace.single i (1 : ℝ)) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-EuclideanSpace.single i (1 : ℝ))) =
          ∫ p : E × E, Fᵢ ε p ∂(volume.prod volume) := by
      have hpair (ξ' : E) :
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ' =
            ε⁻¹ * ∫ p : E × E,
              (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ' 0 1).1 - φ p.1) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := rfl
      rw [hpair (EuclideanSpace.single i (1 : ℝ)), hpair (-EuclideanSpace.single i (1 : ℝ)),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint_dir ε (EuclideanSpace.single i (1 : ℝ))).const_mul _)
          ((hint_dir ε (-EuclideanSpace.single i (1 : ℝ))).const_mul _),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Fᵢ, eᵢ]; ring
    rw [show (fun ε : ℝ ↦
        (1 / 2 : ℝ) *
          (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (EuclideanSpace.single i (1 : ℝ)) +
            weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (-EuclideanSpace.single i (1 : ℝ)))) =
        fun ε : ℝ ↦ ∫ p : E × E, Fᵢ ε p ∂(volume.prod volume) from funext hrewᵢ]
    have hmeasᵢ : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Fᵢ ε) (volume.prod volume) := by
      refine Eventually.of_forall fun ε ↦ ?_
      have hcomb : Fᵢ ε = fun p : E × E ↦ ((1 / 2 : ℝ) * ε⁻¹) *
          ((φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 eᵢ 0 1).1 - φ p.1) *
            f₀ p.1 * f₁ p.2 +
            (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-eᵢ) 0 1).1 - φ p.1) *
              f₀ p.1 * f₁ p.2) := by funext p; dsimp only [Fᵢ]; ring
      rw [hcomb]
      exact ((hint_dir ε eᵢ).add (hint_dir ε (-eᵢ))).aestronglyMeasurable.const_mul _
    have hdomᵢ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ p : E × E ∂(volume.prod volume), ‖Fᵢ ε p‖ ≤ bound p := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      refine ae_of_all _ fun p ↦ ?_
      let u : E := (ν_F / ρ₁) • (p.2 - p.1)
      let w : E := (σ_F / Real.sqrt ρ₁) • col i p.1
      have hstep_p :
          (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 eᵢ 0 1).1 =
            p.1 + ε • u + Real.sqrt ε • w := by
        rw [gkboBinaryStep_follower_leader]; dsimp only [u, w, col, eᵢ]
        rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε),
          mul_smul, mul_smul]
      have hstep_m :
          (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-eᵢ) 0 1).1 =
            p.1 + ε • u - Real.sqrt ε • w := by
        rw [gkboBinaryStep_follower_leader]
        have hneg : WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ (-eᵢ).ofLp) =
          -col i p.1 := by
          dsimp only [col, eᵢ]; rw [WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg]
        rw [hneg, smul_neg]; dsimp only [u, w]
        rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε),
          mul_smul, mul_smul, ← sub_eq_add_neg]
      have hinc := norm_symm_follower_increment_le hφ₁ hφ₂ hbound₁ hbound₂ hε0 hε1 p.1 u w
      have hu_norm : ‖u‖ ≤ |ν_F / ρ₁| * (‖p.1‖ + ‖p.2‖) := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le p.2 p.1).trans_eq (add_comm _ _))
          (abs_nonneg _)
      have hu_sq : ‖u‖ ^ 2 ≤ 2 * (ν_F / ρ₁) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsub_sq : ‖p.2 - p.1‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
          have := norm_sub_le p.2 p.1; nlinarith [norm_nonneg (p.2 - p.1), sq_nonneg (‖p.2‖ -
            ‖p.1‖)]
        exact (mul_le_mul_of_nonneg_left hsub_sq (sq_nonneg _)).trans_eq (by ring)
      have hcol_sq : ‖col i p.1‖ ^ 2 ≤ diffusionDimFactor kind d * ‖xHat - p.1‖ ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖col j p.1‖)) (Finset.mem_univ i)).trans_eq
          (sum_basis_norm_sq_diffusionMatrix kind (xHat - p.1))
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * (σ_F ^ 2 / ρ₁) * diffusionDimFactor kind d *
          (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hρ₁.le]
        have hsub_sq : ‖xHat - p.1‖ ^ 2 ≤ 2 * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
          have := norm_sub_le xHat p.1; nlinarith [norm_nonneg (xHat - p.1), sq_nonneg (‖xHat‖ -
            ‖p.1‖)]
        exact (mul_le_mul_of_nonneg_left
          (hcol_sq.trans (mul_le_mul_of_nonneg_left hsub_sq (diffusionDimFactor_nonneg kind d)))
          (by positivity)).trans_eq (by ring)
      dsimp only [Fᵢ, bound, C₀, C₁, C₂]
      rw [hstep_p, hstep_m, norm_mul, norm_mul, Real.norm_eq_abs (f₀ p.1),
        Real.norm_eq_abs (f₁ p.2), abs_of_nonneg (hf₀_nonneg p.1), abs_of_nonneg (hf₁_nonneg p.2)]
      have hpre :
          ‖(1 / 2 : ℝ) *
              (ε⁻¹ * (φ (p.1 + ε • u + Real.sqrt ε • w) - φ p.1) +
                ε⁻¹ * (φ (p.1 + ε • u - Real.sqrt ε • w) - φ p.1))‖ ≤
            M₁ * |ν_F / ρ₁| * (‖p.1‖ + ‖p.2‖) +
              4 * M₂ * (ν_F / ρ₁) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
              4 * M₂ * (σ_F ^ 2 / ρ₁) * diffusionDimFactor kind d * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) :=
        (hinc.trans (add_le_add (mul_le_mul_of_nonneg_left hu_norm hM₁_nn)
          (mul_le_mul_of_nonneg_left (add_le_add hu_sq hw_sq) (by positivity)))).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpre (hf₀_nonneg p.1)) (hf₁_nonneg p.2)
    have hlimᵢ : ∀ᵐ p : E × E ∂(volume.prod volume),
        Tendsto (fun ε : ℝ ↦ Fᵢ ε p) (𝓝[>] 0) (𝓝 (Flimᵢ p)) := by
      refine ae_of_all _ fun p ↦ ?_
      have hpt := tendsto_quasiInvariant_follower_symm_pointwise kind hφ₁ hφ₂ hcont₂ hρ₁
        ν_F ν_L σ_F xHat p.1 p.2 eᵢ
      simpa only [Fᵢ, Flimᵢ, col, eᵢ, mul_assoc] using (hpt.mul_const (f₀ p.1 * f₁ p.2))
    exact tendsto_integral_filter_of_dominated_convergence bound hmeasᵢ hdomᵢ hbound_int hlimᵢ
  have hsum_tendsto :
      Tendsto
        (fun ε : ℝ ↦
          ∑ i : Fin d,
            (1 / 2 : ℝ) *
              (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                  (EuclideanSpace.single i (1 : ℝ)) +
                weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                  (-EuclideanSpace.single i (1 : ℝ))))
        (𝓝[>] 0)
        (𝓝 (∑ i : Fin d,
          ∫ p : E × E,
            ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
              (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have hint_drift := integrable_fderiv_drift_pair hφ₂ hbound₁ hf₀_nonneg hf₁_nonneg
    hf₀_int hf₁_int hm1₀ hm1₁
  have hint_diff (i : Fin d) :
      Integrable (fun p : E × E ↦
        fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1) * f₀ p.1 * f₁ p.2)
        (volume.prod volume) :=
    integrable_fderiv_hessian_pair kind hcont₂ hbound₂ xHat
      hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int hm2₀ i
  have hsum_eq :
      (∑ i : Fin d,
        ∫ p : E × E,
          ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
            (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume)) =
      (d : ℝ) * (ν_F / ρ₁) *
          ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
        (σ_F ^ 2 / (2 * ρ₁)) *
          ∫ p : E × E,
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
    have hsplit_i (i : Fin d) :
        ∫ p : E × E,
          ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
            (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume) =
        (ν_F / ρ₁) *
            ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
          (σ_F ^ 2 / (2 * ρ₁)) *
            ∫ p : E × E,
              fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
      rw [show (fun p : E × E ↦
            ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
              (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2) =
            fun p : E × E ↦
              (ν_F / ρ₁) * (fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2) +
                (σ_F ^ 2 / (2 * ρ₁)) *
                  (fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1) * f₀ p.1 * f₁ p.2) from
          funext fun p ↦ by ring,
        integral_add (hint_drift.const_mul _) ((hint_diff i).const_mul _),
        integral_const_mul, integral_const_mul]
    simp_rw [hsplit_i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum,
      ← integral_finsetSum Finset.univ (fun i _ ↦ hint_diff i)]
    rw [show (fun p : E × E ↦ ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1) * f₀ p.1 * f₁ p.2) =
          fun p : E × E ↦
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2 from funext fun p ↦ by
                simp_rw [mul_assoc]; rw [← Finset.sum_mul, ← mul_assoc]]
    ring
  rwa [hsum_eq] at hsum_tendsto

/-! ### Symmetric Rademacher-averaged follower weak Boltzmann limit -/

/-- Sign-flipping all Rademacher coordinates negates
`WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))`. -/
private lemma rademacherVec_neg {d : ℕ} (s : Fin d → Bool) :
    WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign !(s i)) =
      -WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)) := by
  ext j
  simp only [PiLp.neg_apply, ProbabilityTheory.rademacherSign_not]

/-- Every Rademacher vector `ξ ∈ {±1}^d` satisfies `‖ξ‖^2 = d`. -/
private lemma rademacherVec_norm_sq {d : ℕ} (s : Fin d → Bool) :
    ‖WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord (i : Fin d) :
      ‖(WithLp.toLp 2 (fun j ↦ ProbabilityTheory.rademacherSign (s j))) i‖ ^ 2 = 1 := by
    rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, ProbabilityTheory.rademacherSign_sq]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Helper: toggling coordinate `k` negates the `(i, j)` Rademacher product iff `i ≠ j` (taking
`k = i`). -/
private lemma rademacher_coord_flip_sum_eq_zero {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    ∑ s : Fin d → Bool,
      (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) = 0 := by
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun s k ↦ if k = i then !(s i) else s k
  have hinv : Function.Involutive flip := by
    intro s
    funext k
    dsimp only [flip]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  have hsum_flip :
      ∑ s : Fin d → Bool,
        (if flip s i then (1 : ℝ) else -1) * (if flip s j then (1 : ℝ) else -1) =
      ∑ s : Fin d → Bool,
        (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) :=
    Equiv.sum_comp hinv.toPerm (fun s ↦
      (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1))
  have hneg :
      ∑ s : Fin d → Bool,
        (if flip s i then (1 : ℝ) else -1) * (if flip s j then (1 : ℝ) else -1) =
      - ∑ s : Fin d → Bool,
        (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hi : flip s i = !(s i) := by dsimp only [flip]; simp
    have hj : flip s j = s j := by
      dsimp only [flip]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hij)
    rw [hi, hj]
    cases s i <;> cases s j <;> norm_num
  linarith

/-- Uniform Rademacher configurations `s : Fin d → Bool` have unit covariance matrix
`E[ξ_i ξ_j] = δ_{ij}`. -/
theorem rademacher_cov_eq {d : ℕ} (i j : Fin d) :
    (1 / (2 ^ d : ℝ)) *
        ∑ s : Fin d → Bool, (if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1) =
      if i = j then 1 else 0 := by
  have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 ^ d : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  have hpow_ne : (2 ^ d : ℝ) ≠ 0 := pow_ne_zero d two_ne_zero
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hdiag (s : Fin d → Bool) :
        (if s i then (1 : ℝ) else -1) * (if s i then (1 : ℝ) else -1) = 1 := by
      cases s i <;> norm_num
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    field_simp [hpow_ne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), rademacher_coord_flip_sum_eq_zero hij,
      mul_zero]

/-- Averaging `B (D s) (D s)` over Rademacher noise vectors
`ξ = WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))` yields the exact
canonical-basis Hessian trace `∑ i, B (col i) (col i)` by unit covariance `E[ξ ξ^T] = I_d`. -/
private lemma rademacher_hessian_avg_eq {d : ℕ} (kind : DiffusionKind)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (xHat x : EuclideanSpace ℝ (Fin d)) :
    (1 / (2 ^ d : ℝ)) *
        ∑ s : Fin d → Bool,
          B (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
              (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp))
            (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
              (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp)) =
      ∑ i : Fin d,
        B (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
            (EuclideanSpace.single i (1 : ℝ)).ofLp))
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
            (EuclideanSpace.single i (1 : ℝ)).ofLp)) := by
  let col : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)
  have hlin (s : Fin d → Bool) :
      WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
          (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp) =
        ∑ i : Fin d, (if s i then (1 : ℝ) else -1) • col i := by
    ext k
    have hcoord_sum :
        (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
          (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp)) k =
          ∑ j : Fin d, diffusionMatrix kind (xHat - x) k j *
            (if s j then (1 : ℝ) else -1) := by
      change (diffusionMatrix kind (xHat - x) *ᵥ
        (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp) k = _
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ProbabilityTheory.rademacherSign_def]
    have hrhs :
        (∑ i : Fin d, (if s i then (1 : ℝ) else -1) • col i) k =
          ∑ i : Fin d, (if s i then (1 : ℝ) else -1) *
            diffusionMatrix kind (xHat - x) k i := by
      have hsum_k :
          (∑ i : Fin d, (if s i then (1 : ℝ) else -1) • col i) k =
            ∑ i : Fin d, ((if s i then (1 : ℝ) else -1) * (col i) k) := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, ih]
      rw [hsum_k]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      change (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) k = _
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hji
        have h0 : ((EuclideanSpace.single i (1 : ℝ)).ofLp : Fin d → ℝ) j = 0 := by
          rw [PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hji)]
        rw [h0, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hcoord_sum, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hquad (s : Fin d → Bool) :
      B (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp))
          (WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp)) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1)) * B (col i) (col j) := by
    rw [hlin s]
    conv_lhs => arg 1; rw [map_sum]
    rw [sum_apply]
    simp_rw [map_smul, smul_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hquad]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Bool)))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  have hinner_sum :
      ∑ j : Fin d, (1 / (2 ^ d : ℝ)) *
          ∑ s : Fin d → Bool,
            ((if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1)) *
              B (col i) (col j) =
        B (col i) (col i) := by
    have hterm (j : Fin d) :
        (1 / (2 ^ d : ℝ)) *
            ∑ s : Fin d → Bool,
              ((if s i then (1 : ℝ) else -1) * (if s j then (1 : ℝ) else -1)) *
                B (col i) (col j) =
          (if i = j then 1 else 0) * B (col i) (col j) := by
      rw [← Finset.sum_mul, ← mul_assoc, rademacher_cov_eq i j]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp [col]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact hinner_sum

/-- Faithful symmetric Rademacher-averaged weak Boltzmann quasi-invariant follower limit
(`λ = 0`, `λ_* = 1`, matching `(\ref{eq:weak_formulation_foll})` in `AFT_arxiv.tex:330-333`):
averaging `weakCollisionPair ε⁻¹ ... 0 1 φ` over
`WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))` uniformly over all `2^d` sign
vectors `s : Fin d → Bool` converges as `ε → 0⁺` to the directional drift pairing with unit
weight `(ν_F / ρ₁)` plus the trace-type Hessian diffusion pairing with weight
`σ_F^2 / (2 ρ₁)`. -/
theorem tendsto_weakCollisionPair_follower_rademacher {d : ℕ} (kind : DiffusionKind)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ M₂ : ℝ}
    (hφ₁ : Differentiable ℝ φ) (hφ₂ : Differentiable ℝ (fderiv ℝ φ))
    (hcont₂ : Continuous (fderiv ℝ (fderiv ℝ φ)))
    (hbound₁ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ φ z‖ ≤ M₁)
    (hbound₂ : ∀ z : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ φ) z‖ ≤ M₂)
    {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (ν_F ν_L σ_F : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₁_nonneg : ∀ x, 0 ≤ f₁ x)
    (hf₀_int : Integrable f₀ volume) (hf₁_int : Integrable f₁ volume)
    (hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume)
    (hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume)
    (hm2₀ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₀ x) volume)
    (hm2₁ : Integrable (fun x ↦ ‖x‖ ^ 2 * f₁ x) volume) :
    Tendsto
      (fun ε : ℝ ↦
        (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))))
      (𝓝[>] 0)
      (𝓝 ((ν_F / ρ₁) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
        (σ_F ^ 2 / (2 * ρ₁)) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (∑ i : Fin d,
              fderiv ℝ (fderiv ℝ φ) p.1
                (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                  (EuclideanSpace.single i (1 : ℝ)).ofLp))
                (WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ
                  (EuclideanSpace.single i (1 : ℝ)).ofLp))) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let col : Fin d → E → E := fun i x ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)
  let colR : (Fin d → Bool) → E → E := fun s x ↦
    WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ
      (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))).ofLp)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg (fderiv ℝ φ 0)).trans (hbound₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hbound₂ 0)
  let C₀ : ℝ := M₁ * |ν_F / ρ₁|
  let C₁ : ℝ := 4 * M₂ * (ν_F / ρ₁) ^ 2
  let C₂ : ℝ := 4 * M₂ * (σ_F ^ 2 / ρ₁) * (d : ℝ)
  let bound : E × E → ℝ := fun p ↦
    (C₀ * (‖p.1‖ + ‖p.2‖) + C₁ * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
      C₂ * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2)) * f₀ p.1 * f₁ p.2
  have hbound_int : Integrable bound (volume.prod volume) := by
    have hb₁ : Integrable (fun x : E ↦
        (C₀ * ‖x‖ + (C₁ + C₂) * ‖x‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ x) volume := by
      have h1 : (fun x : E ↦ (C₀ * ‖x‖ + (C₁ + C₂) * ‖x‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ x) =
          fun x : E ↦ C₀ * (‖x‖ * f₀ x) + (C₁ + C₂) * (‖x‖ ^ 2 * f₀ x) +
            (C₂ * ‖xHat‖ ^ 2) * f₀ x := by funext x; ring
      rw [h1]
      exact ((hm1₀.const_mul C₀).add (hm2₀.const_mul (C₁ + C₂))).add (hf₀_int.const_mul _)
    have hb₂ : Integrable (fun y : E ↦ (C₀ * ‖y‖ + C₁ * ‖y‖ ^ 2) * f₁ y) volume := by
      have h2 : (fun y : E ↦ (C₀ * ‖y‖ + C₁ * ‖y‖ ^ 2) * f₁ y) =
          fun y : E ↦ C₀ * (‖y‖ * f₁ y) + C₁ * (‖y‖ ^ 2 * f₁ y) := by funext y; ring
      rw [h2]
      exact (hm1₁.const_mul C₀).add (hm2₁.const_mul C₁)
    have hrew_b : bound = fun p : E × E ↦
        ((C₀ * ‖p.1‖ + (C₁ + C₂) * ‖p.1‖ ^ 2 + C₂ * ‖xHat‖ ^ 2) * f₀ p.1) * f₁ p.2 +
          f₀ p.1 * ((C₀ * ‖p.2‖ + C₁ * ‖p.2‖ ^ 2) * f₁ p.2) := by
      funext p; dsimp only [bound]; ring
    rw [hrew_b]
    exact (hb₁.mul_prod hf₁_int).add (hf₀_int.mul_prod hb₂)
  let negInv : (Fin d → Bool) → (Fin d → Bool) := fun s i ↦ !(s i)
  have hneg_inv : Function.Involutive negInv := fun s ↦ by
    funext i; dsimp only [negInv]; simp
  have havg_symm (ε : ℝ) :
      (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) =
        (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))) := by
    have hflip :
        ∑ s : Fin d → Bool,
            weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) =
          ∑ s : Fin d → Bool,
            weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) := by
      have h1 :
          ∑ s : Fin d → Bool,
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) =
            ∑ s : Fin d → Bool,
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (negInv s i))) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [negInv]
        rw [rademacherVec_neg]
      rw [h1]
      exact Equiv.sum_comp hneg_inv.toPerm (fun s ↦
        weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
          ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
          (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hflip]
    ring
  simp_rw [havg_symm]
  have hterm (s : Fin d → Bool) :
      Tendsto
        (fun ε : ℝ ↦
          (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))))
        (𝓝[>] 0)
        (𝓝 (∫ p : E × E,
          ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
            (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
    let ξ : E := WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))
    let Fₛ : ℝ → E × E → ℝ := fun ε p ↦
      (1 / 2 : ℝ) *
        (ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ 0 1).1 - φ p.1) +
          ε⁻¹ * (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-ξ) 0 1).1 - φ p.1)) *
        f₀ p.1 * f₁ p.2
    let Flimₛ : E × E → ℝ := fun p ↦
      ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
        (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
        f₀ p.1 * f₁ p.2
    have hint_dir (ε : ℝ) (ξ' : E) := integrable_follower_collision_pair kind hφ₁ hbound₁
      ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε) ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε)
      xHat ξ' hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int hm1₀ hm1₁
    have hrewₛ (ε : ℝ) :
        (1 / 2 : ℝ) *
            (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
              weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))) =
          ∫ p : E × E, Fₛ ε p ∂(volume.prod volume) := by
      have hpair (ξ' : E) :
          weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ ξ' =
            ε⁻¹ * ∫ p : E × E,
              (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ' 0 1).1 - φ p.1) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := rfl
      rw [hpair (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))),
        hpair (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))),
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add
          ((hint_dir ε
            (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))).const_mul _)
          ((hint_dir ε
            (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))).const_mul _),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only [Fₛ, ξ]; ring
    rw [show (fun ε : ℝ ↦
        (1 / 2 : ℝ) *
          (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
            weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
              (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))))) =
        fun ε : ℝ ↦ ∫ p : E × E, Fₛ ε p ∂(volume.prod volume) from funext hrewₛ]
    have hmeasₛ : ∀ᶠ ε : ℝ in 𝓝[>] 0, AEStronglyMeasurable (Fₛ ε) (volume.prod volume) := by
      refine Eventually.of_forall fun ε ↦ ?_
      have hcomb : Fₛ ε = fun p : E × E ↦ ((1 / 2 : ℝ) * ε⁻¹) *
          ((φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ 0 1).1 - φ p.1) *
            f₀ p.1 * f₁ p.2 +
            (φ (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
              ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-ξ) 0 1).1 - φ p.1) *
              f₀ p.1 * f₁ p.2) := by funext p; dsimp only [Fₛ]; ring
      rw [hcomb]
      exact ((hint_dir ε ξ).add (hint_dir ε (-ξ))).aestronglyMeasurable.const_mul _
    have hdomₛ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ p : E × E ∂(volume.prod volume), ‖Fₛ ε p‖ ≤ bound p := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      refine ae_of_all _ fun p ↦ ?_
      let u : E := (ν_F / ρ₁) • (p.2 - p.1)
      let w : E := (σ_F / Real.sqrt ρ₁) • colR s p.1
      have hstep_p :
          (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 ξ 0 1).1 =
            p.1 + ε • u + Real.sqrt ε • w := by
        rw [gkboBinaryStep_follower_leader]; dsimp only [u, w, colR, ξ]
        rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε),
          mul_smul, mul_smul]
      have hstep_m :
          (gkboBinaryStep kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
            ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat p.1 p.2 (-ξ) 0 1).1 =
            p.1 + ε • u - Real.sqrt ε • w := by
        rw [gkboBinaryStep_follower_leader]
        have hneg : WithLp.toLp 2 (diffusionMatrix kind (xHat - p.1) *ᵥ (-ξ).ofLp) =
          -colR s p.1 := by
          dsimp only [colR, ξ]; rw [WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg]
        rw [hneg, smul_neg]; dsimp only [u, w]
        rw [mul_comm (ν_F / ρ₁) ε, mul_comm (σ_F / Real.sqrt ρ₁) (Real.sqrt ε),
          mul_smul, mul_smul, ← sub_eq_add_neg]
      have hinc := norm_symm_follower_increment_le hφ₁ hφ₂ hbound₁ hbound₂ hε0 hε1 p.1 u w
      have hu_norm : ‖u‖ ≤ |ν_F / ρ₁| * (‖p.1‖ + ‖p.2‖) := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le p.2 p.1).trans_eq (add_comm _ _))
          (abs_nonneg _)
      have hu_sq : ‖u‖ ^ 2 ≤ 2 * (ν_F / ρ₁) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsub_sq : ‖p.2 - p.1‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
          have := norm_sub_le p.2 p.1; nlinarith [norm_nonneg (p.2 - p.1), sq_nonneg (‖p.2‖ -
            ‖p.1‖)]
        exact (mul_le_mul_of_nonneg_left hsub_sq (sq_nonneg _)).trans_eq (by ring)
      have hcol_sq : ‖colR s p.1‖ ^ 2 ≤ (d : ℝ) * ‖xHat - p.1‖ ^ 2 := by
        have hmul := pow_le_pow_left₀ (norm_nonneg _)
          (norm_diffusionMatrix_mulVec_le kind (xHat - p.1) ξ) 2
        rw [mul_pow, rademacherVec_norm_sq s, mul_comm] at hmul
        exact hmul
      have hw_sq : ‖w‖ ^ 2 ≤ 2 * (σ_F ^ 2 / ρ₁) * (d : ℝ) * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt hρ₁.le]
        have hsub_sq : ‖xHat - p.1‖ ^ 2 ≤ 2 * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) := by
          have := norm_sub_le xHat p.1; nlinarith [norm_nonneg (xHat - p.1), sq_nonneg (‖xHat‖ -
            ‖p.1‖)]
        exact (mul_le_mul_of_nonneg_left
          (hcol_sq.trans (mul_le_mul_of_nonneg_left hsub_sq (Nat.cast_nonneg d)))
          (by positivity)).trans_eq (by ring)
      dsimp only [Fₛ, bound, C₀, C₁, C₂]
      rw [hstep_p, hstep_m, norm_mul, norm_mul, Real.norm_eq_abs (f₀ p.1),
        Real.norm_eq_abs (f₁ p.2), abs_of_nonneg (hf₀_nonneg p.1), abs_of_nonneg (hf₁_nonneg p.2)]
      have hpre :
          ‖(1 / 2 : ℝ) *
              (ε⁻¹ * (φ (p.1 + ε • u + Real.sqrt ε • w) - φ p.1) +
                ε⁻¹ * (φ (p.1 + ε • u - Real.sqrt ε • w) - φ p.1))‖ ≤
            M₁ * |ν_F / ρ₁| * (‖p.1‖ + ‖p.2‖) +
              4 * M₂ * (ν_F / ρ₁) ^ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) +
              4 * M₂ * (σ_F ^ 2 / ρ₁) * (d : ℝ) * (‖xHat‖ ^ 2 + ‖p.1‖ ^ 2) :=
        (hinc.trans (add_le_add (mul_le_mul_of_nonneg_left hu_norm hM₁_nn)
          (mul_le_mul_of_nonneg_left (add_le_add hu_sq hw_sq) (by positivity)))).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpre (hf₀_nonneg p.1)) (hf₁_nonneg p.2)
    have hlimₛ : ∀ᵐ p : E × E ∂(volume.prod volume),
        Tendsto (fun ε : ℝ ↦ Fₛ ε p) (𝓝[>] 0) (𝓝 (Flimₛ p)) := by
      refine ae_of_all _ fun p ↦ ?_
      have hpt := tendsto_quasiInvariant_follower_symm_pointwise kind hφ₁ hφ₂ hcont₂ hρ₁
        ν_F ν_L σ_F xHat p.1 p.2 ξ
      simpa only [Fₛ, Flimₛ, colR, ξ, mul_assoc] using (hpt.mul_const (f₀ p.1 * f₁ p.2))
    exact tendsto_integral_filter_of_dominated_convergence bound hmeasₛ hdomₛ hbound_int hlimₛ
  have hsum_tendsto :
      Tendsto
        (fun ε : ℝ ↦
          (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
            (1 / 2 : ℝ) *
              (weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                  (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i))) +
                weakCollisionPair ε⁻¹ kind ((ν_F / ρ₁) * ε) ((ν_L / ρ₁) * ε)
                  ((σ_F / Real.sqrt ρ₁) * Real.sqrt ε) xHat f₀ f₁ 0 1 φ
                  (-WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))))
        (𝓝[>] 0)
        (𝓝 ((1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          ∫ p : E × E,
            ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
              (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) := by
    refine tendsto_const_nhds.mul ?_
    induction (Finset.univ : Finset (Fin d → Bool)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have hint_drift := integrable_fderiv_drift_pair hφ₂ hbound₁ hf₀_nonneg hf₁_nonneg
    hf₀_int hf₁_int hm1₀ hm1₁
  have hint_hess_rad (s : Fin d → Bool) :
      Integrable (fun p : E × E ↦
        fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) * f₀ p.1 * f₁ p.2)
        (volume.prod volume) := by
    refine integrable_fderiv_hessian_pair_dir kind hcont₂ hbound₂ xHat
      (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))
      hf₀_nonneg hf₁_nonneg hf₀_int hf₁_int hm2₀ (Nat.cast_nonneg d) fun x ↦ ?_
    have hmul := pow_le_pow_left₀ (norm_nonneg _)
      (norm_diffusionMatrix_mulVec_le kind (xHat - x)
        (WithLp.toLp 2 (fun i ↦ ProbabilityTheory.rademacherSign (s i)))) 2
    rw [mul_pow, rademacherVec_norm_sq s, mul_comm] at hmul
    exact hmul
  have hsum_eq :
      (1 / (2 ^ d : ℝ)) * ∑ s : Fin d → Bool,
          ∫ p : E × E,
            ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
              (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume) =
        (ν_F / ρ₁) *
            ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
          (σ_F ^ 2 / (2 * ρ₁)) *
            ∫ p : E × E,
              (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
    have hsplit_s (s : Fin d → Bool) :
        ∫ p : E × E,
          ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
            (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
            f₀ p.1 * f₁ p.2 ∂(volume.prod volume) =
        (ν_F / ρ₁) *
            ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) +
          (σ_F ^ 2 / (2 * ρ₁)) *
            ∫ p : E × E,
              fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
      rw [show (fun p : E × E ↦
            ((ν_F / ρ₁) * fderiv ℝ φ p.1 (p.2 - p.1) +
              (σ_F ^ 2 / (2 * ρ₁)) * fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
              f₀ p.1 * f₁ p.2) =
            fun p : E × E ↦
              (ν_F / ρ₁) * (fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2) +
                (σ_F ^ 2 / (2 * ρ₁)) *
                  (fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) * f₀ p.1 * f₁ p.2) from
          funext fun p ↦ by ring,
        integral_add (hint_drift.const_mul _) ((hint_hess_rad s).const_mul _),
        integral_const_mul, integral_const_mul]
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 ^ d : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      rfl
    have hpow_ne : (2 ^ d : ℝ) ≠ 0 := pow_ne_zero d two_ne_zero
    have hdrift_coeff :
        (1 / (2 ^ d : ℝ)) *
            ((Fintype.card (Fin d → Bool) : ℝ) *
              ((ν_F / ρ₁) * ∫ p : E × E,
                fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume))) =
          (ν_F / ρ₁) *
            ∫ p : E × E, fderiv ℝ φ p.1 (p.2 - p.1) * f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
      rw [hcard]
      field_simp [hpow_ne]
    have hhess_avg :
        (1 / (2 ^ d : ℝ)) *
            ∑ s : Fin d → Bool,
              ∫ p : E × E,
                fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) *
                  f₀ p.1 * f₁ p.2 ∂(volume.prod volume) =
          ∫ p : E × E,
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by
      rw [← integral_finsetSum Finset.univ (fun s _ ↦ hint_hess_rad s), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      have hpt := rademacher_hessian_avg_eq kind (fderiv ℝ (fderiv ℝ φ) p.1) xHat p.1
      calc
        (1 / (2 ^ d : ℝ)) *
            ∑ s : Fin d → Bool,
              fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) * f₀ p.1 * f₁ p.2
          = ((1 / (2 ^ d : ℝ)) *
              ∑ s : Fin d → Bool, fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1)) *
              (f₀ p.1 * f₁ p.2) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc]
                ring
        _ = (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              (f₀ p.1 * f₁ p.2) := by rw [hpt]
        _ = (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
              f₀ p.1 * f₁ p.2 := by ring
    simp_rw [hsplit_s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, mul_add]
    rw [hdrift_coeff]
    congr 1
    calc
      (1 / (2 ^ d : ℝ)) *
          ((σ_F ^ 2 / (2 * ρ₁)) *
            ∑ s : Fin d → Bool,
              ∫ p : E × E,
                fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) *
                  f₀ p.1 * f₁ p.2 ∂(volume.prod volume))
        = (σ_F ^ 2 / (2 * ρ₁)) *
            ((1 / (2 ^ d : ℝ)) *
              ∑ s : Fin d → Bool,
                ∫ p : E × E,
                  fderiv ℝ (fderiv ℝ φ) p.1 (colR s p.1) (colR s p.1) *
                    f₀ p.1 * f₁ p.2 ∂(volume.prod volume)) := by ring
      _ = (σ_F ^ 2 / (2 * ρ₁)) *
            ∫ p : E × E,
              (∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) p.1 (col i p.1) (col i p.1)) *
                f₀ p.1 * f₁ p.2 ∂(volume.prod volume) := by rw [hhess_avg]
  rwa [hsum_eq] at hsum_tendsto

end Papers.arxiv_2306_09199
