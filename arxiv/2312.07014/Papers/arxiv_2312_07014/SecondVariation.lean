module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07014.ContinuumPotential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second Variation of the Continuum Swarmalator Potential

Formalization under standard Lean axioms of the single-component second variation quadratic form
`secondVariation` (Eq. `(18)`, `revision-clean.tex:249-250`), the full two-component second
variation `secondVariationFull`, the literal Eq. `(13)` second variation
`secondVariationLiteral`, rigorous second-derivative proofs along `perturbedPot2`,
`perturbedPot`, and `perturbedPotLiteral`, and exact mode decoupling under linear pinning
$\Gamma(\alpha) = (r - 1)\alpha$.

## Main declarations

- **Second-variation quadratic forms**: `secondVariation`, `secondVariationFull`,
  `secondVariationLiteral`, with `_def` / `_apply` lemmas,
  `secondVariationLiteral_eq_secondVariation`, and `secondVariationFull_diag`.
- **Second-derivative theorems**: `perturbedPot2_hasSecondDeriv`,
  `perturbedPot2_iteratedDeriv_two_zero`, `perturbedPot_hasSecondDeriv`,
  `perturbedPot_iteratedDeriv_two_zero`, `perturbedPotLiteral_hasSecondDeriv`, and
  `perturbedPotLiteral_iteratedDeriv_two_zero`.
- **Two-component decoupling**: `secondVariationFull_linearPin` and
  `secondVariationFull_linearPin_int` (decoupling into sum mode $r$ and difference mode $2 - r$).

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`),
Section 3.1, lines 243--253:
- Eq. `(17)` (line 245, noting the paper's notation collision $\Gamma(\eta)$ and dropped
  $\theta_\alpha(\epsilon)$ argument) and Eq. `(18)` (`\eqref{sec-var}`, lines 249--252):
  `secondVariation`, `perturbedPot_hasSecondDeriv`, and `perturbedPot_iteratedDeriv_two_zero`.
- Two-component perturbation extension and linear pinning $\Gamma(\alpha) = (r - 1)\alpha$:
  `secondVariationFull`, `perturbedPot2_hasSecondDeriv`, and `secondVariationFull_linearPin_int`.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory

/-! ### 1. Second Variation Quadratic Forms -/

/-- Second variation quadratic form $\Omega(\eta)$ about the pinned async fixed point
(Eq. `(18)`, `revision-clean.tex:249-250`). -/
noncomputable def secondVariation (E K : ℝ) (Γ η : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
    (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)))

/-- Full two-component second variation quadratic form $\Omega_{\mathrm{full}}(\eta, \zeta)$
around the pinned async fixed point for independent spatial and phase perturbations. -/
noncomputable def secondVariationFull (E K : ℝ) (Γ η ζ : ℝ → ℝ) : ℝ :=
  Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + ζ α ^ 2)) +
    (K / (8 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (((η β + ζ β) - (η α + ζ α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
          ((η β - ζ β) - (η α - ζ α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α))))

/-- Second variation quadratic form corresponding to `swarmalatorPotentialLiteral` (literal
Eq. `(13)`), carrying coupling coefficient $K/\pi$ instead of $K/(2\pi)$. -/
noncomputable def secondVariationLiteral (E K : ℝ) (Γ η : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
    (K / Real.pi) * (∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..(2 * Real.pi),
        (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)))

/-- Unfolding identity for `secondVariation`. -/
theorem secondVariation_def :
    secondVariation = fun E K Γ η ↦
      2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
        (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α))) :=
  (rfl)

/-- Application identity for `secondVariation`. -/
theorem secondVariation_apply (E K : ℝ) (Γ η : ℝ → ℝ) :
    secondVariation E K Γ η =
      2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
        (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α))) :=
  (rfl)

/-- Unfolding identity for `secondVariationFull`. -/
theorem secondVariationFull_def :
    secondVariationFull = fun E K Γ η ζ ↦
      Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + ζ α ^ 2)) +
        (K / (8 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (((η β + ζ β) - (η α + ζ α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
              ((η β - ζ β) - (η α - ζ α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α)))) :=
  (rfl)

/-- Application identity for `secondVariationFull`. -/
theorem secondVariationFull_apply (E K : ℝ) (Γ η ζ : ℝ → ℝ) :
    secondVariationFull E K Γ η ζ =
      Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + ζ α ^ 2)) +
        (K / (8 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (((η β + ζ β) - (η α + ζ α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
              ((η β - ζ β) - (η α - ζ α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α)))) :=
  (rfl)

/-- Unfolding identity for `secondVariationLiteral`. -/
theorem secondVariationLiteral_def :
    secondVariationLiteral = fun E K Γ η ↦
      2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
        (K / Real.pi) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α))) :=
  (rfl)

/-- Application identity for `secondVariationLiteral`. -/
theorem secondVariationLiteral_apply (E K : ℝ) (Γ η : ℝ → ℝ) :
    secondVariationLiteral E K Γ η =
      2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
        (K / Real.pi) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α))) :=
  (rfl)

/-- Exact relation between `secondVariationLiteral` and `secondVariation` at $2K$. -/
theorem secondVariationLiteral_eq_secondVariation (E K : ℝ) (Γ η : ℝ → ℝ) :
    secondVariationLiteral E K Γ η = secondVariation E (2 * K) Γ η := by
  rw [secondVariationLiteral_apply, secondVariation_apply]
  have hcoeff : (2 * K) / (2 * Real.pi) = K / Real.pi := by ring
  rw [hcoeff]

/-- Diagonal specialization `secondVariationFull E K Γ η η = secondVariation E K Γ η`. -/
theorem secondVariationFull_diag (E K : ℝ) (Γ η : ℝ → ℝ) :
    secondVariationFull E K Γ η η = secondVariation E K Γ η := by
  rw [secondVariationFull_apply, secondVariation_apply]
  have h1 :
      Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + η α ^ 2)) =
        2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) := by
    have hcongr :
        (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + η α ^ 2)) =
          ∫ α in (0 : ℝ)..(2 * Real.pi), (2 * η α ^ 2) :=
      intervalIntegral.integral_congr fun α _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    ring
  have h2 :
      (K / (8 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (((η β + η β) - (η α + η α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
              ((η β - η β) - (η α - η α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α)))) =
        (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α))) := by
    have hcongr :
        (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            (((η β + η β) - (η α + η α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
              ((η β - η β) - (η α - η α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α)))) =
          4 * ∫ β in (0 : ℝ)..(2 * Real.pi),
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              (η β - η α) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      ring
    rw [hcongr]
    ring
  rw [h1, h2]

/-! ### 2. Second-Derivative Theorems Along Perturbed Profiles -/

private lemma hasDerivAt_cos_arcsin_shift (E : ℝ) {η : ℝ → ℝ}
    (hη : IntervalIntegrable η volume 0 (2 * Real.pi)) (ε₀ : ℝ) :
    HasDerivAt
      (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + ε * η α))
      (-∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε₀ * η α) * η α) ε₀ := by
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hη
  let F : ℝ → ℝ → ℝ := fun ε α ↦ Real.cos (Real.arcsin E + ε * η α)
  let F' : ℝ → ℝ → ℝ := fun ε α ↦ -(Real.sin (Real.arcsin E + ε * η α) * η α)
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun ε ↦
    Real.continuous_cos.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hη_meas.const_mul ε))
  have hF_int : IntervalIntegrable (F ε₀) volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_norm_le 1 (hF_meas ε₀) fun _ ↦
      Real.abs_cos_le_one _
  have hF'_meas : AEStronglyMeasurable (F' ε₀)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ((Real.continuous_sin.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hη_meas.const_mul ε₀))).mul hη_meas).neg
  have h_bound : ∀ ε α : ℝ, ‖F' ε α‖ ≤ |η α| := fun ε α ↦ by
    rw [Real.norm_eq_abs, abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h_diff : ∀ ε α : ℝ, HasDerivAt (fun t ↦ F t α) (F' ε α) ε := fun ε α ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ t * η α) (η α) ε := by
      simpa using (hasDerivAt_id ε).mul_const (η α)
    have hlin := hm.const_add (Real.arcsin E)
    convert hlin.cos using 1
    dsimp [F']
    ring
  simpa [F, F', intervalIntegral.integral_neg] using hasDerivAt_intervalIntegral_two_pi_of_dominated
    hF_meas hF_int hF'_meas h_bound hη.abs h_diff

private lemma hasDerivAt_sin_arcsin_mul_at_zero (E : ℝ) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    HasDerivAt
      (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε * η α) * η α)
      (Real.sqrt (1 - E ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) 0 := by
  have hη_int := integrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  let F : ℝ → ℝ → ℝ := fun ε α ↦ Real.sin (Real.arcsin E + ε * η α) * η α
  let F' : ℝ → ℝ → ℝ := fun ε α ↦ Real.cos (Real.arcsin E + ε * η α) * η α ^ 2
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun ε ↦
    (Real.continuous_sin.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hη_meas.const_mul ε))).mul hη_meas
  have hF_int : IntervalIntegrable (F 0) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine (hη_int.norm).mono' (hF_meas 0) (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hF'_meas : AEStronglyMeasurable (F' 0)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Real.continuous_cos.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hη_meas.const_mul 0))).mul (hη_meas.pow 2)
  have h_bound : ∀ ε α : ℝ, ‖F' ε α‖ ≤ η α ^ 2 := fun ε α ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (η α))]
    exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)
  have h_diff : ∀ ε α : ℝ, HasDerivAt (fun t ↦ F t α) (F' ε α) ε := fun ε α ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ t * η α) (η α) ε := by
      simpa using (hasDerivAt_id ε).mul_const (η α)
    have hlin := hm.const_add (Real.arcsin E)
    convert hlin.sin.mul_const (η α) using 1
    dsimp [F']
    ring
  have hres := hasDerivAt_intervalIntegral_two_pi_of_dominated
    hF_meas hF_int hF'_meas h_bound hη_sq h_diff
  have hval :
      (∫ α in (0 : ℝ)..(2 * Real.pi), F' 0 α) =
        Real.sqrt (1 - E ^ 2) * ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 := by
    have hcongr :
        (∫ α in (0 : ℝ)..(2 * Real.pi), F' 0 α) =
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.sqrt (1 - E ^ 2) * η α ^ 2 := by
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      simp [F', Real.cos_arcsin]
    rw [hcongr, intervalIntegral.integral_const_mul]
  simpa [F, hval] using hres

/-- Full two-component second variation theorem: for any `IntervalIntegrable` pinning map $\Gamma$
and $L^2$ perturbations $\eta, \zeta$, there exists a global first derivative `dPot` of
`perturbedPot2 E K Γ η ζ` whose derivative at $\epsilon = 0$ equals
`secondVariationFull E K Γ η ζ`. -/
theorem perturbedPot2_hasSecondDeriv (E K : ℝ) {Γ η ζ : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hζ_sq : IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi)) :
    ∃ dPot : ℝ → ℝ,
      (∀ ε, HasDerivAt (perturbedPot2 E K Γ η ζ) (dPot ε) ε) ∧
        HasDerivAt dPot (secondVariationFull E K Γ η ζ) 0 := by
  let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hfin : IsFiniteMeasure μs := isFiniteMeasure_Ioc_two_pi
  have hΓ_meas : AEStronglyMeasurable Γ μs := aestronglyMeasurable_of_intervalIntegrable hΓ
  have hη_int : Integrable η μs := integrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  have hζ_int : Integrable ζ μs := integrable_of_aestronglyMeasurable_sq hζ_meas hζ_sq
  have hη_ii : IntervalIntegrable η volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  have hζ_ii : IntervalIntegrable ζ volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_sq hζ_meas hζ_sq
  have hη_sq_int : Integrable (fun α ↦ η α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hη_sq
  have hζ_sq_int : Integrable (fun α ↦ ζ α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hζ_sq
  have hax_ii : IntervalIntegrable (asyncFixedX E) volume 0 (2 * Real.pi) := by
    rw [asyncFixedX_def]
    exact (by fun_prop : Continuous fun α ↦ α + Real.arcsin E).intervalIntegrable _ _
  have haθ_ii : IntervalIntegrable (asyncFixedTheta E Γ) volume 0 (2 * Real.pi) := by
    rw [asyncFixedTheta_def]
    exact hΓ.add intervalIntegrable_const
  let uPlus : ℝ × ℝ → ℝ := fun p ↦ (p.1 + Γ p.1) - (p.2 + Γ p.2)
  let uMinus : ℝ × ℝ → ℝ := fun p ↦ (p.1 - Γ p.1) - (p.2 - Γ p.2)
  let dPlus : ℝ × ℝ → ℝ := fun p ↦ (η p.1 + ζ p.1) - (η p.2 + ζ p.2)
  let dMinus : ℝ × ℝ → ℝ := fun p ↦ (η p.1 - ζ p.1) - (η p.2 - ζ p.2)
  have huPlus_meas : AEStronglyMeasurable uPlus (μs.prod μs) :=
    (continuous_id.aestronglyMeasurable.add hΓ_meas).comp_fst.sub
      (continuous_id.aestronglyMeasurable.add hΓ_meas).comp_snd
  have huMinus_meas : AEStronglyMeasurable uMinus (μs.prod μs) :=
    (continuous_id.aestronglyMeasurable.sub hΓ_meas).comp_fst.sub
      (continuous_id.aestronglyMeasurable.sub hΓ_meas).comp_snd
  have hdPlus_meas : AEStronglyMeasurable dPlus (μs.prod μs) :=
    (hη_meas.add hζ_meas).comp_fst.sub (hη_meas.add hζ_meas).comp_snd
  have hdMinus_meas : AEStronglyMeasurable dMinus (μs.prod μs) :=
    (hη_meas.sub hζ_meas).comp_fst.sub (hη_meas.sub hζ_meas).comp_snd
  let F₅ : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    Real.cos (uPlus p + ε * dPlus p) + Real.cos (uMinus p + ε * dMinus p)
  let F₅' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    -(dPlus p * Real.sin (uPlus p + ε * dPlus p)) -
      dMinus p * Real.sin (uMinus p + ε * dMinus p)
  let F₅'' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    -(dPlus p ^ 2 * Real.cos (uPlus p + ε * dPlus p)) -
      dMinus p ^ 2 * Real.cos (uMinus p + ε * dMinus p)
  have hF₅_meas : ∀ ε : ℝ, AEStronglyMeasurable (F₅ ε) (μs.prod μs) := fun ε ↦
    (Real.continuous_cos.comp_aestronglyMeasurable
      (huPlus_meas.add (hdPlus_meas.const_mul ε))).add
      (Real.continuous_cos.comp_aestronglyMeasurable
        (huMinus_meas.add (hdMinus_meas.const_mul ε)))
  have hF₅_int : ∀ ε : ℝ, Integrable (F₅ ε) (μs.prod μs) := fun ε ↦
    integrable_prod_Ioc_of_bound 2 (hF₅_meas ε) fun p ↦ by
      rw [Real.norm_eq_abs]
      calc
        |Real.cos (uPlus p + ε * dPlus p) + Real.cos (uMinus p + ε * dMinus p)|
            ≤ |Real.cos (uPlus p + ε * dPlus p)| + |Real.cos (uMinus p + ε * dMinus p)| :=
              abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 := by norm_num
  have hF₅'_meas : ∀ ε : ℝ, AEStronglyMeasurable (F₅' ε) (μs.prod μs) := fun ε ↦
    ((hdPlus_meas.mul (Real.continuous_sin.comp_aestronglyMeasurable
      (huPlus_meas.add (hdPlus_meas.const_mul ε)))).neg).sub
      (hdMinus_meas.mul (Real.continuous_sin.comp_aestronglyMeasurable
        (huMinus_meas.add (hdMinus_meas.const_mul ε))))
  have hF₅''_meas : AEStronglyMeasurable (F₅'' 0) (μs.prod μs) :=
    (((hdPlus_meas.pow 2).mul (Real.continuous_cos.comp_aestronglyMeasurable
      (huPlus_meas.add (hdPlus_meas.const_mul 0)))).neg).sub
      ((hdMinus_meas.pow 2).mul (Real.continuous_cos.comp_aestronglyMeasurable
        (huMinus_meas.add (hdMinus_meas.const_mul 0))))
  have hbound1 :
      Integrable (fun p : ℝ × ℝ ↦ 2 * (|η p.1| + |η p.2| + |ζ p.1| + |ζ p.2|)) (μs.prod μs) :=
    ((((hη_int.abs.comp_fst μs).add (hη_int.abs.comp_snd μs)).add
      (hζ_int.abs.comp_fst μs)).add (hζ_int.abs.comp_snd μs)).const_mul 2
  have hbound2 :
      Integrable (fun p : ℝ × ℝ ↦ 8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2))
        (μs.prod μs) :=
    ((((hη_sq_int.comp_fst μs).add (hη_sq_int.comp_snd μs)).add
      (hζ_sq_int.comp_fst μs)).add (hζ_sq_int.comp_snd μs)).const_mul 8
  have hF₅'_bound : ∀ ε : ℝ, ∀ p : ℝ × ℝ,
      ‖F₅' ε p‖ ≤ 2 * (|η p.1| + |η p.2| + |ζ p.1| + |ζ p.2|) := fun ε p ↦ by
    rw [Real.norm_eq_abs]
    dsimp [F₅']
    have h1 : |dPlus p| ≤ |η p.1| + |η p.2| + |ζ p.1| + |ζ p.2| := by
      dsimp [dPlus]
      have ha := abs_sub (η p.1 + ζ p.1) (η p.2 + ζ p.2)
      have hb := abs_add_le (η p.1) (ζ p.1)
      have hc := abs_add_le (η p.2) (ζ p.2)
      linarith
    have h2 : |dMinus p| ≤ |η p.1| + |η p.2| + |ζ p.1| + |ζ p.2| := by
      dsimp [dMinus]
      have ha := abs_sub (η p.1 - ζ p.1) (η p.2 - ζ p.2)
      have hb := abs_sub (η p.1) (ζ p.1)
      have hc := abs_sub (η p.2) (ζ p.2)
      linarith
    calc
      |-(dPlus p * Real.sin (uPlus p + ε * dPlus p)) -
          dMinus p * Real.sin (uMinus p + ε * dMinus p)|
          ≤ |-(dPlus p * Real.sin (uPlus p + ε * dPlus p))| +
              |dMinus p * Real.sin (uMinus p + ε * dMinus p)| := abs_sub _ _
      _ = |dPlus p| * |Real.sin (uPlus p + ε * dPlus p)| +
            |dMinus p| * |Real.sin (uMinus p + ε * dMinus p)| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ |dPlus p| * 1 + |dMinus p| * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_sin_le_one _
      _ ≤ 2 * (|η p.1| + |η p.2| + |ζ p.1| + |ζ p.2|) := by linarith
  have hF₅''_bound : ∀ ε : ℝ, ∀ p : ℝ × ℝ,
      ‖F₅'' ε p‖ ≤ 8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := fun ε p ↦ by
    rw [Real.norm_eq_abs]
    dsimp [F₅'']
    have h1 : dPlus p ^ 2 ≤ 4 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := by
      dsimp [dPlus]
      nlinarith [sq_nonneg ((η p.1 + ζ p.1) + (η p.2 + ζ p.2)), sq_nonneg (η p.1 - ζ p.1),
        sq_nonneg (η p.2 - ζ p.2)]
    have h2 : dMinus p ^ 2 ≤ 4 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := by
      dsimp [dMinus]
      nlinarith [sq_nonneg ((η p.1 - ζ p.1) + (η p.2 - ζ p.2)), sq_nonneg (η p.1 + ζ p.1),
        sq_nonneg (η p.2 + ζ p.2)]
    calc
      |-(dPlus p ^ 2 * Real.cos (uPlus p + ε * dPlus p)) -
          dMinus p ^ 2 * Real.cos (uMinus p + ε * dMinus p)|
          ≤ |-(dPlus p ^ 2 * Real.cos (uPlus p + ε * dPlus p))| +
              |dMinus p ^ 2 * Real.cos (uMinus p + ε * dMinus p)| := abs_sub _ _
      _ = dPlus p ^ 2 * |Real.cos (uPlus p + ε * dPlus p)| +
            dMinus p ^ 2 * |Real.cos (uMinus p + ε * dMinus p)| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (dPlus p)),
            abs_of_nonneg (sq_nonneg (dMinus p))]
      _ ≤ dPlus p ^ 2 * 1 + dMinus p ^ 2 * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ 8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := by linarith
  have hF₅_diff : ∀ ε : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun t ↦ F₅ t p) (F₅' ε p) ε := fun ε p ↦ by
    have hm1 : HasDerivAt (fun t : ℝ ↦ t * dPlus p) (dPlus p) ε := by
      simpa using (hasDerivAt_id ε).mul_const (dPlus p)
    have hm2 : HasDerivAt (fun t : ℝ ↦ t * dMinus p) (dMinus p) ε := by
      simpa using (hasDerivAt_id ε).mul_const (dMinus p)
    have hd1 := hm1.const_add (uPlus p)
    have hd2 := hm2.const_add (uMinus p)
    convert hd1.cos.add hd2.cos using 1
    dsimp [F₅']
    ring
  have hF₅'_diff : ∀ ε : ℝ, ∀ p : ℝ × ℝ,
      HasDerivAt (fun t ↦ F₅' t p) (F₅'' ε p) ε := fun ε p ↦ by
    have hm1 : HasDerivAt (fun t : ℝ ↦ t * dPlus p) (dPlus p) ε := by
      simpa using (hasDerivAt_id ε).mul_const (dPlus p)
    have hm2 : HasDerivAt (fun t : ℝ ↦ t * dMinus p) (dMinus p) ε := by
      simpa using (hasDerivAt_id ε).mul_const (dMinus p)
    have hd1 := hm1.const_add (uPlus p)
    have hd2 := hm2.const_add (uMinus p)
    have hs1 := (hd1.sin).const_mul (dPlus p)
    have hs2 := (hd2.sin).const_mul (dMinus p)
    convert hs1.neg.sub hs2 using 1
    dsimp [F₅'']
    ring
  have hF₅'_int : ∀ ε : ℝ, Integrable (F₅' ε) (μs.prod μs) := fun ε ↦
    hbound1.mono' (hF₅'_meas ε) (Filter.Eventually.of_forall fun p ↦ hF₅'_bound ε p)
  let dPot : ℝ → ℝ := fun ε ↦
    -E * (∫ α in (0 : ℝ)..(2 * Real.pi), η α) -
      E * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) +
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε * η α) * η α) +
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε * ζ α) * ζ α) -
      (K / (8 * Real.pi)) * ∫ p : ℝ × ℝ, F₅' ε p ∂(μs.prod μs)
  refine ⟨dPot, ?_, ?_⟩
  · intro ε
    have hT1 :
        HasDerivAt (fun t : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedX E α + t * η α))
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) ε := by
      have hlin :
          (fun t : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedX E α + t * η α)) =
            fun t : ℝ ↦ -E * (∫ α in (0 : ℝ)..(2 * Real.pi), asyncFixedX E α) +
              t * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) := by
        funext t
        rw [intervalIntegral.integral_add hax_ii (hη_ii.const_mul t),
          intervalIntegral.integral_const_mul]
        ring
      rw [hlin]
      have hm : HasDerivAt (fun t : ℝ ↦ t * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α))
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) ε := by
        simpa using (hasDerivAt_id ε).mul_const (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α)
      exact hm.const_add (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), asyncFixedX E α)
    have hT2 :
        HasDerivAt
          (fun t : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedTheta E Γ α + t * ζ α))
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) ε := by
      have hlin :
          (fun t : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedTheta E Γ α + t * ζ α)) =
            fun t : ℝ ↦ -E * (∫ α in (0 : ℝ)..(2 * Real.pi), asyncFixedTheta E Γ α) +
              t * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) := by
        funext t
        rw [intervalIntegral.integral_add haθ_ii (hζ_ii.const_mul t),
          intervalIntegral.integral_const_mul]
        ring
      rw [hlin]
      have hm : HasDerivAt (fun t : ℝ ↦ t * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α))
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) ε := by
        simpa using (hasDerivAt_id ε).mul_const (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α)
      exact hm.const_add (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), asyncFixedTheta E Γ α)
    have hT3 :
        HasDerivAt
          (fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (α - (asyncFixedX E α + t * η α)))
          (-∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε * η α) * η α) ε := by
      have hcongr :
          (fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (α - (asyncFixedX E α + t * η α))) =
            fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + t * η α) := by
        funext t
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        simp only [asyncFixedX_apply]
        have harg : α - (α + Real.arcsin E + t * η α) = -(Real.arcsin E + t * η α) := by ring
        rw [harg, Real.cos_neg]
      rw [hcongr]
      exact hasDerivAt_cos_arcsin_shift E hη_ii ε
    have hT4 :
        HasDerivAt
          (fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (Γ α - (asyncFixedTheta E Γ α + t * ζ α)))
          (-∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Real.arcsin E + ε * ζ α) * ζ α) ε := by
      have hcongr :
          (fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (Γ α - (asyncFixedTheta E Γ α + t * ζ α))) =
            fun t : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + t * ζ α) := by
        funext t
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        simp only [asyncFixedTheta_apply]
        have harg : Γ α - (Γ α + Real.arcsin E + t * ζ α) = -(Real.arcsin E + t * ζ α) := by
          ring
        rw [harg, Real.cos_neg]
      rw [hcongr]
      exact hasDerivAt_cos_arcsin_shift E hζ_ii ε
    have hT5_prod := hasDerivAt_prodIntegral_two_pi_of_dominated
      hF₅_meas (hF₅_int ε) (hF₅'_meas ε) hF₅'_bound hbound1 hF₅_diff
    have hT5 :
        HasDerivAt
          (fun t : ℝ ↦ (K / (4 * Real.pi)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((asyncFixedX E β + t * η β) - (asyncFixedX E α + t * η α)) *
                Real.cos ((asyncFixedTheta E Γ β + t * ζ β) -
                  (asyncFixedTheta E Γ α + t * ζ α)))
          ((K / (8 * Real.pi)) * ∫ p : ℝ × ℝ, F₅' ε p ∂(μs.prod μs)) ε := by
      have hcongr :
          (fun t : ℝ ↦ (K / (4 * Real.pi)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
            ∫ α in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((asyncFixedX E β + t * η β) - (asyncFixedX E α + t * η α)) *
                Real.cos ((asyncFixedTheta E Γ β + t * ζ β) -
                  (asyncFixedTheta E Γ α + t * ζ α))) =
            fun t : ℝ ↦ (K / (8 * Real.pi)) * ∫ p : ℝ × ℝ, F₅ t p ∂(μs.prod μs) := by
        funext t
        have hprod_eq :
            (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
              Real.cos ((asyncFixedX E β + t * η β) - (asyncFixedX E α + t * η α)) *
                Real.cos ((asyncFixedTheta E Γ β + t * ζ β) -
                  (asyncFixedTheta E Γ α + t * ζ α))) =
              (1 / 2) * ∫ p : ℝ × ℝ, F₅ t p ∂(μs.prod μs) := by
          rw [← double_intervalIntegral_eq_prod (hF₅_int t), ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun β _ ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun α _ ↦ ?_
          simp only [asyncFixedX_apply, asyncFixedTheta_apply]
          have hmul := Real.two_mul_cos_mul_cos
            ((β + Real.arcsin E + t * η β) - (α + Real.arcsin E + t * η α))
            ((Γ β + Real.arcsin E + t * ζ β) - (Γ α + Real.arcsin E + t * ζ α))
          have hadd :
              ((β + Real.arcsin E + t * η β) - (α + Real.arcsin E + t * η α)) +
                  ((Γ β + Real.arcsin E + t * ζ β) - (Γ α + Real.arcsin E + t * ζ α)) =
                uPlus (β, α) + t * dPlus (β, α) := by
            dsimp [uPlus, dPlus]
            ring
          have hsub :
              ((β + Real.arcsin E + t * η β) - (α + Real.arcsin E + t * η α)) -
                  ((Γ β + Real.arcsin E + t * ζ β) - (Γ α + Real.arcsin E + t * ζ α)) =
                uMinus (β, α) + t * dMinus (β, α) := by
            dsimp [uMinus, dMinus]
            ring
          rw [hadd, hsub] at hmul
          dsimp [F₅]
          linarith
        rw [hprod_eq]
        ring
      rw [hcongr]
      exact hT5_prod.const_mul (K / (8 * Real.pi))
    have hcomb := (((hT1.add hT2).sub hT3).sub hT4).sub hT5
    have hpot_eq :
        perturbedPot2 E K Γ η ζ = fun t : ℝ ↦
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedX E α + t * η α)) +
            (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), (asyncFixedTheta E Γ α + t * ζ α)) -
            (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - (asyncFixedX E α + t * η α))) -
            (∫ α in (0 : ℝ)..(2 * Real.pi),
              Real.cos (Γ α - (asyncFixedTheta E Γ α + t * ζ α))) -
            (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
              ∫ α in (0 : ℝ)..(2 * Real.pi),
                Real.cos ((asyncFixedX E β + t * η β) - (asyncFixedX E α + t * η α)) *
                  Real.cos ((asyncFixedTheta E Γ β + t * ζ β) -
                    (asyncFixedTheta E Γ α + t * ζ α))) := by
      funext t
      rw [perturbedPot2_apply, swarmalatorPotential_apply]
      ring
    rw [hpot_eq]
    convert hcomb using 1
    dsimp [dPot]
    ring
  · have hD3 := hasDerivAt_sin_arcsin_mul_at_zero E hη_meas hη_sq
    have hD4 := hasDerivAt_sin_arcsin_mul_at_zero E hζ_meas hζ_sq
    have hD5_prod := hasDerivAt_prodIntegral_two_pi_of_dominated
      hF₅'_meas (hF₅'_int 0) hF₅''_meas hF₅''_bound hbound2 hF₅'_diff
    have hD5 := hD5_prod.const_mul (K / (8 * Real.pi))
    have hconst :
        HasDerivAt (fun _ : ℝ ↦ -E * (∫ α in (0 : ℝ)..(2 * Real.pi), η α) -
          E * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α)) 0 0 :=
      hasDerivAt_const 0 _
    have hcomb := ((hconst.add hD3).add hD4).sub hD5
    have hInt'' : Integrable (F₅'' 0) (μs.prod μs) :=
      hbound2.mono' hF₅''_meas (Filter.Eventually.of_forall fun p ↦ hF₅''_bound 0 p)
    have hval_eq :
        0 + Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
            Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) -
            (K / (8 * Real.pi)) * ∫ p : ℝ × ℝ, F₅'' 0 p ∂(μs.prod μs) =
          secondVariationFull E K Γ η ζ := by
      have hterm1 :
          Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
              Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) =
            Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + ζ α ^ 2)) := by
        rw [intervalIntegral.integral_add hη_sq hζ_sq]
        ring
      have hterm2 :
          -(∫ p : ℝ × ℝ, F₅'' 0 p ∂(μs.prod μs)) =
            ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
              (((η β + ζ β) - (η α + ζ α)) ^ 2 * Real.cos ((β + Γ β) - (α + Γ α)) +
                ((η β - ζ β) - (η α - ζ α)) ^ 2 * Real.cos ((β - Γ β) - (α - Γ α))) := by
        rw [← MeasureTheory.integral_neg]
        have hneg_int : Integrable (fun p : ℝ × ℝ ↦ -(F₅'' 0 p)) (μs.prod μs) := hInt''.neg
        have heq_fn :
            (fun p : ℝ × ℝ ↦ -(F₅'' 0 p)) = fun p : ℝ × ℝ ↦
              dPlus p ^ 2 * Real.cos (uPlus p) + dMinus p ^ 2 * Real.cos (uMinus p) := by
          funext p
          simp [F₅'']
          ring
        rw [heq_fn] at hneg_int ⊢
        exact (double_intervalIntegral_eq_prod hneg_int).symm
      rw [secondVariationFull_apply, zero_add, hterm1]
      have hmul :
          -(K / (8 * Real.pi) * ∫ p : ℝ × ℝ, F₅'' 0 p ∂(μs.prod μs)) =
            K / (8 * Real.pi) * (-∫ p : ℝ × ℝ, F₅'' 0 p ∂(μs.prod μs)) := by
        ring
      rw [sub_eq_add_neg, hmul, hterm2]
    rwa [hval_eq] at hcomb

/-- Second derivative identity `deriv (deriv (perturbedPot2 E K Γ η ζ)) 0 = secondVariationFull`. -/
theorem perturbedPot2_iteratedDeriv_two_zero (E K : ℝ) {Γ η ζ : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hζ_sq : IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi)) :
    deriv (deriv (perturbedPot2 E K Γ η ζ)) 0 = secondVariationFull E K Γ η ζ := by
  obtain ⟨dPot, hd1, hd2⟩ := perturbedPot2_hasSecondDeriv E K hΓ hη_meas hη_sq hζ_meas hζ_sq
  have hderiv : deriv (perturbedPot2 E K Γ η ζ) = dPot := funext fun ε ↦ (hd1 ε).deriv
  rw [hderiv, hd2.deriv]

/-- Single-component second variation theorem (Eq. `(18)`, `revision-clean.tex:249-250`):
there exists a global first derivative `dPot` of `perturbedPot E K Γ η` whose derivative at
$\epsilon = 0$ equals `secondVariation E K Γ η`. -/
theorem perturbedPot_hasSecondDeriv (E K : ℝ) {Γ η : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    ∃ dPot : ℝ → ℝ,
      (∀ ε, HasDerivAt (perturbedPot E K Γ η) (dPot ε) ε) ∧
        HasDerivAt dPot (secondVariation E K Γ η) 0 := by
  simpa only [perturbedPot_eq_perturbedPot2, secondVariationFull_diag] using
    perturbedPot2_hasSecondDeriv E K hΓ hη_meas hη_sq hη_meas hη_sq

/-- Second derivative identity `deriv (deriv (perturbedPot E K Γ η)) 0 = secondVariation`. -/
theorem perturbedPot_iteratedDeriv_two_zero (E K : ℝ) {Γ η : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    deriv (deriv (perturbedPot E K Γ η)) 0 = secondVariation E K Γ η := by
  obtain ⟨dPot, hd1, hd2⟩ := perturbedPot_hasSecondDeriv E K hΓ hη_meas hη_sq
  have hderiv : deriv (perturbedPot E K Γ η) = dPot := funext fun ε ↦ (hd1 ε).deriv
  rw [hderiv, hd2.deriv]

/-- Second variation theorem for the literal Eq. `(13)` potential `perturbedPotLiteral`. -/
theorem perturbedPotLiteral_hasSecondDeriv (E K : ℝ) {Γ η : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    ∃ dPot : ℝ → ℝ,
      (∀ ε, HasDerivAt (perturbedPotLiteral E K Γ η) (dPot ε) ε) ∧
        HasDerivAt dPot (secondVariationLiteral E K Γ η) 0 := by
  simpa only [perturbedPotLiteral_eq_perturbedPot, secondVariationLiteral_eq_secondVariation] using
    perturbedPot_hasSecondDeriv E (2 * K) hΓ hη_meas hη_sq

/-- Second derivative identity
`deriv (deriv (perturbedPotLiteral E K Γ η)) 0 = secondVariationLiteral`. -/
theorem perturbedPotLiteral_iteratedDeriv_two_zero (E K : ℝ) {Γ η : ℝ → ℝ}
    (hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi))
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    deriv (deriv (perturbedPotLiteral E K Γ η)) 0 = secondVariationLiteral E K Γ η := by
  obtain ⟨dPot, hd1, hd2⟩ := perturbedPotLiteral_hasSecondDeriv E K hΓ hη_meas hη_sq
  have hderiv : deriv (perturbedPotLiteral E K Γ η) = dPot := funext fun ε ↦ (hd1 ε).deriv
  rw [hderiv, hd2.deriv]

/-! ### 3. Two-Component Mode Decoupling under Linear Pinning -/

/-- Exact decoupling of the two-component second variation under linear pinning
$\Gamma(\alpha) = (r - 1)\alpha$ into sum and difference single-component modes:
$$\Omega_{\mathrm{full}}(\eta, \zeta)
  = \frac{1}{4}\Omega_{(r-1)}(\eta + \zeta) + \frac{1}{4}\Omega_{(1-r)}(\eta - \zeta).$$ -/
theorem secondVariationFull_linearPin (E K r : ℝ) {η ζ : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hζ_sq : IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi)) :
    secondVariationFull E K (fun α ↦ (r - 1) * α) η ζ =
      (1 / 4) * secondVariation E K (fun α ↦ (r - 1) * α) (fun α ↦ η α + ζ α) +
        (1 / 4) * secondVariation E K (fun α ↦ (1 - r) * α) (fun α ↦ η α - ζ α) := by
  let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hfin : IsFiniteMeasure μs := isFiniteMeasure_Ioc_two_pi
  have hη_sq_int : Integrable (fun α ↦ η α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hη_sq
  have hζ_sq_int : Integrable (fun α ↦ ζ α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hζ_sq
  have h_sum_sq : IntervalIntegrable (fun α ↦ (η α + ζ α) ^ 2) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hη_sq_int.add hζ_sq_int).const_mul 2).mono' ((hη_meas.add hζ_meas).pow 2)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (η α - ζ α)]
  have h_diff_sq : IntervalIntegrable (fun α ↦ (η α - ζ α) ^ 2) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hη_sq_int.add hζ_sq_int).const_mul 2).mono' ((hη_meas.sub hζ_meas).pow 2)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (η α + ζ α)]
  let A : ℝ × ℝ → ℝ := fun p ↦
    ((η p.1 + ζ p.1) - (η p.2 + ζ p.2)) ^ 2 *
      Real.cos ((p.1 + (r - 1) * p.1) - (p.2 + (r - 1) * p.2))
  let B : ℝ × ℝ → ℝ := fun p ↦
    ((η p.1 - ζ p.1) - (η p.2 - ζ p.2)) ^ 2 *
      Real.cos ((p.1 - (r - 1) * p.1) - (p.2 - (r - 1) * p.2))
  have hdom_prod :
      Integrable (fun p : ℝ × ℝ ↦ 8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2))
        (μs.prod μs) :=
    ((((hη_sq_int.comp_fst μs).add (hη_sq_int.comp_snd μs)).add
      (hζ_sq_int.comp_fst μs)).add (hζ_sq_int.comp_snd μs)).const_mul 8
  have hA_int : Integrable A (μs.prod μs) := by
    have hmeas : AEStronglyMeasurable A (μs.prod μs) :=
      (((hη_meas.add hζ_meas).comp_fst.sub (hη_meas.add hζ_meas).comp_snd).pow 2).mul
        (Real.continuous_cos.comp_aestronglyMeasurable
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            (p.1 + (r - 1) * p.1) - (p.2 + (r - 1) * p.2)).aestronglyMeasurable)
    refine hdom_prod.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hle1 : ((η p.1 + ζ p.1) - (η p.2 + ζ p.2)) ^ 2 *
        |Real.cos ((p.1 + (r - 1) * p.1) - (p.2 + (r - 1) * p.2))| ≤
        ((η p.1 + ζ p.1) - (η p.2 + ζ p.2)) ^ 2 * 1 := by
      gcongr
      exact Real.abs_cos_le_one _
    have hle2 : ((η p.1 + ζ p.1) - (η p.2 + ζ p.2)) ^ 2 ≤
        8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := by
      nlinarith [sq_nonneg ((η p.1 + ζ p.1) + (η p.2 + ζ p.2)), sq_nonneg (η p.1 - ζ p.1),
        sq_nonneg (η p.2 - ζ p.2)]
    linarith
  have hB_int : Integrable B (μs.prod μs) := by
    have hmeas : AEStronglyMeasurable B (μs.prod μs) :=
      (((hη_meas.sub hζ_meas).comp_fst.sub (hη_meas.sub hζ_meas).comp_snd).pow 2).mul
        (Real.continuous_cos.comp_aestronglyMeasurable
          (by fun_prop : Continuous fun p : ℝ × ℝ ↦
            (p.1 - (r - 1) * p.1) - (p.2 - (r - 1) * p.2)).aestronglyMeasurable)
    refine hdom_prod.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hle1 : ((η p.1 - ζ p.1) - (η p.2 - ζ p.2)) ^ 2 *
        |Real.cos ((p.1 - (r - 1) * p.1) - (p.2 - (r - 1) * p.2))| ≤
        ((η p.1 - ζ p.1) - (η p.2 - ζ p.2)) ^ 2 * 1 := by
      gcongr
      exact Real.abs_cos_le_one _
    have hle2 : ((η p.1 - ζ p.1) - (η p.2 - ζ p.2)) ^ 2 ≤
        8 * (η p.1 ^ 2 + η p.2 ^ 2 + ζ p.1 ^ 2 + ζ p.2 ^ 2) := by
      nlinarith [sq_nonneg ((η p.1 - ζ p.1) + (η p.2 - ζ p.2)), sq_nonneg (η p.1 + ζ p.1),
        sq_nonneg (η p.2 + ζ p.2)]
    linarith
  have h1 :
      (∫ α in (0 : ℝ)..(2 * Real.pi), (η α + ζ α) ^ 2) +
          (∫ α in (0 : ℝ)..(2 * Real.pi), (η α - ζ α) ^ 2) =
        2 * ∫ α in (0 : ℝ)..(2 * Real.pi), (η α ^ 2 + ζ α ^ 2) := by
    rw [← intervalIntegral.integral_add h_sum_sq h_diff_sq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    ring
  have h2 :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((η β + ζ β) - (η α + ζ α)) ^ 2 *
            Real.cos ((β + (r - 1) * β) - (α + (r - 1) * α))) +
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((η β - ζ β) - (η α - ζ α)) ^ 2 *
            Real.cos ((β + (1 - r) * β) - (α + (1 - r) * α))) =
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          (((η β + ζ β) - (η α + ζ α)) ^ 2 *
              Real.cos ((β + (r - 1) * β) - (α + (r - 1) * α)) +
            ((η β - ζ β) - (η α - ζ α)) ^ 2 *
              Real.cos ((β - (r - 1) * β) - (α - (r - 1) * α))) := by
    have hB_congr :
        (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          ((η β - ζ β) - (η α - ζ α)) ^ 2 *
            Real.cos ((β + (1 - r) * β) - (α + (1 - r) * α))) =
          ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), B (β, α) := by
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      have harg : (β + (1 - r) * β) - (α + (1 - r) * α) =
          (β - (r - 1) * β) - (α - (r - 1) * α) := by ring
      rw [harg]
    rw [hB_congr, double_intervalIntegral_eq_prod hA_int, double_intervalIntegral_eq_prod hB_int,
      ← MeasureTheory.integral_add hA_int hB_int]
    exact (double_intervalIntegral_eq_prod (hA_int.add hB_int)).symm
  rw [secondVariationFull_apply, secondVariation_apply, secondVariation_apply]
  linear_combination (Real.sqrt (1 - E ^ 2) / 2) * h1.symm + (K / (8 * Real.pi)) * h2.symm

/-- Integer-parameter form of `secondVariationFull_linearPin`, writing $(1 - r)\alpha$ as
$((2 - r) - 1)\alpha$ with $(2 - r) \in \mathbb{Z}$. -/
theorem secondVariationFull_linearPin_int (E K : ℝ) (r : ℤ) {η ζ : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi))
    (hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hζ_sq : IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi)) :
    secondVariationFull E K (fun α ↦ ((r : ℝ) - 1) * α) η ζ =
      (1 / 4) * secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) (fun α ↦ η α + ζ α) +
        (1 / 4) *
          secondVariation E K (fun α ↦ (((2 - r : ℤ) : ℝ) - 1) * α) (fun α ↦ η α - ζ α) := by
  have h := secondVariationFull_linearPin E K (r : ℝ) hη_meas hη_sq hζ_meas hζ_sq
  have hpin : (fun α : ℝ ↦ (1 - (r : ℝ)) * α) = fun α : ℝ ↦ (((2 - r : ℤ) : ℝ) - 1) * α := by
    funext α
    push_cast
    ring
  rwa [hpin] at h

end Papers.arxiv_2312_07014
