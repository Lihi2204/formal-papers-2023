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

public import Papers.arxiv_2312_07014.AsyncFixed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuum Potential Functional, First Variation, and Eq. (13) Repair

Formalization under standard Lean axioms of the continuum swarmalator potential functional
`swarmalatorPotential` (with the repaired coupling coefficient $-K/(4\pi)$ consistent with the
gradient-flow equations `(8)`--`(9)` and Eq. `(16)`), comparison with the literal Eq. `(13)`
expression `swarmalatorPotentialLiteral` ($-K/(2\pi)$), the gradient-flow first variation
theorem, a concrete refutation showing Eq. `(13)` differs from the Eqs. `(8)`--`(9)` gradient
flow whenever $K \neq 0$, Eq. `(16)` perturbation substitution, and stationarity at the pinned
async fixed point.

## Main declarations

- **Potentials and perturbations**: `swarmalatorPotential`, `swarmalatorPotentialLiteral`,
  `perturbedPot`, `perturbedPot2`, `perturbedPotLiteral`, with `_def` / `_apply` lemmas,
  `swarmalatorPotentialLiteral_eq_swarmalatorPotential`, `perturbedPot_eq_perturbedPot2`, and
  `perturbedPotLiteral_eq_perturbedPot`.
- **First variation and Eq. `(13)` refutation**: `swarmalatorPotential_hasDerivAt`,
  `swarmalatorPotentialLiteral_hasDerivAt`, and `swarmalatorPotentialLiteral_not_gradient_flow`.
- **Eq. `(16)` substitution and fixed-point stationarity**: `perturbedPot_eq_pot2` and
  `perturbedPot_hasDerivAt_zero_of_linearPin`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`),
Section 3.1, lines 227--242:
- Eq. `(13)` (`\eqref{pot}`, lines 229--230): `swarmalatorPotential` (repaired $-K/(4\pi)$) and
  `swarmalatorPotentialLiteral` (literal $-K/(2\pi)$).
- Eqs. `(14)`--`(16)` (`\eqref{perturb1}`--`\eqref{pot2}`, lines 234--242): `perturbedPot`,
  `perturbedPot2`, and `perturbedPot_eq_pot2`.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory

/-! ### 1. Continuum Potentials and Perturbed Profiles -/

/-- Repaired continuum potential functional matching the gradient-flow equations `(8)`--`(9)` and
Eq. `(16)` (`revision-clean.tex:240`), with coupling coefficient $-K/(4\pi)$. -/
noncomputable def swarmalatorPotential (E K : ℝ) (Γ x θ : ℝ → ℝ) : ℝ :=
  -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
    E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
    (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
    (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
    (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α))

/-- Literal Eq. `(13)` continuum potential (`revision-clean.tex:229`) with coupling coefficient
$-K/(2\pi)$ (twice the gradient-flow coupling coefficient). -/
noncomputable def swarmalatorPotentialLiteral (E K : ℝ) (Γ x θ : ℝ → ℝ) : ℝ :=
  -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
    E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
    (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
    (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
    (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
      ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α))

/-- Repaired potential evaluated along equal single-component perturbations
$(x^*(\epsilon), \theta^*(\epsilon))$ (Eqs. `(14)`--`(15)`). -/
noncomputable def perturbedPot (E K : ℝ) (Γ η : ℝ → ℝ) (ε : ℝ) : ℝ :=
  swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
    (fun α ↦ asyncFixedTheta E Γ α + ε * η α)

/-- Repaired potential evaluated along independent two-component perturbations
$(x^*_\alpha + \epsilon \eta_\alpha, \theta^*_\alpha + \epsilon \zeta_\alpha)$. -/
noncomputable def perturbedPot2 (E K : ℝ) (Γ η ζ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
    (fun α ↦ asyncFixedTheta E Γ α + ε * ζ α)

/-- Literal Eq. `(13)` potential evaluated along equal single-component perturbations. -/
noncomputable def perturbedPotLiteral (E K : ℝ) (Γ η : ℝ → ℝ) (ε : ℝ) : ℝ :=
  swarmalatorPotentialLiteral E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
    (fun α ↦ asyncFixedTheta E Γ α + ε * η α)

/-- Unfolding identity for `swarmalatorPotential`. -/
theorem swarmalatorPotential_def :
    swarmalatorPotential = fun E K Γ x θ ↦
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
        E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
        (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Application identity for `swarmalatorPotential`. -/
theorem swarmalatorPotential_apply (E K : ℝ) (Γ x θ : ℝ → ℝ) :
    swarmalatorPotential E K Γ x θ =
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
        E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
        (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Unfolding identity for `swarmalatorPotentialLiteral`. -/
theorem swarmalatorPotentialLiteral_def :
    swarmalatorPotentialLiteral = fun E K Γ x θ ↦
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
        E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
        (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Application identity for `swarmalatorPotentialLiteral`. -/
theorem swarmalatorPotentialLiteral_apply (E K : ℝ) (Γ x θ : ℝ → ℝ) :
    swarmalatorPotentialLiteral E K Γ x θ =
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) -
        E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - x α)) -
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - θ α)) -
        (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (x β - x α) * Real.cos (θ β - θ α)) :=
  (rfl)

/-- Exact relation between the literal Eq. `(13)` potential and the repaired potential at $2K$. -/
theorem swarmalatorPotentialLiteral_eq_swarmalatorPotential (E K : ℝ) (Γ x θ : ℝ → ℝ) :
    swarmalatorPotentialLiteral E K Γ x θ = swarmalatorPotential E (2 * K) Γ x θ := by
  rw [swarmalatorPotentialLiteral_apply, swarmalatorPotential_apply]
  have hcoeff : (2 * K) / (4 * Real.pi) = K / (2 * Real.pi) := by ring
  rw [hcoeff]

/-- Unfolding identity for `perturbedPot`. -/
theorem perturbedPot_def (E K : ℝ) (Γ η : ℝ → ℝ) :
    perturbedPot E K Γ η = fun ε ↦
      swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * η α) :=
  (rfl)

/-- Application identity for `perturbedPot`. -/
theorem perturbedPot_apply (E K : ℝ) (Γ η : ℝ → ℝ) (ε : ℝ) :
    perturbedPot E K Γ η ε =
      swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * η α) :=
  (rfl)

/-- Unfolding identity for `perturbedPot2`. -/
theorem perturbedPot2_def (E K : ℝ) (Γ η ζ : ℝ → ℝ) :
    perturbedPot2 E K Γ η ζ = fun ε ↦
      swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * ζ α) :=
  (rfl)

/-- Application identity for `perturbedPot2`. -/
theorem perturbedPot2_apply (E K : ℝ) (Γ η ζ : ℝ → ℝ) (ε : ℝ) :
    perturbedPot2 E K Γ η ζ ε =
      swarmalatorPotential E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * ζ α) :=
  (rfl)

/-- Unfolding identity for `perturbedPotLiteral`. -/
theorem perturbedPotLiteral_def (E K : ℝ) (Γ η : ℝ → ℝ) :
    perturbedPotLiteral E K Γ η = fun ε ↦
      swarmalatorPotentialLiteral E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * η α) :=
  (rfl)

/-- Application identity for `perturbedPotLiteral`. -/
theorem perturbedPotLiteral_apply (E K : ℝ) (Γ η : ℝ → ℝ) (ε : ℝ) :
    perturbedPotLiteral E K Γ η ε =
      swarmalatorPotentialLiteral E K Γ (fun α ↦ asyncFixedX E α + ε * η α)
        (fun α ↦ asyncFixedTheta E Γ α + ε * η α) :=
  (rfl)

/-- Diagonal specialization `perturbedPot E K Γ η = perturbedPot2 E K Γ η η`. -/
theorem perturbedPot_eq_perturbedPot2 (E K : ℝ) (Γ η : ℝ → ℝ) :
    perturbedPot E K Γ η = perturbedPot2 E K Γ η η :=
  (rfl)

/-- Exact relation `perturbedPotLiteral E K Γ η = perturbedPot E (2 * K) Γ η`. -/
theorem perturbedPotLiteral_eq_perturbedPot (E K : ℝ) (Γ η : ℝ → ℝ) :
    perturbedPotLiteral E K Γ η = perturbedPot E (2 * K) Γ η := by
  funext ε
  exact swarmalatorPotentialLiteral_eq_swarmalatorPotential E K Γ _ _

/-! ### 2. Gradient-Flow First Variation and Eq. (13) Discrepancy -/

private lemma hasDerivAt_cos_shift (a b : ℝ → ℝ)
    (ha : AEStronglyMeasurable a (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hb : IntervalIntegrable b volume 0 (2 * Real.pi)) :
    HasDerivAt
      (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (a α - ε * b α))
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (a α) * b α) 0 := by
  have hb_meas : AEStronglyMeasurable b (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    aestronglyMeasurable_of_intervalIntegrable hb
  let F : ℝ → ℝ → ℝ := fun ε α ↦ Real.cos (a α - ε * b α)
  let F' : ℝ → ℝ → ℝ := fun ε α ↦ Real.sin (a α - ε * b α) * b α
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (F ε)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun ε ↦
    Real.continuous_cos.comp_aestronglyMeasurable (ha.sub (hb_meas.const_mul ε))
  have hF_int : IntervalIntegrable (F 0) volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_norm_le 1 (hF_meas 0) fun _ ↦
      Real.abs_cos_le_one _
  have hF'_meas : AEStronglyMeasurable (F' 0)
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Real.continuous_sin.comp_aestronglyMeasurable (ha.sub (hb_meas.const_mul 0))).mul hb_meas
  have h_bound : ∀ ε α : ℝ, ‖F' ε α‖ ≤ |b α| := fun ε α ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h_diff : ∀ ε α : ℝ, HasDerivAt (fun t ↦ F t α) (F' ε α) ε := fun ε α ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ t * b α) (b α) ε := by
      simpa using (hasDerivAt_id ε).mul_const (b α)
    have hlin : HasDerivAt (fun t : ℝ ↦ a α - t * b α) (-b α) ε := hm.const_sub (a α)
    convert hlin.cos using 1
    dsimp [F']
    ring
  simpa [F, F'] using hasDerivAt_intervalIntegral_two_pi_of_dominated
    hF_meas hF_int hF'_meas h_bound hb.abs h_diff

private lemma integral_skew_diff_eq {S : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hS_meas : AEStronglyMeasurable S
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
        (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hS_bound : ∀ p, |S p| ≤ 1)
    (hS_skew : ∀ p, S p.swap = -S p)
    (hh : Integrable h (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    ∫ p : ℝ × ℝ, S p * (h p.2 - h p.1) ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod
      (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) =
      2 * ∫ α in (0 : ℝ)..(2 * Real.pi),
        (∫ β in (0 : ℝ)..(2 * Real.pi), S (β, α)) * h α := by
  let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hfin : IsFiniteMeasure μs := isFiniteMeasure_Ioc_two_pi
  have hh_snd : Integrable (fun p : ℝ × ℝ ↦ h p.2) (μs.prod μs) := hh.comp_snd μs
  have hh_fst : Integrable (fun p : ℝ × ℝ ↦ h p.1) (μs.prod μs) := hh.comp_fst μs
  have hInt2 : Integrable (fun p : ℝ × ℝ ↦ S p * h p.2) (μs.prod μs) := by
    refine (hh_snd.norm).mono' (hS_meas.mul hh_snd.1) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hS_bound p)
  have hInt1 : Integrable (fun p : ℝ × ℝ ↦ S p * h p.1) (μs.prod μs) := by
    refine (hh_fst.norm).mono' (hS_meas.mul hh_fst.1) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hS_bound p)
  have hcongr :
      (∫ p : ℝ × ℝ, S p * (h p.2 - h p.1) ∂(μs.prod μs)) =
        (∫ p : ℝ × ℝ, S p * h p.2 ∂(μs.prod μs)) -
          ∫ p : ℝ × ℝ, S p * h p.1 ∂(μs.prod μs) := by
    simp_rw [mul_sub]
    exact MeasureTheory.integral_sub hInt2 hInt1
  have hswap :
      (∫ p : ℝ × ℝ, S p * h p.1 ∂(μs.prod μs)) =
        -∫ p : ℝ × ℝ, S p * h p.2 ∂(μs.prod μs) := by
    rw [← MeasureTheory.integral_prod_swap (μ := μs) (ν := μs)
      (fun p : ℝ × ℝ ↦ S p * h p.1)]
    have hfn :
        (fun p : ℝ × ℝ ↦ S p.swap * h p.swap.1) = fun p : ℝ × ℝ ↦ -(S p * h p.2) := by
      funext p
      rw [hS_skew p]
      simp [Prod.swap]
    rw [hfn, MeasureTheory.integral_neg]
  have hfub :
      (∫ p : ℝ × ℝ, S p * h p.2 ∂(μs.prod μs)) =
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          (∫ β in (0 : ℝ)..(2 * Real.pi), S (β, α)) * h α := by
    rw [MeasureTheory.integral_prod_symm _ hInt2]
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const]
  rw [hcongr, hswap, sub_neg_eq_add, ← two_mul, hfub]

/-- Gradient-flow first variation theorem: differentiating `swarmalatorPotential` along any
integrable variation $(\eta, \zeta)$ at $\epsilon = 0$ yields
$-\int_0^{2\pi} (\dot{x}_\alpha \eta_\alpha + \dot{\theta}_\alpha \zeta_\alpha)\,d\alpha$. -/
theorem swarmalatorPotential_hasDerivAt (E K : ℝ) {Γ x θ η ζ : ℝ → ℝ}
    (hΓ : AEStronglyMeasurable Γ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hx : IntervalIntegrable x volume 0 (2 * Real.pi))
    (hθ : IntervalIntegrable θ volume 0 (2 * Real.pi))
    (hη : IntervalIntegrable η volume 0 (2 * Real.pi))
    (hζ : IntervalIntegrable ζ volume 0 (2 * Real.pi)) :
    HasDerivAt
      (fun ε ↦ swarmalatorPotential E K Γ (fun α ↦ x α + ε * η α) (fun α ↦ θ α + ε * ζ α))
      (-∫ α in (0 : ℝ)..(2 * Real.pi),
        (contXVel E K x θ α * η α + contThetaVel E K Γ x θ α * ζ α))
      0 := by
  let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hfin : IsFiniteMeasure μs := isFiniteMeasure_Ioc_two_pi
  have hx_meas : AEStronglyMeasurable x μs := aestronglyMeasurable_of_intervalIntegrable hx
  have hθ_meas : AEStronglyMeasurable θ μs := aestronglyMeasurable_of_intervalIntegrable hθ
  have hη_meas : AEStronglyMeasurable η μs := aestronglyMeasurable_of_intervalIntegrable hη
  have hζ_meas : AEStronglyMeasurable ζ μs := aestronglyMeasurable_of_intervalIntegrable hζ
  have hη_int : Integrable η μs := integrable_Ioc_of_intervalIntegrable hη
  have hζ_int : Integrable ζ μs := integrable_Ioc_of_intervalIntegrable hζ
  have hT1 :
      HasDerivAt (fun ε : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (x α + ε * η α))
        (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) 0 := by
    have hlin : (fun ε : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (x α + ε * η α)) =
        fun ε : ℝ ↦ -E * (∫ α in (0 : ℝ)..(2 * Real.pi), x α) +
          ε * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) := by
      funext ε
      rw [intervalIntegral.integral_add hx (hη.const_mul ε), intervalIntegral.integral_const_mul]
      ring
    rw [hlin]
    have hmul : HasDerivAt (fun ε : ℝ ↦ ε * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α))
        (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), η α)
    exact hmul.const_add (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), x α)
  have hT2 :
      HasDerivAt (fun ε : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (θ α + ε * ζ α))
        (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) 0 := by
    have hlin : (fun ε : ℝ ↦ -E * ∫ α in (0 : ℝ)..(2 * Real.pi), (θ α + ε * ζ α)) =
        fun ε : ℝ ↦ -E * (∫ α in (0 : ℝ)..(2 * Real.pi), θ α) +
          ε * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) := by
      funext ε
      rw [intervalIntegral.integral_add hθ (hζ.const_mul ε), intervalIntegral.integral_const_mul]
      ring
    rw [hlin]
    have hmul : HasDerivAt (fun ε : ℝ ↦ ε * (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α))
        (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α)
    exact hmul.const_add (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), θ α)
  have ha1 : AEStronglyMeasurable (fun α : ℝ ↦ α - x α) μs :=
    continuous_id.aestronglyMeasurable.sub hx_meas
  have hT3 :
      HasDerivAt
        (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - (x α + ε * η α)))
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (α - x α) * η α) 0 := by
    have hfun : (fun ε : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - (x α + ε * η α))) =
        fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((α - x α) - ε * η α) := by
      funext ε
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      ring_nf
    rw [hfun]
    exact hasDerivAt_cos_shift (fun α ↦ α - x α) η ha1 hη
  have ha2 : AEStronglyMeasurable (fun α : ℝ ↦ Γ α - θ α) μs := hΓ.sub hθ_meas
  have hT4 :
      HasDerivAt
        (fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - (θ α + ε * ζ α)))
        (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Γ α - θ α) * ζ α) 0 := by
    have hfun : (fun ε : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - (θ α + ε * ζ α))) =
        fun ε ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((Γ α - θ α) - ε * ζ α) := by
      funext ε
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      ring_nf
    rw [hfun]
    exact hasDerivAt_cos_shift (fun α ↦ Γ α - θ α) ζ ha2 hζ
  let F₅ : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    Real.cos ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2)) *
      Real.cos ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2))
  let F₅' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    -(Real.sin ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2)) * (η p.1 - η p.2)) *
        Real.cos ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2)) +
      Real.cos ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2)) *
        -(Real.sin ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2)) * (ζ p.1 - ζ p.2))
  have hF₅_meas : ∀ ε : ℝ, AEStronglyMeasurable (F₅ ε) (μs.prod μs) := fun ε ↦ by
    have hxε : AEStronglyMeasurable (fun t ↦ x t + ε * η t) μs :=
      hx_meas.add (hη_meas.const_mul ε)
    have hθε : AEStronglyMeasurable (fun t ↦ θ t + ε * ζ t) μs :=
      hθ_meas.add (hζ_meas.const_mul ε)
    exact (Real.continuous_cos.comp_aestronglyMeasurable (hxε.comp_fst.sub hxε.comp_snd)).mul
      (Real.continuous_cos.comp_aestronglyMeasurable (hθε.comp_fst.sub hθε.comp_snd))
  have hF₅_int : ∀ ε : ℝ, Integrable (F₅ ε) (μs.prod μs) := fun ε ↦
    integrable_prod_Ioc_of_bound 1 (hF₅_meas ε) fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Real.abs_cos_le_one _)
  have hF₅'_meas : AEStronglyMeasurable (F₅' 0) (μs.prod μs) := by
    have hs1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.sin ((x p.1 + 0 * η p.1) - (x p.2 + 0 * η p.2))) (μs.prod μs) :=
      Real.continuous_sin.comp_aestronglyMeasurable
        ((hx_meas.add (hη_meas.const_mul 0)).comp_fst.sub
          (hx_meas.add (hη_meas.const_mul 0)).comp_snd)
    have hc1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.cos ((x p.1 + 0 * η p.1) - (x p.2 + 0 * η p.2))) (μs.prod μs) :=
      Real.continuous_cos.comp_aestronglyMeasurable
        ((hx_meas.add (hη_meas.const_mul 0)).comp_fst.sub
          (hx_meas.add (hη_meas.const_mul 0)).comp_snd)
    have hs2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.sin ((θ p.1 + 0 * ζ p.1) - (θ p.2 + 0 * ζ p.2))) (μs.prod μs) :=
      Real.continuous_sin.comp_aestronglyMeasurable
        ((hθ_meas.add (hζ_meas.const_mul 0)).comp_fst.sub
          (hθ_meas.add (hζ_meas.const_mul 0)).comp_snd)
    have hc2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Real.cos ((θ p.1 + 0 * ζ p.1) - (θ p.2 + 0 * ζ p.2))) (μs.prod μs) :=
      Real.continuous_cos.comp_aestronglyMeasurable
        ((hθ_meas.add (hζ_meas.const_mul 0)).comp_fst.sub
          (hθ_meas.add (hζ_meas.const_mul 0)).comp_snd)
    exact ((hs1.mul (hη_meas.comp_fst.sub hη_meas.comp_snd)).neg.mul hc2).add
      (hc1.mul (hs2.mul (hζ_meas.comp_fst.sub hζ_meas.comp_snd)).neg)
  have hbound_int :
      Integrable (fun p : ℝ × ℝ ↦ |η p.1| + |η p.2| + |ζ p.1| + |ζ p.2|) (μs.prod μs) :=
    (((hη_int.abs.comp_fst μs).add (hη_int.abs.comp_snd μs)).add
      (hζ_int.abs.comp_fst μs)).add (hζ_int.abs.comp_snd μs)
  have hF₅_bound : ∀ ε : ℝ, ∀ p : ℝ × ℝ, ‖F₅' ε p‖ ≤ |η p.1| + |η p.2| + |ζ p.1| + |ζ p.2| :=
    fun ε p ↦ by
      rw [Real.norm_eq_abs]
      dsimp [F₅']
      have h1 :
          |-(Real.sin ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2)) * (η p.1 - η p.2)) *
              Real.cos ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2))| ≤
            |η p.1 - η p.2| := by
        rw [abs_mul, abs_neg, abs_mul]
        calc
          |Real.sin ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2))| * |η p.1 - η p.2| *
              |Real.cos ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2))|
              ≤ 1 * |η p.1 - η p.2| * 1 := by
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
          _ = |η p.1 - η p.2| := by ring
      have h2 :
          |Real.cos ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2)) *
              -(Real.sin ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2)) * (ζ p.1 - ζ p.2))| ≤
            |ζ p.1 - ζ p.2| := by
        rw [abs_mul, abs_neg, abs_mul]
        calc
          |Real.cos ((x p.1 + ε * η p.1) - (x p.2 + ε * η p.2))| *
              (|Real.sin ((θ p.1 + ε * ζ p.1) - (θ p.2 + ε * ζ p.2))| * |ζ p.1 - ζ p.2|)
              ≤ 1 * (1 * |ζ p.1 - ζ p.2|) := by
                gcongr
                · exact Real.abs_cos_le_one _
                · exact Real.abs_sin_le_one _
          _ = |ζ p.1 - ζ p.2| := by ring
      have h3 : |η p.1 - η p.2| ≤ |η p.1| + |η p.2| := abs_sub _ _
      have h4 : |ζ p.1 - ζ p.2| ≤ |ζ p.1| + |ζ p.2| := abs_sub _ _
      exact (abs_add_le _ _).trans (by linarith)
  have hF₅_diff : ∀ ε : ℝ, ∀ p : ℝ × ℝ, HasDerivAt (fun t ↦ F₅ t p) (F₅' ε p) ε := fun ε p ↦ by
    have hdx : HasDerivAt (fun t : ℝ ↦ (x p.1 + t * η p.1) - (x p.2 + t * η p.2))
        (η p.1 - η p.2) ε := by
      have hfn : (fun t : ℝ ↦ (x p.1 + t * η p.1) - (x p.2 + t * η p.2)) =
          fun t : ℝ ↦ (x p.1 - x p.2) + t * (η p.1 - η p.2) := by
        funext t
        ring
      have hm : HasDerivAt (fun t : ℝ ↦ t * (η p.1 - η p.2)) (η p.1 - η p.2) ε := by
        simpa using (hasDerivAt_id ε).mul_const (η p.1 - η p.2)
      rw [hfn]
      exact hm.const_add (x p.1 - x p.2)
    have hdθ : HasDerivAt (fun t : ℝ ↦ (θ p.1 + t * ζ p.1) - (θ p.2 + t * ζ p.2))
        (ζ p.1 - ζ p.2) ε := by
      have hfn : (fun t : ℝ ↦ (θ p.1 + t * ζ p.1) - (θ p.2 + t * ζ p.2)) =
          fun t : ℝ ↦ (θ p.1 - θ p.2) + t * (ζ p.1 - ζ p.2) := by
        funext t
        ring
      have hm : HasDerivAt (fun t : ℝ ↦ t * (ζ p.1 - ζ p.2)) (ζ p.1 - ζ p.2) ε := by
        simpa using (hasDerivAt_id ε).mul_const (ζ p.1 - ζ p.2)
      rw [hfn]
      exact hm.const_add (θ p.1 - θ p.2)
    convert hdx.cos.mul hdθ.cos using 1
    dsimp [F₅']
    ring
  have hT5_prod := hasDerivAt_prodIntegral_two_pi_of_dominated
    hF₅_meas (hF₅_int 0) hF₅'_meas hF₅_bound hbound_int hF₅_diff
  have hT5 :
      HasDerivAt
        (fun ε : ℝ ↦ (K / (4 * Real.pi)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((x β + ε * η β) - (x α + ε * η α)) *
              Real.cos ((θ β + ε * ζ β) - (θ α + ε * ζ α)))
        ((K / (4 * Real.pi)) * ∫ p : ℝ × ℝ, F₅' 0 p ∂(μs.prod μs)) 0 := by
    have hcongr :
        (fun ε : ℝ ↦ (K / (4 * Real.pi)) * ∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos ((x β + ε * η β) - (x α + ε * η α)) *
              Real.cos ((θ β + ε * ζ β) - (θ α + ε * ζ α))) =
          fun ε : ℝ ↦ (K / (4 * Real.pi)) * ∫ p : ℝ × ℝ, F₅ ε p ∂(μs.prod μs) :=
      funext fun ε ↦ by rw [double_intervalIntegral_eq_prod (hF₅_int ε)]
    rw [hcongr]
    exact hT5_prod.const_mul (K / (4 * Real.pi))
  have hPot_deriv := (((hT1.add hT2).sub hT3).sub hT4).sub hT5
  have hPot_fun :
      (fun ε : ℝ ↦ swarmalatorPotential E K Γ (fun α ↦ x α + ε * η α)
        (fun α ↦ θ α + ε * ζ α)) =
        fun ε : ℝ ↦
          (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), (x α + ε * η α)) +
            (-E * ∫ α in (0 : ℝ)..(2 * Real.pi), (θ α + ε * ζ α)) -
            (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - (x α + ε * η α))) -
            (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - (θ α + ε * ζ α))) -
            (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
              ∫ α in (0 : ℝ)..(2 * Real.pi),
                Real.cos ((x β + ε * η β) - (x α + ε * η α)) *
                  Real.cos ((θ β + ε * ζ β) - (θ α + ε * ζ α))) := by
    funext ε
    rw [swarmalatorPotential_apply]
    ring
  rw [hPot_fun]
  let S₁ : ℝ × ℝ → ℝ := fun p ↦ Real.sin (x p.1 - x p.2) * Real.cos (θ p.1 - θ p.2)
  let S₂ : ℝ × ℝ → ℝ := fun p ↦ Real.sin (θ p.1 - θ p.2) * Real.cos (x p.1 - x p.2)
  have hS₁_meas : AEStronglyMeasurable S₁ (μs.prod μs) :=
    (Real.continuous_sin.comp_aestronglyMeasurable (hx_meas.comp_fst.sub hx_meas.comp_snd)).mul
      (Real.continuous_cos.comp_aestronglyMeasurable (hθ_meas.comp_fst.sub hθ_meas.comp_snd))
  have hS₂_meas : AEStronglyMeasurable S₂ (μs.prod μs) :=
    (Real.continuous_sin.comp_aestronglyMeasurable (hθ_meas.comp_fst.sub hθ_meas.comp_snd)).mul
      (Real.continuous_cos.comp_aestronglyMeasurable (hx_meas.comp_fst.sub hx_meas.comp_snd))
  have hS₁_bound : ∀ p, |S₁ p| ≤ 1 := fun p ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)
  have hS₂_bound : ∀ p, |S₂ p| ≤ 1 := fun p ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (Real.abs_cos_le_one _)
  have hS₁_skew : ∀ p : ℝ × ℝ, S₁ p.swap = -S₁ p := fun p ↦ by
    dsimp [S₁, Prod.swap]
    have h1 : x p.2 - x p.1 = -(x p.1 - x p.2) := by ring
    have h2 : θ p.2 - θ p.1 = -(θ p.1 - θ p.2) := by ring
    rw [h1, h2, Real.sin_neg, Real.cos_neg]
    ring
  have hS₂_skew : ∀ p : ℝ × ℝ, S₂ p.swap = -S₂ p := fun p ↦ by
    dsimp [S₂, Prod.swap]
    have h1 : θ p.2 - θ p.1 = -(θ p.1 - θ p.2) := by ring
    have h2 : x p.2 - x p.1 = -(x p.1 - x p.2) := by ring
    rw [h1, h2, Real.sin_neg, Real.cos_neg]
    ring
  have hIntP1 : Integrable (fun p : ℝ × ℝ ↦ S₁ p * (η p.2 - η p.1)) (μs.prod μs) := by
    refine ((hη_int.abs.comp_snd μs).add (hη_int.abs.comp_fst μs)).mono'
      (hS₁_meas.mul (hη_meas.comp_snd.sub hη_meas.comp_fst))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    calc
      |S₁ p| * |η p.2 - η p.1| ≤ 1 * |η p.2 - η p.1| := by gcongr; exact hS₁_bound p
      _ ≤ |η p.2| + |η p.1| := by rw [one_mul]; exact abs_sub _ _
  have hIntP2 : Integrable (fun p : ℝ × ℝ ↦ S₂ p * (ζ p.2 - ζ p.1)) (μs.prod μs) := by
    refine ((hζ_int.abs.comp_snd μs).add (hζ_int.abs.comp_fst μs)).mono'
      (hS₂_meas.mul (hζ_meas.comp_snd.sub hζ_meas.comp_fst))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    dsimp only [Pi.add_apply]
    calc
      |S₂ p| * |ζ p.2 - ζ p.1| ≤ 1 * |ζ p.2 - ζ p.1| := by gcongr; exact hS₂_bound p
      _ ≤ |ζ p.2| + |ζ p.1| := by rw [one_mul]; exact abs_sub _ _
  have hF₅'_split :
      (∫ p : ℝ × ℝ, F₅' 0 p ∂(μs.prod μs)) =
        (∫ p : ℝ × ℝ, S₁ p * (η p.2 - η p.1) ∂(μs.prod μs)) +
          ∫ p : ℝ × ℝ, S₂ p * (ζ p.2 - ζ p.1) ∂(μs.prod μs) := by
    have hcongr :
        (fun p : ℝ × ℝ ↦ F₅' 0 p) =
          fun p : ℝ × ℝ ↦ S₁ p * (η p.2 - η p.1) + S₂ p * (ζ p.2 - ζ p.1) := by
      funext p
      dsimp [F₅', S₁, S₂]
      simp only [zero_mul, add_zero]
      ring
    rw [hcongr]
    exact MeasureTheory.integral_add hIntP1 hIntP2
  have hSwap1 := integral_skew_diff_eq hS₁_meas hS₁_bound hS₁_skew hη_int
  have hSwap2 := integral_skew_diff_eq hS₂_meas hS₂_bound hS₂_skew hζ_int
  have hInt_S1_prod : Integrable S₁ (μs.prod μs) :=
    integrable_prod_Ioc_of_bound 1 hS₁_meas fun p ↦ by rw [Real.norm_eq_abs]; exact hS₁_bound p
  have hInt_S2_prod : Integrable S₂ (μs.prod μs) :=
    integrable_prod_Ioc_of_bound 1 hS₂_meas fun p ↦ by rw [Real.norm_eq_abs]; exact hS₂_bound p
  have hS1_int_meas :
      AEStronglyMeasurable (fun α ↦ ∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) μs := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hInt_S1_prod.integral_prod_right.aestronglyMeasurable
  have hS2_int_meas :
      AEStronglyMeasurable (fun α ↦ ∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) μs := by
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact hInt_S2_prod.integral_prod_right.aestronglyMeasurable
  have hS1_int_bound : ∀ α : ℝ, |∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)| ≤ 2 * Real.pi := by
    intro α
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := 1) (f := fun β ↦ S₁ (β, α)) fun β _ ↦ by
        rw [Real.norm_eq_abs]
        exact hS₁_bound (β, α)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos, one_mul] at h1
    exact h1
  have hS2_int_bound : ∀ α : ℝ, |∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)| ≤ 2 * Real.pi := by
    intro α
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := 1) (f := fun β ↦ S₂ (β, α)) fun β _ ↦ by
        rw [Real.norm_eq_abs]
        exact hS₂_bound (β, α)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos, one_mul] at h1
    exact h1
  have hII_x1 : IntervalIntegrable (fun α ↦ (E + Real.sin (α - x α)) * η α)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hη_int.norm).const_mul (|E| + 1)).mono'
      ((aestronglyMeasurable_const.add
        (Real.continuous_sin.comp_aestronglyMeasurable ha1)).mul hη_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc
      |E + Real.sin (α - x α)| * |η α| ≤ (|E| + |Real.sin (α - x α)|) * |η α| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (|E| + 1) * |η α| := by
        gcongr
        exact Real.abs_sin_le_one _
  have hII_x2 : IntervalIntegrable
      (fun α ↦ (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) * η α)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hη_int.norm).const_mul (|K / (2 * Real.pi)| * (2 * Real.pi))).mono'
      ((aestronglyMeasurable_const.mul hS1_int_meas).mul hη_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    gcongr
    exact hS1_int_bound α
  have hII_t1 : IntervalIntegrable (fun α ↦ (E + Real.sin (Γ α - θ α)) * ζ α)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hζ_int.norm).const_mul (|E| + 1)).mono'
      ((aestronglyMeasurable_const.add
        (Real.continuous_sin.comp_aestronglyMeasurable ha2)).mul hζ_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc
      |E + Real.sin (Γ α - θ α)| * |ζ α| ≤ (|E| + |Real.sin (Γ α - θ α)|) * |ζ α| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (|E| + 1) * |ζ α| := by
        gcongr
        exact Real.abs_sin_le_one _
  have hII_t2 : IntervalIntegrable
      (fun α ↦ (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) * ζ α)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hζ_int.norm).const_mul (|K / (2 * Real.pi)| * (2 * Real.pi))).mono'
      ((aestronglyMeasurable_const.mul hS2_int_meas).mul hζ_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
    gcongr
    exact hS2_int_bound α
  have hII_x : IntervalIntegrable (fun α ↦ contXVel E K x θ α * η α) volume 0 (2 * Real.pi) := by
    have heq : (fun α ↦ contXVel E K x θ α * η α) = fun α ↦
        (E + Real.sin (α - x α)) * η α +
          (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) * η α := by
      funext α
      rw [contXVel_apply]
      dsimp [S₁]
      ring
    rw [heq]
    exact hII_x1.add hII_x2
  have hII_t : IntervalIntegrable (fun α ↦ contThetaVel E K Γ x θ α * ζ α)
      volume 0 (2 * Real.pi) := by
    have heq : (fun α ↦ contThetaVel E K Γ x θ α * ζ α) = fun α ↦
        (E + Real.sin (Γ α - θ α)) * ζ α +
          (K / (2 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) * ζ α := by
      funext α
      rw [contThetaVel_apply]
      dsimp [S₂]
      ring
    rw [heq]
    exact hII_t1.add hII_t2
  have h_sin1 : IntervalIntegrable (fun α ↦ Real.sin (α - x α) * η α) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine (hη_int.norm).mono'
      ((Real.continuous_sin.comp_aestronglyMeasurable ha1).mul hη_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h_sin2 : IntervalIntegrable (fun α ↦ Real.sin (Γ α - θ α) * ζ α) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine (hζ_int.norm).mono'
      ((Real.continuous_sin.comp_aestronglyMeasurable ha2).mul hζ_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have h_s1_int : IntervalIntegrable
      (fun α ↦ (∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) * η α) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hη_int.norm).const_mul (2 * Real.pi)).mono' (hS1_int_meas.mul hη_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hS1_int_bound α) (abs_nonneg _)
  have h_s2_int : IntervalIntegrable
      (fun α ↦ (∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) * ζ α) volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    refine ((hζ_int.norm).const_mul (2 * Real.pi)).mono' (hS2_int_meas.mul hζ_meas)
      (Filter.Eventually.of_forall fun α ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hS2_int_bound α) (abs_nonneg _)
  have hderiv_eq :
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), η α) +
          -E * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) -
          (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (α - x α) * η α) -
          (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Γ α - θ α) * ζ α) -
          (K / (4 * Real.pi)) * ∫ p : ℝ × ℝ, F₅' 0 p ∂(μs.prod μs) =
        -∫ α in (0 : ℝ)..(2 * Real.pi),
          (contXVel E K x θ α * η α + contThetaVel E K Γ x θ α * ζ α) := by
    rw [hF₅'_split, hSwap1, hSwap2, intervalIntegral.integral_add hII_x hII_t]
    have hx_split :
        (∫ α in (0 : ℝ)..(2 * Real.pi), contXVel E K x θ α * η α) =
          E * (∫ α in (0 : ℝ)..(2 * Real.pi), η α) +
            (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (α - x α) * η α) +
            (K / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
              (∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) * η α := by
      have hcongr :
          (fun α ↦ contXVel E K x θ α * η α) = fun α ↦
            (E * η α + Real.sin (α - x α) * η α) +
              (K / (2 * Real.pi)) * ((∫ β in (0 : ℝ)..(2 * Real.pi), S₁ (β, α)) * η α) := by
        funext α
        rw [contXVel_apply]
        dsimp [S₁]
        ring
      rw [hcongr, intervalIntegral.integral_add ((hη.const_mul E).add h_sin1)
          (h_s1_int.const_mul _),
        intervalIntegral.integral_add (hη.const_mul E) h_sin1,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have ht_split :
        (∫ α in (0 : ℝ)..(2 * Real.pi), contThetaVel E K Γ x θ α * ζ α) =
          E * (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α) +
            (∫ α in (0 : ℝ)..(2 * Real.pi), Real.sin (Γ α - θ α) * ζ α) +
            (K / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi),
              (∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) * ζ α := by
      have hcongr :
          (fun α ↦ contThetaVel E K Γ x θ α * ζ α) = fun α ↦
            (E * ζ α + Real.sin (Γ α - θ α) * ζ α) +
              (K / (2 * Real.pi)) * ((∫ β in (0 : ℝ)..(2 * Real.pi), S₂ (β, α)) * ζ α) := by
        funext α
        rw [contThetaVel_apply]
        dsimp [S₂]
        ring
      rw [hcongr, intervalIntegral.integral_add ((hζ.const_mul E).add h_sin2)
          (h_s2_int.const_mul _),
        intervalIntegral.integral_add (hζ.const_mul E) h_sin2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hx_split, ht_split]
    ring
  rw [← hderiv_eq]
  exact hPot_deriv

/-- First variation of the literal Eq. `(13)` potential: differentiating
`swarmalatorPotentialLiteral` yields the velocity fields at doubled coupling $2K$
(demonstrating the factor-of-2 discrepancy against Eqs. `(8)`--`(9)`). -/
theorem swarmalatorPotentialLiteral_hasDerivAt (E K : ℝ) {Γ x θ η ζ : ℝ → ℝ}
    (hΓ : AEStronglyMeasurable Γ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hx : IntervalIntegrable x volume 0 (2 * Real.pi))
    (hθ : IntervalIntegrable θ volume 0 (2 * Real.pi))
    (hη : IntervalIntegrable η volume 0 (2 * Real.pi))
    (hζ : IntervalIntegrable ζ volume 0 (2 * Real.pi)) :
    HasDerivAt
      (fun ε ↦ swarmalatorPotentialLiteral E K Γ
        (fun α ↦ x α + ε * η α) (fun α ↦ θ α + ε * ζ α))
      (-∫ α in (0 : ℝ)..(2 * Real.pi),
        (contXVel E (2 * K) x θ α * η α + contThetaVel E (2 * K) Γ x θ α * ζ α))
      0 := by
  simp_rw [swarmalatorPotentialLiteral_eq_swarmalatorPotential]
  exact swarmalatorPotential_hasDerivAt E (2 * K) hΓ hx hθ hη hζ

/-- Concrete refutation showing that for any $K \neq 0$, the literal Eq. `(13)` potential fails
the gradient-flow first-variation identity for Eqs. `(8)`--`(9)` at the piecewise-constant state
$x_\alpha = 0$ ($\alpha \le \pi$), $x_\alpha = \pi/2$ ($\alpha > \pi$), $\theta_\alpha = 0$,
and variation $\eta_\alpha = \mathbf{1}_{\alpha \le \pi}$, $\zeta_\alpha = 0$. -/
theorem swarmalatorPotentialLiteral_not_gradient_flow (E : ℝ) {K : ℝ} (hK : K ≠ 0) (Γ : ℝ → ℝ)
    (hΓ : AEStronglyMeasurable Γ (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) :
    let x : ℝ → ℝ := fun α ↦ if α ≤ Real.pi then 0 else Real.pi / 2
    let θ : ℝ → ℝ := fun _ ↦ 0
    let η : ℝ → ℝ := fun α ↦ if α ≤ Real.pi then 1 else 0
    let ζ : ℝ → ℝ := fun _ ↦ 0
    ¬ HasDerivAt
      (fun ε ↦ swarmalatorPotentialLiteral E K Γ (fun α ↦ x α + ε * η α) (fun α ↦ θ α + ε * ζ α))
      (-∫ α in (0 : ℝ)..(2 * Real.pi),
        (contXVel E K x θ α * η α + contThetaVel E K Γ x θ α * ζ α))
      0 := by
  intro x θ η ζ hd_claim
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hpi_le2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hm_s : MeasurableSet (Set.Iic Real.pi) := measurableSet_Iic
  have hx_meas : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Measurable.ite hm_s measurable_const measurable_const).aestronglyMeasurable
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (Measurable.ite hm_s measurable_const measurable_const).aestronglyMeasurable
  have hx_ii : IntervalIntegrable x volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_norm_le (Real.pi / 2) hx_meas fun t ↦ by
      dsimp [x]
      split_ifs
      · rw [abs_zero]
        positivity
      · rw [abs_of_pos (by positivity)]
  have hη_ii : IntervalIntegrable η volume 0 (2 * Real.pi) :=
    intervalIntegrable_of_aestronglyMeasurable_norm_le 1 hη_meas fun t ↦ by
      dsimp [η]
      split_ifs <;> norm_num
  have hd_true := swarmalatorPotentialLiteral_hasDerivAt E K (θ := θ) (ζ := ζ) hΓ hx_ii
    intervalIntegrable_const hη_ii intervalIntegrable_const
  have heq := hd_true.unique hd_claim
  have h_inner_x : ∀ α ∈ Set.Ioc 0 Real.pi,
      (∫ β in (0 : ℝ)..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α)) = Real.pi := by
    intro α hα
    have hxα : x α = 0 := by simp [x, hα.2]
    have hi1 : IntervalIntegrable (fun β ↦ Real.sin (x β - x α) * Real.cos (θ β - θ α))
        volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
      have hsub : Measure.restrict volume (Set.Ioc 0 Real.pi) ≤
          Measure.restrict volume (Set.Ioc 0 (2 * Real.pi)) :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_right hpi_le2) le_rfl
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 Real.pi)) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      refine Integrable.of_bound
        ((Real.continuous_sin.comp_aestronglyMeasurable
          ((hx_meas.mono_measure hsub).sub aestronglyMeasurable_const)).mul
          (by dsimp [θ]; exact aestronglyMeasurable_const)) 1
        (Filter.Eventually.of_forall fun β ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.abs_cos_le_one _)
    have hi2 : IntervalIntegrable (fun β ↦ Real.sin (x β - x α) * Real.cos (θ β - θ α))
        volume Real.pi (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le2]
      have hsub : Measure.restrict volume (Set.Ioc Real.pi (2 * Real.pi)) ≤
          Measure.restrict volume (Set.Ioc 0 (2 * Real.pi)) :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_left hpi_le) le_rfl
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc Real.pi (2 * Real.pi))) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      refine Integrable.of_bound
        ((Real.continuous_sin.comp_aestronglyMeasurable
          ((hx_meas.mono_measure hsub).sub aestronglyMeasurable_const)).mul
          (by dsimp [θ]; exact aestronglyMeasurable_const)) 1
        (Filter.Eventually.of_forall fun β ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.abs_cos_le_one _)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hpart1 :
        (∫ β in (0 : ℝ)..Real.pi, Real.sin (x β - x α) * Real.cos (θ β - θ α)) = 0 := by
      rw [intervalIntegral.integral_of_le hpi_le]
      have hzero : Set.EqOn (fun β ↦ Real.sin (x β - x α) * Real.cos (θ β - θ α))
          (fun _ ↦ (0 : ℝ)) (Set.Ioc 0 Real.pi) := fun β hβ ↦ by
        simp [x, θ, hxα, hβ.2]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero]
      simp
    have hpart2 :
        (∫ β in Real.pi..(2 * Real.pi), Real.sin (x β - x α) * Real.cos (θ β - θ α)) = Real.pi := by
      rw [intervalIntegral.integral_of_le hpi_le2]
      have hone : Set.EqOn (fun β ↦ Real.sin (x β - x α) * Real.cos (θ β - θ α))
          (fun _ ↦ (1 : ℝ)) (Set.Ioc Real.pi (2 * Real.pi)) := fun β hβ ↦ by
        have hnot : ¬ β ≤ Real.pi := not_le.mpr hβ.1
        simp [x, θ, hxα, hnot, Real.sin_pi_div_two]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hone,
        ← intervalIntegral.integral_of_le hpi_le2, intervalIntegral.integral_const, smul_eq_mul,
        mul_one]
      ring
    rw [hpart1, hpart2, zero_add]
  have hdiff_int (c : ℝ) :
      (∫ α in (0 : ℝ)..(2 * Real.pi),
        (contXVel E c x θ α * η α + contThetaVel E c Γ x θ α * ζ α)) =
        (E * Real.pi + ∫ α in (0 : ℝ)..Real.pi, Real.sin α) + (c / 2) * Real.pi := by
    have hzeta : (fun α ↦ contXVel E c x θ α * η α + contThetaVel E c Γ x θ α * ζ α) =
        fun α ↦ contXVel E c x θ α * η α := by
      funext α
      simp [ζ]
    rw [hzeta]
    have hi1 : IntervalIntegrable (fun α ↦ contXVel E c x θ α * η α) volume 0 Real.pi := by
      have hcongr : Set.EqOn (fun α ↦ contXVel E c x θ α * η α)
          (fun α ↦ E + Real.sin α + c / 2) (Set.Ioc 0 Real.pi) := fun α hα ↦ by
        dsimp only
        rw [contXVel_apply, h_inner_x α hα]
        have hxα : x α = 0 := by simp [x, hα.2]
        have hηα : η α = 1 := by simp [η, hα.2]
        rw [hxα, hηα, sub_zero, mul_one]
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le]
      have hci : IntegrableOn (fun α ↦ E + Real.sin α + c / 2) (Set.Ioc 0 Real.pi) volume :=
        (by fun_prop :
          Continuous fun α ↦ E + Real.sin α + c / 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      exact hci.congr_fun hcongr.symm measurableSet_Ioc
    have hi2 : IntervalIntegrable (fun α ↦ contXVel E c x θ α * η α)
        volume Real.pi (2 * Real.pi) := by
      have hcongr : Set.EqOn (fun α ↦ contXVel E c x θ α * η α) (fun _ ↦ (0 : ℝ))
          (Set.Ioc Real.pi (2 * Real.pi)) := fun α hα ↦ by
        have hnot : ¬ α ≤ Real.pi := not_le.mpr hα.1
        simp [η, hnot]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi_le2]
      exact integrableOn_zero.congr_fun hcongr.symm measurableSet_Ioc
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hp1 :
        (∫ α in (0 : ℝ)..Real.pi, contXVel E c x θ α * η α) =
          (E * Real.pi + ∫ α in (0 : ℝ)..Real.pi, Real.sin α) + (c / 2) * Real.pi := by
      rw [intervalIntegral.integral_of_le hpi_le]
      have hcongr : Set.EqOn (fun α ↦ contXVel E c x θ α * η α)
          (fun α ↦ (E + c / 2) + Real.sin α) (Set.Ioc 0 Real.pi) := fun α hα ↦ by
        dsimp only
        rw [contXVel_apply, h_inner_x α hα]
        have hxα : x α = 0 := by simp [x, hα.2]
        have hηα : η α = 1 := by simp [η, hα.2]
        rw [hxα, hηα, sub_zero, mul_one]
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
        ring
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hpi_le,
        intervalIntegral.integral_add intervalIntegrable_const
          (Real.continuous_sin.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hp2 :
        (∫ α in Real.pi..(2 * Real.pi), contXVel E c x θ α * η α) = 0 := by
      rw [intervalIntegral.integral_of_le hpi_le2]
      have hcongr : Set.EqOn (fun α ↦ contXVel E c x θ α * η α) (fun _ ↦ (0 : ℝ))
          (Set.Ioc Real.pi (2 * Real.pi)) := fun α hα ↦ by
        have hnot : ¬ α ≤ Real.pi := not_le.mpr hα.1
        simp [η, hnot]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
      simp
    rw [hp1, hp2, add_zero]
  rw [hdiff_int (2 * K), hdiff_int K] at heq
  have hKpi : K * Real.pi = 0 := by linarith
  exact (mul_ne_zero hK Real.pi_ne_zero) hKpi

/-! ### 3. Eq. (16) Substitution Identity and Fixed-Point Stationarity -/

/-- Eq. `(16)` substitution identity (`revision-clean.tex:240`): substituting the perturbed async
ansatz `(asyncFixedX E + ε * η, asyncFixedTheta E Γ + ε * η)` into `swarmalatorPotential`. -/
theorem perturbedPot_eq_pot2 (E K : ℝ) (Γ η : ℝ → ℝ) (ε : ℝ) :
    perturbedPot E K Γ η ε =
      -E * (∫ α in (0 : ℝ)..(2 * Real.pi), (α + Real.arcsin E + ε * η α)) -
        E * (∫ α in (0 : ℝ)..(2 * Real.pi), (Γ α + Real.arcsin E + ε * η α)) -
        2 * (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + ε * η α)) -
        (K / (4 * Real.pi)) * (∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (β - α + ε * η β - ε * η α) *
              Real.cos (Γ β - Γ α + ε * η β - ε * η α)) := by
  rw [perturbedPot_apply, swarmalatorPotential_apply]
  simp only [asyncFixedX_apply, asyncFixedTheta_apply]
  have h1 :
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (α - (α + Real.arcsin E + ε * η α))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + ε * η α) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have harg : α - (α + Real.arcsin E + ε * η α) = -(Real.arcsin E + ε * η α) := by ring
    rw [harg, Real.cos_neg]
  have h2 :
      (∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Γ α - (Γ α + Real.arcsin E + ε * η α))) =
        ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos (Real.arcsin E + ε * η α) := by
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have harg : Γ α - (Γ α + Real.arcsin E + ε * η α) = -(Real.arcsin E + ε * η α) := by ring
    rw [harg, Real.cos_neg]
  have h3 :
      (∫ β in (0 : ℝ)..(2 * Real.pi),
        ∫ α in (0 : ℝ)..(2 * Real.pi),
          Real.cos ((β + Real.arcsin E + ε * η β) - (α + Real.arcsin E + ε * η α)) *
            Real.cos ((Γ β + Real.arcsin E + ε * η β) - (Γ α + Real.arcsin E + ε * η α))) =
        ∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (0 : ℝ)..(2 * Real.pi),
            Real.cos (β - α + ε * η β - ε * η α) *
              Real.cos (Γ β - Γ α + ε * η β - ε * η α) := by
    refine intervalIntegral.integral_congr fun β _ ↦ ?_
    refine intervalIntegral.integral_congr fun α _ ↦ ?_
    have ha : (β + Real.arcsin E + ε * η β) - (α + Real.arcsin E + ε * η α) =
        β - α + ε * η β - ε * η α := by ring
    have hb : (Γ β + Real.arcsin E + ε * η β) - (Γ α + Real.arcsin E + ε * η α) =
        Γ β - Γ α + ε * η β - ε * η α := by ring
    rw [ha, hb]
  rw [h1, h2, h3]
  ring

/-- Stationarity (vanishing first variation) of `swarmalatorPotential` at the pinned async
fixed point for $|E| \le 1$ and linear pinning $\Gamma(\alpha) = (r - 1)\alpha$
($r \in \mathbb{Z}$). -/
theorem perturbedPot_hasDerivAt_zero_of_linearPin {E : ℝ} (K : ℝ) (r : ℤ) (hE : |E| ≤ 1)
    {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    HasDerivAt (perturbedPot E K (fun α ↦ ((r : ℝ) - 1) * α) η) 0 0 := by
  let Γ : ℝ → ℝ := fun α ↦ ((r : ℝ) - 1) * α
  have hΓ_cont : Continuous Γ := by fun_prop
  have hΓ_ii : IntervalIntegrable Γ volume 0 (2 * Real.pi) := hΓ_cont.intervalIntegrable _ _
  have hx_ii : IntervalIntegrable (asyncFixedX E) volume 0 (2 * Real.pi) := by
    rw [asyncFixedX_def]
    exact (by fun_prop : Continuous fun α ↦ α + Real.arcsin E).intervalIntegrable _ _
  have hθ_ii : IntervalIntegrable (asyncFixedTheta E Γ) volume 0 (2 * Real.pi) := by
    rw [asyncFixedTheta_def]
    exact hΓ_ii.add intervalIntegrable_const
  have hη_ii := intervalIntegrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  have hd := swarmalatorPotential_hasDerivAt E K hΓ_cont.aestronglyMeasurable hx_ii hθ_ii hη_ii
    hη_ii
  have hzero :
      (-∫ α in (0 : ℝ)..(2 * Real.pi),
        (contXVel E K (asyncFixedX E) (asyncFixedTheta E Γ) α * η α +
          contThetaVel E K Γ (asyncFixedX E) (asyncFixedTheta E Γ) α * η α)) = 0 := by
    have hcongr :
        (∫ α in (0 : ℝ)..(2 * Real.pi),
          (contXVel E K (asyncFixedX E) (asyncFixedTheta E Γ) α * η α +
            contThetaVel E K Γ (asyncFixedX E) (asyncFixedTheta E Γ) α * η α)) = 0 := by
      have h0 :
          (∫ α in (0 : ℝ)..(2 * Real.pi),
            (contXVel E K (asyncFixedX E) (asyncFixedTheta E Γ) α * η α +
              contThetaVel E K Γ (asyncFixedX E) (asyncFixedTheta E Γ) α * η α)) =
            ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [contXVel_asyncFixed_linearPin K hE r α, contThetaVel_asyncFixed_linearPin K hE r α,
          zero_mul, add_zero]
      rw [h0, intervalIntegral.integral_zero]
    rw [hcongr, neg_zero]
  rw [hzero] at hd
  simpa only [perturbedPot_def] using hd

end Papers.arxiv_2312_07014
