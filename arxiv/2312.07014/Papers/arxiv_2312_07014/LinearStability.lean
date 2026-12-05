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

public import Papers.arxiv_2312_07014.SecondVariation
public import Papers.arxiv_2312_07014.CircleFourier

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Stability Boundary of the Pinned Asynchronous State

Formalization under standard Lean axioms of the Eq. `(19)` cross-term reduction, Eq. `(24)`
Fourier diagonalization, and Eq. `(25)` exact stability boundary in Section 3.1
(`revision-clean.tex:253-298`) and Section 4 (`revision-clean.tex:333-340`) of
`revision-clean.tex` (`arXiv:2312.07014v1`).

## Main declarations

- **Eq. `(19)` reduction and $r = 0$ counterexample**: `integral_diff_sq_mul_cos_linearPin`,
  `secondVariation_linearPin_eq_cross`, and `eq19_false_at_zero`.
- **Eqs. `(24)`--`(25)` diagonalization and stability boundary**: `secondVariationL2`,
  `secondVariation_linearPin_eq_diag`, `secondVariation_eq_secondVariationL2`, `criticalDriving`,
  `criticalDriving_zero`, `criticalDriving_two`, `secondVariationL2_pos_iff`,
  `secondVariation_linearPin_pos_iff`, `secondVariationFull_linearPin_pos_iff`,
  `stability_boundary_iff_criticalDriving`, `stability_boundary_nonpos_coupling`,
  `stability_boundary_at_zero_driving`, and `secondVariation_linearPin_pos_at_zero_driving_iff`.
- **Eq. `(13)` instability witness and joint non-vacuity**:
  `secondVariationLiteral_unstable_inside_stable_regime` and `pinned_async_stability_joint_witness`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`),
Section 3.1, lines 253--298, and Section 4, lines 333--340:
- Eq. `(19)` (`\eqref{eq43}`, lines 255--258): `integral_diff_sq_mul_cos_linearPin` ($r \neq 0$)
  and `secondVariation_linearPin_eq_cross`.
- Eq. `(24)` (`\eqref{eq50}`, lines 289--292): `secondVariationL2` and
  `secondVariation_linearPin_eq_diag`.
- Eq. `(25)` (`\eqref{critical}`, lines 293--297, and Fig. 5, lines 333--340): `criticalDriving`,
  `secondVariation_linearPin_pos_iff`, `secondVariationFull_linearPin_pos_iff`,
  `stability_boundary_iff_criticalDriving`, `stability_boundary_nonpos_coupling`, and
  `stability_boundary_at_zero_driving`.

## Formalization Notes

- `revision-clean.tex:254-258` (Eq. `(19)`): omits the hypothesis $r \neq 0$; proved sharp in
  `eq19_false_at_zero` using $\eta(\alpha) = \cos\alpha$.
- `revision-clean.tex:229` (Eq. `(13)`): the factor-of-2 potential discrepancy shifts the
  predicted critical coupling at $E = 0$ from $K_c = 2$ to $K_c = 1$; witnessed at $K = 3/2$ in
  `secondVariationLiteral_unstable_inside_stable_regime`.
-/

public section

namespace Papers.arxiv_2312_07014

open MeasureTheory InnerProductSpace

/-! ### 1. Eq. (19) Cross-Term Reduction and `r = 0` Counterexample -/

private lemma integral_cos_int_mul_sub_eq_zero {r : ℤ} (hr : r ≠ 0) (c : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * t - c) = 0 := by
  have hc : IntervalIntegrable (fun t ↦ Real.cos ((r : ℝ) * t) * Real.cos c)
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun t ↦ Real.cos ((r : ℝ) * t) * Real.cos c).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t ↦ Real.sin ((r : ℝ) * t) * Real.sin c)
      volume 0 (2 * Real.pi) :=
    (by fun_prop :
      Continuous fun t ↦ Real.sin ((r : ℝ) * t) * Real.sin c).intervalIntegrable _ _
  have hcongr :
      (∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * t - c)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.cos ((r : ℝ) * t) * Real.cos c + Real.sin ((r : ℝ) * t) * Real.sin c) :=
    intervalIntegral.integral_congr fun t _ ↦ Real.cos_sub ((r : ℝ) * t) c
  rw [hcongr, intervalIntegral.integral_add hc hs, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_cos_int_mul_two_pi r,
    integral_sin_int_mul_two_pi r]
  simp [hr]

/-- Eq. `(19)` (`revision-clean.tex:255-257`) for linear pinning $\Gamma(\alpha) = (r - 1)\alpha$
with $r \neq 0$: the squared-difference integral reduces to $-2$ times the cross integral. -/
theorem integral_diff_sq_mul_cos_linearPin {r : ℤ} (hr : r ≠ 0) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        (η β - η α) ^ 2 * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
      -2 * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α) := by
  let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hfin : IsFiniteMeasure μs := isFiniteMeasure_Ioc_two_pi
  have hη_int : Integrable η μs := integrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  have hη_sq_int : Integrable (fun α ↦ η α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hη_sq
  let A : ℝ × ℝ → ℝ := fun p ↦ η p.1 ^ 2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2)
  let B : ℝ × ℝ → ℝ := fun p ↦ (-2) * (η p.1 * η p.2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2))
  let C : ℝ × ℝ → ℝ := fun p ↦ η p.2 ^ 2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2)
  have hcos_meas :
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2))
        (μs.prod μs) :=
    (Real.continuous_cos.comp
      (by fun_prop :
        Continuous fun p : ℝ × ℝ ↦ (r : ℝ) * p.1 - (r : ℝ) * p.2)).aestronglyMeasurable
  have hA_int : Integrable A (μs.prod μs) := by
    refine (hη_sq_int.comp_fst μs).mono' ((hη_meas.pow 2).comp_fst.mul hcos_meas)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hC_int : Integrable C (μs.prod μs) := by
    refine (hη_sq_int.comp_snd μs).mono' ((hη_meas.pow 2).comp_snd.mul hcos_meas)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hη_prod_int : Integrable (fun p : ℝ × ℝ ↦ η p.1 * η p.2) (μs.prod μs) :=
    hη_int.mul_prod hη_int
  have hB_int : Integrable B (μs.prod μs) := by
    refine (hη_prod_int.norm.const_mul 2).mono'
      (aestronglyMeasurable_const.mul ((hη_meas.comp_fst.mul hη_meas.comp_snd).mul hcos_meas))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_mul, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsplit :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          (η β - η α) ^ 2 * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
        (∫ p : ℝ × ℝ, A p ∂(μs.prod μs)) +
          (∫ p : ℝ × ℝ, B p ∂(μs.prod μs)) +
          (∫ p : ℝ × ℝ, C p ∂(μs.prod μs)) := by
    have hsum :
        (fun p : ℝ × ℝ ↦ (η p.1 - η p.2) ^ 2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2)) =
          fun p ↦ A p + B p + C p := by
      funext p
      dsimp [A, B, C]
      ring
    have hABC_int :
        Integrable
          (fun p : ℝ × ℝ ↦ (η p.1 - η p.2) ^ 2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2))
          (μs.prod μs) := by
      rw [hsum]
      exact (hA_int.add hB_int).add hC_int
    have hadd1 := MeasureTheory.integral_add (hA_int.add hB_int) hC_int
    have hadd2 := MeasureTheory.integral_add hA_int hB_int
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [double_intervalIntegral_eq_prod hABC_int, hsum, hadd1, hadd2]
  have hA0 : ∫ p : ℝ × ℝ, A p ∂(μs.prod μs) = 0 := by
    rw [← double_intervalIntegral_eq_prod hA_int]
    have hinner :
        (fun β : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi), A (β, α)) = fun _ ↦ (0 : ℝ) := by
      funext β
      have heq :
          (∫ α in (0 : ℝ)..(2 * Real.pi), A (β, α)) =
            η β ^ 2 * ∫ α in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * α - (r : ℝ) * β) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        dsimp [A]
        rw [← Real.cos_neg ((r : ℝ) * β - (r : ℝ) * α)]
        ring_nf
      rw [heq, integral_cos_int_mul_sub_eq_zero hr ((r : ℝ) * β), mul_zero]
    rw [hinner, intervalIntegral.integral_zero]
  have hC0 : ∫ p : ℝ × ℝ, C p ∂(μs.prod μs) = 0 := by
    rw [MeasureTheory.integral_prod_symm C hC_int]
    have hinner :
        (fun α : ℝ ↦ ∫ β : ℝ, C (β, α) ∂μs) = fun _ ↦ (0 : ℝ) := by
      funext α
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have heq :
          (∫ β in (0 : ℝ)..(2 * Real.pi), C (β, α)) =
            η α ^ 2 * ∫ β in (0 : ℝ)..(2 * Real.pi), Real.cos ((r : ℝ) * β - (r : ℝ) * α) := by
        rw [← intervalIntegral.integral_const_mul]
      rw [heq, integral_cos_int_mul_sub_eq_zero hr ((r : ℝ) * α), mul_zero]
    rw [hinner, MeasureTheory.integral_zero]
  have hB_eq :
      (∫ p : ℝ × ℝ, B p ∂(μs.prod μs)) =
        -2 * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α) := by
    have hcross_int :
        Integrable (fun p : ℝ × ℝ ↦ η p.1 * η p.2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2))
          (μs.prod μs) := by
      have heq :
          (fun p : ℝ × ℝ ↦ η p.1 * η p.2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2)) =
            fun p ↦ (-1 / 2 : ℝ) * B p := by
        funext p
        dsimp [B]
        ring
      rw [heq]
      exact hB_int.const_mul _
    rw [double_intervalIntegral_eq_prod hcross_int]
    have hB_fun :
        B = fun p : ℝ × ℝ ↦ (-2) * (η p.1 * η p.2 * Real.cos ((r : ℝ) * p.1 - (r : ℝ) * p.2)) :=
      rfl
    rw [hB_fun, MeasureTheory.integral_const_mul]
  rw [hsplit, hA0, hC0, zero_add, add_zero, hB_eq]

/-- Rewriting `secondVariation` under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ ($r \neq 0$)
using Eq. `(19)`. -/
theorem secondVariation_linearPin_eq_cross (E K : ℝ) {r : ℤ} (hr : r ≠ 0) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η =
      2 * Real.sqrt (1 - E ^ 2) * (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) -
        (K / Real.pi) * (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) := by
  rw [secondVariation_apply]
  have hcos :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          (η β - η α) ^ 2 * Real.cos ((β + ((r : ℝ) - 1) * β) - (α + ((r : ℝ) - 1) * α))) =
        ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          (η β - η α) ^ 2 * Real.cos ((r : ℝ) * β - (r : ℝ) * α) := by
    refine intervalIntegral.integral_congr fun β _ ↦ intervalIntegral.integral_congr fun α _ ↦ ?_
    have harg : (β + ((r : ℝ) - 1) * β) - (α + ((r : ℝ) - 1) * α) =
        (r : ℝ) * β - (r : ℝ) * α := by ring
    rw [harg]
  rw [hcos, integral_diff_sq_mul_cos_linearPin hr hη_meas hη_sq]
  ring

/-- Sharpness counterexample showing Eq. `(19)` (`revision-clean.tex:255-257`) fails at $r = 0$
for $\eta(\alpha) = \cos\alpha$, where the left-hand side is $4\pi^2 \neq 0$. -/
theorem eq19_false_at_zero :
    let η : ℝ → ℝ := Real.cos
    (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        (η β - η α) ^ 2 * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) ≠
      -2 * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
        η β * η α * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α) := by
  intro η
  have hcos0 : ∀ β α : ℝ, Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α) = 1 := by
    intro β α
    simp
  have hcos_int : ∫ α in (0 : ℝ)..(2 * Real.pi), η α = 0 := by
    simp [η]
  have hcos_sq_int : ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 = Real.pi := by
    simp [η]
  have h_ii1 : IntervalIntegrable η volume 0 (2 * Real.pi) :=
    Real.continuous_cos.intervalIntegrable _ _
  have h_ii2 : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hlhs :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          (η β - η α) ^ 2 * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) =
        4 * Real.pi ^ 2 := by
    have hinner :
        (fun β : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            (η β - η α) ^ 2 * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) =
          fun β ↦ 2 * Real.pi * η β ^ 2 + Real.pi := by
      funext β
      have hcongr :
          (∫ α in (0 : ℝ)..(2 * Real.pi),
              (η β - η α) ^ 2 * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) =
            ∫ α in (0 : ℝ)..(2 * Real.pi), (η β ^ 2 - 2 * η β * η α + η α ^ 2) := by
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [hcos0]
        ring
      rw [hcongr,
        intervalIntegral.integral_add
          (intervalIntegrable_const.sub (h_ii1.const_mul (2 * η β))) h_ii2,
        intervalIntegral.integral_sub intervalIntegrable_const (h_ii1.const_mul (2 * η β)),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul,
        intervalIntegral.integral_const_mul, hcos_int, hcos_sq_int]
      ring
    rw [hinner, intervalIntegral.integral_add (h_ii2.const_mul (2 * Real.pi))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hcos_sq_int, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  have hrhs :
      (-2 * ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          η β * η α * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) = 0 := by
    have hinner :
        (fun β : ℝ ↦ ∫ α in (0 : ℝ)..(2 * Real.pi),
            η β * η α * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) =
          fun _ ↦ (0 : ℝ) := by
      funext β
      have hcongr :
          (∫ α in (0 : ℝ)..(2 * Real.pi),
              η β * η α * Real.cos (((0 : ℤ) : ℝ) * β - ((0 : ℤ) : ℝ) * α)) =
            η β * ∫ α in (0 : ℝ)..(2 * Real.pi), η α := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun α _ ↦ ?_
        rw [hcos0]
        ring
      rw [hcongr, hcos_int, mul_zero]
    rw [hinner, intervalIntegral.integral_zero, mul_zero]
  rw [hlhs, hrhs]
  positivity

/-! ### 2. Eqs. (24)--(25) Diagonalization, Stability Boundary, and Two-Component Criterion -/

/-- Diagonalized `CircleL2` second variation quadratic form (Eq. `(24)`,
`revision-clean.tex:290`). -/
noncomputable def secondVariationL2 (E K : ℝ) (r : ℤ) (f : CircleL2) : ℝ :=
  4 * Real.pi *
    ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) +
      Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2)

/-- Definitional unfolding of `secondVariationL2`. -/
theorem secondVariationL2_def :
    secondVariationL2 = fun E K r f ↦
      4 * Real.pi *
        ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) +
          Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2) :=
  (rfl)

/-- Pointwise evaluation of `secondVariationL2`. -/
theorem secondVariationL2_apply (E K : ℝ) (r : ℤ) (f : CircleL2) :
    secondVariationL2 E K r f =
      4 * Real.pi *
        ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) +
          Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2) :=
  (rfl)

/-- Eq. `(24)` (`\eqref{eq50}`, `revision-clean.tex:289-291`): diagonalization of
`secondVariation` under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ ($r \neq 0$) in terms of
$p$, $q$, and $\|\eta^\perp\|^2$. -/
theorem secondVariation_linearPin_eq_diag (E K : ℝ) {r : ℤ} (hr : r ≠ 0) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    let f : CircleL2 := toCircleL2 η hη_meas hη_sq
    secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η =
      4 * Real.pi *
        (Real.sqrt (1 - E ^ 2) *
            (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2 + ‖modePerp r f‖ ^ 2) -
          K * ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) / 2)) ∧
      secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η = secondVariationL2 E K r f := by
  intro f
  have hη_ii := intervalIntegrable_of_aestronglyMeasurable_sq hη_meas hη_sq
  have hcross := secondVariation_linearPin_eq_cross E K hr hη_meas hη_sq
  have hnorm : (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) = 2 * Real.pi * ‖f‖ ^ 2 := by
    rw [norm_sq_toCircleL2]
    field_simp [Real.pi_ne_zero]
  obtain ⟨h20a, h20b, h20c⟩ := integral_mul_cos_sub_eq_fourier (r := r) hη_ii
  obtain ⟨h23a, h23b, h23c⟩ := contFourierCoeff_norm_sq_eq_half_pq hr hη_meas hη_sq
  have hdouble :
      (∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi),
          η β * η α * Real.cos ((r : ℝ) * β - (r : ℝ) * α)) =
        4 * Real.pi ^ 2 * ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) / 2) := by
    rw [h20a, h20b, h20c]
    dsimp [f] at h23a h23b h23c ⊢
    rw [h23a, h23b, h23c]
  have h1 :
      secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η =
        4 * Real.pi *
          (Real.sqrt (1 - E ^ 2) *
              (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2 + ‖modePerp r f‖ ^ 2) -
            K * ((modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) / 2)) := by
    rw [hcross, hnorm, circleL2_norm_sq_decomp hr f, hdouble]
    field_simp [Real.pi_ne_zero]
    ring
  have h2 : secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η = secondVariationL2 E K r f := by
    rw [h1, secondVariationL2_apply]
    ring
  exact ⟨h1, h2⟩

/-- Direct equality between `secondVariation` under linear pinning and `secondVariationL2`. -/
theorem secondVariation_eq_secondVariationL2 (E K : ℝ) {r : ℤ} (hr : r ≠ 0) {η : ℝ → ℝ}
    (hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi)) :
    secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η =
      secondVariationL2 E K r (toCircleL2 η hη_meas hη_sq) :=
  (secondVariation_linearPin_eq_diag E K hr hη_meas hη_sq).2

/-- Eq. `(25)` (`\eqref{critical}`, `revision-clean.tex:295`) stability boundary
$E_c(K) = \sqrt{1 - K^2 / 4}$. -/
noncomputable def criticalDriving (K : ℝ) : ℝ :=
  Real.sqrt (1 - K ^ 2 / 4)

/-- Definitional unfolding of `criticalDriving`. -/
theorem criticalDriving_def :
    criticalDriving = fun K ↦ Real.sqrt (1 - K ^ 2 / 4) :=
  (rfl)

/-- Application identity for `criticalDriving`. -/
@[simp]
theorem criticalDriving_apply (K : ℝ) :
    criticalDriving K = Real.sqrt (1 - K ^ 2 / 4) :=
  (rfl)

/-- At zero coupling $K = 0$, $E_c(0) = 1$. -/
theorem criticalDriving_zero : criticalDriving 0 = 1 := by
  simp [criticalDriving_apply]

/-- At the zero-driving critical coupling $K_c = 2$, $E_c(2) = 0$ (`revision-clean.tex:297`). -/
theorem criticalDriving_two : criticalDriving 2 = 0 := by
  rw [criticalDriving_apply]
  norm_num

private lemma modeCoord_cosModeL2 {r : ℤ} (hr : r ≠ 0) :
    modeCoordP r (cosModeL2 r) ^ 2 = 1 / 2 ∧
      modeCoordQ r (cosModeL2 r) = 0 ∧
      modePerp r (cosModeL2 r) = 0 := by
  have hp : modeCoordP r (cosModeL2 r) = Real.sqrt 2 * (1 / 2) := by
    rw [modeCoordP_def, real_inner_self_eq_norm_sq, norm_sq_cosModeL2 hr]
  have hp2 : modeCoordP r (cosModeL2 r) ^ 2 = 1 / 2 := by
    rw [hp, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hq : modeCoordQ r (cosModeL2 r) = 0 := by
    rw [modeCoordQ_def, inner_cosModeL2_sinModeL2, mul_zero]
  have hperp : modePerp r (cosModeL2 r) = 0 := by
    rw [modePerp_def, hp, hq, zero_smul, sub_zero, smul_smul]
    have hcoeff : Real.sqrt 2 * (1 / 2) * Real.sqrt 2 = 1 := by
      calc
        Real.sqrt 2 * (1 / 2) * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 2) * (1 / 2) := by ring
        _ = 2 * (1 / 2) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = 1 := by norm_num
    rw [hcoeff, one_smul, sub_self]
  exact ⟨hp2, hq, hperp⟩

private lemma modeCoord_constOneL2 {r : ℤ} (hr : r ≠ 0) :
    modeCoordP r constOneL2 = 0 ∧
      modeCoordQ r constOneL2 = 0 ∧
      modePerp r constOneL2 = constOneL2 := by
  have hp : modeCoordP r constOneL2 = 0 := by
    rw [modeCoordP_def, inner_constOneL2_cosModeL2 hr, mul_zero]
  have hq : modeCoordQ r constOneL2 = 0 := by
    rw [modeCoordQ_def, inner_constOneL2_sinModeL2, mul_zero]
  have hperp : modePerp r constOneL2 = constOneL2 := by
    rw [modePerp_def, hp, hq, zero_smul, zero_smul, sub_zero, sub_zero]
  exact ⟨hp, hq, hperp⟩

private lemma abs_lt_one_iff_sqrt_pos (E : ℝ) :
    |E| < 1 ↔ 0 < Real.sqrt (1 - E ^ 2) := by
  rw [Real.sqrt_pos, sub_pos]
  constructor
  · intro hE
    have hsq : E ^ 2 < 1 ^ 2 := by nlinarith [abs_lt.mp hE]
    linarith
  · intro hE
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Necessary and sufficient positive-definiteness criterion for `secondVariationL2` (`r ≠ 0`):
$\Omega(\eta) > 0$ for all nonzero $\eta \in L^2(\mathbb{S}^1)$ iff
$|E| < 1 \wedge K < 2\sqrt{1 - E^2}$. -/
theorem secondVariationL2_pos_iff (E K : ℝ) {r : ℤ} (hr : r ≠ 0) :
    (∀ f : CircleL2, f ≠ 0 → 0 < secondVariationL2 E K r f) ↔
      |E| < 1 ∧ K < 2 * Real.sqrt (1 - E ^ 2) := by
  constructor
  · intro hpos
    have h1 : 0 < secondVariationL2 E K r constOneL2 := hpos constOneL2 constOneL2_ne_zero
    obtain ⟨hp1, hq1, hperp1⟩ := modeCoord_cosModeL2 hr
    obtain ⟨hp0, hq0, hperp0⟩ := modeCoord_constOneL2 hr
    rw [secondVariationL2_apply, hp0, hq0, hperp0, norm_sq_constOneL2] at h1
    have hsqrt : 0 < Real.sqrt (1 - E ^ 2) := by nlinarith [Real.pi_pos]
    have hE : |E| < 1 := (abs_lt_one_iff_sqrt_pos E).mpr hsqrt
    have h2 : 0 < secondVariationL2 E K r (cosModeL2 r) :=
      hpos (cosModeL2 r) (cosModeL2_ne_zero hr)
    rw [secondVariationL2_apply, hp1, hq1, hperp1, norm_zero] at h2
    have hK : K < 2 * Real.sqrt (1 - E ^ 2) := by nlinarith [Real.pi_pos]
    exact ⟨hE, hK⟩
  · rintro ⟨hE, hK⟩ f hf
    have hsqrt : 0 < Real.sqrt (1 - E ^ 2) := (abs_lt_one_iff_sqrt_pos E).mp hE
    have hcoeff : 0 < Real.sqrt (1 - E ^ 2) - K / 2 := by linarith
    have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    rw [circleL2_norm_sq_decomp hr f] at hnorm_pos
    have h1 : 0 ≤ (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) :=
      mul_nonneg (by positivity) hcoeff.le
    have h2 : 0 ≤ Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2 := by positivity
    have hsum_pos :
        0 < (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) +
          Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2 := by
      by_cases hpq : modeCoordP r f ^ 2 + modeCoordQ r f ^ 2 = 0
      · have hperp_pos : 0 < ‖modePerp r f‖ ^ 2 := by linarith
        have hstrict : 0 < Real.sqrt (1 - E ^ 2) * ‖modePerp r f‖ ^ 2 :=
          mul_pos hsqrt hperp_pos
        linarith
      · have hpq_pos : 0 < modeCoordP r f ^ 2 + modeCoordQ r f ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hpq)
        have hstrict :
            0 < (modeCoordP r f ^ 2 + modeCoordQ r f ^ 2) * (Real.sqrt (1 - E ^ 2) - K / 2) :=
          mul_pos hpq_pos hcoeff
        linarith
    rw [secondVariationL2_apply]
    exact mul_pos (by linarith [Real.pi_pos]) hsum_pos

/-- Exact positive-definiteness criterion for `secondVariation` under linear pinning
$\Gamma(\alpha) = (r - 1)\alpha$ ($r \neq 0$) over $L^2((0, 2\pi])$ perturbations. -/
theorem secondVariation_linearPin_pos_iff (E K : ℝ) {r : ℤ} (hr : r ≠ 0) :
    (∀ η : ℝ → ℝ,
        AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) →
        IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) →
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) ≠ 0 →
        0 < secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η) ↔
      |E| < 1 ∧ K < 2 * Real.sqrt (1 - E ^ 2) := by
  constructor
  · intro hpos
    let η₁ : ℝ → ℝ := fun _ ↦ 1
    have h1m : AEStronglyMeasurable η₁ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      aestronglyMeasurable_const
    have h1s : IntervalIntegrable (fun α ↦ η₁ α ^ 2) volume 0 (2 * Real.pi) := by
      simp only [η₁, one_pow]
      exact intervalIntegrable_const
    have h1nz : (∫ α in (0 : ℝ)..(2 * Real.pi), η₁ α ^ 2) ≠ 0 := by
      simp [η₁, Real.two_pi_pos.ne']
    have h1pos : 0 < secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η₁ := hpos η₁ h1m h1s h1nz
    rw [secondVariation_eq_secondVariationL2 E K hr h1m h1s, secondVariationL2_apply] at h1pos
    let f₁ := toCircleL2 η₁ h1m h1s
    have hp1 : modeCoordP r f₁ = 0 := by
      rw [modeCoordP_def, inner_toCircleL2_cosModeL2]
      have hint : (∫ α in (0 : ℝ)..(2 * Real.pi), η₁ α * Real.cos ((r : ℝ) * α)) = 0 := by
        simp [η₁, integral_cos_int_mul_two_pi r, hr]
      rw [hint, mul_zero, mul_zero]
    have hq1 : modeCoordQ r f₁ = 0 := by
      rw [modeCoordQ_def, inner_toCircleL2_sinModeL2]
      have hint : (∫ α in (0 : ℝ)..(2 * Real.pi), η₁ α * Real.sin ((r : ℝ) * α)) = 0 := by
        simp [η₁, integral_sin_int_mul_two_pi r]
      rw [hint, mul_zero, mul_zero]
    have hn1 : ‖f₁‖ ^ 2 = 1 := by
      rw [norm_sq_toCircleL2]
      simp [η₁]
      field_simp [Real.pi_ne_zero]
    have hperp1 : ‖modePerp r f₁‖ ^ 2 = 1 := by
      have hdec := circleL2_norm_sq_decomp hr f₁
      rw [hn1, hp1, hq1] at hdec
      linarith
    change 0 < 4 * Real.pi * ((modeCoordP r f₁ ^ 2 + modeCoordQ r f₁ ^ 2) *
      (Real.sqrt (1 - E ^ 2) - K / 2) + Real.sqrt (1 - E ^ 2) * ‖modePerp r f₁‖ ^ 2) at h1pos
    rw [hp1, hq1, hperp1] at h1pos
    have hsqrt : 0 < Real.sqrt (1 - E ^ 2) := by nlinarith [Real.pi_pos]
    have hE : |E| < 1 := (abs_lt_one_iff_sqrt_pos E).mpr hsqrt
    let η₂ : ℝ → ℝ := fun α ↦ Real.cos ((r : ℝ) * α)
    have h2m : AEStronglyMeasurable η₂ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      (by fun_prop : Continuous η₂).aestronglyMeasurable
    have h2s : IntervalIntegrable (fun α ↦ η₂ α ^ 2) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun α ↦ η₂ α ^ 2).intervalIntegrable _ _
    have h2nz : (∫ α in (0 : ℝ)..(2 * Real.pi), η₂ α ^ 2) ≠ 0 := by
      simp_rw [η₂]
      rw [integral_cos_int_mul_sq_two_pi hr]
      exact Real.pi_ne_zero
    have h2pos : 0 < secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) η₂ := hpos η₂ h2m h2s h2nz
    rw [secondVariation_eq_secondVariationL2 E K hr h2m h2s, secondVariationL2_apply] at h2pos
    let f₂ := toCircleL2 η₂ h2m h2s
    have hp2_inner : ⟪f₂, cosModeL2 r⟫_ℝ = 1 / 2 := by
      rw [inner_toCircleL2_cosModeL2]
      have hint : (∫ α in (0 : ℝ)..(2 * Real.pi), η₂ α * Real.cos ((r : ℝ) * α)) = Real.pi := by
        simp_rw [η₂, ← sq]
        exact integral_cos_int_mul_sq_two_pi hr
      rw [hint]
      field_simp [Real.pi_ne_zero]
    have hp2 : modeCoordP r f₂ ^ 2 = 1 / 2 := by
      rw [modeCoordP_def, hp2_inner, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hq2 : modeCoordQ r f₂ = 0 := by
      rw [modeCoordQ_def, inner_toCircleL2_sinModeL2]
      simp_rw [η₂]
      rw [integral_cos_mul_sin_int_two_pi r, mul_zero, mul_zero]
    have hn2 : ‖f₂‖ ^ 2 = 1 / 2 := by
      rw [norm_sq_toCircleL2]
      simp_rw [η₂]
      rw [integral_cos_int_mul_sq_two_pi hr]
      field_simp [Real.pi_ne_zero]
    have hperp2 : ‖modePerp r f₂‖ ^ 2 = 0 := by
      have hdec := circleL2_norm_sq_decomp hr f₂
      rw [hn2, hp2, hq2] at hdec
      linarith
    change 0 < 4 * Real.pi * ((modeCoordP r f₂ ^ 2 + modeCoordQ r f₂ ^ 2) *
      (Real.sqrt (1 - E ^ 2) - K / 2) + Real.sqrt (1 - E ^ 2) * ‖modePerp r f₂‖ ^ 2) at h2pos
    rw [hp2, hq2, hperp2] at h2pos
    have hK : K < 2 * Real.sqrt (1 - E ^ 2) := by nlinarith [Real.pi_pos]
    exact ⟨hE, hK⟩
  · rintro hstab η hη_meas hη_sq hnz
    rw [secondVariation_eq_secondVariationL2 E K hr hη_meas hη_sq]
    refine (secondVariationL2_pos_iff E K hr).mpr hstab _ ?_
    intro h0
    have hnorm := norm_sq_toCircleL2 hη_meas hη_sq
    rw [h0, norm_zero, sq, mul_zero, eq_comm, mul_eq_zero, inv_eq_zero] at hnorm
    rcases hnorm with hpi0 | hint0
    · exact Real.two_pi_pos.ne' hpi0
    · exact hnz hint0

private lemma secondVariation_linearPin_nonneg {E K : ℝ} (hE : |E| < 1)
    (hK : K < 2 * Real.sqrt (1 - E ^ 2)) {m : ℤ} (hm : m ≠ 0) {ξ : ℝ → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ (volume.restrict (Set.Ioc 0 (2 * Real.pi))))
    (hξ_sq : IntervalIntegrable (fun α ↦ ξ α ^ 2) volume 0 (2 * Real.pi)) :
    0 ≤ secondVariation E K (fun α ↦ ((m : ℝ) - 1) * α) ξ := by
  by_cases h0 : (∫ α in (0 : ℝ)..(2 * Real.pi), ξ α ^ 2) = 0
  · rw [secondVariation_eq_secondVariationL2 E K hm hξ_meas hξ_sq, secondVariationL2_apply]
    let f := toCircleL2 ξ hξ_meas hξ_sq
    have hnorm : ‖f‖ ^ 2 = 0 := by
      rw [norm_sq_toCircleL2, h0, mul_zero]
    have hdec := circleL2_norm_sq_decomp hm f
    rw [hnorm] at hdec
    have hp : modeCoordP m f = 0 := by
      nlinarith [sq_nonneg (modeCoordP m f), sq_nonneg (modeCoordQ m f),
        sq_nonneg ‖modePerp m f‖]
    have hq : modeCoordQ m f = 0 := by
      nlinarith [sq_nonneg (modeCoordP m f), sq_nonneg (modeCoordQ m f),
        sq_nonneg ‖modePerp m f‖]
    have hperp : ‖modePerp m f‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (modeCoordP m f), sq_nonneg (modeCoordQ m f),
        sq_nonneg ‖modePerp m f‖]
    change 0 ≤ 4 * Real.pi * ((modeCoordP m f ^ 2 + modeCoordQ m f ^ 2) *
      (Real.sqrt (1 - E ^ 2) - K / 2) + Real.sqrt (1 - E ^ 2) * ‖modePerp m f‖ ^ 2)
    rw [hp, hq, hperp]
    norm_num
  · exact ((secondVariation_linearPin_pos_iff E K hm).mpr ⟨hE, hK⟩ ξ hξ_meas hξ_sq h0).le

/-- Exact positive-definiteness criterion for the two-component second variation
`secondVariationFull` under linear pinning $\Gamma(\alpha) = (r - 1)\alpha$ with
$r \in \mathbb{Z} \setminus \{0, 2\}$. -/
theorem secondVariationFull_linearPin_pos_iff (E K : ℝ) {r : ℤ} (hr0 : r ≠ 0) (hr2 : r ≠ 2) :
    (∀ η ζ : ℝ → ℝ,
        AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) →
        IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) →
        AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) →
        IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi) →
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
            (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) ≠ 0 →
        0 < secondVariationFull E K (fun α ↦ ((r : ℝ) - 1) * α) η ζ) ↔
      |E| < 1 ∧ K < 2 * Real.sqrt (1 - E ^ 2) := by
  constructor
  · intro hpos
    refine (secondVariation_linearPin_pos_iff E K hr0).mp fun η hη_meas hη_sq hnz ↦ ?_
    have hnn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ ↦ sq_nonneg (η α)
    have hsum_nz :
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
          (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) ≠ 0 := by
      intro h0
      apply hnz
      linarith
    have hfull := hpos η η hη_meas hη_sq hη_meas hη_sq hsum_nz
    rwa [secondVariationFull_diag] at hfull
  · rintro ⟨hE, hK⟩ η ζ hη_meas hη_sq hζ_meas hζ_sq hsum_nz
    let μs := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hη_sq_int : Integrable (fun α ↦ η α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hη_sq
    have hζ_sq_int : Integrable (fun α ↦ ζ α ^ 2) μs := integrable_Ioc_of_intervalIntegrable hζ_sq
    have h_sum_meas : AEStronglyMeasurable (fun α ↦ η α + ζ α) μs := hη_meas.add hζ_meas
    have h_diff_meas : AEStronglyMeasurable (fun α ↦ η α - ζ α) μs := hη_meas.sub hζ_meas
    have h_sum_sq : IntervalIntegrable (fun α ↦ (η α + ζ α) ^ 2) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      refine ((hη_sq_int.add hζ_sq_int).const_mul 2).mono' (h_sum_meas.pow 2)
        (Filter.Eventually.of_forall fun α ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (η α - ζ α)]
    have h_diff_sq : IntervalIntegrable (fun α ↦ (η α - ζ α) ^ 2) volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      refine ((hη_sq_int.add hζ_sq_int).const_mul 2).mono' (h_diff_meas.pow 2)
        (Filter.Eventually.of_forall fun α ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (η α + ζ α)]
    have hpar :
        (∫ α in (0 : ℝ)..(2 * Real.pi), (η α + ζ α) ^ 2) +
            (∫ α in (0 : ℝ)..(2 * Real.pi), (η α - ζ α) ^ 2) =
          2 * ((∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
            (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2)) := by
      rw [← intervalIntegral.integral_add h_sum_sq h_diff_sq,
        ← intervalIntegral.integral_add hη_sq hζ_sq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      ring
    have hη_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ ↦ sq_nonneg (η α)
    have hζ_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ ↦ sq_nonneg (ζ α)
    have hsum_pos :
        0 < (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
          (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) :=
      lt_of_le_of_ne (add_nonneg hη_nn hζ_nn) (Ne.symm hsum_nz)
    have hr2' : (2 - r : ℤ) ≠ 0 := sub_ne_zero.mpr hr2.symm
    rw [secondVariationFull_linearPin_int E K r hη_meas hη_sq hζ_meas hζ_sq]
    by_cases hp : (∫ α in (0 : ℝ)..(2 * Real.pi), (η α + ζ α) ^ 2) = 0
    · have hm : (∫ α in (0 : ℝ)..(2 * Real.pi), (η α - ζ α) ^ 2) ≠ 0 := by linarith
      have h1 : 0 ≤ secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) (fun α ↦ η α + ζ α) :=
        secondVariation_linearPin_nonneg hE hK hr0 h_sum_meas h_sum_sq
      have h2 :
          0 < secondVariation E K (fun α ↦ (((2 - r : ℤ) : ℝ) - 1) * α) (fun α ↦ η α - ζ α) :=
        (secondVariation_linearPin_pos_iff E K hr2').mpr ⟨hE, hK⟩ _ h_diff_meas h_diff_sq hm
      linarith
    · have h1 : 0 < secondVariation E K (fun α ↦ ((r : ℝ) - 1) * α) (fun α ↦ η α + ζ α) :=
        (secondVariation_linearPin_pos_iff E K hr0).mpr ⟨hE, hK⟩ _ h_sum_meas h_sum_sq hp
      have h2 :
          0 ≤ secondVariation E K (fun α ↦ (((2 - r : ℤ) : ℝ) - 1) * α) (fun α ↦ η α - ζ α) :=
        secondVariation_linearPin_nonneg hE hK hr2' h_diff_meas h_diff_sq
      linarith

/-- Equivalence between the positive-definiteness condition and the Eq. `(25)` boundary
$|E| < E_c(K) = \sqrt{1 - K^2/4}$ (`revision-clean.tex:295`) for nonnegative coupling $K \ge 0$. -/
theorem stability_boundary_iff_criticalDriving (E : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    (|E| < 1 ∧ K < 2 * Real.sqrt (1 - E ^ 2)) ↔ |E| < criticalDriving K := by
  rw [criticalDriving_apply]
  constructor
  · rintro ⟨hE, hlt⟩
    have hK2 : K / 2 < Real.sqrt (1 - E ^ 2) := by linarith
    have hE2 : 1 - E ^ 2 > 0 := by
      have hsq : E ^ 2 < 1 := by nlinarith [abs_lt.mp hE]
      linarith
    have hsq1 : (K / 2) ^ 2 < Real.sqrt (1 - E ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hK2 (by positivity) (by norm_num)
    rw [Real.sq_sqrt hE2.le] at hsq1
    have hrad : E ^ 2 < 1 - K ^ 2 / 4 := by linarith
    have habs_sq : |E| ^ 2 < 1 - K ^ 2 / 4 := by simpa [sq_abs] using hrad
    have hsqrt_pos : 0 < 1 - K ^ 2 / 4 := lt_of_le_of_lt (sq_nonneg _) habs_sq
    rw [← Real.sqrt_sq (abs_nonneg E)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) habs_sq
  · intro hE
    have hpos : 0 < Real.sqrt (1 - K ^ 2 / 4) := lt_of_le_of_lt (abs_nonneg E) hE
    have hrad_pos : 0 < 1 - K ^ 2 / 4 := Real.sqrt_pos.mp hpos
    have hle1 : Real.sqrt (1 - K ^ 2 / 4) ≤ 1 := by
      have hsq : Real.sqrt (1 - K ^ 2 / 4) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      simpa using hsq
    have hE1 : |E| < 1 := lt_of_lt_of_le hE hle1
    have hsq : |E| ^ 2 < Real.sqrt (1 - K ^ 2 / 4) ^ 2 :=
      pow_lt_pow_left₀ hE (abs_nonneg E) (by norm_num)
    rw [sq_abs, Real.sq_sqrt hrad_pos.le] at hsq
    have hK4 : (K / 2) ^ 2 < 1 - E ^ 2 := by linarith
    have hE2_nn : 0 ≤ 1 - E ^ 2 := by nlinarith [abs_lt.mp hE1]
    have hK2 : K / 2 < Real.sqrt (1 - E ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ K / 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hK4
    exact ⟨hE1, by linarith⟩

/-- For nonpositive coupling $K \le 0$, the pinned async stability domain coincides with the entire
existence strip $|E| < 1$ (Fig. 5, `revision-clean.tex:333-340`). -/
theorem stability_boundary_nonpos_coupling (E : ℝ) {K : ℝ} (hK : K ≤ 0) :
    (|E| < 1 ∧ K < 2 * Real.sqrt (1 - E ^ 2)) ↔ |E| < 1 := by
  constructor
  · exact And.left
  · intro hE
    have hsqrt : 0 < Real.sqrt (1 - E ^ 2) := (abs_lt_one_iff_sqrt_pos E).mp hE
    exact ⟨hE, by linarith⟩

/-- At zero driving $E = 0$, the stability criterion reduces to $K < K_c = 2$
(`revision-clean.tex:297`). -/
theorem stability_boundary_at_zero_driving (K : ℝ) :
    (|(0 : ℝ)| < 1 ∧ K < 2 * Real.sqrt (1 - (0 : ℝ) ^ 2)) ↔ K < 2 := by
  norm_num

/-- At zero driving $E = 0$, `secondVariation` under linear pinning ($r \neq 0$) is positive
definite if and only if $K < K_c = 2$ (`revision-clean.tex:297`). -/
theorem secondVariation_linearPin_pos_at_zero_driving_iff (K : ℝ) {r : ℤ} (hr : r ≠ 0) :
    (∀ η : ℝ → ℝ,
        AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) →
        IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) →
        (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) ≠ 0 →
        0 < secondVariation 0 K (fun α ↦ ((r : ℝ) - 1) * α) η) ↔
      K < 2 := by
  rw [secondVariation_linearPin_pos_iff 0 K hr, stability_boundary_at_zero_driving]

/-! ### 3. Literal Eq. (13) Instability Witness and Joint Non-Vacuity Witness -/

/-- Counterexample showing the literal Eq. `(13)` potential (`revision-clean.tex:229`) falsely
predicts instability inside the genuinely stable pinned async regime: at $E = 0$, $K = 3/2$,
$r = 3$ ($\Gamma(\alpha) = 2\alpha$), $(E, K)$ satisfies $|E| < E_c(K)$ and
`secondVariation 0 (3/2) Γ η > 0`, while `secondVariationLiteral 0 (3/2) Γ η = -π < 0` for
$\eta(\alpha) = \cos(3\alpha)$. -/
theorem secondVariationLiteral_unstable_inside_stable_regime :
    let Γ : ℝ → ℝ := fun α ↦ ((3 : ℤ) - 1 : ℝ) * α
    let η : ℝ → ℝ := fun α ↦ Real.cos (((3 : ℤ) : ℝ) * α)
    (0 : ℝ) < criticalDriving (3 / 2) ∧
      (|(0 : ℝ)| < 1 ∧ (3 / 2 : ℝ) < 2 * Real.sqrt (1 - (0 : ℝ) ^ 2)) ∧
      0 < secondVariation 0 (3 / 2) Γ η ∧
      secondVariationLiteral 0 (3 / 2) Γ η = -Real.pi ∧
      secondVariationLiteral 0 (3 / 2) Γ η < 0 := by
  intro Γ η
  have hcrit : (0 : ℝ) < criticalDriving (3 / 2) := by
    rw [criticalDriving_apply, Real.sqrt_pos]
    norm_num
  have hstab : |(0 : ℝ)| < 1 ∧ (3 / 2 : ℝ) < 2 * Real.sqrt (1 - (0 : ℝ) ^ 2) := by norm_num
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (by fun_prop : Continuous η).aestronglyMeasurable
  have hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun α ↦ η α ^ 2).intervalIntegrable _ _
  have hr : (3 : ℤ) ≠ 0 := by norm_num
  let f := toCircleL2 η hη_meas hη_sq
  have hp_inner : ⟪f, cosModeL2 3⟫_ℝ = 1 / 2 := by
    rw [inner_toCircleL2_cosModeL2]
    have hint : (∫ α in (0 : ℝ)..(2 * Real.pi), η α * Real.cos (((3 : ℤ) : ℝ) * α)) = Real.pi := by
      simp_rw [η, ← sq]
      exact integral_cos_int_mul_sq_two_pi hr
    rw [hint]
    field_simp [Real.pi_ne_zero]
  have hp2 : modeCoordP 3 f ^ 2 = 1 / 2 := by
    rw [modeCoordP_def, hp_inner, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hq : modeCoordQ 3 f = 0 := by
    rw [modeCoordQ_def, inner_toCircleL2_sinModeL2]
    simp_rw [η]
    rw [integral_cos_mul_sin_int_two_pi 3, mul_zero, mul_zero]
  have hn : ‖f‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_toCircleL2]
    simp_rw [η]
    rw [integral_cos_int_mul_sq_two_pi hr]
    field_simp [Real.pi_ne_zero]
  have hperp : ‖modePerp 3 f‖ ^ 2 = 0 := by
    have hdec := circleL2_norm_sq_decomp hr f
    rw [hn, hp2, hq] at hdec
    linarith
  have hpos : 0 < secondVariation 0 (3 / 2) Γ η := by
    rw [secondVariation_eq_secondVariationL2 0 (3 / 2) hr hη_meas hη_sq, secondVariationL2_apply]
    change 0 < 4 * Real.pi * ((modeCoordP 3 f ^ 2 + modeCoordQ 3 f ^ 2) *
      (Real.sqrt (1 - (0 : ℝ) ^ 2) - (3 / 2) / 2) +
      Real.sqrt (1 - (0 : ℝ) ^ 2) * ‖modePerp 3 f‖ ^ 2)
    rw [hp2, hq, hperp]
    norm_num [Real.pi_pos]
  have hlit : secondVariationLiteral 0 (3 / 2) Γ η = -Real.pi := by
    rw [secondVariationLiteral_eq_secondVariation,
      secondVariation_eq_secondVariationL2 0 (2 * (3 / 2)) hr hη_meas hη_sq,
      secondVariationL2_apply]
    change 4 * Real.pi * ((modeCoordP 3 f ^ 2 + modeCoordQ 3 f ^ 2) *
      (Real.sqrt (1 - (0 : ℝ) ^ 2) - (2 * (3 / 2)) / 2) +
      Real.sqrt (1 - (0 : ℝ) ^ 2) * ‖modePerp 3 f‖ ^ 2) = -Real.pi
    rw [hp2, hq, hperp]
    norm_num
    ring
  refine ⟨hcrit, hstab, hpos, hlit, ?_⟩
  rw [hlit]
  linarith [Real.pi_pos]

/-- Joint non-vacuity witness connecting the continuum fixed point, order parameters, gradient-flow
first variation, second derivative, diagonalization, and two-component stability boundary at the
non-degenerate parameters $E = 1/2$, $K = 1$, linear pinning $\Gamma(\alpha) = 2\alpha$ ($r = 3$),
and perturbations $\eta(\alpha) = \cos\alpha$, $\zeta(\alpha) = \sin\alpha$. -/
theorem pinned_async_stability_joint_witness :
    let E : ℝ := 1 / 2
    let K : ℝ := 1
    let Γ : ℝ → ℝ := fun α ↦ ((3 : ℤ) - 1 : ℝ) * α
    let x : ℝ → ℝ := asyncFixedX E
    let θ : ℝ → ℝ := asyncFixedTheta E Γ
    let η : ℝ → ℝ := Real.cos
    let ζ : ℝ → ℝ := Real.sin
    contOrderParamPlus x θ = 0 ∧
      contOrderParamMinus x θ = 0 ∧
      (∀ α, contXVel E K x θ α = 0) ∧
      (∀ α, contThetaVel E K Γ x θ α = 0) ∧
      HasDerivAt (perturbedPot E K Γ η) 0 0 ∧
      deriv (deriv (perturbedPot E K Γ η)) 0 = secondVariation E K Γ η ∧
      deriv (deriv (perturbedPot2 E K Γ η ζ)) 0 = secondVariationFull E K Γ η ζ ∧
      |E| < criticalDriving K ∧
      0 < secondVariation E K Γ η ∧
      0 < secondVariationFull E K Γ η ζ := by
  intro E K Γ x θ η ζ
  have hE : |E| ≤ 1 := by norm_num [E]
  have hE_lt : |E| < 1 := by norm_num [E]
  have hK_lt : K < 2 * Real.sqrt (1 - E ^ 2) := by
    have h34 : (1 / 2 : ℝ) < Real.sqrt (3 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have heq : (1 - E ^ 2 : ℝ) = 3 / 4 := by norm_num [E]
    dsimp only [K]
    rw [heq]
    linarith
  have hΓ : IntervalIntegrable Γ volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous Γ).intervalIntegrable _ _
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    Real.continuous_cos.aestronglyMeasurable
  have hη_sq : IntervalIntegrable (fun α ↦ η α ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hζ_meas : AEStronglyMeasurable ζ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    Real.continuous_sin.aestronglyMeasurable
  have hζ_sq : IntervalIntegrable (fun α ↦ ζ α ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hη_nz : (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) ≠ 0 := by
    have hcos := integral_cos_int_mul_sq_two_pi (r := 1) one_ne_zero
    simp only [Int.cast_one, one_mul] at hcos
    rw [show η = Real.cos from rfl, hcos]
    exact Real.pi_ne_zero
  have hζ_nz : (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) ≠ 0 := by
    have hsin := integral_sin_int_mul_sq_two_pi (r := 1) one_ne_zero
    simp only [Int.cast_one, one_mul] at hsin
    rw [show ζ = Real.sin from rfl, hsin]
    exact Real.pi_ne_zero
  have hsum_nz :
      (∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2) +
        (∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2) ≠ 0 := by
    have hη_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), η α ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ ↦ sq_nonneg (η α)
    have hζ_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * Real.pi), ζ α ^ 2 :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun α _ ↦ sq_nonneg (ζ α)
    intro h0
    apply hη_nz
    linarith
  refine ⟨contOrderParamPlus_asyncFixed_linearPin E (by norm_num : (3 : ℤ) ≠ 0),
    contOrderParamMinus_asyncFixed_linearPin E (by norm_num : (3 : ℤ) ≠ 2),
    fun α ↦ contXVel_asyncFixed_linearPin K hE 3 α,
    fun α ↦ contThetaVel_asyncFixed_linearPin K hE 3 α,
    perturbedPot_hasDerivAt_zero_of_linearPin K 3 hE hη_meas hη_sq,
    perturbedPot_iteratedDeriv_two_zero E K hΓ hη_meas hη_sq,
    perturbedPot2_iteratedDeriv_two_zero E K hΓ hη_meas hη_sq hζ_meas hζ_sq,
    (stability_boundary_iff_criticalDriving E (by norm_num : (0 : ℝ) ≤ K)).mp ⟨hE_lt, hK_lt⟩,
    (secondVariation_linearPin_pos_iff E K (by norm_num : (3 : ℤ) ≠ 0)).mpr
      ⟨hE_lt, hK_lt⟩ η hη_meas hη_sq hη_nz,
    (secondVariationFull_linearPin_pos_iff E K (by norm_num : (3 : ℤ) ≠ 0)
      (by norm_num : (3 : ℤ) ≠ 2)).mpr ⟨hE_lt, hK_lt⟩ η ζ hη_meas hη_sq hζ_meas hζ_sq hsum_nz⟩

end Papers.arxiv_2312_07014
