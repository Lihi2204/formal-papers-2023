module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2308_07563.AveragingKernels

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# One-Dimensional Periodic Cell Problem and Resonance Expansion

This module formalizes the one-dimensional periodic elliptic cell problem, the exact and
oversampled/mismatched harmonic averages, the symmetric-interval reduction to even reciprocal
conductivities, the convergent geometric-series expansion of the cell resonance error, the
smoothed harmonic average $S^\varepsilon(\eta)$, the uniform series-integral interchange on
$[\eta, 2\eta]$, and the
iterated integration-by-parts antiderivative identity behind `\eqref{eq:third_bound}`.

## Main declarations

* `Papers.arxiv_2308_07563.IsOneDimConductivity`: continuous $1$-periodic coercive conductivity
  $0 < \lambda < a(s) < \Lambda$.
* `Papers.arxiv_2308_07563.IsOneDimCellCorrector`: 1D periodic mean-zero elliptic cell corrector
  on $[-\varepsilon/2, \varepsilon/2]$.
* `Papers.arxiv_2308_07563.trueHarmonicAvg`: homogenized harmonic average $\overline{a}$.
* `Papers.arxiv_2308_07563.centeredHarmonicAvg`, `Papers.arxiv_2308_07563.incorrectHarmonicAvg`:
  centered and uncentered cell harmonic averages.
* `Papers.arxiv_2308_07563.incorrect_harmonic_avg_expansion`: geometric series expansion of
  $\rho^\varepsilon(\eta)$.
* `Papers.arxiv_2308_07563.smoothedHarmonicAvg`: smoothed harmonic average $S^\varepsilon(\eta)$.
* `Papers.arxiv_2308_07563.integral_pow_mul_rpow_ibp`: closed-form antiderivative of
  $t^n \alpha^t$.

## Source correspondence

* `one_d_error.tex` lines 1--60 (`arXiv:2308.07563v1`): `IsOneDimConductivity`,
  `IsOneDimCellCorrector`, `existsUnique_oneDimCellCorrector`, `trueHarmonicAvg`,
  `centeredHarmonicAvg`, `evenHarmonicSymmetrization`, `incorrectHarmonicAvg`,
  `centeredHarmonicAvg_eq_even_incorrectHarmonicAvg`, `unsmoothed_harmonic_avg_error_bound`.
* `one_d_error.tex`, `\label{eq:main_decomposition}`
  (`arXiv:2308.07563v1`): `invFluctuationNorm`, `invFluctuationPrimitive`,
  `incorrect_harmonic_avg_expansion`.
* `one_d_error.tex`, `\label{eq:third_bound}`
  (`arXiv:2308.07563v1`): `smoothedHarmonicAvg`, `weighted_harmonic_avg_series`,
  `integral_pow_mul_rpow_ibp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07563

open MeasureTheory Set Function Filter intervalIntegral
open scoped Topology

/-! ### 1D periodic conductivity and cell problem -/

/-- Standing 1D conductivity assumptions (`one_d_error.tex`, lines 1--5): $a : \mathbb{R} \to
\mathbb{R}$ is continuous, $1$-periodic, and satisfies $0 < \lambda < a(s) < \Lambda$ for all
$s \in \mathbb{R}$. -/
def IsOneDimConductivity (a : ℝ → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧ lam < Lam ∧ Continuous a ∧ Periodic a 1 ∧ ∀ s : ℝ, lam < a s ∧ a s < Lam

theorem isOneDimConductivity_def (a : ℝ → ℝ) (lam Lam : ℝ) :
    IsOneDimConductivity a lam Lam ↔
      0 < lam ∧ lam < Lam ∧ Continuous a ∧ Periodic a 1 ∧ ∀ s : ℝ, lam < a s ∧ a s < Lam := by
  rfl

theorem IsOneDimConductivity.continuous {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : Continuous a :=
  ha.2.2.1

theorem IsOneDimConductivity.periodic {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : Periodic a 1 :=
  ha.2.2.2.1

theorem IsOneDimConductivity.pos {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (s : ℝ) : 0 < a s :=
  ha.1.trans (ha.2.2.2.2 s).1

theorem IsOneDimConductivity.continuous_inv {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : Continuous (fun s ↦ (a s)⁻¹) :=
  ha.continuous.inv₀ (fun s ↦ (ha.pos s).ne')

theorem IsOneDimConductivity.periodic_inv {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : Periodic (fun s ↦ (a s)⁻¹) 1 :=
  fun s ↦ by simp [ha.periodic s]

/-- Rescaled coefficient $a^\varepsilon(x) := a(x / \varepsilon)$ (`one_d_error.tex`, line 16). -/
noncomputable def rescaledCoeff (a : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  a (x / ε)

@[simp]
theorem rescaledCoeff_apply (a : ℝ → ℝ) (ε x : ℝ) :
    rescaledCoeff a ε x = a (x / ε) := by rfl

/-- True 1D homogenized harmonic average $\overline{a} := \left(\int_0^1 a(s)^{-1}\,ds\right)^{-1}$
(`one_d_error.tex`). -/
noncomputable def trueHarmonicAvg (a : ℝ → ℝ) : ℝ :=
  (unitPeriodMean (fun s ↦ (a s)⁻¹))⁻¹

theorem trueHarmonicAvg_def (a : ℝ → ℝ) :
    trueHarmonicAvg a = (unitPeriodMean (fun s ↦ (a s)⁻¹))⁻¹ := by rfl

/-- Strict coercivity bounds $\lambda < \overline{a} < \Lambda$ for the harmonic average. -/
theorem trueHarmonicAvg_bounds {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) :
    lam < trueHarmonicAvg a ∧ trueHarmonicAvg a < Lam := by
  rcases ha with ⟨hlam0, hlamLam, ha_cont, _, hbounds⟩
  have hLam0 : 0 < Lam := hlam0.trans hlamLam
  let b : ℝ → ℝ := fun s ↦ (a s)⁻¹
  have hb_cont : Continuous b := ha_cont.inv₀ (fun s ↦ (hlam0.trans (hbounds s).1).ne')
  have hlow : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < b s - Lam⁻¹ := by
    intro s _
    exact sub_pos.mpr (inv_strictAnti₀ (hlam0.trans (hbounds s).1) (hbounds s).2)
  have hhigh : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < lam⁻¹ - b s := by
    intro s _
    exact sub_pos.mpr (inv_strictAnti₀ hlam0 (hbounds s).1)
  have hint_low : 0 < ∫ s in (0 : ℝ)..1, (b s - Lam⁻¹) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hb_cont.sub continuous_const).intervalIntegrable 0 1) hlow zero_lt_one
  have hint_high : 0 < ∫ s in (0 : ℝ)..1, (lam⁻¹ - b s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_const.sub hb_cont).intervalIntegrable 0 1) hhigh zero_lt_one
  rw [intervalIntegral.integral_sub (hb_cont.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_low
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hb_cont.intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint_high
  have hmb_gt : Lam⁻¹ < unitPeriodMean b := by
    rw [unitPeriodMean_def]; linarith
  have hmb_lt : unitPeriodMean b < lam⁻¹ := by
    rw [unitPeriodMean_def]; linarith
  have hmb_pos : 0 < unitPeriodMean b := (inv_pos.mpr hLam0).trans hmb_gt
  rw [trueHarmonicAvg_def]
  exact ⟨by simpa using inv_strictAnti₀ hmb_pos hmb_lt,
    by simpa using inv_strictAnti₀ (inv_pos.mpr hLam0) hmb_gt⟩

theorem trueHarmonicAvg_pos {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : 0 < trueHarmonicAvg a :=
  ha.1.trans (trueHarmonicAvg_bounds ha).1

/-- Rescaled cell representation
$\overline{a} = \left(\frac{1}{\varepsilon}\int_{-\varepsilon/2}^{\varepsilon/2}
\frac{1}{a^\varepsilon(s)}\,ds\right)^{-1}$ (`one_d_error.tex`). -/
theorem trueHarmonicAvg_eq_rescaled {a : ℝ → ℝ} {lam Lam ε : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hε : 0 < ε) :
    trueHarmonicAvg a =
      ((1 / ε) * ∫ s in (-ε / 2)..(ε / 2), (rescaledCoeff a ε s)⁻¹)⁻¹ := by
  simp only [rescaledCoeff_apply]
  have hsub := intervalIntegral.integral_comp_div (a := -ε / 2) (b := ε / 2)
    (fun u ↦ (a u)⁻¹) hε.ne'
  have h1 : -ε / 2 / ε = -1 / 2 := by field_simp [hε.ne']
  have h2 : ε / 2 / ε = 1 / 2 := by field_simp [hε.ne']
  rw [h1, h2, smul_eq_mul] at hsub
  have hper := ha.periodic_inv.intervalIntegral_add_eq (-1 / 2) 0
  have h3 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [h3, zero_add] at hper
  rw [hsub, hper, ← unitPeriodMean_def, trueHarmonicAvg_def]
  congr 1
  field_simp [hε.ne']

/-- Solution predicate for the rescaled 1D periodic mean-zero elliptic cell problem
$-\frac{d}{dx}\left(a^\varepsilon(x)\frac{d\chi}{dx}(x)\right) = \frac{d}{dx}a^\varepsilon(x)$ on
$[-\varepsilon/2, \varepsilon/2]$, formulated in flux form $\frac{d}{dx}\left(a^\varepsilon(x)
(1 + \chi'(x))\right) = 0$ so it applies to every continuous conductivity $a$
(`one_d_error.tex`). -/
def IsOneDimCellCorrector (a : ℝ → ℝ) (ε : ℝ) (χ : ℝ → ℝ) : Prop :=
  0 < ε ∧ ContDiff ℝ 1 χ ∧ Periodic χ ε ∧
    (∫ x in (-ε / 2)..(ε / 2), χ x = 0) ∧
    ∀ x : ℝ, HasDerivAt (fun y ↦ rescaledCoeff a ε y * (1 + deriv χ y)) 0 x

theorem isOneDimCellCorrector_def (a : ℝ → ℝ) (ε : ℝ) (χ : ℝ → ℝ) :
    IsOneDimCellCorrector a ε χ ↔
      0 < ε ∧ ContDiff ℝ 1 χ ∧ Periodic χ ε ∧
        (∫ x in (-ε / 2)..(ε / 2), χ x = 0) ∧
        ∀ x : ℝ, HasDerivAt (fun y ↦ rescaledCoeff a ε y * (1 + deriv χ y)) 0 x := by
  rfl

/-- Existence, uniqueness, and homogenized-flux formula for the 1D periodic cell problem
`\eqref{eq:1d_true_cell_problem}`: there exists a unique $C^1$ $\varepsilon$-periodic mean-zero
corrector $\chi$, and its cell-averaged homogenized flux equals `trueHarmonicAvg a`. -/
theorem existsUnique_oneDimCellCorrector {a : ℝ → ℝ} {lam Lam ε : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hε : 0 < ε) :
    (∃! χ : ℝ → ℝ, IsOneDimCellCorrector a ε χ) ∧
      ∀ χ : ℝ → ℝ, IsOneDimCellCorrector a ε χ →
        (1 / ε) * (∫ x in (-ε / 2)..(ε / 2), rescaledCoeff a ε x * (1 + deriv χ x)) =
          trueHarmonicAvg a := by
  let b : ℝ → ℝ := fun s ↦ (a s)⁻¹
  have hb_cont : Continuous b := ha.continuous_inv
  have hb_per : Periodic b 1 := ha.periodic_inv
  have habar_pos : 0 < trueHarmonicAvg a := trueHarmonicAvg_pos ha
  let w : ℝ → ℝ := fun y ↦ trueHarmonicAvg a * b (y / ε) - 1
  have hw_cont : Continuous w :=
    (continuous_const.mul (hb_cont.comp (continuous_id.div_const ε))).sub continuous_const
  have hw_per : Periodic w ε := by
    intro y
    have hdiv : (y + ε) / ε = y / ε + 1 := by field_simp [hε.ne']
    simp [w, hdiv, hb_per (y / ε)]
  have hw_int_zero : ∫ y in (0 : ℝ)..ε, w y = 0 := by
    have hw1_int : IntervalIntegrable (fun y ↦ trueHarmonicAvg a * b (y / ε)) volume 0 ε :=
      (continuous_const.mul (hb_cont.comp (continuous_id.div_const ε))).intervalIntegrable 0 ε
    dsimp only [w]
    rw [intervalIntegral.integral_sub hw1_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
    have hsub := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := ε) b hε.ne'
    rw [zero_div, div_self hε.ne', smul_eq_mul, ← unitPeriodMean_def] at hsub
    have hmb_ne : unitPeriodMean b ≠ 0 := by
      intro h0
      rw [trueHarmonicAvg_def, h0, inv_zero] at habar_pos
      exact lt_irrefl 0 habar_pos
    rw [hsub, trueHarmonicAvg_def, ← mul_assoc, mul_comm (unitPeriodMean b)⁻¹, mul_assoc,
      inv_mul_cancel₀ hmb_ne, mul_one, sub_self]
  let P₀ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, w y
  have hP₀_deriv : ∀ x : ℝ, HasDerivAt P₀ (w x) x := fun x ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hw_cont.intervalIntegrable 0 x)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hw_cont.continuousAt).hasDerivAt
  have hP₀_cont : Continuous P₀ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hP₀_deriv x).continuousAt
  have hP₀_per : Periodic P₀ ε := by
    intro x
    dsimp only [P₀]
    rw [hw_per.intervalIntegral_add_eq_add 0 x (fun c d ↦ hw_cont.intervalIntegrable c d),
      zero_add, hw_int_zero, add_zero]
  let c₀ : ℝ := -(1 / ε) * ∫ x in (-ε / 2)..(ε / 2), P₀ x
  let χ₀ : ℝ → ℝ := fun x ↦ P₀ x + c₀
  have hχ₀_deriv : ∀ x : ℝ, HasDerivAt χ₀ (w x) x := fun x ↦ (hP₀_deriv x).add_const c₀
  have hχ₀_cd : ContDiff ℝ 1 χ₀ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hχ₀_deriv x).differentiableAt, ?_⟩
    have hd : deriv χ₀ = w := funext fun x ↦ (hχ₀_deriv x).deriv
    rwa [hd]
  have hχ₀_per : Periodic χ₀ ε := fun x ↦ by simp [χ₀, hP₀_per x]
  have hχ₀_mean : ∫ x in (-ε / 2)..(ε / 2), χ₀ x = 0 := by
    dsimp only [χ₀]
    rw [intervalIntegral.integral_add (hP₀_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [c₀]
    field_simp [hε.ne']
    ring
  have hχ₀_flux : ∀ x : ℝ, HasDerivAt (fun y ↦ rescaledCoeff a ε y * (1 + deriv χ₀ y)) 0 x := by
    have hconst : (fun y ↦ rescaledCoeff a ε y * (1 + deriv χ₀ y)) = fun _ ↦ trueHarmonicAvg a := by
      ext y
      rw [(hχ₀_deriv y).deriv]
      dsimp only [rescaledCoeff, w, b]
      have hay : a (y / ε) ≠ 0 := (ha.pos (y / ε)).ne'
      field_simp [hay]
      ring
    rw [hconst]
    exact fun x ↦ hasDerivAt_const x (trueHarmonicAvg a)
  have hχ₀_sol : IsOneDimCellCorrector a ε χ₀ := ⟨hε, hχ₀_cd, hχ₀_per, hχ₀_mean, hχ₀_flux⟩
  have hflux_val : ∀ χ : ℝ → ℝ, IsOneDimCellCorrector a ε χ →
      ∀ x : ℝ, rescaledCoeff a ε x * (1 + deriv χ x) = trueHarmonicAvg a := by
    intro χ ⟨_, hcd, hper, _, hfl⟩
    let F : ℝ → ℝ := fun y ↦ rescaledCoeff a ε y * (1 + deriv χ y)
    have hF_const : ∀ y : ℝ, F y = F 0 :=
      fun y ↦ is_const_of_deriv_eq_zero (fun z ↦ (hfl z).differentiableAt)
        (fun z ↦ (hfl z).deriv) y 0
    have hχ_deriv : ∀ y : ℝ, HasDerivAt χ (F 0 * (a (y / ε))⁻¹ - 1) y := by
      intro y
      have hd : HasDerivAt χ (deriv χ y) y := (hcd.differentiable one_ne_zero y).hasDerivAt
      have hFy : a (y / ε) * (1 + deriv χ y) = F 0 := hF_const y
      have hay : a (y / ε) ≠ 0 := (ha.pos (y / ε)).ne'
      have hval : deriv χ y = F 0 * (a (y / ε))⁻¹ - 1 := by
        have h1 : 1 + deriv χ y = F 0 * (a (y / ε))⁻¹ := by
          calc 1 + deriv χ y = (a (y / ε))⁻¹ * (a (y / ε) * (1 + deriv χ y)) := by field_simp [hay]
            _ = F 0 * (a (y / ε))⁻¹ := by rw [hFy]; ring
        linarith
      rwa [hval] at hd
    have hint_cont : Continuous (fun y ↦ F 0 * (a (y / ε))⁻¹ - 1) :=
      (continuous_const.mul (hb_cont.comp (continuous_id.div_const ε))).sub continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := ε) (fun y _ ↦ hχ_deriv y) (hint_cont.intervalIntegrable 0 ε)
    have hper0 : χ ε - χ 0 = 0 := by
      have hp := hper 0; rw [zero_add] at hp; linarith
    rw [hper0] at hftc
    have hf1_int : IntervalIntegrable (fun y ↦ F 0 * (a (y / ε))⁻¹) volume 0 ε :=
      (continuous_const.mul (hb_cont.comp (continuous_id.div_const ε))).intervalIntegrable 0 ε
    rw [intervalIntegral.integral_sub hf1_int
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hftc
    have hsub := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := ε) b hε.ne'
    rw [zero_div, div_self hε.ne', smul_eq_mul, ← unitPeriodMean_def] at hsub
    dsimp only [b] at hsub
    rw [hsub] at hftc
    have hmb_ne : unitPeriodMean b ≠ 0 := by
      intro h0
      rw [trueHarmonicAvg_def, h0, inv_zero] at habar_pos
      exact lt_irrefl 0 habar_pos
    have hF0 : F 0 = trueHarmonicAvg a := by
      rw [trueHarmonicAvg_def]
      apply eq_inv_of_mul_eq_one_left
      have h1 : F 0 * (ε * unitPeriodMean b) = ε := sub_eq_zero.mp hftc
      calc F 0 * unitPeriodMean b = (F 0 * (ε * unitPeriodMean b)) / ε := by field_simp [hε.ne']
        _ = 1 := by rw [h1, div_self hε.ne']
    intro x
    exact (hF_const x).trans hF0
  refine ⟨⟨χ₀, hχ₀_sol, ?_⟩, ?_⟩
  · intro χ hχ
    have hdiff_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ χ y - χ₀ y) 0 x := by
      intro x
      have hd1 : HasDerivAt χ (deriv χ x) x := (hχ.2.1.differentiable one_ne_zero x).hasDerivAt
      have hd2 : HasDerivAt χ₀ (deriv χ₀ x) x := (hχ₀_cd.differentiable one_ne_zero x).hasDerivAt
      have hf1 := hflux_val χ hχ x
      have hf2 := hflux_val χ₀ hχ₀_sol x
      have hay : rescaledCoeff a ε x ≠ 0 := (ha.pos (x / ε)).ne'
      have hdeq : deriv χ x = deriv χ₀ x := by
        have h1 : 1 + deriv χ x = 1 + deriv χ₀ x := mul_left_cancel₀ hay (hf1.trans hf2.symm)
        linarith
      exact (hd1.sub hd2).congr_deriv (by rw [hdeq, sub_self])
    have hconst_diff : ∀ x : ℝ, χ x - χ₀ x = χ 0 - χ₀ 0 :=
      fun x ↦ is_const_of_deriv_eq_zero (fun z ↦ (hdiff_deriv z).differentiableAt)
        (fun z ↦ (hdiff_deriv z).deriv) x 0
    have hint_diff : ∫ x in (-ε / 2)..(ε / 2), (χ x - χ₀ x) = 0 := by
      rw [intervalIntegral.integral_sub (hχ.2.1.continuous.intervalIntegrable _ _)
        (hχ₀_cd.continuous.intervalIntegrable _ _), hχ.2.2.2.1, hχ₀_mean, sub_zero]
    have hconst_int : (∫ x in (-ε / 2)..(ε / 2), (χ x - χ₀ x)) = ε * (χ 0 - χ₀ 0) := by
      have heq : (fun x ↦ χ x - χ₀ x) = fun _ ↦ χ 0 - χ₀ 0 := funext hconst_diff
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hc0_eq : χ 0 - χ₀ 0 = 0 := by
      rw [hint_diff] at hconst_int
      exact (mul_eq_zero.mp hconst_int.symm).resolve_left hε.ne'
    ext x
    linarith [hconst_diff x, hc0_eq]
  · intro χ hχ
    have hfn : (fun x ↦ rescaledCoeff a ε x * (1 + deriv χ x)) = fun _ ↦ trueHarmonicAvg a :=
      funext (hflux_val χ hχ)
    rw [hfn, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hε.ne']
    ring

/-! ### Centered and uncentered harmonic averages -/

/-- Centered cell harmonic average
$\left(\frac{1}{\eta}\int_{-\eta/2}^{\eta/2} \frac{1}{a^\varepsilon(s)}\,ds\right)^{-1}$ on
$I_\eta = [-\eta/2, \eta/2]$ (`one_d_error.tex`). -/
noncomputable def centeredHarmonicAvg (a : ℝ → ℝ) (ε η : ℝ) : ℝ :=
  ((1 / η) * ∫ s in (-η / 2)..(η / 2), (rescaledCoeff a ε s)⁻¹)⁻¹

theorem centeredHarmonicAvg_def (a : ℝ → ℝ) (ε η : ℝ) :
    centeredHarmonicAvg a ε η =
      ((1 / η) * ∫ s in (-η / 2)..(η / 2), (rescaledCoeff a ε s)⁻¹)⁻¹ := by rfl

/-- Harmonic-even symmetrization $a_{\mathrm{even}}(s) := \left(\frac{1}{2}(a(s)^{-1} +
a(-s)^{-1})\right)^{-1}$ whose reciprocal is $b_{\mathrm{even}}(s)$ (`one_d_error.tex`,
lines 28--32). -/
noncomputable def evenHarmonicSymmetrization (a : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ((a s)⁻¹ + (a (-s))⁻¹))⁻¹

theorem evenHarmonicSymmetrization_def (a : ℝ → ℝ) (s : ℝ) :
    evenHarmonicSymmetrization a s = ((1 / 2 : ℝ) * ((a s)⁻¹ + (a (-s))⁻¹))⁻¹ := by rfl

/-- Uncentered "incorrect" harmonic average
$\rho^\varepsilon(\eta) := \left(\frac{\varepsilon}{\eta}\int_0^{\eta/\varepsilon}
\frac{1}{a(s)}\,ds\right)^{-1}$ (`one_d_error.tex`). -/
noncomputable def incorrectHarmonicAvg (a : ℝ → ℝ) (ε η : ℝ) : ℝ :=
  ((ε / η) * ∫ s in (0 : ℝ)..(η / ε), (a s)⁻¹)⁻¹

theorem incorrectHarmonicAvg_def (a : ℝ → ℝ) (ε η : ℝ) :
    incorrectHarmonicAvg a ε η = ((ε / η) * ∫ s in (0 : ℝ)..(η / ε), (a s)⁻¹)⁻¹ := by rfl

/-- Unscaled integral representation
$\rho^\varepsilon(\eta) =
\left(\frac{1}{\eta}\int_0^\eta \frac{1}{a^\varepsilon(x)}\,dx\right)^{-1}$
for $\varepsilon > 0$. -/
theorem incorrectHarmonicAvg_eq_rescaled (a : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (η : ℝ) :
    incorrectHarmonicAvg a ε η =
      ((1 / η) * ∫ x in (0 : ℝ)..η, (rescaledCoeff a ε x)⁻¹)⁻¹ := by
  rw [incorrectHarmonicAvg_def]
  simp only [rescaledCoeff_apply]
  have hsub := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := η)
    (fun s ↦ (a s)⁻¹) hε.ne'
  rw [zero_div, smul_eq_mul] at hsub
  rw [hsub]
  congr 1
  ring

/-- Symmetry reduction (`one_d_error.tex`, lines 25--33): `evenHarmonicSymmetrization a` preserves
`IsOneDimConductivity`, is even, has the same `trueHarmonicAvg`, and satisfies
`centeredHarmonicAvg a ε η = incorrectHarmonicAvg (evenHarmonicSymmetrization a) ε (η / 2)`. -/
theorem centeredHarmonicAvg_eq_even_incorrectHarmonicAvg {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let a_ev := evenHarmonicSymmetrization a
    IsOneDimConductivity a_ev lam Lam ∧
      (∀ s : ℝ, a_ev (-s) = a_ev s) ∧
      trueHarmonicAvg a_ev = trueHarmonicAvg a ∧
      centeredHarmonicAvg a ε η = incorrectHarmonicAvg a_ev ε (η / 2) := by
  intro a_ev
  rcases ha with ⟨hlam0, hlamLam, ha_cont, ha_per, hbounds⟩
  have hLam0 : 0 < Lam := hlam0.trans hlamLam
  have hb_cont : Continuous (fun s ↦ (a s)⁻¹) :=
    ha_cont.inv₀ (fun s ↦ (hlam0.trans (hbounds s).1).ne')
  let b_ev : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ((a s)⁻¹ + (a (-s))⁻¹)
  have hbev_bounds : ∀ s : ℝ, Lam⁻¹ < b_ev s ∧ b_ev s < lam⁻¹ := by
    intro s
    have h1 : Lam⁻¹ < (a s)⁻¹ := inv_strictAnti₀ (hlam0.trans (hbounds s).1) (hbounds s).2
    have h2 : Lam⁻¹ < (a (-s))⁻¹ := inv_strictAnti₀ (hlam0.trans (hbounds (-s)).1) (hbounds (-s)).2
    have h3 : (a s)⁻¹ < lam⁻¹ := inv_strictAnti₀ hlam0 (hbounds s).1
    have h4 : (a (-s))⁻¹ < lam⁻¹ := inv_strictAnti₀ hlam0 (hbounds (-s)).1
    exact ⟨by dsimp only [b_ev]; linarith, by dsimp only [b_ev]; linarith⟩
  have hbev_pos : ∀ s : ℝ, 0 < b_ev s := fun s ↦ (inv_pos.mpr hLam0).trans (hbev_bounds s).1
  have hbev_cont : Continuous b_ev :=
    continuous_const.mul (hb_cont.add (hb_cont.comp continuous_neg))
  have haev_cont : Continuous a_ev := hbev_cont.inv₀ (fun s ↦ (hbev_pos s).ne')
  have haev_per : Periodic a_ev 1 := by
    intro s
    dsimp only [a_ev, evenHarmonicSymmetrization]
    have hneg : -(s + 1) = -s - 1 := by ring
    have hp1 : a (s + 1) = a s := ha_per s
    have hp2 : a (-s - 1) = a (-s) := by
      have hp := ha_per (-s - 1)
      have hs1 : -s - 1 + 1 = -s := by ring
      rw [hs1] at hp
      exact hp.symm
    rw [hneg, hp1, hp2]
  have haev_bounds : ∀ s : ℝ, lam < a_ev s ∧ a_ev s < Lam := by
    intro s
    change lam < (b_ev s)⁻¹ ∧ (b_ev s)⁻¹ < Lam
    have h1 := inv_strictAnti₀ (hbev_pos s) (hbev_bounds s).2
    have h2 := inv_strictAnti₀ (inv_pos.mpr hLam0) (hbev_bounds s).1
    rw [inv_inv] at h1 h2
    exact ⟨h1, h2⟩
  have haev_even : ∀ s : ℝ, a_ev (-s) = a_ev s := by
    intro s
    dsimp only [a_ev, evenHarmonicSymmetrization]
    rw [neg_neg, add_comm]
  have haev_inv : ∀ s : ℝ, (a_ev s)⁻¹ = b_ev s := fun s ↦ inv_inv (b_ev s)
  have htrue_eq : trueHarmonicAvg a_ev = trueHarmonicAvg a := by
    rw [trueHarmonicAvg_def, trueHarmonicAvg_def]
    congr 1
    rw [unitPeriodMean_def, unitPeriodMean_def]
    simp_rw [haev_inv]
    dsimp only [b_ev]
    have hb_neg_int : IntervalIntegrable (fun s ↦ (a (-s))⁻¹) volume 0 1 :=
      (hb_cont.comp continuous_neg).intervalIntegrable 0 1
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hb_cont.intervalIntegrable 0 1) hb_neg_int]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun s ↦ (a s)⁻¹)
    rw [neg_zero] at hcomp
    have hper_neg : (∫ s in (-1 : ℝ)..0, (a s)⁻¹) = ∫ s in (0 : ℝ)..1, (a s)⁻¹ := by
      have hpinv : Periodic (fun s ↦ (a s)⁻¹) 1 := fun s ↦ by simp [ha_per s]
      have hp := hpinv.intervalIntegral_add_eq (-1) 0
      have h1 : (-1 : ℝ) + 1 = 0 := by ring
      rw [h1, zero_add] at hp
      exact hp
    rw [hcomp, hper_neg]
    ring
  have hcent_eq : centeredHarmonicAvg a ε η = incorrectHarmonicAvg a_ev ε (η / 2) := by
    rw [centeredHarmonicAvg_def, incorrectHarmonicAvg_def]
    congr 1
    simp only [rescaledCoeff_apply, haev_inv]
    have hsub := intervalIntegral.integral_comp_div (a := -η / 2) (b := η / 2)
      (fun u ↦ (a u)⁻¹) hε.ne'
    have h1 : -η / 2 / ε = -(η / 2 / ε) := by ring
    rw [h1, smul_eq_mul] at hsub
    rw [hsub, integral_symm_eq_two_mul_integral_even hb_cont (η / 2 / ε)]
    dsimp only [b_ev]
    field_simp [hη.ne', hε.ne']
  exact ⟨⟨hlam0, hlamLam, haev_cont, haev_per, haev_bounds⟩, haev_even, htrue_eq, hcent_eq⟩

/-! ### Geometric series expansion -/

/-- Fluctuation norm $B := \left\|a^{-1} - \int_0^1 a(s)^{-1}\,ds\right\|_{L^\infty(\mathbb{R})}$
(`one_d_error.tex`). -/
noncomputable def invFluctuationNorm (a : ℝ → ℝ) : ℝ :=
  supNormR (fun s ↦ (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹))

theorem invFluctuationNorm_def (a : ℝ → ℝ) :
    invFluctuationNorm a = supNormR (fun s ↦ (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹)) := by rfl

/-- Scaled reciprocal fluctuation primitive
$q(u) := \overline{a} \int_0^u \left(a(s)^{-1} - \langle a^{-1} \rangle\right) ds$
(`one_d_error.tex`, line 89). -/
noncomputable def invFluctuationPrimitive (a : ℝ → ℝ) (u : ℝ) : ℝ :=
  trueHarmonicAvg a * ∫ s in (0 : ℝ)..u, ((a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹))

theorem invFluctuationPrimitive_def (a : ℝ → ℝ) (u : ℝ) :
    invFluctuationPrimitive a u =
      trueHarmonicAvg a * ∫ s in (0 : ℝ)..u, ((a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹)) := by
  rfl

/-- Geometric tail amplification factor $\varphi(\theta) := (1 - \theta)^{-1}$
(`one_d_error.tex`, line 120). -/
noncomputable def resonanceGeomFactor (θ : ℝ) : ℝ :=
  (1 - θ)⁻¹

@[simp]
theorem resonanceGeomFactor_apply (θ : ℝ) :
    resonanceGeomFactor θ = (1 - θ)⁻¹ := by rfl

theorem invFluctuationNorm_nonneg {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) : 0 ≤ invFluctuationNorm a := by
  rw [invFluctuationNorm_def]
  exact supNormR_nonneg_of_periodic (ha.continuous_inv.sub continuous_const)
    (fun s ↦ by simp [ha.periodic s])

theorem continuous_invFluctuationPrimitive {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) :
    Continuous (invFluctuationPrimitive a) := by
  unfold invFluctuationPrimitive
  exact continuous_const.mul (intervalIntegral.continuous_primitive
    (fun c d ↦ (ha.continuous_inv.sub continuous_const).intervalIntegrable c d) 0)

theorem periodic_invFluctuationPrimitive {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) :
    Periodic (invFluctuationPrimitive a) 1 := by
  let g := fun s ↦ (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹)
  have hg_cont : Continuous g := ha.continuous_inv.sub continuous_const
  have hg_per : Periodic g 1 := fun s ↦ by simp [g, ha.periodic s]
  have hg_mean : unitPeriodMean g = 0 := by
    rw [unitPeriodMean_def]
    simp only [g]
    rw [intervalIntegral.integral_sub (ha.continuous_inv.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [unitPeriodMean_def]
  have hp := periodic_primitive_of_unitPeriodMean_zero hg_cont hg_per hg_mean
  intro u
  rw [invFluctuationPrimitive_def, invFluctuationPrimitive_def]
  congr 1
  exact hp u

theorem abs_invFluctuationPrimitive_le {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (u : ℝ) :
    |invFluctuationPrimitive a u| ≤ trueHarmonicAvg a * invFluctuationNorm a := by
  let g := fun s ↦ (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹)
  have hg_cont : Continuous g := ha.continuous_inv.sub continuous_const
  have hg_per : Periodic g 1 := fun s ↦ by simp [g, ha.periodic s]
  have hg_mean : unitPeriodMean g = 0 := by
    rw [unitPeriodMean_def]
    simp only [g]
    rw [intervalIntegral.integral_sub (ha.continuous_inv.intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [unitPeriodMean_def]
  have habar : 0 < trueHarmonicAvg a := trueHarmonicAvg_pos ha
  rw [invFluctuationPrimitive_def, abs_mul, abs_of_pos habar, invFluctuationNorm_def]
  exact mul_le_mul_of_nonneg_left (abs_integral_zero_to_le_supNormR hg_cont hg_per hg_mean u)
    habar.le

theorem incorrectHarmonicAvg_eq_inv_one_sub {a : ℝ → ℝ} {lam Lam ε η : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hη : 0 < η) (hε : 0 < ε) :
    incorrectHarmonicAvg a ε η =
      trueHarmonicAvg a * (1 - (-(ε / η) * invFluctuationPrimitive a (η / ε)))⁻¹ := by
  let b := fun s ↦ (a s)⁻¹
  let mb := unitPeriodMean b
  let g := fun s ↦ b s - mb
  have hb_cont : Continuous b := ha.continuous_inv
  have hg_cont : Continuous g := hb_cont.sub continuous_const
  have habar : 0 < trueHarmonicAvg a := trueHarmonicAvg_pos ha
  have hmb_ne : mb ≠ 0 := by
    intro h0
    rw [trueHarmonicAvg_def] at habar
    change 0 < mb⁻¹ at habar
    rw [h0, inv_zero] at habar
    exact lt_irrefl 0 habar
  have hsplit : (∫ s in (0 : ℝ)..(η / ε), b s) =
      (∫ s in (0 : ℝ)..(η / ε), g s) + (η / ε) * mb := by
    have heq : b = fun s ↦ g s + mb := by ext s; simp [g]
    conv_lhs => rw [heq]
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 (η / ε))
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [incorrectHarmonicAvg_def, invFluctuationPrimitive_def, trueHarmonicAvg_def]
  change ((ε / η) * ∫ s in (0 : ℝ)..(η / ε), b s)⁻¹ =
    mb⁻¹ * (1 - (-(ε / η) * (mb⁻¹ * ∫ s in (0 : ℝ)..(η / ε), g s)))⁻¹
  rw [hsplit]
  have hlin : (ε / η) * ((∫ s in (0 : ℝ)..(η / ε), g s) + (η / ε) * mb) =
      mb * (1 - (-(ε / η) * (mb⁻¹ * ∫ s in (0 : ℝ)..(η / ε), g s))) := by
    field_simp [hη.ne', hε.ne', hmb_ne]
    ring
  rw [hlin, mul_inv]

private theorem pos_of_resonance_cond {a : ℝ → ℝ} {lam Lam ε η : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hε : 0 < ε)
    (hcond : trueHarmonicAvg a * invFluctuationNorm a < η / ε) :
    0 < trueHarmonicAvg a ∧ 0 ≤ invFluctuationNorm a ∧ 0 < η := by
  have habar : 0 < trueHarmonicAvg a := trueHarmonicAvg_pos ha
  have hB0 : 0 ≤ invFluctuationNorm a := invFluctuationNorm_nonneg ha
  have hηε_pos : 0 < η / ε := (mul_nonneg habar.le hB0).trans_lt hcond
  have hη : 0 < η := by
    have h := mul_pos hηε_pos hε
    rwa [div_mul_cancel₀ η hε.ne'] at h
  exact ⟨habar, hB0, hη⟩

/-- Geometric series expansion of the cell harmonic average (`one_d_error.tex`): if $\eta /
\varepsilon > \overline{a} B$,
then $\eta \mapsto q(\eta / \varepsilon)$ is $\varepsilon$-periodic,
$\left|\frac{\varepsilon}{\eta} q(\eta / \varepsilon)\right| < 1$, and
$$\rho^\varepsilon(\eta) = \overline{a} \sum_{k=0}^\infty \left(-\frac{\varepsilon}{\eta}
q(\eta / \varepsilon)\right)^k.$$ -/
theorem incorrect_harmonic_avg_expansion {a : ℝ → ℝ} {lam Lam ε η : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hε : 0 < ε)
    (hcond : trueHarmonicAvg a * invFluctuationNorm a < η / ε) :
    Periodic (fun y ↦ invFluctuationPrimitive a (y / ε)) ε ∧
      |(ε / η) * invFluctuationPrimitive a (η / ε)| < 1 ∧
      HasSum (fun k : ℕ ↦
        trueHarmonicAvg a * (-(ε / η) * invFluctuationPrimitive a (η / ε)) ^ k)
        (incorrectHarmonicAvg a ε η) := by
  obtain ⟨_, _, hη⟩ := pos_of_resonance_cond ha hε hcond
  have hper_ε : Periodic (fun y ↦ invFluctuationPrimitive a (y / ε)) ε := by
    intro y
    dsimp only
    have hdiv : (y + ε) / ε = y / ε + 1 := by field_simp [hε.ne']
    rw [hdiv, periodic_invFluctuationPrimitive ha (y / ε)]
  have hq_le : |invFluctuationPrimitive a (η / ε)| ≤ trueHarmonicAvg a * invFluctuationNorm a :=
    abs_invFluctuationPrimitive_le ha (η / ε)
  have hz_lt : |(ε / η) * invFluctuationPrimitive a (η / ε)| < 1 := by
    rw [abs_mul, abs_of_pos (div_pos hε hη)]
    calc (ε / η) * |invFluctuationPrimitive a (η / ε)|
        ≤ (ε / η) * (trueHarmonicAvg a * invFluctuationNorm a) :=
          mul_le_mul_of_nonneg_left hq_le (div_nonneg hε.le hη.le)
      _ < (ε / η) * (η / ε) := mul_lt_mul_of_pos_left hcond (div_pos hε hη)
      _ = 1 := by field_simp [hε.ne', hη.ne']
  have hneg_lt : |-(ε / η) * invFluctuationPrimitive a (η / ε)| < 1 := by
    rwa [neg_mul, abs_neg]
  have hgeom := (hasSum_geometric_of_abs_lt_one hneg_lt).mul_left (trueHarmonicAvg a)
  rw [← incorrectHarmonicAvg_eq_inv_one_sub ha hη hε] at hgeom
  exact ⟨hper_ε, hz_lt, hgeom⟩

/-- First-order cell-resonance error bound
$|\overline{a} - \rho^\varepsilon(\eta)| \le
\overline{a}^2 B \varphi(\overline{a} B \varepsilon/\eta)
(\varepsilon / \eta)$ (`one_d_error.tex`, lines 56--58). -/
theorem unsmoothed_harmonic_avg_error_bound {a : ℝ → ℝ} {lam Lam ε η : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (hε : 0 < ε)
    (hcond : trueHarmonicAvg a * invFluctuationNorm a < η / ε) :
    |trueHarmonicAvg a - incorrectHarmonicAvg a ε η| ≤
      trueHarmonicAvg a ^ 2 * invFluctuationNorm a *
        resonanceGeomFactor (trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
        (ε / η) := by
  obtain ⟨habar, _, hη⟩ := pos_of_resonance_cond ha hε hcond
  let α := trueHarmonicAvg a * invFluctuationNorm a * (ε / η)
  have hα_lt : α < 1 := by
    dsimp only [α]
    calc trueHarmonicAvg a * invFluctuationNorm a * (ε / η)
        < (η / ε) * (ε / η) := mul_lt_mul_of_pos_right hcond (div_pos hε hη)
      _ = 1 := by field_simp [hε.ne', hη.ne']
  let z := -(ε / η) * invFluctuationPrimitive a (η / ε)
  have hz_le : |z| ≤ α := by
    dsimp only [z, α]
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hε hη), mul_comm (ε / η)]
    exact mul_le_mul_of_nonneg_right (abs_invFluctuationPrimitive_le ha (η / ε))
      (div_nonneg hε.le hη.le)
  have h1z_pos : 0 < 1 - z := by
    have h1 : z ≤ |z| := le_abs_self z
    linarith
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  rw [incorrectHarmonicAvg_eq_inv_one_sub ha hη hε]
  change |trueHarmonicAvg a - trueHarmonicAvg a * (1 - z)⁻¹| ≤
    trueHarmonicAvg a ^ 2 * invFluctuationNorm a * resonanceGeomFactor α * (ε / η)
  have hid : trueHarmonicAvg a - trueHarmonicAvg a * (1 - z)⁻¹ =
      -trueHarmonicAvg a * z * (1 - z)⁻¹ := by
    field_simp [h1z_pos.ne']
    ring
  rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos habar, abs_inv, abs_of_pos h1z_pos,
    resonanceGeomFactor_apply]
  have hinv_le : (1 - z)⁻¹ ≤ (1 - α)⁻¹ :=
    inv_anti₀ h1α_pos (by linarith [le_abs_self z, hz_le])
  calc trueHarmonicAvg a * |z| * (1 - z)⁻¹
      ≤ trueHarmonicAvg a * α * (1 - α)⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hz_le habar.le) hinv_le
          (inv_nonneg.mpr h1z_pos.le) (mul_nonneg habar.le ((abs_nonneg z).trans hz_le))
    _ = trueHarmonicAvg a ^ 2 * invFluctuationNorm a * (1 - α)⁻¹ * (ε / η) := by
        dsimp only [α]; ring

/-! ### Smoothed harmonic average and accelerated decay -/

/-- Weighted cell harmonic average $S^\varepsilon(\eta) := \int_\eta^{2\eta} K_\eta(x)
\rho^\varepsilon(x)\,dx$ (`one_d_error.tex`). -/
noncomputable def smoothedHarmonicAvg (K a : ℝ → ℝ) (ε η : ℝ) : ℝ :=
  ∫ x in η..(2 * η), rescaledKernel K η x * incorrectHarmonicAvg a ε x

theorem smoothedHarmonicAvg_def (K a : ℝ → ℝ) (ε η : ℝ) :
    smoothedHarmonicAvg K a ε η =
      ∫ x in η..(2 * η), rescaledKernel K η x * incorrectHarmonicAvg a ε x := by rfl

/-- Uniform geometric series interchange on $[\eta, 2\eta]$ valid for any continuous unit-mass
weight $K$ on $[1, 2]$ when $\overline{a} B < \eta / \varepsilon$: covers both
`\eqref{eq:1d_err_inf_sum}` in Theorem 3.3 and `\eqref{eq:B1}` in Theorem 3.4. -/
theorem weighted_harmonic_avg_series {K a : ℝ → ℝ} {lam Lam ε η : ℝ}
    (hK_cont : ContinuousOn K (Icc 1 2))
    (hK_mass : ∫ u in (1 : ℝ)..2, K u = 1)
    (ha : IsOneDimConductivity a lam Lam)
    (hε : 0 < ε)
    (hcond : trueHarmonicAvg a * invFluctuationNorm a < η / ε) :
    HasSum (fun k : ℕ ↦
      ∫ x in η..(2 * η), rescaledKernel K η x *
        (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ (k + 1)))
      ((∫ x in η..(2 * η), rescaledKernel K η x * incorrectHarmonicAvg a ε x) -
        trueHarmonicAvg a) := by
  obtain ⟨habar, hB0, hη⟩ := pos_of_resonance_cond ha hε hcond
  let α := trueHarmonicAvg a * invFluctuationNorm a * (ε / η)
  have hα0 : 0 ≤ α := mul_nonneg (mul_nonneg habar.le hB0) (div_nonneg hε.le hη.le)
  have hα_lt : α < 1 := by
    dsimp only [α]
    calc trueHarmonicAvg a * invFluctuationNorm a * (ε / η)
        < (η / ε) * (ε / η) := mul_lt_mul_of_pos_right hcond (div_pos hε hη)
      _ = 1 := by field_simp [hε.ne', hη.ne']
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt
  let z : ℝ → ℝ := fun x ↦ -(ε / x) * invFluctuationPrimitive a (x / ε)
  have hz_cont : ContinuousOn z (Icc η (2 * η)) := by
    have hdiv_cont : ContinuousOn (fun x ↦ -(ε / x)) (Icc η (2 * η)) :=
      (continuousOn_const.div continuousOn_id (s := Icc η (2 * η))
        (fun x hx ↦ (hη.trans_le hx.1).ne')).neg
    exact hdiv_cont.mul
      (((continuous_invFluctuationPrimitive ha).comp (continuous_id.div_const ε)).continuousOn)
  have hz_bound : ∀ x ∈ Icc η (2 * η), |z x| ≤ α := by
    intro x hx
    have hx_pos : 0 < x := hη.trans_le hx.1
    dsimp only [z, α]
    rw [neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hε hx_pos)]
    have h1 : ε / x ≤ ε / η := div_le_div_of_nonneg_left hε.le hη hx.1
    have h2 := abs_invFluctuationPrimitive_le ha (x / ε)
    calc (ε / x) * |invFluctuationPrimitive a (x / ε)|
        ≤ (ε / η) * (trueHarmonicAvg a * invFluctuationNorm a) :=
          mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hε.le hη.le)
      _ = trueHarmonicAvg a * invFluctuationNorm a * (ε / η) := by ring
  have hKη_cont : ContinuousOn (rescaledKernel K η) (Icc η (2 * η)) := by
    have hfn : rescaledKernel K η = fun x ↦ (1 / η) * K (x / η) :=
      funext (rescaledKernel_apply K η)
    rw [hfn]
    have hcomp_K : ContinuousOn (fun x ↦ K (x / η)) (Icc η (2 * η)) :=
      hK_cont.comp (continuousOn_id.div_const η) (fun x hx ↦
        ⟨(one_le_div hη).mpr hx.1, (div_le_iff₀ hη).mpr (by linarith [hx.2])⟩)
    exact continuousOn_const.mul hcomp_K
  have hKη_mass : ∫ x in η..(2 * η), rescaledKernel K η x = 1 := by
    simp only [rescaledKernel_apply]
    have hsub := intervalIntegral.integral_comp_div (a := η) (b := 2 * η) K hη.ne'
    have h1 : η / η = 1 := div_self hη.ne'
    have h2 : 2 * η / η = 2 := mul_div_cancel_right₀ 2 hη.ne'
    rw [h1, h2, smul_eq_mul] at hsub
    rw [intervalIntegral.integral_const_mul, hsub, hK_mass]
    field_simp [hη.ne']
  let MK := supNormIcc 1 2 K
  have hMK0 : 0 ≤ MK := supNormIcc_nonneg one_lt_two.le hK_cont
  have hKη_le : ∀ x ∈ Icc η (2 * η), |rescaledKernel K η x| ≤ (1 / η) * MK := by
    intro x hx
    rw [rescaledKernel_apply, abs_mul, abs_of_pos (one_div_pos.mpr hη)]
    have hmem : x / η ∈ Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hη).mpr hx.1, (div_le_iff₀ hη).mpr (by linarith [hx.2])⟩
    exact mul_le_mul_of_nonneg_left (abs_le_supNormIcc hK_cont hmem) (one_div_nonneg.mpr hη.le)
  let term : ℕ → ℝ := fun k ↦
    ∫ x in η..(2 * η), rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1))
  have hterm_norm : ∀ k : ℕ, ‖term k‖ ≤ MK * trueHarmonicAvg a * α ^ (k + 1) := by
    intro k
    have hb : ∀ x ∈ uIoc η (2 * η),
        ‖rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1))‖ ≤
          (1 / η) * MK * trueHarmonicAvg a * α ^ (k + 1) := by
      rw [uIoc_of_le (by linarith)]
      intro x hx
      have hxicc : x ∈ Icc η (2 * η) := Ioc_subset_Icc_self hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos habar, abs_pow]
      have hzpow : |z x| ^ (k + 1) ≤ α ^ (k + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (hz_bound x hxicc) (k + 1)
      calc |rescaledKernel K η x| * (trueHarmonicAvg a * |z x| ^ (k + 1))
          ≤ ((1 / η) * MK) * (trueHarmonicAvg a * α ^ (k + 1)) := by
            refine mul_le_mul (hKη_le x hxicc)
              (mul_le_mul_of_nonneg_left hzpow habar.le) (by positivity) (by positivity)
        _ = (1 / η) * MK * trueHarmonicAvg a * α ^ (k + 1) := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have hlen : |2 * η - η| = η := by
      have hs : 2 * η - η = η := by ring
      rw [hs, abs_of_pos hη]
    rw [hlen] at hle
    calc ‖term k‖ ≤ (1 / η) * MK * trueHarmonicAvg a * α ^ (k + 1) * η := hle
      _ = MK * trueHarmonicAvg a * α ^ (k + 1) := by field_simp [hη.ne']
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖term k‖) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ MK * trueHarmonicAvg a * α * α ^ k) ?_ ?_
    · exact (summable_geometric_of_lt_one hα0 hα_lt).mul_left _
    · intro k
      rw [Real.norm_eq_abs, abs_norm]
      exact (hterm_norm k).trans_eq (by rw [pow_succ']; ring)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
  let S_tot := (∫ x in η..(2 * η), rescaledKernel K η x * incorrectHarmonicAvg a ε x) -
    trueHarmonicAvg a
  rw [← tendsto_sub_nhds_zero_iff]
  have hrem_eq : ∀ N : ℕ, (∑ k ∈ Finset.range N, term k) - S_tot =
      -∫ x in η..(2 * η), rescaledKernel K η x *
        (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹) := by
    intro N
    have hpwise : ∀ x ∈ uIcc η (2 * η),
        rescaledKernel K η x * incorrectHarmonicAvg a ε x =
          rescaledKernel K η x * trueHarmonicAvg a +
            (∑ k ∈ Finset.range N, rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1))) +
            rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹) := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      have hx_pos : 0 < x := hη.trans_le hx.1
      have h1z_pos : 0 < 1 - z x := by linarith [le_abs_self (z x), hz_bound x hx]
      rw [incorrectHarmonicAvg_eq_inv_one_sub ha hx_pos hε]
      change rescaledKernel K η x * (trueHarmonicAvg a * (1 - z x)⁻¹) = _
      have hgeom := geom_sum_mul_neg (z x) (N + 1)
      have hinv_id : (1 - z x)⁻¹ = (∑ j ∈ Finset.range (N + 1), z x ^ j) +
          z x ^ (N + 1) * (1 - z x)⁻¹ := by
        apply mul_right_cancel₀ h1z_pos.ne'
        rw [inv_mul_cancel₀ h1z_pos.ne', add_mul, hgeom, mul_assoc, inv_mul_cancel₀ h1z_pos.ne',
          mul_one, sub_add_cancel]
      conv_lhs => rw [hinv_id]
      rw [Finset.sum_range_succ', pow_zero]
      have hpull : rescaledKernel K η x *
            (trueHarmonicAvg a * ((∑ k ∈ Finset.range N, z x ^ (k + 1)) + 1 +
              z x ^ (N + 1) * (1 - z x)⁻¹)) =
          rescaledKernel K η x * trueHarmonicAvg a +
            (rescaledKernel K η x * trueHarmonicAvg a * ∑ k ∈ Finset.range N, z x ^ (k + 1)) +
            rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹) := by ring
      rw [hpull, Finset.mul_sum]
      congr 2
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
    have hint0 : IntervalIntegrable (fun x ↦ rescaledKernel K η x * trueHarmonicAvg a)
        volume η (2 * η) := by
      have hc : ContinuousOn (fun x ↦ rescaledKernel K η x * trueHarmonicAvg a)
          (uIcc η (2 * η)) := by
        rw [uIcc_of_le (by linarith)]
        exact hKη_cont.mul continuousOn_const
      exact hc.intervalIntegrable
    have hint_k : ∀ k ∈ Finset.range N, IntervalIntegrable
        (fun x ↦ rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1))) volume η (2 * η) := by
      intro k _
      have hc : ContinuousOn (fun x ↦ rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1)))
          (uIcc η (2 * η)) := by
        rw [uIcc_of_le (by linarith)]
        exact hKη_cont.mul (continuousOn_const.mul (hz_cont.pow (k + 1)))
      exact hc.intervalIntegrable
    have hint_rem : IntervalIntegrable (fun x ↦ rescaledKernel K η x *
        (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹)) volume η (2 * η) := by
      have hc : ContinuousOn (fun x ↦ rescaledKernel K η x *
          (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹)) (uIcc η (2 * η)) := by
        rw [uIcc_of_le (by linarith)]
        refine hKη_cont.mul ((continuousOn_const.mul (hz_cont.pow (N + 1))).mul ?_)
        exact (continuousOn_const.sub hz_cont).inv₀
          (fun x hx ↦ (by linarith [le_abs_self (z x), hz_bound x hx] : 0 < 1 - z x).ne')
      exact hc.intervalIntegrable
    have hint_sum : IntervalIntegrable
        (fun x ↦ ∑ k ∈ Finset.range N, rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1)))
        volume η (2 * η) := by
      have hfn_sum : (fun x ↦ ∑ k ∈ Finset.range N,
          rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1))) =
          ∑ k ∈ Finset.range N, fun x ↦
            rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (k + 1)) := by
        ext x; simp
      rw [hfn_sum]
      exact IntervalIntegrable.sum (Finset.range N) hint_k
    have hint_tot := intervalIntegral.integral_congr (μ := volume) hpwise
    rw [intervalIntegral.integral_add (hint0.add hint_sum) hint_rem,
      intervalIntegral.integral_add hint0 hint_sum, intervalIntegral.integral_mul_const,
      hKη_mass, one_mul, intervalIntegral.integral_finsetSum hint_k] at hint_tot
    dsimp only [S_tot, term]
    linarith
  refine squeeze_zero_norm (a := fun N : ℕ ↦
      MK * trueHarmonicAvg a * (1 - α)⁻¹ * α ^ (N + 1)) (fun N ↦ ?_) ?_
  · rw [hrem_eq N, norm_neg]
    have hb : ∀ x ∈ uIoc η (2 * η),
        ‖rescaledKernel K η x * (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹)‖ ≤
          (1 / η) * MK * trueHarmonicAvg a * (1 - α)⁻¹ * α ^ (N + 1) := by
      rw [uIoc_of_le (by linarith)]
      intro x hx
      have hxicc : x ∈ Icc η (2 * η) := Ioc_subset_Icc_self hx
      have h1z_pos : 0 < 1 - z x := by linarith [le_abs_self (z x), hz_bound x hxicc]
      have hinv_le : (1 - z x)⁻¹ ≤ (1 - α)⁻¹ :=
        inv_anti₀ h1α_pos (by linarith [le_abs_self (z x), hz_bound x hxicc])
      have hzpow : |z x| ^ (N + 1) ≤ α ^ (N + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (hz_bound x hxicc) (N + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos habar, abs_pow, abs_inv,
        abs_of_pos h1z_pos]
      have hprod1 : trueHarmonicAvg a * |z x| ^ (N + 1) * (1 - z x)⁻¹ ≤
          trueHarmonicAvg a * α ^ (N + 1) * (1 - α)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hzpow habar.le) hinv_le
          (inv_nonneg.mpr h1z_pos.le) (by positivity)
      calc |rescaledKernel K η x| * (trueHarmonicAvg a * |z x| ^ (N + 1) * (1 - z x)⁻¹)
          ≤ ((1 / η) * MK) * (trueHarmonicAvg a * α ^ (N + 1) * (1 - α)⁻¹) :=
            mul_le_mul (hKη_le x hxicc) hprod1 (by positivity) (by positivity)
        _ = (1 / η) * MK * trueHarmonicAvg a * (1 - α)⁻¹ * α ^ (N + 1) := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have hlen : |2 * η - η| = η := by
      have hs : 2 * η - η = η := by ring
      rw [hs, abs_of_pos hη]
    rw [hlen] at hle
    calc ‖∫ x in η..(2 * η), rescaledKernel K η x *
            (trueHarmonicAvg a * z x ^ (N + 1) * (1 - z x)⁻¹)‖
        ≤ (1 / η) * MK * trueHarmonicAvg a * (1 - α)⁻¹ * α ^ (N + 1) * η := hle
      _ = MK * trueHarmonicAvg a * (1 - α)⁻¹ * α ^ (N + 1) := by field_simp [hη.ne']
  · have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα_lt).mul_const α
    have hmul := hlim.const_mul (MK * trueHarmonicAvg a * (1 - α)⁻¹)
    simp only [zero_mul, mul_zero] at hmul
    refine hmul.congr (fun N ↦ ?_)
    rw [pow_succ, ← mul_assoc]

/-- Iterated integration-by-parts identity for $\int_{a_0}^T t^n \alpha^t\,dt$ ($0 < \alpha < 1$),
establishing the closed-form antiderivative behind `\eqref{eq:third_bound}`
(`one_d_error.tex`, lines 214--222). -/
theorem integral_pow_mul_rpow_ibp {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (a₀ T : ℝ) :
    let F : ℝ → ℝ := fun t ↦
      -(α ^ t) * ∑ j ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) * t ^ (n - j) * (-Real.log α) ^ (-(j + 1 : ℤ))
    (∫ t in a₀..T, t ^ n * α ^ t) = F T - F a₀ := by
  intro F
  have hlog_neg : Real.log α < 0 := Real.log_neg hα0 hα1
  have hmlog_ne : -Real.log α ≠ 0 := (neg_pos.mpr hlog_neg).ne'
  have hderiv : ∀ t : ℝ, HasDerivAt F (t ^ n * α ^ t) t := by
    intro t
    have hα_deriv : HasDerivAt (fun x : ℝ ↦ α ^ x) (α ^ t * Real.log α) t := by
      have heq_rpow : (fun x : ℝ ↦ α ^ x) = fun x : ℝ ↦ Real.exp (Real.log α * x) :=
        funext (Real.rpow_def_of_pos hα0)
      rw [heq_rpow, Real.rpow_def_of_pos hα0 t]
      exact (Real.hasDerivAt_exp (Real.log α * t) |>.comp t
        ((hasDerivAt_id t).const_mul (Real.log α))).congr_deriv (by ring)
    let S : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range (n + 1),
      ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) * x ^ (n - j) * (-Real.log α) ^ (-(j + 1 : ℤ))
    let S' : ℝ := ∑ j ∈ Finset.range n,
      ((n.factorial : ℝ) / ((n - (j + 1)).factorial : ℝ)) * t ^ (n - (j + 1)) *
        (-Real.log α) ^ (-(j + 1 : ℤ))
    have hS_deriv : HasDerivAt S S' t := by
      have hterm : ∀ j ∈ Finset.range (n + 1), HasDerivAt
          (fun x : ℝ ↦ ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) * x ^ (n - j) *
            (-Real.log α) ^ (-(j + 1 : ℤ)))
          (((n.factorial : ℝ) / ((n - j).factorial : ℝ)) *
            (((n - j : ℕ) : ℝ) * t ^ (n - j - 1)) * (-Real.log α) ^ (-(j + 1 : ℤ))) t := by
        intro j _
        exact (((hasDerivAt_pow (n - j) t).const_mul _).mul_const _)
      have hsum := HasDerivAt.sum hterm
      have hfn : (∑ j ∈ Finset.range (n + 1), fun x : ℝ ↦
          ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) * x ^ (n - j) *
            (-Real.log α) ^ (-(j + 1 : ℤ))) = S := by
        ext x; simp [S]
      rw [hfn] at hsum
      refine hsum.congr_deriv ?_
      rw [Finset.sum_range_succ]
      simp only [tsub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hsub1 : n - j - 1 = n - (j + 1) := by omega
      have hfact : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
        have hnj : n - j = (n - (j + 1)) + 1 := by omega
        rw [hnj, Nat.factorial_succ, ← hnj]
      have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - j ≠ 0)
      have hfac_ne : ((n - (j + 1)).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsub1, hfact]
      push_cast
      field_simp [hnj_ne, hfac_ne]
    have hprod := (hα_deriv.neg).mul hS_deriv
    have heqF : (-fun x : ℝ ↦ α ^ x) * S = F := rfl
    rw [heqF] at hprod
    refine hprod.congr_deriv ?_
    have htel : (-Real.log α) * S t - S' = t ^ n := by
      dsimp only [S, S']
      rw [Finset.mul_sum, Finset.sum_range_succ']
      have h0 : (-Real.log α) *
          (((n.factorial : ℝ) / ((n - 0).factorial : ℝ)) * t ^ (n - 0) *
            (-Real.log α) ^ (-(↑(0 : ℕ) + 1 : ℤ))) = t ^ n := by
        have hfnz : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp only [Nat.sub_zero, div_self hfnz, one_mul, Nat.cast_zero, zero_add, zpow_neg,
          zpow_one]
        field_simp [hmlog_ne, hlog_neg.ne]
      have hmid : ∑ k ∈ Finset.range n, (-Real.log α) *
          (((n.factorial : ℝ) / ((n - (k + 1)).factorial : ℝ)) * t ^ (n - (k + 1)) *
            (-Real.log α) ^ (-((k + 1 : ℕ) + 1 : ℤ))) =
          ∑ k ∈ Finset.range n,
            ((n.factorial : ℝ) / ((n - (k + 1)).factorial : ℝ)) * t ^ (n - (k + 1)) *
              (-Real.log α) ^ (-(k + 1 : ℤ)) := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        have hexp : (-((k + 1 : ℕ) + 1 : ℤ)) = (-(k + 1 : ℤ)) - 1 := by omega
        rw [hexp, zpow_sub₀ hmlog_ne, zpow_one]
        field_simp [hmlog_ne, hlog_neg.ne]
      rw [h0, hmid]
      ring
    calc -(α ^ t * Real.log α) * S t + -(α ^ t) * S'
        = ((-Real.log α) * S t - S') * α ^ t := by ring
      _ = t ^ n * α ^ t := by rw [htel]
  have hint : Continuous (fun t : ℝ ↦ t ^ n * α ^ t) :=
    (continuous_id.pow n).mul (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hα0.ne'))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hint.intervalIntegrable a₀ T)

end Papers.arxiv_2308_07563
