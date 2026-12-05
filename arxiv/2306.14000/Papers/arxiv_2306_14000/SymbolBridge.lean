module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.Operator
public import Papers.arxiv_2306_14000.MatrixMultiplication
public import Papers.arxiv_2306_14000.MellinAlgebra

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unitary Mellin Symbol Calculus Bridge for Hausdorff Operators

This module establishes the unitary Mellin intertwiner between generalized one-dimensional
Hausdorff operators $\mathcal{H}_{K,a}$ on $L^2(\mathbb{R})$ and $2 \times 2$ circulant
matrix multiplication operators $M_{\widetilde{\Phi}}$ on $L^2(\mathbb{R}, \mathbb{C}^2)$
via `mellinSplitEquiv`, proves the resulting operator-norm isometry, symbol
uniqueness, operator commutativity, spectrum identification, and Riesz--Dunford holomorphic
functional calculus evaluation, and compares the true Mellin symbol against the paper's literal
formulas.

## Main declarations

* `truePhiPos`, `truePhiNeg`,
  `trueSymbolBCF`, `truePhiPos_apply`,
  `truePhiNeg_apply`, `trueSymbolBCF_apply`,
  `norm_truePhiPos_le`, `norm_truePhiNeg_le`:
  bounded continuous true Mellin symbol components $\widetilde{\varphi}_{\pm}$ and circulant
  symbol $\widetilde{\Phi}$ with uniform norm bounds.
* `truePhiPos_zero`, `truePhiPos_add`,
  `truePhiPos_smul`, `truePhiPos_neg`,
  `truePhiPos_sub`, `truePhiPos_congr_ae`,
  `truePhiNeg_zero`, `truePhiNeg_add`,
  `truePhiNeg_smul`, `truePhiNeg_neg`,
  `truePhiNeg_sub`, `truePhiNeg_congr_ae`:
  linearity and almost-everywhere kernel invariance of the true Mellin symbol components.
* `ae_ne_zero_of_odd_ae_pos`,
  `conj_mellinSplitEquiv_hausdorffOp`:
  unitary Mellin intertwiner $\mathcal{U} \mathcal{H}_{K,a} \mathcal{U}^{-1} =
  M_{\widetilde{\Phi}}$ under almost-everywhere oddness of $a$ and positivity on $(0, \infty)$.
* `norm_hausdorffOp_eq_trueSymbol`,
  `hausdorffOp_eq_iff_truePhi`, `hausdorffOp_comm`,
  `spectrum_hausdorffOp`, `holoCalc_hausdorffOp`:
  exact operator-norm isometry, uniqueness of the symbol representation, operator commutativity,
  spectrum characterization, and holomorphic functional calculus evaluation on `hausdorffOp`.
* `paperKPlus`, `paperKMinus`,
  `integrable_paperKPlus`, `integrable_paperKMinus`,
  `paperPhiPos`, `paperPhiNeg`,
  `paperSmb`, `paperPhiPos_apply`,
  `paperPhiNeg_apply`, `paperSmb_apply`,
  `paperPhiPos_eq_fourierC₀Angle`,
  `paperPhiNeg_eq_fourierC₀Angle`,
  `paperPhiPos_eq_truePhiPos_of_inv`,
  `paperPhiNeg_eq_truePhiNeg_of_inv`,
  `paperSmb_eq_trueSymbolBCF_of_inv`:
  literal Mellin symbol and $L^1$ logarithmic pullbacks from the paper, their angular Fourier
  transform identities, and agreement with the true symbol when $a(u) = u^{-1}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.14000v1`):
* Section 2 (`\label{map}`, `\label{lm1}`, `\label{thm1}`, `\label{Phi}`, `\label{phi+}`,
  `\label{phi-}`): `truePhiPos`, `truePhiNeg`, `trueSymbolBCF`, `norm_hausdorffOp_eq_trueSymbol`,
  `hausdorffOp_eq_iff_truePhi`, `hausdorffOp_comm`, `paperKPlus`, `paperKMinus`,
  `integrable_paperKPlus`, `integrable_paperKMinus`, `paperPhiPos`, `paperPhiNeg`, `paperSmb`,
  `paperPhiPos_eq_fourierC₀Angle`, `paperPhiNeg_eq_fourierC₀Angle`,
  `paperPhiPos_eq_truePhiPos_of_inv`, `paperPhiNeg_eq_truePhiNeg_of_inv`.
* Section 3 (unitary equivalence $\mathcal{U}\mathcal{H}_{K,a}\mathcal{U}^{-1} = M_\Phi$,
  spectrum identification citing `\cite[Theorem 2]{faa}`, and Riesz--Dunford evaluation
  $F(\mathcal{H}_{K,a}) = \mathcal{U}^{-1} M_{F(\Phi)} \mathcal{U}$):
  `conj_mellinSplitEquiv_hausdorffOp`, `spectrum_hausdorffOp`, `holoCalc_hausdorffOp`.

## Formalization notes

* Statement discrepancy in `arXiv:2306.14000v1`, Section 2 (`\eqref{phi+}`--`\eqref{phi-}`, lines
  173--179): the paper writes the oscillatory Mellin factor as $|u|^{is}$ rather than
  $|a(u)|^{-is}$ in the formulas for $\varphi_+$ and $\varphi_-$. Because the unitary half-line
  Mellin transform intertwines dilation by $|a(u)|$ with multiplication by
  $|a(u)|^{-1/2 - is}$ (`mellinHalfLineEquiv_dilate`), the true unitary symbol
  entries (`truePhiPos`, `truePhiNeg`) contain $|a(u)|^{-is}$. In the classical case
  $a(u) = u^{-1}$, $|a(u)|^{-is} = |u|^{is}$, so the paper's literal symbol agrees with the true
  symbol (`paperPhiPos_eq_truePhiPos_of_inv`, `paperPhiNeg_eq_truePhiNeg_of_inv`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Matrix
  Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2306_14000

/-! ### True Mellin symbol and algebraic properties -/

section TrueSymbol

private lemma norm_abs_cpow_neg_mul_I {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    ‖((|r| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hr)]
  simp

private lemma norm_abs_cpow_neg_mul_I_le (r s : ℝ) :
    ‖((|r| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)‖ ≤ 1 := by
  by_cases hr : r = 0
  · subst hr
    simp only [abs_zero, Complex.ofReal_zero]
    by_cases hz : -(s : ℂ) * Complex.I = 0
    · simp only [hz, Complex.cpow_zero, norm_one, le_refl]
    · simp only [Complex.zero_cpow hz, norm_zero, zero_le_one]
  · exact (norm_abs_cpow_neg_mul_I hr s).le

private lemma norm_trueIntegrand_eq_of_ne {K : ℝ → ℂ} {a : ℝ → ℝ} {u : ℝ} (hu : a u ≠ 0)
    (s : ℝ) :
    ‖(K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)‖ =
      ‖K u‖ / Real.sqrt |a u| := by
  rw [norm_mul, norm_abs_cpow_neg_mul_I hu s, mul_one, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma measurable_trueIntegrand {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (s : ℝ) :
    Measurable (fun u : ℝ ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) := by
  have hsqrt : Measurable (fun u : ℝ ↦ ((Real.sqrt |a u| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp ha).sqrt
  have hpow : Measurable (fun u : ℝ ↦ ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp ha)).pow_const _
  exact (hK.div hsqrt).mul hpow

private lemma integrable_trueIntegrand {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    Integrable (fun u : ℝ ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
      volume := by
  refine hK_int.norm_integrable.mono' (measurable_trueIntegrand hK ha s).aestronglyMeasurable ?_
  filter_upwards [ha_ne] with u hu
  exact (norm_trueIntegrand_eq_of_ne hu s).le

private lemma continuous_trueIntegral_on {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (S : Set ℝ) :
    Continuous (fun s : ℝ ↦ ∫ u in S,
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun (s : ℝ) (u : ℝ) ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
    (bound := fun u : ℝ ↦ ‖K u‖ / Real.sqrt |a u|)
    (fun (s : ℝ) ↦ (measurable_trueIntegrand hK ha s).aestronglyMeasurable)
    (fun (s : ℝ) ↦ (ae_restrict_of_ae ha_ne).mono fun (u : ℝ) hu ↦
      (norm_trueIntegrand_eq_of_ne hu s).le)
    hK_int.norm_integrable.restrict ?_
  filter_upwards [ae_restrict_of_ae ha_ne] with u hu
  refine continuous_const.mul (Continuous.cpow continuous_const ?_ ?_)
  · exact (Complex.continuous_ofReal.neg).mul continuous_const
  · exact fun _ ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by exact_mod_cast abs_pos.mpr hu))

private lemma norm_trueIntegral_on_le {K : ℝ → ℂ} {a : ℝ → ℝ}
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) (S : Set ℝ) (s : ℝ) :
    ‖∫ u in S,
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)‖ ≤
      ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcongr : ∫ u in S,
      ‖(K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)‖ =
      ∫ u in S, ‖K u‖ / Real.sqrt |a u| := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ha_ne] with u hu
    exact norm_trueIntegrand_eq_of_ne hu s
  rw [hcongr]
  exact setIntegral_le_integral hK_int.norm_integrable
    (ae_of_all _ fun u ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- True positive-half-line Mellin symbol component $\widetilde{\varphi}_+$ of the generalized
Hausdorff operator $\mathcal{H}_{K,a}$, defined by
$\widetilde{\varphi}_+(s) = \int_{(0, \infty)} \frac{K(u)}{|a(u)|^{1/2}} |a(u)|^{-is}\,du$. -/
def truePhiPos (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
    (continuous_trueIntegral_on hK ha ha_ne hK_int (Set.Ioi 0))
    (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)
    (norm_trueIntegral_on_le ha_ne hK_int (Set.Ioi 0))

/-- True negative-half-line Mellin symbol component $\widetilde{\varphi}_-$ of the generalized
Hausdorff operator $\mathcal{H}_{K,a}$, defined by
$\widetilde{\varphi}_-(s) = \int_{(-\infty, 0)} \frac{K(u)}{|a(u)|^{1/2}} |a(u)|^{-is}\,du$. -/
def truePhiNeg (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℝ ↦ ∫ u in Set.Iio (0 : ℝ),
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I))
    (continuous_trueIntegral_on hK ha ha_ne hK_int (Set.Iio 0))
    (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)
    (norm_trueIntegral_on_le ha_ne hK_int (Set.Iio 0))

/-- True $2 \times 2$ circulant Mellin symbol $\widetilde{\Phi}$ of the generalized Hausdorff
operator $\mathcal{H}_{K,a}$. -/
def trueSymbolBCF (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) :
    ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ :=
  circulantBCF (truePhiPos K a hK ha ha_ne hK_int) (truePhiNeg K a hK ha ha_ne hK_int)

@[simp]
theorem truePhiPos_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiPos K a hK ha ha_ne hK_int s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiPos]; rfl

@[simp]
theorem truePhiNeg_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    truePhiNeg K a hK ha ha_ne hK_int s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [truePhiNeg]; rfl

@[simp]
theorem trueSymbolBCF_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    trueSymbolBCF K a hK ha ha_ne hK_int s =
      circulantMat (truePhiPos K a hK ha ha_ne hK_int s)
        (truePhiNeg K a hK ha ha_ne hK_int s) := by
  rw [trueSymbolBCF, circulantBCF_apply]

/-- Uniform norm bound on `truePhiPos`. -/
theorem norm_truePhiPos_le (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) :
    ‖truePhiPos K a hK ha ha_ne hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| :=
  (BoundedContinuousFunction.norm_le
    (integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).2
    (fun s ↦ by rw [truePhiPos_apply]; exact norm_trueIntegral_on_le ha_ne hK_int (Set.Ioi 0) s)

/-- Uniform norm bound on `truePhiNeg`. -/
theorem norm_truePhiNeg_le (K : ℝ → ℂ) (a : ℝ → ℝ) (hK : Measurable K) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) (hK_int : HasHausdorffWeight K a) :
    ‖truePhiNeg K a hK ha ha_ne hK_int‖ ≤ ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| :=
  (BoundedContinuousFunction.norm_le
    (integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).2
    (fun s ↦ by rw [truePhiNeg_apply]; exact norm_trueIntegral_on_le ha_ne hK_int (Set.Iio 0) s)

/-- The positive-half-line Mellin symbol vanishes for the zero kernel. -/
@[simp]
theorem truePhiPos_zero (a : ℝ → ℝ) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) :
    truePhiPos (0 : ℝ → ℂ) a measurable_zero ha ha_ne (HasHausdorffWeight.zero a) = 0 := by
  ext s
  simp

/-- The negative-half-line Mellin symbol vanishes for the zero kernel. -/
@[simp]
theorem truePhiNeg_zero (a : ℝ → ℝ) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0) :
    truePhiNeg (0 : ℝ → ℂ) a measurable_zero ha ha_ne (HasHausdorffWeight.zero a) = 0 := by
  ext s
  simp

private lemma trueIntegral_on_add {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) (S : Set ℝ) (s : ℝ) :
    ∫ u in S, ((K₁ + K₂) u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) =
      (∫ u in S, (K₁ u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) +
        ∫ u in S, (K₂ u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have hi1 := (integrable_trueIntegrand hK₁ ha ha_ne h₁ s).restrict (s := S)
  have hi2 := (integrable_trueIntegrand hK₂ ha ha_ne h₂ s).restrict (s := S)
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.add_apply]
  ring

private lemma trueIntegral_on_sub {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) (S : Set ℝ) (s : ℝ) :
    ∫ u in S, ((K₁ - K₂) u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) =
      (∫ u in S, (K₁ u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) -
        ∫ u in S, (K₂ u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have hi1 := (integrable_trueIntegrand hK₁ ha ha_ne h₁ s).restrict (s := S)
  have hi2 := (integrable_trueIntegrand hK₂ ha ha_ne h₂ s).restrict (s := S)
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.sub_apply]
  ring

/-- Additivity of `truePhiPos` in the kernel `K`. -/
theorem truePhiPos_add {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    truePhiPos (K₁ + K₂) a (hK₁.add hK₂) ha ha_ne (h₁.add h₂) =
      truePhiPos K₁ a hK₁ ha ha_ne h₁ + truePhiPos K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiPos_apply, add_apply]
  exact trueIntegral_on_add hK₁ hK₂ ha ha_ne h₁ h₂ (Set.Ioi 0) s

/-- Additivity of `truePhiNeg` in the kernel `K`. -/
theorem truePhiNeg_add {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    truePhiNeg (K₁ + K₂) a (hK₁.add hK₂) ha ha_ne (h₁.add h₂) =
      truePhiNeg K₁ a hK₁ ha ha_ne h₁ + truePhiNeg K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiNeg_apply, add_apply]
  exact trueIntegral_on_add hK₁ hK₂ ha ha_ne h₁ h₂ (Set.Iio 0) s

/-- Complex homogeneity of `truePhiPos` in the kernel `K`. -/
theorem truePhiPos_smul {K : ℝ → ℂ} {a : ℝ → ℝ} (c : ℂ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    truePhiPos (c • K) a (hK.const_smul c) ha ha_ne (hK_int.smul c) =
      c • truePhiPos K a hK ha ha_ne hK_int := by
  ext s
  simp only [truePhiPos_apply, smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Complex homogeneity of `truePhiNeg` in the kernel `K`. -/
theorem truePhiNeg_smul {K : ℝ → ℂ} {a : ℝ → ℝ} (c : ℂ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    truePhiNeg (c • K) a (hK.const_smul c) ha ha_ne (hK_int.smul c) =
      c • truePhiNeg K a hK ha ha_ne hK_int := by
  ext s
  simp only [truePhiNeg_apply, smul_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Negation of `truePhiPos` in the kernel `K`. -/
theorem truePhiPos_neg {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    truePhiPos (-K) a hK.neg ha ha_ne hK_int.neg =
      -truePhiPos K a hK ha ha_ne hK_int := by
  ext s
  simp only [truePhiPos_apply, neg_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.neg_apply]
  ring

/-- Negation of `truePhiNeg` in the kernel `K`. -/
theorem truePhiNeg_neg {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) :
    truePhiNeg (-K) a hK.neg ha ha_ne hK_int.neg =
      -truePhiNeg K a hK ha ha_ne hK_int := by
  ext s
  simp only [truePhiNeg_apply, neg_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  simp only [Pi.neg_apply]
  ring

/-- Subtraction of `truePhiPos` in the kernel `K`. -/
theorem truePhiPos_sub {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    truePhiPos (K₁ - K₂) a (hK₁.sub hK₂) ha ha_ne (h₁.sub h₂) =
      truePhiPos K₁ a hK₁ ha ha_ne h₁ - truePhiPos K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiPos_apply, sub_apply]
  exact trueIntegral_on_sub hK₁ hK₂ ha ha_ne h₁ h₂ (Set.Ioi 0) s

/-- Subtraction of `truePhiNeg` in the kernel `K`. -/
theorem truePhiNeg_sub {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    truePhiNeg (K₁ - K₂) a (hK₁.sub hK₂) ha ha_ne (h₁.sub h₂) =
      truePhiNeg K₁ a hK₁ ha ha_ne h₁ - truePhiNeg K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiNeg_apply, sub_apply]
  exact trueIntegral_on_sub hK₁ hK₂ ha ha_ne h₁ h₂ (Set.Iio 0) s

/-- Almost-everywhere congruence of `truePhiPos` in the kernel `K`. -/
theorem truePhiPos_congr_ae {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a)
    (hK : K₁ =ᵐ[volume] K₂) :
    truePhiPos K₁ a hK₁ ha ha_ne h₁ = truePhiPos K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiPos_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hK] with u hu
  rw [hu]

/-- Almost-everywhere congruence of `truePhiNeg` in the kernel `K`. -/
theorem truePhiNeg_congr_ae {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a)
    (hK : K₁ =ᵐ[volume] K₂) :
    truePhiNeg K₁ a hK₁ ha ha_ne h₁ = truePhiNeg K₂ a hK₂ ha ha_ne h₂ := by
  ext s
  simp only [truePhiNeg_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hK] with u hu
  rw [hu]

end TrueSymbol

/-! ### Unitary Mellin intertwiner -/

section Intertwiner

/-- An almost-everywhere odd scaling function that is almost-everywhere positive on `(0, ∞)` is
almost-everywhere nonzero on `ℝ`. -/
theorem ae_ne_zero_of_odd_ae_pos {a : ℝ → ℝ}
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u) :
    ∀ᵐ u ∂volume, a u ≠ 0 := by
  have hne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  have hpos_imp : ∀ᵐ u : ℝ ∂volume, 0 < u → 0 < a u :=
    (ae_restrict_iff' measurableSet_Ioi).mp ha_pos
  have hneg_imp : ∀ᵐ u : ℝ ∂volume, 0 < -u → 0 < a (-u) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hpos_imp
  filter_upwards [hne0, ha_odd, hpos_imp, hneg_imp] with u hu0 hodd hpos hneg
  rcases lt_or_gt_of_ne hu0 with hlt | hgt
  · have hpos' : 0 < a (-u) := hneg (neg_pos.mpr hlt)
    rw [hodd] at hpos'
    exact (neg_pos.mp hpos').ne
  · exact (hpos hgt).ne'

private lemma measurePreserving_neg_Ioi_Iio :
    MeasurePreserving (MeasurableEquiv.neg ℝ)
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Iio (0 : ℝ))) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x; simp
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [← hpre, Measure.restrict_map measurable_neg measurableSet_Iio]
  rfl

private lemma measurePreserving_neg_Iio_Ioi :
    MeasurePreserving (MeasurableEquiv.neg ℝ)
      (volume.restrict (Set.Iio (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x; simp
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [← hpre, Measure.restrict_map measurable_neg measurableSet_Ioi]
  rfl

private lemma ae_neg_of_odd_ae_pos {a : ℝ → ℝ}
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u) :
    ∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)), a u < 0 := by
  have hneg : ∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)), 0 < a (-u) :=
    measurePreserving_neg_Iio_Ioi.quasiMeasurePreserving.ae ha_pos
  filter_upwards [ae_restrict_of_ae ha_odd, hneg] with u hodd hpos
  rw [hodd] at hpos
  exact neg_pos.mp hpos

private lemma enorm_mul_le_sq_add_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := by gcongr
      _ = b ^ 2 := (sq b).symm
      _ ≤ a ^ 2 + b ^ 2 := le_add_self
  · calc a * b ≤ a * a := by gcongr
      _ = a ^ 2 := (sq a).symm
      _ ≤ a ^ 2 + b ^ 2 := le_self_add

private lemma lintegral_enorm_sq_lt_top (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ x : ℝ, ‖(h : ℝ → ℂ) x‖ₑ ^ 2 ∂volume < ∞ := by
  have h2 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable h)
  have hne : eLpNorm (h : ℝ → ℂ) 2 volume ≠ ∞ := Lp.eLpNorm_ne_top h
  rw [h2, ENNReal.toReal_ofNat] at hne
  have hsq : ((∫⁻ x : ℝ, ‖(h : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hne
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hsq
  simpa only [ENNReal.rpow_two] using hsq

private lemma integrable_prod_inner_hausdorff (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (h f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦ ⟪(h : ℝ → ℂ) p.1, K p.2 * f (p.1 * a p.2)⟫_ℂ)
      (volume.prod volume) := by
  have hh_meas : Measurable (h : ℝ → ℂ) := (Lp.stronglyMeasurable h).measurable
  have hf_meas : Measurable (f : ℝ → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
      ⟪(h : ℝ → ℂ) p.1, K p.2 * f (p.1 * a p.2)⟫_ℂ) :=
    continuous_inner.measurable.comp ((hh_meas.comp measurable_fst).prodMk
      ((hK.comp measurable_snd).mul
        (hf_meas.comp (measurable_fst.mul (ha.comp measurable_snd)))))
  refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
  have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖⟪(h : ℝ → ℂ) p.1, K p.2 * f (p.1 * a p.2)⟫_ℂ‖ₑ) =
      fun p : ℝ × ℝ ↦ ‖(h : ℝ → ℂ) p.1‖ₑ * ‖K p.2 * f (p.1 * a p.2)‖ₑ := by
    ext p
    rw [RCLike.inner_apply, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, norm_mul,
      RCLike.norm_conj, mul_comm, ENNReal.ofReal_mul (norm_nonneg _)]
  have hm_outer : Measurable (fun p : ℝ × ℝ ↦
      ‖(h : ℝ → ℂ) p.1‖ₑ * ‖K p.2 * f (p.1 * a p.2)‖ₑ) :=
    (hh_meas.comp measurable_fst).eNorm.mul
      (((hK.comp measurable_snd).mul
        (hf_meas.comp (measurable_fst.mul (ha.comp measurable_snd)))).eNorm)
  have hm_inner : ∀ x : ℝ, Measurable (fun u : ℝ ↦ ‖K u * f (x * a u)‖ₑ) := fun x ↦
    ((hK.mul (hf_meas.comp (measurable_const.mul ha))).eNorm)
  have hm_h2 : Measurable (fun x : ℝ ↦ ‖(h : ℝ → ℂ) x‖ₑ ^ 2) := (hh_meas.eNorm).pow_const 2
  have hfin_haus : ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2 ∂volume < ∞ :=
    (hausdorffOp_lintegral_enorm_sq_le K a hK ha ha_ne hK_int f).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
        (lintegral_enorm_sq_lt_top f))
  rw [HasFiniteIntegral, hnorm_eq, lintegral_prod _ hm_outer.aemeasurable]
  calc ∫⁻ x : ℝ, ∫⁻ u : ℝ, ‖(h : ℝ → ℂ) x‖ₑ * ‖K u * f (x * a u)‖ₑ ∂volume ∂volume
      = ∫⁻ x : ℝ, ‖(h : ℝ → ℂ) x‖ₑ * ∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        exact lintegral_const_mul _ (hm_inner x)
    _ ≤ ∫⁻ x : ℝ, (‖(h : ℝ → ℂ) x‖ₑ ^ 2 +
          (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2) ∂volume :=
        lintegral_mono fun x ↦ enorm_mul_le_sq_add_sq _ _
    _ = (∫⁻ x : ℝ, ‖(h : ℝ → ℂ) x‖ₑ ^ 2 ∂volume) +
          ∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖K u * f (x * a u)‖ₑ ∂volume) ^ 2 ∂volume :=
        lintegral_add_left hm_h2 _
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨lintegral_enorm_sq_lt_top h, hfin_haus⟩

private lemma inner_hausdorffOp_eq_integral_u (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (ha_ne : ∀ᵐ u ∂volume, a u ≠ 0)
    (hK_int : HasHausdorffWeight K a) (h f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪h, hausdorffOp K a hK ha ha_ne hK_int f⟫_ℂ =
      (∫ u in Set.Ioi (0 : ℝ), K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ) +
        ∫ u in Set.Iio (0 : ℝ), K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ := by
  have hprod := integrable_prod_inner_hausdorff K a hK ha ha_ne hK_int h f
  have hmul (u : ℝ) : (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, K u * (f : ℝ → ℂ) (x * a u)⟫_ℂ) =
      fun x : ℝ ↦ K u * ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ := funext fun x ↦ by
    simp only [RCLike.inner_apply]; ring
  have hinner_eq : ⟪h, hausdorffOp K a hK ha ha_ne hK_int f⟫_ℂ =
      ∫ u : ℝ, K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ := by
    rw [L2.inner_def]
    have hcongr : (fun x : ℝ ↦
        ⟪(h : ℝ → ℂ) x, (hausdorffOp K a hK ha ha_ne hK_int f : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
        fun x : ℝ ↦ ∫ u : ℝ, ⟪(h : ℝ → ℂ) x, K u * f (x * a u)⟫_ℂ := by
      filter_upwards [hausdorffOp_apply_ae K a hK ha ha_ne hK_int f,
        hausdorffOp_integrable_ae K a hK ha ha_ne hK_int f] with x hx hx_int
      rw [hx]
      exact ((innerSL ℂ ((h : ℝ → ℂ) x)).integral_comp_comm hx_int).symm
    rw [integral_congr_ae hcongr, (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hmul u, integral_const_mul]
  have hu_int : Integrable (fun u : ℝ ↦ K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ)
      volume := by
    refine hprod.integral_prod_right.congr (.of_forall fun u ↦ ?_)
    dsimp only
    rw [hmul u, integral_const_mul]
  rw [hinner_eq, ← integral_add_compl measurableSet_Ioi hu_int, compl_Ioi,
    setIntegral_congr_set Iio_ae_eq_Iic.symm]

private lemma map_mul_left_Ioi_aux {c : ℝ} (hc : 0 < c) :
    (volume.restrict (Set.Ioi (0 : ℝ))).map (fun x : ℝ ↦ c * x) =
      ENNReal.ofReal c⁻¹ • (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x; simp [mul_pos_iff_of_pos_left hc]
  have hmap : Measure.map (fun x : ℝ ↦ c * x) (volume : Measure ℝ) =
      ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 hc)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  conv_lhs =>
    rw [← hpre, ← Measure.restrict_map (measurable_const_mul c) measurableSet_Ioi, hmap,
      Measure.restrict_smul]

private lemma qmp_mul_left_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x)
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  ⟨(measurable_const_mul c).aemeasurable,
    (map_mul_left_Ioi_aux hc).symm ▸ Measure.AbsolutelyContinuous.rfl.smul_left _⟩

private lemma integral_inner_split_eq (h f : Lp ℂ 2 (volume : Measure ℝ)) (c : ℝ)
    (g₁ g₂ : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg₁ : (fun x : ℝ ↦ (f : ℝ → ℂ) (x * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₁)
    (hg₂ : (fun x : ℝ ↦ (f : ℝ → ℂ) ((-x) * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) :
    ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ =
      ⟪(splitHalfLineEquiv h).fst, g₁⟫_ℂ + ⟪(splitHalfLineEquiv h).snd, g₂⟫_ℂ := by
  have hi1 : Integrable (fun x : ℝ ↦
      ⟪((splitHalfLineEquiv h).fst : ℝ → ℂ) x, (g₁ : ℝ → ℂ) x⟫_ℂ)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    L2.integrable_inner (𝕜 := ℂ) _ _
  have hi2 : Integrable (fun x : ℝ ↦
      ⟪((splitHalfLineEquiv h).snd : ℝ → ℂ) x, (g₂ : ℝ → ℂ) x⟫_ℂ)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    L2.integrable_inner (𝕜 := ℂ) _ _
  have hae1 : (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ ↦ ⟪((splitHalfLineEquiv h).fst : ℝ → ℂ) x, (g₁ : ℝ → ℂ) x⟫_ℂ := by
    filter_upwards [coeFn_splitHalfLineEquiv_fst h, hg₁] with x hx1 hx2
    rw [hx1, hx2]
  have hae2 : (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) (-x), (f : ℝ → ℂ) ((-x) * c)⟫_ℂ) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun x : ℝ ↦ ⟪((splitHalfLineEquiv h).snd : ℝ → ℂ) x, (g₂ : ℝ → ℂ) x⟫_ℂ := by
    filter_upwards [coeFn_splitHalfLineEquiv_snd h, hg₂] with x hx1 hx2
    rw [hx1, hx2]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ)
      (Set.Ioi (0 : ℝ)) volume :=
    hi1.congr hae1.symm
  have hint_neg_Ioi : IntegrableOn (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) (-x), (f : ℝ → ℂ) ((-x) * c)⟫_ℂ)
      (Set.Ioi (0 : ℝ)) volume :=
    hi2.congr hae2.symm
  have hint_neg : IntegrableOn (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ)
      (Set.Iio (0 : ℝ)) volume :=
    (measurePreserving_neg_Ioi_Iio.integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp hint_neg_Ioi
  have hint_compl : IntegrableOn (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ)
      (Set.Ioi (0 : ℝ))ᶜ volume := by
    rw [compl_Ioi]
    exact hint_neg.congr_set_ae Iio_ae_eq_Iic.symm
  have hint_all : Integrable (fun x : ℝ ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioi (0 : ℝ))]
    exact hint_pos.union hint_compl
  have hneg_int : (∫ x in Set.Iio (0 : ℝ), ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), ⟪(h : ℝ → ℂ) (-x), (f : ℝ → ℂ) ((-x) * c)⟫_ℂ := by
    rw [← measurePreserving_neg_Ioi_Iio.integral_comp'
      (g := fun x ↦ ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ)]
    simp only [MeasurableEquiv.neg_apply]
  rw [← integral_add_compl measurableSet_Ioi hint_all, compl_Ioi,
    setIntegral_congr_set Iio_ae_eq_Iic.symm, integral_congr_ae hae1, L2.inner_def,
    hneg_int, integral_congr_ae hae2, L2.inner_def]

private lemma inner_dilateHalfLine_mellin (g₁ g₂ : Lp ℂ 2 (volume.restrict (Set.Ioi (0 : ℝ))))
    {d : ℝ} (hd : 0 < d) :
    ⟪g₁, dilateHalfLine d hd g₂⟫_ℂ =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        ∫ s : ℝ, ((d : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(mellinHalfLineEquiv g₁ : ℝ → ℂ) s, (mellinHalfLineEquiv g₂ : ℝ → ℂ) s⟫_ℂ := by
  rw [← mellinHalfLineEquiv.inner_map_map, L2.inner_def]
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hsqrt_cpow : (d : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hd.le, Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  have hcongr : (fun s : ℝ ↦ ⟪(mellinHalfLineEquiv g₁ : ℝ → ℂ) s,
      (mellinHalfLineEquiv (dilateHalfLine d hd g₂) : ℝ → ℂ) s⟫_ℂ) =ᵐ[volume]
      fun s : ℝ ↦ ((Real.sqrt d : ℝ) : ℂ)⁻¹ * (((d : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
        ⟪(mellinHalfLineEquiv g₁ : ℝ → ℂ) s, (mellinHalfLineEquiv g₂ : ℝ → ℂ) s⟫_ℂ) := by
    filter_upwards [mellinHalfLineEquiv_dilate hd g₂] with s hs
    rw [hs, ← smul_eq_mul, inner_smul_right]
    have hpow : (d : ℂ) ^ (-(1 / 2 : ℂ) - (s : ℂ) * Complex.I) =
        ((Real.sqrt d : ℝ) : ℂ)⁻¹ * (d : ℂ) ^ (-(s : ℂ) * Complex.I) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hd_ne, hsqrt_cpow, ← neg_mul]
    rw [hpow, mul_assoc]
  rw [integral_congr_ae hcongr, integral_const_mul]

private lemma inner_dilate_eq_of_pos (h f : Lp ℂ 2 (volume : Measure ℝ)) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ =
      ((Real.sqrt |c| : ℝ) : ℂ)⁻¹ *
        ((∫ s : ℝ, ((|c| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
              (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) +
          ∫ s : ℝ, ((|c| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
              (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) := by
  have hg₁ : (fun x : ℝ ↦ (f : ℝ → ℂ) (x * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (dilateHalfLine c hc (splitHalfLineEquiv f).fst : ℝ → ℂ) := by
    have hcomp := (qmp_mul_left_Ioi hc).ae_eq_comp (coeFn_splitHalfLineEquiv_fst f)
    filter_upwards [coeFn_dilateHalfLine hc (splitHalfLineEquiv f).fst, hcomp] with x h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, mul_comm x c]
  have hg₂ : (fun x : ℝ ↦ (f : ℝ → ℂ) ((-x) * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (dilateHalfLine c hc (splitHalfLineEquiv f).snd : ℝ → ℂ) := by
    have hcomp := (qmp_mul_left_Ioi hc).ae_eq_comp (coeFn_splitHalfLineEquiv_snd f)
    filter_upwards [coeFn_dilateHalfLine hc (splitHalfLineEquiv f).snd, hcomp] with x h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, show -(c * x) = (-x) * c by ring]
  rw [integral_inner_split_eq h f c _ _ hg₁ hg₂,
    inner_dilateHalfLine_mellin _ _ hc, inner_dilateHalfLine_mellin _ _ hc,
    abs_of_pos hc, mul_add]

private lemma inner_dilate_eq_of_neg (h f : Lp ℂ 2 (volume : Measure ℝ)) {c : ℝ} (hc : c < 0) :
    ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * c)⟫_ℂ =
      ((Real.sqrt |c| : ℝ) : ℂ)⁻¹ *
        ((∫ s : ℝ, ((|c| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
              (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) +
          ∫ s : ℝ, ((|c| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
              (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) := by
  have hd : 0 < -c := neg_pos.mpr hc
  have hg₁ : (fun x : ℝ ↦ (f : ℝ → ℂ) (x * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (dilateHalfLine (-c) hd (splitHalfLineEquiv f).snd : ℝ → ℂ) := by
    have hcomp := (qmp_mul_left_Ioi hd).ae_eq_comp (coeFn_splitHalfLineEquiv_snd f)
    filter_upwards [coeFn_dilateHalfLine hd (splitHalfLineEquiv f).snd, hcomp] with x h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, show -((-c) * x) = x * c by ring]
  have hg₂ : (fun x : ℝ ↦ (f : ℝ → ℂ) ((-x) * c)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (dilateHalfLine (-c) hd (splitHalfLineEquiv f).fst : ℝ → ℂ) := by
    have hcomp := (qmp_mul_left_Ioi hd).ae_eq_comp (coeFn_splitHalfLineEquiv_fst f)
    filter_upwards [coeFn_dilateHalfLine hd (splitHalfLineEquiv f).fst, hcomp] with x h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, show (-c) * x = (-x) * c by ring]
  rw [integral_inner_split_eq h f c _ _ hg₁ hg₂,
    inner_dilateHalfLine_mellin _ _ hd, inner_dilateHalfLine_mellin _ _ hd,
    abs_of_neg hc, mul_add]

private lemma integrable_true_mul_inner (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (hK_int : HasHausdorffWeight K a)
    (S : Set ℝ) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ ↦
      (K p.1 / ((Real.sqrt |a p.1| : ℝ) : ℂ)) *
        ((|a p.1| : ℝ) : ℂ) ^ (-(p.2 : ℂ) * Complex.I) *
        ⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ)
      ((volume.restrict S).prod volume) := by
  have hg₁ : Measurable (g₁ : ℝ → ℂ) := (Lp.stronglyMeasurable g₁).measurable
  have hg₂ : Measurable (g₂ : ℝ → ℂ) := (Lp.stronglyMeasurable g₂).measurable
  have hfun_eq : (fun p : ℝ × ℝ ↦
      (K p.1 / ((Real.sqrt |a p.1| : ℝ) : ℂ)) *
        ((|a p.1| : ℝ) : ℂ) ^ (-(p.2 : ℂ) * Complex.I) *
        ⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ) =
      fun p : ℝ × ℝ ↦
        (K p.1 / ((Real.sqrt |a p.1| : ℝ) : ℂ)) *
          Complex.exp (((Real.log |a p.1| : ℝ) : ℂ) * (-(p.2 : ℂ) * Complex.I)) *
          ⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ := by
    ext p
    by_cases h0 : a p.1 = 0
    · simp [h0]
    · have hpos : 0 < |a p.1| := abs_pos.mpr h0
      have hcpow : ((|a p.1| : ℝ) : ℂ) ^ (-(p.2 : ℂ) * Complex.I) =
          Complex.exp (((Real.log |a p.1| : ℝ) : ℂ) * (-(p.2 : ℂ) * Complex.I)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
          ← Complex.ofReal_log hpos.le]
      rw [hcpow]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      (K p.1 / ((Real.sqrt |a p.1| : ℝ) : ℂ)) *
        Complex.exp (((Real.log |a p.1| : ℝ) : ℂ) * (-(p.2 : ℂ) * Complex.I)) *
        ⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ K p.1 / ((Real.sqrt |a p.1| : ℝ) : ℂ)) :=
      (hK.comp measurable_fst).div (Complex.continuous_ofReal.measurable.comp
        ((continuous_abs.measurable.comp (ha.comp measurable_fst)).sqrt))
    have h2 : Measurable (fun p : ℝ × ℝ ↦
        Complex.exp (((Real.log |a p.1| : ℝ) : ℂ) * (-(p.2 : ℂ) * Complex.I))) :=
      Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp (continuous_abs.measurable.comp (ha.comp measurable_fst)))).mul
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).neg.mul measurable_const))
    have h3 : Measurable (fun p : ℝ × ℝ ↦ ⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ) :=
      continuous_inner.measurable.comp ((hg₁.comp measurable_snd).prodMk (hg₂.comp measurable_snd))
    exact (h1.mul h2).mul h3
  have hprod_bound : Integrable (fun p : ℝ × ℝ ↦
      (‖K p.1‖ / Real.sqrt |a p.1|) * ‖⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ‖)
      ((volume.restrict S).prod volume) :=
    hK_int.norm_integrable.restrict.mul_prod (L2.integrable_inner (𝕜 := ℂ) g₁ g₂).norm
  refine hprod_bound.mono' (hfun_eq ▸ hmeas.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖K p.1‖ / Real.sqrt |a p.1| * ‖((|a p.1| : ℝ) : ℂ) ^ (-(p.2 : ℂ) * Complex.I)‖ *
        ‖⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ‖
      ≤ ‖K p.1‖ / Real.sqrt |a p.1| * 1 * ‖⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ‖ := by
        gcongr
        exact norm_abs_cpow_neg_mul_I_le _ _
    _ = (‖K p.1‖ / Real.sqrt |a p.1|) * ‖⟪(g₁ : ℝ → ℂ) p.2, (g₂ : ℝ → ℂ) p.2⟫_ℂ‖ := by
        rw [mul_one]

private lemma integral_truePhi_mul_inner (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (hK_int : HasHausdorffWeight K a)
    (S : Set ℝ) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) =
      ∫ s : ℝ, (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) *
        ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ := by
  have hprod := integrable_true_mul_inner K a hK ha hK_int S g₁ g₂
  have hlhs : (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
        ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) =
      ∫ u in S, ∫ s : ℝ, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
        ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ := by
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    ring
  have hrhs : (∫ s : ℝ, ∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
      ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) =
      ∫ s : ℝ, (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) *
        ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    exact integral_mul_const _ _
  rw [hlhs, ← hrhs, (integral_prod _ hprod).symm.trans (integral_prod_symm _ hprod)]

private lemma integrable_u_truePhi_mul_inner (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (hK_int : HasHausdorffWeight K a)
    (S : Set ℝ) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun u : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
        ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) (volume.restrict S) := by
  have hprod := integrable_true_mul_inner K a hK ha hK_int S g₁ g₂
  refine hprod.integral_prod_left.congr (.of_forall fun u ↦ ?_)
  dsimp only
  rw [show (fun s : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) * ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) =
      fun s : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        (((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) * ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) from
    funext fun s ↦ mul_assoc _ _ _, integral_const_mul]

private lemma integral_u_truePhi_pair (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a) (hK_int : HasHausdorffWeight K a)
    (S : Set ℝ) (g₁ g₂ g₃ g₄ : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ((∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) +
        ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(g₃ : ℝ → ℂ) s, (g₄ : ℝ → ℂ) s⟫_ℂ)) =
      (∫ s : ℝ, (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) *
          ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) +
        ∫ s : ℝ, (∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
            ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I)) *
          ⟪(g₃ : ℝ → ℂ) s, (g₄ : ℝ → ℂ) s⟫_ℂ := by
  have hadd : (fun u : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
      ((∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) +
        ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
          ⟪(g₃ : ℝ → ℂ) s, (g₄ : ℝ → ℂ) s⟫_ℂ)) =
      fun u : ℝ ↦ ((K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) +
        ((K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
            ⟪(g₃ : ℝ → ℂ) s, (g₄ : ℝ → ℂ) s⟫_ℂ) :=
    funext fun u ↦ mul_add _ _ _
  rw [hadd, integral_add
      (integrable_u_truePhi_mul_inner K a hK ha hK_int S g₁ g₂)
      (integrable_u_truePhi_mul_inner K a hK ha hK_int S g₃ g₄),
    integral_truePhi_mul_inner K a hK ha hK_int S g₁ g₂,
    integral_truePhi_mul_inner K a hK ha hK_int S g₃ g₄]

private lemma inner_mellinSplit_matrixMulOpBCF (φ₁ φ₂ : ℝ →ᵇ ℂ)
    (h f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪mellinSplitEquiv h, matrixMulOpBCF (circulantBCF φ₁ φ₂) (mellinSplitEquiv f)⟫_ℂ =
      (∫ s : ℝ, φ₁ s * ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
          (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) +
        (∫ s : ℝ, φ₁ s * ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
          (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) +
        ((∫ s : ℝ, φ₂ s * ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
          (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) +
        (∫ s : ℝ, φ₂ s * ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
          (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ)) := by
  let U h₀ := (mellinHalfLineEquiv (splitHalfLineEquiv h₀).fst : ℝ → ℂ)
  let V h₀ := (mellinHalfLineEquiv (splitHalfLineEquiv h₀).snd : ℝ → ℂ)
  have hpt : (fun s : ℝ ↦ ⟪(mellinSplitEquiv h : ℝ → EuclideanSpace ℂ (Fin 2)) s,
      (matrixMulOpBCF (circulantBCF φ₁ φ₂) (mellinSplitEquiv f) :
        ℝ → EuclideanSpace ℂ (Fin 2)) s⟫_ℂ) =ᵐ[volume]
      fun s : ℝ ↦
        (φ₁ s * ⟪U h s, U f s⟫_ℂ + φ₁ s * ⟪V h s, V f s⟫_ℂ) +
        (φ₂ s * ⟪U h s, V f s⟫_ℂ + φ₂ s * ⟪V h s, U f s⟫_ℂ) := by
    filter_upwards [coeFn_mellinSplitEquiv h,
      coeFn_matrixMulOpBCF (circulantBCF φ₁ φ₂) (mellinSplitEquiv f),
      coeFn_mellinSplitEquiv f] with s hh hM hf
    rw [hh, hM, hf, circulantBCF_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have h0 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (circulantMat (φ₁ s) (φ₂ s))
        (WithLp.toLp 2 ![U f s, V f s])) 0 = φ₁ s * U f s + φ₂ s * V f s := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp
    have h1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (circulantMat (φ₁ s) (φ₂ s))
        (WithLp.toLp 2 ![U f s, V f s])) 1 = φ₂ s * U f s + φ₁ s * V f s := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp
    change ⟪(WithLp.toLp 2 ![U h s, V h s] : EuclideanSpace ℂ (Fin 2)) 0, _⟫_ℂ +
        ⟪(WithLp.toLp 2 ![U h s, V h s] : EuclideanSpace ℂ (Fin 2)) 1, _⟫_ℂ = _
    rw [h0, h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply]
    ring
  have hint_term (φ : ℝ →ᵇ ℂ) (g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)) :
      Integrable (fun s : ℝ ↦ φ s * ⟪(g₁ : ℝ → ℂ) s, (g₂ : ℝ → ℂ) s⟫_ℂ) volume := by
    refine ((L2.integrable_inner (𝕜 := ℂ) g₁ g₂).norm.const_mul ‖φ‖).mono' ?_
      (.of_forall fun s ↦ ?_)
    · exact (φ.continuous.measurable.mul
        (continuous_inner.measurable.comp
          ((Lp.stronglyMeasurable g₁).measurable.prodMk
            (Lp.stronglyMeasurable g₂).measurable))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm s) (norm_nonneg _)
  let f₁ : ℝ → ℂ := fun s ↦ φ₁ s * ⟪U h s, U f s⟫_ℂ
  let f₂ : ℝ → ℂ := fun s ↦ φ₁ s * ⟪V h s, V f s⟫_ℂ
  let f₃ : ℝ → ℂ := fun s ↦ φ₂ s * ⟪U h s, V f s⟫_ℂ
  let f₄ : ℝ → ℂ := fun s ↦ φ₂ s * ⟪V h s, U f s⟫_ℂ
  have hi₁ : Integrable f₁ volume := hint_term φ₁ _ _
  have hi₂ : Integrable f₂ volume := hint_term φ₁ _ _
  have hi₃ : Integrable f₃ volume := hint_term φ₂ _ _
  have hi₄ : Integrable f₄ volume := hint_term φ₂ _ _
  have hpt' : (fun s : ℝ ↦ ⟪(mellinSplitEquiv h : ℝ → EuclideanSpace ℂ (Fin 2)) s,
      (matrixMulOpBCF (circulantBCF φ₁ φ₂) (mellinSplitEquiv f) :
        ℝ → EuclideanSpace ℂ (Fin 2)) s⟫_ℂ) =ᵐ[volume] ((f₁ + f₂) + (f₃ + f₄)) := hpt
  rw [L2.inner_def, integral_congr_ae hpt']
  change ∫ s : ℝ, ((f₁ + f₂) s + (f₃ + f₄) s) = _
  rw [integral_add (hi₁.add hi₂) (hi₃.add hi₄)]
  change (∫ s : ℝ, (f₁ s + f₂ s)) + (∫ s : ℝ, (f₃ s + f₄ s)) = _
  rw [integral_add hi₁ hi₂, integral_add hi₃ hi₄]

/-- **Fundamental unitary Mellin intertwiner**: under almost-everywhere oddness of `a` and
almost-everywhere positivity of `a` on `(0, ∞)`, conjugation by `mellinSplitEquiv` carries
`hausdorffOp K a ...` onto the $2 \times 2$ circulant multiplication operator
`matrixMulOpBCF (trueSymbolBCF K a ...)`. -/
theorem conj_mellinSplitEquiv_hausdorffOp (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (hK_int : HasHausdorffWeight K a) :
    mellinSplitEquiv.conjStarAlgEquiv
        (hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int) =
      matrixMulOpBCF
        (trueSymbolBCF K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int) := by
  let ha_ne := ae_ne_zero_of_odd_ae_pos ha_odd ha_pos
  let T := hausdorffOp K a hK ha ha_ne hK_int
  let M := matrixMulOpBCF (trueSymbolBCF K a hK ha ha_ne hK_int)
  change mellinSplitEquiv.conjStarAlgEquiv T = M
  refine ContinuousLinearMap.ext fun v ↦ ?_
  refine ext_inner_left ℂ fun w ↦ ?_
  obtain ⟨h, rfl⟩ := mellinSplitEquiv.surjective w
  obtain ⟨f, rfl⟩ := mellinSplitEquiv.surjective v
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, mellinSplitEquiv.symm_apply_apply,
    mellinSplitEquiv.inner_map_map]
  have hIoi : (∫ u in Set.Ioi (0 : ℝ),
      K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ) =
      (∫ s : ℝ, truePhiPos K a hK ha ha_ne hK_int s *
          ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
            (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) +
        ∫ s : ℝ, truePhiPos K a hK ha ha_ne hK_int s *
          ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
            (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ := by
    have hcongr : (fun u : ℝ ↦ K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))]
        fun u : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
              ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
                (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) +
            ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
              ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
                (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) := by
      filter_upwards [ha_pos] with u hu
      rw [inner_dilate_eq_of_pos h f hu, div_eq_mul_inv, mul_assoc]
    rw [integral_congr_ae hcongr, integral_u_truePhi_pair K a hK ha hK_int (Set.Ioi 0)]
    simp only [truePhiPos_apply]
  have hIio : (∫ u in Set.Iio (0 : ℝ),
      K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ) =
      (∫ s : ℝ, truePhiNeg K a hK ha ha_ne hK_int s *
          ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
            (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) +
        ∫ s : ℝ, truePhiNeg K a hK ha ha_ne hK_int s *
          ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
            (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ := by
    have hcongr : (fun u : ℝ ↦ K u * ∫ x : ℝ, ⟪(h : ℝ → ℂ) x, (f : ℝ → ℂ) (x * a u)⟫_ℂ) =ᵐ[
        volume.restrict (Set.Iio (0 : ℝ))]
        fun u : ℝ ↦ (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
              ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).fst : ℝ → ℂ) s,
                (mellinHalfLineEquiv (splitHalfLineEquiv f).snd : ℝ → ℂ) s⟫_ℂ) +
            ∫ s : ℝ, ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) *
              ⟪(mellinHalfLineEquiv (splitHalfLineEquiv h).snd : ℝ → ℂ) s,
                (mellinHalfLineEquiv (splitHalfLineEquiv f).fst : ℝ → ℂ) s⟫_ℂ) := by
      filter_upwards [ae_neg_of_odd_ae_pos ha_odd ha_pos] with u hu
      rw [inner_dilate_eq_of_neg h f hu, div_eq_mul_inv, mul_assoc]
    rw [integral_congr_ae hcongr, integral_u_truePhi_pair K a hK ha hK_int (Set.Iio 0)]
    simp only [truePhiNeg_apply]
  rw [show T = hausdorffOp K a hK ha ha_ne hK_int from rfl,
    inner_hausdorffOp_eq_integral_u K a hK ha ha_ne hK_int h f, hIoi, hIio,
    show M = matrixMulOpBCF (circulantBCF (truePhiPos K a hK ha ha_ne hK_int)
      (truePhiNeg K a hK ha ha_ne hK_int)) from rfl,
    inner_mellinSplit_matrixMulOpBCF]

end Intertwiner

/-! ### Operator norm, uniqueness, commutativity, spectrum, and `holoCalc` -/

section Consequences

private lemma norm_conjStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) (T : H₁ →L[ℂ] H₁) :
    ‖e.conjStarAlgEquiv T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
    exact (T.le_opNorm (e.symm y)).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖T x‖ = ‖e.conjStarAlgEquiv T (e x)‖ := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.norm_map]
    rw [hnorm]
    exact ((e.conjStarAlgEquiv T).le_opNorm (e x)).trans_eq (by rw [e.norm_map])

/-- **Exact operator-norm isometry**:
`‖hausdorffOp K a ...‖ = ‖trueSymbolBCF K a ...‖`. -/
theorem norm_hausdorffOp_eq_trueSymbol (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (hK_int : HasHausdorffWeight K a) :
    ‖hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int‖ =
      ‖trueSymbolBCF K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int‖ := by
  rw [← norm_conjStarAlgEquiv mellinSplitEquiv,
    conj_mellinSplitEquiv_hausdorffOp K a hK ha ha_odd ha_pos hK_int, norm_matrixMulOpBCF]

/-- **Uniqueness of the true Mellin symbol**: two generalized Hausdorff operators with the same
scaling function `a` coincide iff their true symbol components `truePhiPos` and `truePhiNeg`
coincide. -/
theorem hausdorffOp_eq_iff_truePhi {K₁ K₂ : ℝ → ℂ} {a : ℝ → ℝ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    hausdorffOp K₁ a hK₁ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₁ =
        hausdorffOp K₂ a hK₂ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₂ ↔
      truePhiPos K₁ a hK₁ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₁ =
          truePhiPos K₂ a hK₂ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₂ ∧
        truePhiNeg K₁ a hK₁ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₁ =
          truePhiNeg K₂ a hK₂ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₂ := by
  let ha_ne := ae_ne_zero_of_odd_ae_pos ha_odd ha_pos
  constructor
  · intro heq
    have hM : matrixMulOpBCF (trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ -
        trueSymbolBCF K₂ a hK₂ ha ha_ne h₂) = 0 := by
      rw [map_sub, ← conj_mellinSplitEquiv_hausdorffOp K₁ a hK₁ ha ha_odd ha_pos h₁,
        ← conj_mellinSplitEquiv_hausdorffOp K₂ a hK₂ ha ha_odd ha_pos h₂, heq, sub_self]
    have hnorm : ‖trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ - trueSymbolBCF K₂ a hK₂ ha ha_ne h₂‖ = 0 := by
      rw [← norm_matrixMulOpBCF, hM, norm_zero]
    have hsym : trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ = trueSymbolBCF K₂ a hK₂ ha ha_ne h₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    constructor
    · ext s
      have h00 := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ s 0 0) hsym
      simpa only [trueSymbolBCF_apply, circulantMat_apply, ↓reduceIte] using h00
    · ext s
      have h01 := congrArg (fun Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ ↦ Φ s 0 1) hsym
      simpa only [trueSymbolBCF_apply, circulantMat_apply, Fin.reduceEq, ↓reduceIte] using h01
  · rintro ⟨hpos, hneg⟩
    refine mellinSplitEquiv.conjStarAlgEquiv.injective ?_
    have h1 := conj_mellinSplitEquiv_hausdorffOp K₁ a hK₁ ha ha_odd ha_pos h₁
    have h2 := conj_mellinSplitEquiv_hausdorffOp K₂ a hK₂ ha ha_odd ha_pos h₂
    have hsym : trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ = trueSymbolBCF K₂ a hK₂ ha ha_ne h₂ := by
      rw [trueSymbolBCF, trueSymbolBCF, hpos, hneg]
    calc mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₁ a hK₁ ha ha_ne h₁)
        = matrixMulOpBCF (trueSymbolBCF K₁ a hK₁ ha ha_ne h₁) := h1
      _ = matrixMulOpBCF (trueSymbolBCF K₂ a hK₂ ha ha_ne h₂) := by rw [hsym]
      _ = mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₂ a hK₂ ha ha_ne h₂) := h2.symm

/-- **Commutativity of generalized Hausdorff operators** with the same scaling function `a`. -/
theorem hausdorffOp_comm (K₁ K₂ : ℝ → ℂ) (a : ℝ → ℝ)
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    hausdorffOp K₁ a hK₁ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₁ *
        hausdorffOp K₂ a hK₂ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₂ =
      hausdorffOp K₂ a hK₂ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₂ *
        hausdorffOp K₁ a hK₁ ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) h₁ := by
  let ha_ne := ae_ne_zero_of_odd_ae_pos ha_odd ha_pos
  refine mellinSplitEquiv.conjStarAlgEquiv.injective ?_
  have h1 := conj_mellinSplitEquiv_hausdorffOp K₁ a hK₁ ha ha_odd ha_pos h₁
  have h2 := conj_mellinSplitEquiv_hausdorffOp K₂ a hK₂ ha ha_odd ha_pos h₂
  have hsym : trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ * trueSymbolBCF K₂ a hK₂ ha ha_ne h₂ =
      trueSymbolBCF K₂ a hK₂ ha ha_ne h₂ * trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ := by
    ext s i j
    simp only [mul_apply, trueSymbolBCF_apply, circulantMat_mul]
    ring_nf
  calc mellinSplitEquiv.conjStarAlgEquiv
        (hausdorffOp K₁ a hK₁ ha ha_ne h₁ * hausdorffOp K₂ a hK₂ ha ha_ne h₂)
      = mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₁ a hK₁ ha ha_ne h₁) *
          mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₂ a hK₂ ha ha_ne h₂) :=
        map_mul mellinSplitEquiv.conjStarAlgEquiv _ _
    _ = matrixMulOpBCF (trueSymbolBCF K₁ a hK₁ ha ha_ne h₁ *
          trueSymbolBCF K₂ a hK₂ ha ha_ne h₂) := by rw [h1, h2, ← map_mul]
    _ = matrixMulOpBCF (trueSymbolBCF K₂ a hK₂ ha ha_ne h₂ *
          trueSymbolBCF K₁ a hK₁ ha ha_ne h₁) := by rw [hsym]
    _ = mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₂ a hK₂ ha ha_ne h₂) *
          mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K₁ a hK₁ ha ha_ne h₁) := by
        rw [map_mul, h1, h2]
    _ = mellinSplitEquiv.conjStarAlgEquiv
          (hausdorffOp K₂ a hK₂ ha ha_ne h₂ * hausdorffOp K₁ a hK₁ ha ha_ne h₁) :=
        (map_mul mellinSplitEquiv.conjStarAlgEquiv _ _).symm

/-- **Spectrum identification**:
`σ(hausdorffOp K a ...) = closure (range (φ₊ + φ₋) ∪ range (φ₊ - φ₋))`. -/
theorem spectrum_hausdorffOp (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (hK_int : HasHausdorffWeight K a) :
    spectrum ℂ (hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int) =
      closure (Set.range (fun s ↦
          truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s +
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s) ∪
        Set.range (fun s ↦
          truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s -
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s)) := by
  have hconj := conj_mellinSplitEquiv_hausdorffOp K a hK ha ha_odd ha_pos hK_int
  have hspec := AlgEquiv.spectrum_eq mellinSplitEquiv.conjStarAlgEquiv.toAlgEquiv
    (hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int)
  change spectrum ℂ (mellinSplitEquiv.conjStarAlgEquiv _) = _ at hspec
  rw [← hspec, hconj, trueSymbolBCF, spectrum_matrixMulOpBCF_circulant]

/-- **Holomorphic functional calculus evaluation on `hausdorffOp`**:
`mellinSplitEquiv.conjStarAlgEquiv (holoCalc U F (hausdorffOp K a ...)) = M_{circulant ψ₁ ψ₂}`. -/
theorem holoCalc_hausdorffOp (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK : Measurable K) (ha : Measurable a)
    (ha_odd : ∀ᵐ u ∂volume, a (-u) = -a u)
    (ha_pos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u)
    (hK_int : HasHausdorffWeight K a) {U : Set ℂ} (hU : IsOpen U)
    (hTU : spectrum ℂ
      (hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int) ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (ψ₁ ψ₂ : ℝ →ᵇ ℂ)
    (hψ₁ : ∀ s : ℝ, ψ₁ s =
      (F (truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s +
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s) +
        F (truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s -
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s)) / 2)
    (hψ₂ : ∀ s : ℝ, ψ₂ s =
      (F (truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s +
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s) -
        F (truePhiPos K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s -
            truePhiNeg K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int s)) / 2) :
    mellinSplitEquiv.conjStarAlgEquiv (ContinuousLinearMap.holoCalc U F
        (hausdorffOp K a hK ha (ae_ne_zero_of_odd_ae_pos ha_odd ha_pos) hK_int)) =
      matrixMulOpBCF (circulantBCF ψ₁ ψ₂) := by
  let ha_ne := ae_ne_zero_of_odd_ae_pos ha_odd ha_pos
  have hconj_calc : mellinSplitEquiv.conjStarAlgEquiv (ContinuousLinearMap.holoCalc U F
      (hausdorffOp K a hK ha ha_ne hK_int)) =
      ContinuousLinearMap.holoCalc U F
        (mellinSplitEquiv.conjStarAlgEquiv (hausdorffOp K a hK ha ha_ne hK_int)) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
    exact (ContinuousLinearMap.holoCalc_conj mellinSplitEquiv.toContinuousLinearEquiv
      hU hTU hF).symm
  have hconj := conj_mellinSplitEquiv_hausdorffOp K a hK ha ha_odd ha_pos hK_int
  have hspec : spectrum ℂ (matrixMulOpBCF (circulantBCF
      (truePhiPos K a hK ha ha_ne hK_int) (truePhiNeg K a hK ha ha_ne hK_int))) ⊆ U := by
    have hse := AlgEquiv.spectrum_eq mellinSplitEquiv.conjStarAlgEquiv.toAlgEquiv
      (hausdorffOp K a hK ha ha_ne hK_int)
    change spectrum ℂ (mellinSplitEquiv.conjStarAlgEquiv _) = _ at hse
    rw [← trueSymbolBCF, ← hconj, hse]
    exact hTU
  rw [hconj_calc, hconj, trueSymbolBCF]
  exact holoCalc_matrixMulOpBCF_circulant
    (truePhiPos K a hK ha ha_ne hK_int) (truePhiNeg K a hK ha ha_ne hK_int)
    hU hspec hF ψ₁ ψ₂ hψ₁ hψ₂

end Consequences

/-! ### Paper's literal `\eqref{phi+}`--`\eqref{phi-}` definitions and classical agreement -/

section PaperLiteral

/-- Exponential pullback kernel $K_+(t) = \frac{K(e^{-t}) e^{-t}}{|a(e^{-t})|^{1/2}}$ from
`\eqref{phi+}`--`\eqref{phi-}` of the paper. -/
def paperKPlus (K : ℝ → ℂ) (a : ℝ → ℝ) (t : ℝ) : ℂ :=
  K (Real.exp (-t)) * (Real.exp (-t) : ℂ) / ((Real.sqrt |a (Real.exp (-t))| : ℝ) : ℂ)

/-- Exponential pullback kernel $K_-(t) = \frac{K(-e^{-t}) e^{-t}}{|a(e^{-t})|^{1/2}}$ from
`\eqref{phi+}`--`\eqref{phi-}` of the paper. -/
def paperKMinus (K : ℝ → ℂ) (a : ℝ → ℝ) (t : ℝ) : ℂ :=
  K (-Real.exp (-t)) * (Real.exp (-t) : ℂ) / ((Real.sqrt |a (Real.exp (-t))| : ℝ) : ℂ)

private lemma integrable_comp_exp_neg (g : ℝ → ℂ) :
    Integrable (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * g (Real.exp (-t))) volume ↔
      IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
  have hneg : Integrable (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * g (Real.exp (-t))) volume ↔
      Integrable (fun x : ℝ ↦ (Real.exp x : ℂ) * g (Real.exp x)) volume := by
    simpa only [Function.comp_def, MeasurableEquiv.neg_apply] using
      (Measure.measurePreserving_neg volume).integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (g := fun x : ℝ ↦ (Real.exp x : ℂ) * g (Real.exp x))
  have hsmul : (fun x : ℝ ↦ (Real.exp x : ℂ) * g (Real.exp x)) =
      fun x : ℝ ↦ Real.exp x • g (Real.exp x) := funext fun x ↦ by
    rw [Complex.real_smul]
  rw [hneg, hsmul, integrable_comp_exp]

private lemma integral_comp_exp_neg (g : ℝ → ℂ) :
    ∫ t : ℝ, (Real.exp (-t) : ℂ) * g (Real.exp (-t)) = ∫ u in Set.Ioi (0 : ℝ), g u := by
  have h1 : (∫ t : ℝ, (Real.exp (-t) : ℂ) * g (Real.exp (-t))) =
      ∫ x : ℝ, (Real.exp x : ℂ) * g (Real.exp x) :=
    integral_neg_eq_self (fun x : ℝ ↦ (Real.exp x : ℂ) * g (Real.exp x)) volume
  have hsmul : (fun x : ℝ ↦ (Real.exp x : ℂ) * g (Real.exp x)) =
      fun x : ℝ ↦ Real.exp x • g (Real.exp x) := funext fun x ↦ by
    rw [Complex.real_smul]
  rw [h1, hsmul, integral_comp_exp]

/-- Integrability of `paperKPlus K a` on `ℝ` under `HasHausdorffWeight K a`. -/
theorem integrable_paperKPlus {K : ℝ → ℂ} {a : ℝ → ℝ} (hK_int : HasHausdorffWeight K a) :
    Integrable (paperKPlus K a) volume := by
  have hfun : paperKPlus K a =
      fun t : ℝ ↦ (Real.exp (-t) : ℂ) *
        (K (Real.exp (-t)) / ((Real.sqrt |a (Real.exp (-t))| : ℝ) : ℂ)) :=
    funext fun t ↦ by simp only [paperKPlus]; ring
  rw [hfun, integrable_comp_exp_neg (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ))]
  exact ((hasHausdorffWeight_def K a).mp hK_int).integrableOn

/-- Integrability of `paperKMinus K a` on `ℝ` when `a` is almost-everywhere odd on `(0, ∞)` and
`HasHausdorffWeight K a` holds. -/
theorem integrable_paperKMinus {K : ℝ → ℂ} {a : ℝ → ℝ}
    (ha_odd : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), a (-u) = -a u)
    (hK_int : HasHausdorffWeight K a) :
    Integrable (paperKMinus K a) volume := by
  have hIio : IntegrableOn (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Iio (0 : ℝ)) volume :=
    ((hasHausdorffWeight_def K a).mp hK_int).integrableOn
  have hIoi_neg : IntegrableOn (fun u : ℝ ↦ K (-u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) volume :=
    (measurePreserving_neg_Ioi_Iio.integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIio
  have hIoi_odd : IntegrableOn (fun u : ℝ ↦ K (-u) / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi (0 : ℝ)) volume := by
    refine hIoi_neg.congr ?_
    filter_upwards [ha_odd] with u hu
    rw [hu, abs_neg]
  have hfun : paperKMinus K a =
      fun t : ℝ ↦ (Real.exp (-t) : ℂ) *
        (K (-Real.exp (-t)) / ((Real.sqrt |a (Real.exp (-t))| : ℝ) : ℂ)) :=
    funext fun t ↦ by simp only [paperKMinus]; ring
  rw [hfun, integrable_comp_exp_neg (fun u : ℝ ↦ K (-u) / ((Real.sqrt |a u| : ℝ) : ℂ))]
  exact hIoi_odd

private lemma norm_paperIntegrand_le (K : ℝ → ℂ) (a : ℝ → ℝ) (u s : ℝ) :
    ‖(K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)‖ ≤
      ‖K u‖ / Real.sqrt |a u| := by
  by_cases hu : u = 0
  · subst hu
    simp only [abs_zero, Complex.ofReal_zero]
    by_cases hz : (s : ℂ) * Complex.I = 0
    · simp only [hz, Complex.cpow_zero, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), le_refl]
    · simp only [Complex.zero_cpow hz, mul_zero, norm_zero]
      exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  · have hcpow : ‖((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hu)]
      simp
    rw [norm_mul, hcpow, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma continuous_paperIntegral_on {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK_int : HasHausdorffWeight K a) (S : Set ℝ) (hS0 : ∀ᵐ u ∂volume.restrict S, u ≠ 0) :
    Continuous (fun s : ℝ ↦ ∫ u in S,
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)) := by
  have hg_meas : AEStronglyMeasurable (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (volume.restrict S) :=
    ((hasHausdorffWeight_def K a).mp hK_int).aestronglyMeasurable.restrict
  refine MeasureTheory.continuous_of_dominated
    (F := fun (s : ℝ) (u : ℝ) ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))
    (bound := fun u : ℝ ↦ ‖K u‖ / Real.sqrt |a u|)
    (fun (s : ℝ) ↦ hg_meas.mul (((Complex.continuous_ofReal.measurable.comp
      continuous_abs.measurable).pow_const _).aestronglyMeasurable))
    (fun (s : ℝ) ↦ .of_forall fun (u : ℝ) ↦ norm_paperIntegrand_le K a u s)
    hK_int.norm_integrable.restrict ?_
  filter_upwards [hS0] with u hu
  refine continuous_const.mul (Continuous.cpow continuous_const ?_ ?_)
  · exact Complex.continuous_ofReal.mul continuous_const
  · exact fun _ ↦ Complex.mem_slitPlane_iff.2 (Or.inl (by exact_mod_cast abs_pos.mpr hu))

private lemma norm_paperIntegral_on_le {K : ℝ → ℂ} {a : ℝ → ℝ}
    (hK_int : HasHausdorffWeight K a) (S : Set ℝ) (s : ℝ) :
    ‖∫ u in S, (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)‖ ≤
      ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    hK_int.norm_integrable.restrict (.of_forall fun u ↦ norm_paperIntegrand_le K a u s)).trans ?_
  exact setIntegral_le_integral hK_int.norm_integrable
    (ae_of_all _ fun u ↦ div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Literal positive-half-line symbol $\varphi_+(s) = \int_{(0, \infty)} \frac{K(u)|u|^{is}}
{|a(u)|^{1/2}}\,du$ from `\eqref{phi+}` of the paper. -/
def paperPhiPos (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))
    (continuous_paperIntegral_on hK_int (Set.Ioi 0)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ hu.ne'))
    (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)
    (norm_paperIntegral_on_le hK_int (Set.Ioi 0))

/-- Literal negative-half-line symbol $\varphi_-(s) = \int_{(-\infty, 0)} \frac{K(u)|u|^{is}}
{|a(u)|^{1/2}}\,du$ from `\eqref{phi-}` of the paper. -/
def paperPhiNeg (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s : ℝ ↦ ∫ u in Set.Iio (0 : ℝ),
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))
    (continuous_paperIntegral_on hK_int (Set.Iio 0)
      ((ae_restrict_mem measurableSet_Iio).mono fun _ hu ↦ hu.ne))
    (∫ u : ℝ, ‖K u‖ / Real.sqrt |a u|)
    (norm_paperIntegral_on_le hK_int (Set.Iio 0))

/-- Literal $2 \times 2$ circulant symbol $\Phi$ built from `paperPhiPos` and `paperPhiNeg`. -/
def paperSmb (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) :
    ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ :=
  circulantBCF (paperPhiPos K a hK_int) (paperPhiNeg K a hK_int)

@[simp]
theorem paperPhiPos_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    paperPhiPos K a hK_int s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) := by
  rw [paperPhiPos]; rfl

@[simp]
theorem paperPhiNeg_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    paperPhiNeg K a hK_int s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) := by
  rw [paperPhiNeg]; rfl

@[simp]
theorem paperSmb_apply (K : ℝ → ℂ) (a : ℝ → ℝ) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    paperSmb K a hK_int s =
      circulantMat (paperPhiPos K a hK_int s) (paperPhiNeg K a hK_int s) := by
  rw [paperSmb, circulantBCF_apply]

private lemma cpow_abs_exp_neg_eq (s t : ℝ) :
    ((|Real.exp (-t)| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) =
      Complex.exp (-(s * t : ℂ) * Complex.I) := by
  rw [abs_of_pos (Real.exp_pos (-t)),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (-t)).ne'),
    ← Complex.ofReal_log (Real.exp_pos (-t)).le, Real.log_exp]
  congr 1
  push_cast
  ring

/-- Equality between the literal positive-half-line symbol `\eqref{phi+}` and the angular Fourier
transform of `paperKPlus K a`. -/
theorem paperPhiPos_eq_fourierC₀Angle (K : ℝ → ℂ) (a : ℝ → ℝ)
    (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    paperPhiPos K a hK_int s =
      fourierC₀Angle
        (L1ConvStarAlgebra.ofIntegrable (paperKPlus K a) (integrable_paperKPlus hK_int)) s := by
  rw [paperPhiPos_apply, fourierC₀Angle_ofIntegrable_apply,
    ← integral_comp_exp_neg (fun u : ℝ ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [cpow_abs_exp_neg_eq, paperKPlus]
  ring

/-- Equality between the literal negative-half-line symbol `\eqref{phi-}` and the angular Fourier
transform of `paperKMinus K a` when `a` is almost-everywhere odd on `(0, ∞)`. -/
theorem paperPhiNeg_eq_fourierC₀Angle (K : ℝ → ℂ) (a : ℝ → ℝ)
    (ha_odd : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), a (-u) = -a u)
    (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    paperPhiNeg K a hK_int s =
      fourierC₀Angle (L1ConvStarAlgebra.ofIntegrable (paperKMinus K a)
        (integrable_paperKMinus ha_odd hK_int)) s := by
  rw [paperPhiNeg_apply, fourierC₀Angle_ofIntegrable_apply,
    ← measurePreserving_neg_Ioi_Iio.integral_comp' (g := fun u : ℝ ↦
      (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))]
  simp only [MeasurableEquiv.neg_apply]
  have hcongr : (fun u : ℝ ↦
      (K (-u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ)) * ((|-u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ ↦ (K (-u) / ((Real.sqrt |a u| : ℝ) : ℂ)) *
        ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I) := by
    filter_upwards [ha_odd] with u hu
    rw [hu, abs_neg, abs_neg]
  rw [integral_congr_ae hcongr,
    ← integral_comp_exp_neg (fun u : ℝ ↦
      (K (-u) / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|u| : ℝ) : ℂ) ^ ((s : ℂ) * Complex.I))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [cpow_abs_exp_neg_eq, paperKMinus]
  ring

private lemma inv_cpow_neg_mul_I_eq {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ((r⁻¹ : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) = (r : ℂ) ^ ((s : ℂ) * Complex.I) := by
  rw [Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
    show -(s : ℂ) * Complex.I = -((s : ℂ) * Complex.I) by ring, Complex.cpow_neg, inv_inv]

/-- For the classical scaling `a(u) = u⁻¹`, `paperPhiPos` coincides with `truePhiPos`. -/
theorem paperPhiPos_eq_truePhiPos_of_inv (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K (fun u ↦ u⁻¹)) :
    paperPhiPos K (fun u ↦ u⁻¹) hK_int =
      truePhiPos K (fun u ↦ u⁻¹) hK measurable_inv
        (ae_ne_zero_of_odd_ae_pos (Eventually.of_forall fun _ : ℝ ↦ inv_neg)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ inv_pos.mpr hu))
        hK_int := by
  ext s
  simp only [paperPhiPos_apply, truePhiPos_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu_pos : 0 < |u| := abs_pos.mpr (Set.mem_Ioi.mp hu).ne'
  rw [abs_inv, inv_cpow_neg_mul_I_eq hu_pos s]

/-- For the classical scaling `a(u) = u⁻¹`, `paperPhiNeg` coincides with `truePhiNeg`. -/
theorem paperPhiNeg_eq_truePhiNeg_of_inv (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K (fun u ↦ u⁻¹)) :
    paperPhiNeg K (fun u ↦ u⁻¹) hK_int =
      truePhiNeg K (fun u ↦ u⁻¹) hK measurable_inv
        (ae_ne_zero_of_odd_ae_pos (Eventually.of_forall fun _ : ℝ ↦ inv_neg)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ inv_pos.mpr hu))
        hK_int := by
  ext s
  simp only [paperPhiNeg_apply, truePhiNeg_apply]
  refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
  have hu_pos : 0 < |u| := abs_pos.mpr (Set.mem_Iio.mp hu).ne
  rw [abs_inv, inv_cpow_neg_mul_I_eq hu_pos s]

/-- For the classical scaling `a(u) = u⁻¹`, `paperSmb` coincides with `trueSymbolBCF`. -/
theorem paperSmb_eq_trueSymbolBCF_of_inv (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K (fun u ↦ u⁻¹)) :
    paperSmb K (fun u ↦ u⁻¹) hK_int =
      trueSymbolBCF K (fun u ↦ u⁻¹) hK measurable_inv
        (ae_ne_zero_of_odd_ae_pos (Eventually.of_forall fun _ : ℝ ↦ inv_neg)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hu ↦ inv_pos.mpr hu))
        hK_int := by
  rw [paperSmb, trueSymbolBCF, paperPhiPos_eq_truePhiPos_of_inv K hK hK_int,
    paperPhiNeg_eq_truePhiNeg_of_inv K hK hK_int]

end PaperLiteral

end Papers.arxiv_2306_14000

end
