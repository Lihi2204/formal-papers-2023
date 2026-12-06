module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Learning Fair
   Classifiers via Min-Max F-divergence Regularization", arXiv:2306.16552 (v1),
   https://arxiv.org/abs/2306.16552v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16552.ClassifierAndFDivergence

import Mathlib.Analysis.Convex.Deriv

/-!
# Fenchel Conjugate and Variational Representation of $F$-Divergences

This module formalizes the Fenchel conjugate and variational representation of $F$-divergences
from Section III-A (`main.tex:158–168`, Equations (5)–(6)) of Meiyu Zhong and Ravi Tandon,
*Learning Fair Classifiers via Min-Max F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Fenchel (convex) conjugate on `[0, ∞)`**: we define `fenchelConjNonneg f t` as
   $\sup_{x \ge 0} \{x t - f(x)\}$ (`main.tex:163`), establish the Fenchel–Young inequalities
   (`sub_le_fenchelConjNonneg`, `mul_sub_fenchelConjNonneg_le`), prove subgradient attainment
   (`fenchelConjNonneg_eq_of_subgrad`), show $t \le f^*(t)$ whenever $f(1) = 0$
   (`le_fenchelConjNonneg_of_map_one_zero`), and compute exact closed-form conjugates for the
   Pearson $\chi^2$ generator $f(x) = (x - 1)^2$ (`fenchelConjNonneg_sub_one_sq`,
   `fenchelConjNonneg_sub_one_sq_of_le`), the Kullback–Leibler generator $f(x) = x \log x$
   (`fenchelConjNonneg_mul_log`), and the Squared Hellinger generator $f(x) = (1 - \sqrt{x})^2$
   (`fenchelConjNonneg_sqHellingerGen_of_lt_one`,
   `not_bddAbove_fenchelConjNonneg_sqHellingerGen_of_one_le`).
2. **Variational representation of $F$-divergences (Equation (5))**: we define the variational
   objective $\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f^*(T(X))]$ (`varDivObj`) and
   its admissible domain `varDivDomain`, prove weak duality (`varDivObj_le_integral_rnDeriv`,
   `ofReal_varDivObj_le_fDiv`, `varDivObj_le_toReal_fDiv`, and the unconditional domain forms
   `ofReal_varDivObj_le_fDiv_of_mem_varDivDomain`, `varDivObj_le_toReal_fDiv_of_mem_varDivDomain`),
   prove subgradient attainment (`varDivObj_eq_integral_of_subgrad`,
   `ofReal_varDivObj_eq_fDiv_of_subgrad`, `varDivObj_eq_toReal_fDiv_of_subgrad`), and prove the
   full general supremum representation
   $D_f(P \parallel Q) = \sup_{T \in \mathrm{varDivDomain}}
   (\mathbb{E}_P[T] - \mathbb{E}_Q[f^*(T)])$
   in both `ℝ≥0∞` (`iSup_ofReal_varDivObj_eq_fDiv`, `iSup_ofReal_varDivObj_eq_fDiv_of_lsc`) and
   `ℝ` (`sSup_varDivObj_eq_toReal_fDiv`, `sSup_varDivObj_eq_toReal_fDiv_of_lsc`), together with
   explicit boundary-zero witnesses for KL and Squared Hellinger divergences
   (`exists_bool_klGen_boundary_sup_eq`, `exists_bool_sqHellingerGen_boundary_sup_eq`).
3. **Parametric variational lower bound (Equation (6))**: for any parametric family
   $T_\theta : \alpha \to \mathbb{R}$, we prove
   $\sup_\theta (\mathbb{E}_{X \sim P}[T_\theta(X)] - \mathbb{E}_{X \sim Q}[f^*(T_\theta(X))])
   \le D_f(P \parallel Q)$ (`ciSup_varDivObj_le_integral_rnDeriv`,
   `iSup_ofReal_varDivObj_le_fDiv`).

## Main declarations

* `Papers.arxiv_2306_16552.fenchelConjNonneg`, `Papers.arxiv_2306_16552.fenchelConjNonneg_def`
* `Papers.arxiv_2306_16552.sub_le_fenchelConjNonneg`,
  `Papers.arxiv_2306_16552.mul_sub_fenchelConjNonneg_le`,
  `Papers.arxiv_2306_16552.fenchelConjNonneg_eq_of_subgrad`,
  `Papers.arxiv_2306_16552.fenchelConjNonneg_sub_one_sq`,
  `Papers.arxiv_2306_16552.fenchelConjNonneg_sub_one_sq_of_le`,
  `Papers.arxiv_2306_16552.fenchelConjNonneg_mul_log`,
  `Papers.arxiv_2306_16552.fenchelConjNonneg_sqHellingerGen_of_lt_one`,
  `Papers.arxiv_2306_16552.not_bddAbove_fenchelConjNonneg_sqHellingerGen_of_one_le`
* `Papers.arxiv_2306_16552.varDivObj`, `Papers.arxiv_2306_16552.varDivObj_def`,
  `Papers.arxiv_2306_16552.varDivDomain`, `Papers.arxiv_2306_16552.varDivDomain_def`,
  `Papers.arxiv_2306_16552.varDivObj_le_integral_rnDeriv`,
  `Papers.arxiv_2306_16552.ofReal_varDivObj_le_fDiv`,
  `Papers.arxiv_2306_16552.varDivObj_le_toReal_fDiv`,
  `Papers.arxiv_2306_16552.ofReal_varDivObj_le_fDiv_of_mem_varDivDomain`,
  `Papers.arxiv_2306_16552.varDivObj_le_toReal_fDiv_of_mem_varDivDomain`,
  `Papers.arxiv_2306_16552.varDivObj_eq_integral_of_subgrad`,
  `Papers.arxiv_2306_16552.ofReal_varDivObj_eq_fDiv_of_subgrad`,
  `Papers.arxiv_2306_16552.varDivObj_eq_toReal_fDiv_of_subgrad`,
  `Papers.arxiv_2306_16552.iSup_ofReal_varDivObj_eq_fDiv`,
  `Papers.arxiv_2306_16552.sSup_varDivObj_eq_toReal_fDiv`,
  `Papers.arxiv_2306_16552.iSup_ofReal_varDivObj_eq_fDiv_of_lsc`,
  `Papers.arxiv_2306_16552.sSup_varDivObj_eq_toReal_fDiv_of_lsc`,
  `Papers.arxiv_2306_16552.exists_bool_klGen_boundary_sup_eq`,
  `Papers.arxiv_2306_16552.exists_bool_sqHellingerGen_boundary_sup_eq`
* `Papers.arxiv_2306_16552.ciSup_varDivObj_le_integral_rnDeriv`,
  `Papers.arxiv_2306_16552.iSup_ofReal_varDivObj_le_fDiv`

## Source correspondence

* `main.tex`:
  Section III-A (`main.tex:158–168`), Fenchel conjugate (`main.tex:163`),
  Equation (5) (`main.tex:161`), and Equation (6) (`main.tex:166`).

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Fenchel / Convex Conjugate on `[0, ∞)` (`main.tex:163`) -/

section FenchelConjugate

/-- Fenchel (convex) conjugate $f^*(t) = \sup_{x \in [0, \infty)} \{x t - f(x)\}$ of a generator
`f : ℝ → ℝ` over the nonnegative domain `dom_f = [0, ∞)` (`main.tex:163`). -/
@[nolint defsWithUnderscore]
noncomputable def fenchelConjNonneg (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun x ↦ x * t - f x) '' Set.Ici 0)

/-- Definitional unfolding of `fenchelConjNonneg`. -/
theorem fenchelConjNonneg_def (f : ℝ → ℝ) (t : ℝ) :
    fenchelConjNonneg f t = sSup ((fun x ↦ x * t - f x) '' Set.Ici 0) := by rfl

/-- The image `(fun x ↦ x * t - f x) '' Set.Ici 0` is always nonempty (witnessed by `x = 0`). -/
theorem fenchelConjNonneg_image_nonempty (f : ℝ → ℝ) (t : ℝ) :
    ((fun x ↦ x * t - f x) '' Set.Ici (0 : ℝ)).Nonempty :=
  ⟨0 * t - f 0, 0, le_rfl, rfl⟩

/-- **Fenchel–Young inequality (conjugate form)**: if `x ↦ x * t - f x` is bounded above on
`[0, ∞)`, then `x * t - f x ≤ fenchelConjNonneg f t` for every `x ≥ 0`. -/
theorem sub_le_fenchelConjNonneg {f : ℝ → ℝ} {t : ℝ}
    (hbdd : BddAbove ((fun x ↦ x * t - f x) '' Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    x * t - f x ≤ fenchelConjNonneg f t :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- **Fenchel–Young inequality (variational lower-bound form)**: if `x ↦ x * t - f x` is bounded
above on `[0, ∞)`, then `x * t - fenchelConjNonneg f t ≤ f x` for every `x ≥ 0`. -/
theorem mul_sub_fenchelConjNonneg_le {f : ℝ → ℝ} {t : ℝ}
    (hbdd : BddAbove ((fun x ↦ x * t - f x) '' Set.Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    x * t - fenchelConjNonneg f t ≤ f x := by
  have h := sub_le_fenchelConjNonneg hbdd hx
  linarith

/-- If `t` is a supporting slope (subgradient) of `f` at `x₀ ≥ 0` on `[0, ∞)`, then
`x ↦ x * t - f x` is bounded above on `[0, ∞)` by `x₀ * t - f x₀`. -/
theorem bddAbove_fenchelConjNonneg_of_subgrad {f : ℝ → ℝ} {x₀ t : ℝ}
    (hsub : ∀ x ≥ 0, f x₀ + t * (x - x₀) ≤ f x) :
    BddAbove ((fun x ↦ x * t - f x) '' Set.Ici 0) := by
  refine ⟨x₀ * t - f x₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h := hsub x hx
  linarith

/-- **Subgradient attainment of the Fenchel conjugate**: if `x₀ ≥ 0` and `t` is a supporting slope
of `f` at `x₀` on `[0, ∞)` (`∀ x ≥ 0, f x₀ + t * (x - x₀) ≤ f x`), then
`fenchelConjNonneg f t = x₀ * t - f x₀`. -/
theorem fenchelConjNonneg_eq_of_subgrad {f : ℝ → ℝ} {x₀ t : ℝ} (hx₀ : 0 ≤ x₀)
    (hsub : ∀ x ≥ 0, f x₀ + t * (x - x₀) ≤ f x) :
    fenchelConjNonneg f t = x₀ * t - f x₀ := by
  apply le_antisymm
  · refine csSup_le (fenchelConjNonneg_image_nonempty f t) ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := hsub x hx
    linarith
  · exact sub_le_fenchelConjNonneg (bddAbove_fenchelConjNonneg_of_subgrad hsub) hx₀

/-- **Subgradient attainment for Fenchel–Young equality**: if `x₀ ≥ 0` and `t` is a supporting
slope of `f` at `x₀` on `[0, ∞)`, then `(fun x ↦ x * t - f x) '' Set.Ici 0` is bounded above,
`fenchelConjNonneg f t = x₀ * t - f x₀`, and `x₀ * t - fenchelConjNonneg f t = f x₀`. -/
theorem mul_sub_fenchelConjNonneg_eq_of_subgrad {f : ℝ → ℝ} {x₀ t : ℝ} (hx₀ : 0 ≤ x₀)
    (hsub : ∀ x ≥ 0, f x₀ + t * (x - x₀) ≤ f x) :
    BddAbove ((fun x ↦ x * t - f x) '' Set.Ici 0) ∧
      fenchelConjNonneg f t = x₀ * t - f x₀ ∧
      x₀ * t - fenchelConjNonneg f t = f x₀ := by
  have hbdd := bddAbove_fenchelConjNonneg_of_subgrad hsub
  have heq := fenchelConjNonneg_eq_of_subgrad hx₀ hsub
  exact ⟨hbdd, heq, by linarith⟩

/-- For any generator `f` satisfying `f 1 = 0`, if `x ↦ x * t - f x` is bounded above on `[0, ∞)`,
then `t ≤ fenchelConjNonneg f t` (by evaluating at `x = 1 ∈ [0, ∞)`). -/
theorem le_fenchelConjNonneg_of_map_one_zero {f : ℝ → ℝ} (hf1 : f 1 = 0) {t : ℝ}
    (hbdd : BddAbove ((fun x ↦ x * t - f x) '' Set.Ici 0)) :
    t ≤ fenchelConjNonneg f t := by
  have h := sub_le_fenchelConjNonneg hbdd (zero_le_one : (0 : ℝ) ≤ 1)
  simpa [hf1] using h

/-- Closed-form Fenchel conjugate on `[0, ∞)` for the Pearson $\chi^2$ generator
`f(x) = (x - 1) ^ 2`: for `t ≥ -2`, the supremum is attained at `x₀ = 1 + t / 2 ≥ 0` with value
`t + t ^ 2 / 4`. -/
theorem fenchelConjNonneg_sub_one_sq {t : ℝ} (ht : -2 ≤ t) :
    fenchelConjNonneg chiSqGen t = t + t ^ 2 / 4 := by
  have hx₀ : 0 ≤ 1 + t / 2 := by linarith
  have hsub : ∀ x ≥ 0, chiSqGen (1 + t / 2) + t * (x - (1 + t / 2)) ≤ chiSqGen x := by
    intro x _
    simp only [chiSqGen_apply]
    have hsq : 0 ≤ (x - (1 + t / 2)) ^ 2 := sq_nonneg _
    linarith
  rw [fenchelConjNonneg_eq_of_subgrad hx₀ hsub]
  simp only [chiSqGen_apply]
  ring

/-- Boundary branch of the Fenchel conjugate on `[0, ∞)` for the Pearson $\chi^2$ generator
`f(x) = (x - 1) ^ 2`: for `t ≤ -2`, the supremum on `[0, ∞)` is attained at `x₀ = 0` with value
`-1`. -/
theorem fenchelConjNonneg_sub_one_sq_of_le {t : ℝ} (ht : t ≤ -2) :
    fenchelConjNonneg chiSqGen t = -1 := by
  have hsub : ∀ x ≥ 0, chiSqGen 0 + t * (x - 0) ≤ chiSqGen x := by
    intro x hx
    simp only [chiSqGen_apply]
    have hmul : x * (t + 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  rw [fenchelConjNonneg_eq_of_subgrad le_rfl hsub]
  simp only [chiSqGen_apply]
  ring

/-- Closed-form Fenchel conjugate on `[0, ∞)` for the Kullback–Leibler generator
`klGen x = x * Real.log x`: for every `t : ℝ`, the supremum is attained at `x₀ = Real.exp (t - 1)`
with value `Real.exp (t - 1)`. -/
theorem fenchelConjNonneg_mul_log (t : ℝ) :
    fenchelConjNonneg klGen t = Real.exp (t - 1) := by
  set x₀ := Real.exp (t - 1)
  have hx₀_pos : 0 < x₀ := Real.exp_pos (t - 1)
  have hsub : ∀ x ≥ 0, klGen x₀ + t * (x - x₀) ≤ klGen x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp only [klGen_apply, x₀, Real.log_exp]
      linarith [hx₀_pos]
    · simp only [klGen_apply, x₀, Real.log_exp]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx₀_pos hx_pos)
      rw [Real.log_div hx₀_pos.ne' hx_pos.ne', Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hx_pos.le
      simp only [mul_sub, mul_div_cancel₀ _ hx_pos.ne', mul_one] at hmul
      linarith
  rw [fenchelConjNonneg_eq_of_subgrad hx₀_pos.le hsub]
  simp only [klGen_apply, x₀, Real.log_exp]
  ring

/-- Closed-form Fenchel conjugate on `[0, ∞)` for the Squared Hellinger generator
`sqHellingerGen x = (1 - √x)^2`: for `t < 1`, the supremum is attained at `x₀ = (1 - t)⁻¹ ^ 2`
with value `t / (1 - t)`. -/
theorem fenchelConjNonneg_sqHellingerGen_of_lt_one {t : ℝ} (ht : t < 1) :
    fenchelConjNonneg sqHellingerGen t = t / (1 - t) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht
  set x₀ := (1 - t)⁻¹ ^ 2
  have hx₀_pos : 0 < x₀ := sq_pos_of_pos (inv_pos.mpr h1t_pos)
  have hsqrt_x₀ : √x₀ = (1 - t)⁻¹ := by
    rw [show x₀ = (1 - t)⁻¹ ^ 2 from rfl, Real.sqrt_sq (inv_pos.mpr h1t_pos).le]
  have hsub : ∀ x ≥ 0, sqHellingerGen x₀ + t * (x - x₀) ≤ sqHellingerGen x := by
    intro x hx
    simp only [sqHellingerGen_apply]
    have hsq : 0 ≤ (1 - t) * (√x - (1 - t)⁻¹) ^ 2 := mul_nonneg h1t_pos.le (sq_nonneg _)
    have hdiff : (1 - √x) ^ 2 - ((1 - √x₀) ^ 2 + t * (x - x₀)) =
        (1 - t) * (√x - (1 - t)⁻¹) ^ 2 := by
      rw [hsqrt_x₀]
      have hx_sq : √x ^ 2 = x := Real.sq_sqrt hx
      have htx : t * (x - x₀) = t * (√x ^ 2 - x₀) := by rw [hx_sq]
      have hx₀_def : x₀ = (1 - t)⁻¹ ^ 2 := rfl
      rw [htx, hx₀_def]
      field_simp [h1t_pos.ne']
      ring
    linarith
  rw [fenchelConjNonneg_eq_of_subgrad hx₀_pos.le hsub]
  simp only [sqHellingerGen_apply, hsqrt_x₀]
  have hx₀_def : x₀ = (1 - t)⁻¹ ^ 2 := rfl
  rw [hx₀_def]
  field_simp [h1t_pos.ne']
  ring

/-- Boundary divergence of the Fenchel conjugate on `[0, ∞)` for the Squared Hellinger generator
`sqHellingerGen x = (1 - √x)^2`: for `1 ≤ t`, `x ↦ x * t - sqHellingerGen x` is not bounded
above on `[0, ∞)`. -/
theorem not_bddAbove_fenchelConjNonneg_sqHellingerGen_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    ¬ BddAbove ((fun x ↦ x * t - sqHellingerGen x) '' Set.Ici 0) := by
  rintro ⟨M, hM⟩
  set s : ℝ := max 0 (M + 2) + 1
  have hs_pos : 0 < s := by positivity
  have hs_gt : M + 2 < s := lt_of_le_of_lt (le_max_right 0 (M + 2)) (lt_add_one _)
  have hmem := hM ⟨s ^ 2, sq_nonneg s, rfl⟩
  simp only [sqHellingerGen_apply, Real.sqrt_sq hs_pos.le] at hmem
  have h1t : (s ^ 2) * 1 ≤ (s ^ 2) * t := mul_le_mul_of_nonneg_left ht (sq_nonneg s)
  nlinarith

end FenchelConjugate

/-! ### 2. Variational Representation & Parametric Lower Bound (`main.tex:158–168`) -/

section VariationalRepresentation

variable {α : Type*} [MeasurableSpace α]

/-- Variational divergence objective
$\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f^*(T(X))]$ for a generator `f : ℝ → ℝ`,
measures `P Q : Measure α`, and test function `T : α → ℝ` (`main.tex:161`). -/
@[nolint defsWithUnderscore]
noncomputable def varDivObj (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) : ℝ :=
  ∫ x, T x ∂P - ∫ x, fenchelConjNonneg f (T x) ∂Q

/-- Definitional unfolding of `varDivObj`. -/
theorem varDivObj_def (f : ℝ → ℝ) (P Q : Measure α) (T : α → ℝ) :
    varDivObj f P Q T = ∫ x, T x ∂P - ∫ x, fenchelConjNonneg f (T x) ∂Q := by rfl

/-- **Variational lower bound on the Radon–Nikodym integral**: for `σ`-finite measures `P ≪ Q` and
any test function `T : α → ℝ` with `Integrable T P`,
`Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q`,
`Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q`, and `Q`-a.e. bounded conjugate,
`varDivObj f P Q T ≤ ∫ x, f (P.rnDeriv Q x).toReal ∂Q`. -/
theorem varDivObj_le_integral_rnDeriv {f : ℝ → ℝ} {P Q : Measure α}
    [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q) {T : α → ℝ}
    (hTP : Integrable T P) (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hbdd : ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)) :
    varDivObj f P Q T ≤ ∫ x, f (P.rnDeriv Q x).toReal ∂Q := by
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * T x) Q :=
    (integrable_toReal_rnDeriv_mul_iff hPQ).mpr hTP
  rw [varDivObj_def, ← integral_toReal_rnDeriv_mul hPQ, ← integral_sub hrn_int hTQ]
  refine integral_mono_ae (hrn_int.sub hTQ) hfQ ?_
  filter_upwards [hbdd] with x hx
  exact mul_sub_fenchelConjNonneg_le hx ENNReal.toReal_nonneg

/-- **Measure-theoretic variational lower bound on `InformationTheory.fDiv`**: for probability
measures `P ≪ Q` and a right-continuous convex generator `f` on `(0, ∞)` with `f 1 = 0`
(including sign-changing generators such as KL), any test function `T : α → ℝ` satisfying the
integrability and `Q`-a.e. bounded-conjugate hypotheses satisfies
`ENNReal.ofReal (varDivObj f P Q T) ≤ fDiv f P Q`. -/
theorem ofReal_varDivObj_le_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {T : α → ℝ} (hTP : Integrable T P)
    (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hbdd : ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)) :
    ENNReal.ofReal (varDivObj f P Q T) ≤ fDiv f P Q := by
  rw [fDiv_eq_ofReal_integral hf hf1 hcont0 hPQ hfQ]
  exact ENNReal.ofReal_le_ofReal (varDivObj_le_integral_rnDeriv hPQ hTP hTQ hfQ hbdd)

/-- Real-valued variational lower bound `varDivObj f P Q T ≤ (fDiv f P Q).toReal` for probability
measures `P ≪ Q`. -/
theorem varDivObj_le_toReal_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {T : α → ℝ} (hTP : Integrable T P)
    (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hbdd : ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)) :
    varDivObj f P Q T ≤ (fDiv f P Q).toReal := by
  rw [fDiv_toReal_eq_integral hf hf1 hcont0 hPQ hfQ]
  exact varDivObj_le_integral_rnDeriv hPQ hTP hTQ hfQ hbdd

/-- **Variational equality attainment (Equation (5), `main.tex:161`)**: if `P ≪ Q`
and for `Q`-almost all `x`, `T x` is a supporting slope of `f` at `(P.rnDeriv Q x).toReal` on
`[0, ∞)`, then `varDivObj f P Q T = ∫ x, f (P.rnDeriv Q x).toReal ∂Q`. -/
theorem varDivObj_eq_integral_of_subgrad {f : ℝ → ℝ} {P Q : Measure α}
    [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q) {T : α → ℝ}
    (hTP : Integrable T P) (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hsub : ∀ᵐ x ∂Q, ∀ u ≥ 0,
      f (P.rnDeriv Q x).toReal + T x * (u - (P.rnDeriv Q x).toReal) ≤ f u) :
    varDivObj f P Q T = ∫ x, f (P.rnDeriv Q x).toReal ∂Q := by
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * T x) Q :=
    (integrable_toReal_rnDeriv_mul_iff hPQ).mpr hTP
  rw [varDivObj_def, ← integral_toReal_rnDeriv_mul hPQ, ← integral_sub hrn_int hTQ]
  refine integral_congr_ae ?_
  filter_upwards [hsub] with x hx
  exact (mul_sub_fenchelConjNonneg_eq_of_subgrad ENNReal.toReal_nonneg hx).2.2

/-- **Variational equality attainment for `InformationTheory.fDiv` (Equation (5), `main.tex:161`)**:
under the subgradient optimality condition on `T`,
`ENNReal.ofReal (varDivObj f P Q T) = fDiv f P Q`. -/
theorem ofReal_varDivObj_eq_fDiv_of_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {T : α → ℝ} (hTP : Integrable T P)
    (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hsub : ∀ᵐ x ∂Q, ∀ u ≥ 0,
      f (P.rnDeriv Q x).toReal + T x * (u - (P.rnDeriv Q x).toReal) ≤ f u) :
    ENNReal.ofReal (varDivObj f P Q T) = fDiv f P Q := by
  rw [varDivObj_eq_integral_of_subgrad hPQ hTP hTQ hsub,
    fDiv_eq_ofReal_integral hf hf1 hcont0 hPQ hfQ]

/-- **Real-valued variational equality attainment (Equation (5), `main.tex:161`)**:
under the subgradient optimality condition on `T`, `varDivObj f P Q T = (fDiv f P Q).toReal`. -/
theorem varDivObj_eq_toReal_fDiv_of_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {T : α → ℝ} (hTP : Integrable T P)
    (hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hsub : ∀ᵐ x ∂Q, ∀ u ≥ 0,
      f (P.rnDeriv Q x).toReal + T x * (u - (P.rnDeriv Q x).toReal) ≤ f u) :
    varDivObj f P Q T = (fDiv f P Q).toReal := by
  rw [varDivObj_eq_integral_of_subgrad hPQ hTP hTQ hsub,
    fDiv_toReal_eq_integral hf hf1 hcont0 hPQ hfQ]

/-- **Parametric variational lower bound in `ℝ` (Equation (6), `main.tex:166`)**:
for a nonempty parameter type `Θ` and parametric family `T : Θ → α → ℝ`,
`⨆ θ : Θ, varDivObj f P Q (T θ) ≤ ∫ x, f (P.rnDeriv Q x).toReal ∂Q`. -/
theorem ciSup_varDivObj_le_integral_rnDeriv {Θ : Type*} [Nonempty Θ] {f : ℝ → ℝ}
    {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q] (hPQ : P ≪ Q) {T : Θ → α → ℝ}
    (hTP : ∀ θ, Integrable (T θ) P)
    (hTQ : ∀ θ, Integrable (fun x ↦ fenchelConjNonneg f (T θ x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hbdd : ∀ θ, ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T θ x - f u) '' Set.Ici 0)) :
    ⨆ θ : Θ, varDivObj f P Q (T θ) ≤ ∫ x, f (P.rnDeriv Q x).toReal ∂Q :=
  ciSup_le fun θ ↦ varDivObj_le_integral_rnDeriv hPQ (hTP θ) (hTQ θ) hfQ (hbdd θ)

/-- **Parametric variational lower bound on `InformationTheory.fDiv` (Equation (6),
`main.tex:166`)**: for any parameter type `Θ` and parametric family `T : Θ → α → ℝ`,
`⨆ θ : Θ, ENNReal.ofReal (varDivObj f P Q (T θ)) ≤ fDiv f P Q`. -/
theorem iSup_ofReal_varDivObj_le_fDiv {Θ : Type*} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {T : Θ → α → ℝ} (hTP : ∀ θ, Integrable (T θ) P)
    (hTQ : ∀ θ, Integrable (fun x ↦ fenchelConjNonneg f (T θ x)) Q)
    (hfQ : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q)
    (hbdd : ∀ θ, ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T θ x - f u) '' Set.Ici 0)) :
    ⨆ θ : Θ, ENNReal.ofReal (varDivObj f P Q (T θ)) ≤ fDiv f P Q :=
  iSup_le fun θ ↦
    ofReal_varDivObj_le_fDiv hf hf1 hcont0 hPQ (hTP θ) (hTQ θ) hfQ (hbdd θ)

/-- Admissible test-function domain for the variational objective `varDivObj f P Q`: functions
`T : α → ℝ` that are `P`-integrable, have `Q`-integrable Fenchel conjugate
`x ↦ fenchelConjNonneg f (T x)`, and satisfy `BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)`
`Q`-almost everywhere. -/
@[nolint defsWithUnderscore]
def varDivDomain (f : ℝ → ℝ) (P Q : Measure α) : Set (α → ℝ) :=
  {T : α → ℝ | Integrable T P ∧
    Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q ∧
    ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)}

/-- Definitional unfolding of `varDivDomain`. -/
theorem varDivDomain_def (f : ℝ → ℝ) (P Q : Measure α) :
    varDivDomain f P Q =
      {T : α → ℝ | Integrable T P ∧
        Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q ∧
        ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0)} := by rfl

/-- Membership characterization for `varDivDomain`. -/
@[simp, grind =]
theorem mem_varDivDomain_iff {f : ℝ → ℝ} {P Q : Measure α} {T : α → ℝ} :
    T ∈ varDivDomain f P Q ↔
      Integrable T P ∧
      Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q ∧
      ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0) := by rfl

private lemma fDivSubgrad_support_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ∀ u ≥ 0, fDivSubgrad f * (u - 1) ≤ f u := by
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hlim : Tendsto (fun s : ℝ ↦ fDivSubgrad f * (s - 1)) (𝓝[>] 0)
        (𝓝 (fDivSubgrad f * (0 - 1))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim hcont0
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦
        fDivSubgrad_spec hf hf1 hs))
  · exact fDivSubgrad_spec hf hf1 hu_pos

/-- The constant test function equal to the canonical subgradient `fDivSubgrad f` belongs to
`varDivDomain f P Q` for any finite measures `P, Q`. -/
theorem const_fDivSubgrad_mem_varDivDomain {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (fun _ : α ↦ fDivSubgrad f) ∈ varDivDomain f P Q := by
  have hsub : ∀ u ≥ 0, f 1 + fDivSubgrad f * (u - 1) ≤ f u := by
    intro u hu; rw [hf1, zero_add]; exact fDivSubgrad_support_nonneg hf hf1 hcont0 u hu
  exact ⟨integrable_const _, integrable_const _,
    ae_of_all _ fun _ ↦ bddAbove_fenchelConjNonneg_of_subgrad hsub⟩

/-- `varDivDomain f P Q` is nonempty for any finite measures `P, Q` and right-continuous convex
generator `f` on `(0, ∞)` with `f 1 = 0`. -/
theorem nonempty_varDivDomain {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    (varDivDomain f P Q).Nonempty :=
  ⟨fun _ ↦ fDivSubgrad f, const_fDivSubgrad_mem_varDivDomain hf hf1 hcont0 P Q⟩

private lemma continuousOn_Ici_of_convexOn_Ioi {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) :
    ContinuousOn f (Set.Ici 0) := by
  have hf_pos : ContinuousOn f (Set.Ioi 0) := by simpa using hf.continuousOn_interior
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · change Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 (f 0))
    rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hcont0⟩
  · exact (hf_pos.continuousAt (Ioi_mem_nhds ht_pos)).continuousWithinAt

private lemma measurable_comp_nonneg_of_convexOn_Ioi {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {r : α → ℝ} (hr : Measurable r)
    (hr_nn : ∀ x, 0 ≤ r x) :
    Measurable (fun x ↦ f (r x)) := by
  have hpiece : Measurable ((Set.Ici (0 : ℝ)).piecewise f (fun _ ↦ f 0)) :=
    (continuousOn_Ici_of_convexOn_Ioi hf hcont0).measurable_piecewise continuousOn_const
      measurableSet_Ici
  have heq : (fun x ↦ f (r x)) = fun x ↦ (Set.Ici (0 : ℝ)).piecewise f (fun _ ↦ f 0) (r x) := by
    ext x; simp [Set.piecewise, hr_nn x]
  rw [heq]; exact hpiece.comp hr

private lemma integrable_rnDeriv_of_fDiv_ne_top {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hfin : fDiv f P Q ≠ ⊤) :
    Integrable (fun x ↦ f (P.rnDeriv Q x).toReal) Q := by
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  have hr_meas : Measurable (fun x ↦ (P.rnDeriv Q x).toReal) :=
    (P.measurable_rnDeriv Q).ennreal_toReal
  have hr_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have haff_int : Integrable (fun x ↦ a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (hr_int.sub (integrable_const 1)).const_mul a
  have hm_sh : Measurable (fun x ↦ f (P.rnDeriv Q x).toReal -
      a * ((P.rnDeriv Q x).toReal - 1)) :=
    (measurable_comp_nonneg_of_convexOn_Ioi hf hcont0 hr_meas
      (fun _ ↦ ENNReal.toReal_nonneg)).sub
      ((hr_meas.sub measurable_const).const_mul a)
  have hnn : ∀ u ≥ 0, 0 ≤ f u - a * (u - 1) := fun u hu ↦
    sub_nonneg.mpr (fDivSubgrad_support_nonneg hf hf1 hcont0 u hu)
  have hsh_eq : ∀ u ≥ 0, fDivShifted f a u = ENNReal.ofReal (f u - a * (u - 1)) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hlim_real :
          Tendsto (fun s : ℝ ↦ f s - a * (s - 1)) (𝓝[>] 0) (𝓝 (f 0 - a * (0 - 1))) :=
        hcont0.sub ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
      have hcont := (continuousOn_fDivShifted hf hf1 ha 0 (Set.mem_Ici.mpr le_rfl)).tendsto
        |>.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hev : fDivShifted f a =ᶠ[𝓝[>] 0] fun s ↦ ENNReal.ofReal (f s - a * (s - 1)) :=
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ fDivShifted_of_pos f a hs)
      exact tendsto_nhds_unique (hcont.congr' hev)
        ((ENNReal.continuous_ofReal.tendsto _).comp hlim_real)
    · exact fDivShifted_of_pos f a hu_pos
  have hlint_ne_top : ∫⁻ x, ‖f (P.rnDeriv Q x).toReal -
      a * ((P.rnDeriv Q x).toReal - 1)‖ₑ ∂Q ≠ ⊤ := by
    have hcongr : (fun x ↦ ‖f (P.rnDeriv Q x).toReal -
        a * ((P.rnDeriv Q x).toReal - 1)‖ₑ) =
        fun x ↦ fDivShifted f a (P.rnDeriv Q x).toReal := by
      ext x
      rw [← ofReal_norm, Real.norm_of_nonneg (hnn _ ENNReal.toReal_nonneg),
        hsh_eq _ ENNReal.toReal_nonneg]
    rw [hcongr, ← fDiv_eq_lintegral_of_subgrad hf hf1 ha hPQ]
    exact hfin
  have hsh_int : Integrable (fun x ↦ f (P.rnDeriv Q x).toReal -
      a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    ⟨hm_sh.aestronglyMeasurable, lt_top_iff_ne_top.mpr hlint_ne_top⟩
  exact (hsh_int.add haff_int).congr (Eventually.of_forall fun _ ↦ by simp)

/-- **Unconditional `ℝ≥0∞` variational lower bound over `varDivDomain`**: for any probability
measures `P, Q : Measure α` (without assuming `P ≪ Q` or `fDiv f P Q ≠ ⊤`) and any
`T ∈ varDivDomain f P Q`, `ENNReal.ofReal (varDivObj f P Q T) ≤ fDiv f P Q`. -/
theorem ofReal_varDivObj_le_fDiv_of_mem_varDivDomain {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : α → ℝ} (hT : T ∈ varDivDomain f P Q) :
    ENNReal.ofReal (varDivObj f P Q T) ≤ fDiv f P Q := by
  by_cases hfin : fDiv f P Q = ⊤
  · rw [hfin]; exact le_top
  · have hPQ : P ≪ Q := by_contra fun h ↦ hfin (fDiv_of_not_ac f h)
    have hfQ := integrable_rnDeriv_of_fDiv_ne_top hf hf1 hcont0 hPQ hfin
    exact ofReal_varDivObj_le_fDiv hf hf1 hcont0 hPQ hT.1 hT.2.1 hfQ hT.2.2

/-- **Real-valued variational lower bound over `varDivDomain`**: when `fDiv f P Q ≠ ⊤` and
`T ∈ varDivDomain f P Q`, `varDivObj f P Q T ≤ (fDiv f P Q).toReal`. -/
theorem varDivObj_le_toReal_fDiv_of_mem_varDivDomain {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) {T : α → ℝ} (hT : T ∈ varDivDomain f P Q) :
    varDivObj f P Q T ≤ (fDiv f P Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_varDivObj_le_fDiv_of_mem_varDivDomain hf hf1 hcont0 hT)

private lemma rightSlope_support_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {q : ℝ} (hq : 0 < q) :
    ∀ u ≥ 0,
      f q + (fDivSubgrad f + fDivRightSlope f (fDivSubgrad f) q) * (u - q) ≤ f u := by
  set a := fDivSubgrad f
  set g : ℝ → ℝ := fun s ↦ f s - a * (s - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := by
    refine ⟨convex_Ioi 0, fun u hu v hv c d hc hd hcd ↦ ?_⟩
    have hfx := hf.2 hu hv hc hd hcd
    simp only [smul_eq_mul] at hfx ⊢
    have hlin : a * (c * u + d * v - 1) = c * (a * (u - 1)) + d * (a * (v - 1)) := by
      linear_combination a * hcd
    dsimp only [g]
    linarith
  have hpos : ∀ u > 0, f q + (a + fDivRightSlope f a q) * (u - q) ≤ f u := by
    intro u hu
    have hq_int : q ∈ interior (Set.Ioi (0 : ℝ)) := by simpa using hq
    have hg_le : g q + fDivRightSlope f a q * (u - q) ≤ g u := by
      rw [fDivRightSlope_def]
      change g q + derivWithin g (Set.Ioi q) q * (u - q) ≤ g u
      rcases lt_trichotomy u q with hlt | rfl | hgt
      · have hle : (g q - g u) / (q - u) ≤ derivWithin g (Set.Ioi q) q := by
          simpa [slope_def_field] using
            (hg_cvx.slope_le_leftDeriv_of_mem_interior hu hq_int hlt).trans
              (hg_cvx.leftDeriv_le_rightDeriv_of_mem_interior hq_int)
        have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
        linarith
      · simp
      · have hsl := hg_cvx.rightDeriv_le_slope_of_mem_interior hq_int hu hgt
        rw [slope_def_field] at hsl
        have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
        linarith
    dsimp only [g] at hg_le
    linarith
  intro u hu
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hlim : Tendsto (fun s : ℝ ↦ f q + (a + fDivRightSlope f a q) * (s - q)) (𝓝[>] 0)
        (𝓝 (f q + (a + fDivRightSlope f a q) * (0 - q))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim hcont0
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall hpos))
  · exact hpos u hu_pos

private noncomputable def varAffineTerm (f : ℝ → ℝ) (q r : ℝ) : ℝ :=
  f q - fDivSubgrad f * (q - 1) + fDivRightSlope f (fDivSubgrad f) q * (r - q)

private noncomputable def varGSeq (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (varGSeq f qs r n) (varAffineTerm f (qs n).1 r)

private lemma varGSeq_nonneg (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) :
    ∀ n, 0 ≤ varGSeq f qs r n
  | 0 => le_rfl
  | n + 1 => le_max_of_le_left (varGSeq_nonneg f qs r n)

private lemma varGSeq_mono (f : ℝ → ℝ) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) :
    Monotone (varGSeq f qs r) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma max_zero_varAffineTerm_le_varGSeq (f : ℝ → ℝ)
    (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (r : ℝ) (n : ℕ) :
    max 0 (varAffineTerm f (qs n).1 r) ≤ varGSeq f qs r (n + 1) :=
  max_le (varGSeq_nonneg f qs r (n + 1)) (le_max_right _ _)

private noncomputable def varMaxStep (r : α → ℝ) (t c : ℝ) (T C : α → ℝ) :
    (α → ℝ) × (α → ℝ) :=
  (fun x ↦ if r x * T x - C x ≤ r x * t - c then t else T x,
   fun x ↦ if r x * T x - C x ≤ r x * t - c then c else C x)

private noncomputable def varFiniteStepSeq (f : ℝ → ℝ) (r : α → ℝ)
    (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) : ℕ → (α → ℝ) × (α → ℝ)
  | 0 => (fun _ ↦ fDivSubgrad f, fun _ ↦ fDivSubgrad f)
  | n + 1 =>
    let prev := varFiniteStepSeq f r qs n
    let q : ℝ := ((qs n).1 : ℝ)
    let t : ℝ := fDivSubgrad f + fDivRightSlope f (fDivSubgrad f) q
    let c : ℝ := q * t - f q
    varMaxStep r t c prev.1 prev.2

private lemma varFiniteStepSeq_spec {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {r : α → ℝ} (hr : Measurable r) (qs : ℕ → {q : ℚ // (0 : ℝ) < q}) (n : ℕ) :
    Measurable (varFiniteStepSeq f r qs n).1 ∧
      Measurable (varFiniteStepSeq f r qs n).2 ∧
      (∃ M : ℝ, ∀ x, |(varFiniteStepSeq f r qs n).1 x| ≤ M) ∧
      (∃ M : ℝ, ∀ x, |(varFiniteStepSeq f r qs n).2 x| ≤ M) ∧
      (∀ x, BddAbove ((fun u ↦ u * (varFiniteStepSeq f r qs n).1 x - f u) '' Set.Ici 0)) ∧
      (∀ x, fenchelConjNonneg f ((varFiniteStepSeq f r qs n).1 x) =
        (varFiniteStepSeq f r qs n).2 x) ∧
      (∀ x, r x * (varFiniteStepSeq f r qs n).1 x - (varFiniteStepSeq f r qs n).2 x -
          fDivSubgrad f * (r x - 1) = varGSeq f qs (r x) n) := by
  induction n with
  | zero =>
    have hsub0 : ∀ u ≥ 0, f 1 + fDivSubgrad f * (u - 1) ≤ f u := by
      intro u hu; rw [hf1, zero_add]; exact fDivSubgrad_support_nonneg hf hf1 hcont0 u hu
    have hmul0 := mul_sub_fenchelConjNonneg_eq_of_subgrad zero_le_one hsub0
    have hconj0 : fenchelConjNonneg f (fDivSubgrad f) = fDivSubgrad f := by
      simpa [hf1] using hmul0.2.1
    refine ⟨measurable_const, measurable_const,
      ⟨|fDivSubgrad f|, fun _ ↦ le_rfl⟩, ⟨|fDivSubgrad f|, fun _ ↦ le_rfl⟩,
      fun _ ↦ hmul0.1, fun _ ↦ hconj0, fun x ↦ ?_⟩
    simp only [varFiniteStepSeq, varGSeq]
    ring
  | succ n ih =>
    obtain ⟨hT_meas, hC_meas, ⟨MT, hMT⟩, ⟨MC, hMC⟩, hbdd, hconj, heq⟩ := ih
    set q : ℝ := ((qs n).1 : ℝ)
    set t : ℝ := fDivSubgrad f + fDivRightSlope f (fDivSubgrad f) q
    set c : ℝ := q * t - f q
    have hq_pos : 0 < q := (qs n).2
    have hmul_t := mul_sub_fenchelConjNonneg_eq_of_subgrad hq_pos.le
      (rightSlope_support_nonneg hf hcont0 hq_pos)
    have hset_meas :
        MeasurableSet {x : α | r x * (varFiniteStepSeq f r qs n).1 x -
          (varFiniteStepSeq f r qs n).2 x ≤ r x * t - c} :=
      measurableSet_le ((hr.mul hT_meas).sub hC_meas)
        ((hr.mul measurable_const).sub measurable_const)
    refine ⟨Measurable.ite hset_meas measurable_const hT_meas,
      Measurable.ite hset_meas measurable_const hC_meas,
      ⟨max |t| MT, fun x ↦ ?_⟩, ⟨max |c| MC, fun x ↦ ?_⟩,
      fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · dsimp only [varFiniteStepSeq, varMaxStep]
      split_ifs
      · exact le_max_left _ _
      · exact (hMT x).trans (le_max_right _ _)
    · dsimp only [varFiniteStepSeq, varMaxStep]
      split_ifs
      · exact le_max_left _ _
      · exact (hMC x).trans (le_max_right _ _)
    · dsimp only [varFiniteStepSeq, varMaxStep]
      split_ifs
      · exact hmul_t.1
      · exact hbdd x
    · dsimp only [varFiniteStepSeq, varMaxStep]
      split_ifs
      · exact hmul_t.2.1
      · exact hconj x
    · dsimp only [varFiniteStepSeq, varMaxStep, varGSeq]
      have hlin : r x * t - c - fDivSubgrad f * (r x - 1) = varAffineTerm f q (r x) := by
        dsimp only [t, c, varAffineTerm]; ring
      split_ifs with hle
      · rw [hlin, max_eq_right]
        rw [← heq x, ← hlin]; linarith
      · rw [heq x, max_eq_left]
        rw [← heq x, ← hlin]; linarith

/-- **General variational representation of $F$-divergences in `ℝ≥0∞` (Equation (5),
`main.tex:161`)**: for any probability measures `P, Q : Measure α` and any right-continuous convex
generator `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0`,
`⨆ T : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q T.1) = fDiv f P Q`.
This holds unconditionally, including when `¬ P ≪ Q`, when `fDiv f P Q = ⊤`, when `f` is not
everywhere differentiable, and on boundary sets where `Q {x | P.rnDeriv Q x = 0} > 0` with
`f'(0⁺) = -∞` (such as KL and squared Hellinger divergences). -/
theorem iSup_ofReal_varDivObj_eq_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ⨆ T : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q T.1) = fDiv f P Q := by
  apply le_antisymm
  · exact iSup_le fun T ↦ ofReal_varDivObj_le_fDiv_of_mem_varDivDomain hf hf1 hcont0 T.2
  · by_cases hPQ : P ≪ Q
    · set r : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
      have hr_meas : Measurable r := (P.measurable_rnDeriv Q).ennreal_toReal
      have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
      have hr_one : ∫ x, r x ∂Q = 1 := by
        have h := Measure.integral_toReal_rnDeriv hPQ
        simpa [r, measureReal_def, measure_univ] using h
      have hne : Nonempty {q : ℚ // (0 : ℝ) < q} := ⟨⟨1, by norm_num⟩⟩
      obtain ⟨qs, hqs_surj⟩ := exists_surjective_nat {q : ℚ // (0 : ℝ) < q}
      have hsup_pt (x : α) :
          fDivIntegrand f (r x) = ⨆ n : ℕ, ENNReal.ofReal (varGSeq f qs (r x) n) := by
        rw [fDivIntegrand_def, fDivShifted_eq_iSup_affine hf hf1
          (fun t ht ↦ fDivSubgrad_spec hf hf1 ht) ENNReal.toReal_nonneg]
        apply le_antisymm
        · refine iSup_le fun q ↦ ?_
          obtain ⟨n, rfl⟩ := hqs_surj q
          exact (ENNReal.ofReal_le_ofReal (max_zero_varAffineTerm_le_varGSeq f qs (r x) n)).trans
            (le_iSup (fun k ↦ ENNReal.ofReal (varGSeq f qs (r x) k)) (n + 1))
        · refine iSup_le fun n ↦ ?_
          have hle : ∀ k, ENNReal.ofReal (varGSeq f qs (r x) k) ≤
              ⨆ q : {q : ℚ // (0 : ℝ) < q},
                ENNReal.ofReal (max 0 (varAffineTerm f q.1 (r x))) := by
            intro k
            induction k with
            | zero => simp [varGSeq]
            | succ k ih =>
              dsimp only [varGSeq]
              rw [ENNReal.ofReal_max]
              exact max_le ih ((ENNReal.ofReal_le_ofReal (le_max_right 0 _)).trans
                (le_iSup (fun q : {q : ℚ // (0 : ℝ) < q} ↦
                  ENNReal.ofReal (max 0 (varAffineTerm f q.1 (r x)))) (qs k)))
          exact hle n
      have hmeas_g (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (varGSeq f qs (r x) n)) := by
        obtain ⟨hT_meas, hC_meas, _, _, _, _, heq⟩ :=
          varFiniteStepSeq_spec hf hf1 hcont0 hr_meas qs n
        have hfun : (fun x ↦ varGSeq f qs (r x) n) =
            fun x ↦ r x * (varFiniteStepSeq f r qs n).1 x - (varFiniteStepSeq f r qs n).2 x -
              fDivSubgrad f * (r x - 1) := by
          ext x; exact (heq x).symm
        change Measurable (ENNReal.ofReal ∘ fun x ↦ varGSeq f qs (r x) n)
        rw [hfun]
        exact ENNReal.measurable_ofReal.comp
          (((hr_meas.mul hT_meas).sub hC_meas).sub
            (measurable_const.mul (hr_meas.sub measurable_const)))
      have hmono_g : Monotone (fun n x ↦ ENNReal.ofReal (varGSeq f qs (r x) n)) :=
        fun m n hmn x ↦ ENNReal.ofReal_le_ofReal (varGSeq_mono f qs (r x) hmn)
      rw [fDiv_of_ac f hPQ]
      calc
        ∫⁻ x, fDivIntegrand f (r x) ∂Q
          = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (varGSeq f qs (r x) n) ∂Q :=
              lintegral_congr hsup_pt
        _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (varGSeq f qs (r x) n) ∂Q :=
              lintegral_iSup hmeas_g hmono_g
        _ ≤ ⨆ T : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q T.1) := by
            refine iSup_le fun n ↦ ?_
            obtain ⟨hT_meas, hC_meas, ⟨MT, hMT⟩, ⟨MC, hMC⟩, hbdd, hconj, heq⟩ :=
              varFiniteStepSeq_spec hf hf1 hcont0 hr_meas qs n
            set Tn := (varFiniteStepSeq f r qs n).1
            set Cn := (varFiniteStepSeq f r qs n).2
            have hTP : Integrable Tn P :=
              Integrable.of_bound hT_meas.aestronglyMeasurable MT
                (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMT x)
            have hconj_eq : (fun x ↦ fenchelConjNonneg f (Tn x)) = Cn := funext hconj
            have hTQ : Integrable (fun x ↦ fenchelConjNonneg f (Tn x)) Q := by
              rw [hconj_eq]
              exact Integrable.of_bound hC_meas.aestronglyMeasurable MC
                (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMC x)
            have hadm : Tn ∈ varDivDomain f P Q := ⟨hTP, hTQ, ae_of_all _ hbdd⟩
            have hrT_int : Integrable (fun x ↦ r x * Tn x) Q :=
              (integrable_toReal_rnDeriv_mul_iff hPQ).mpr hTP
            have hrT_eq : ∫ x, r x * Tn x ∂Q = ∫ x, Tn x ∂P :=
              integral_toReal_rnDeriv_mul hPQ
            have hshift_zero : ∫ x, fDivSubgrad f * (r x - 1) ∂Q = 0 := by
              rw [integral_const_mul, integral_sub hr_int (integrable_const 1), hr_one,
                integral_const, probReal_univ, smul_eq_mul, mul_one, sub_self, mul_zero]
            have hg_eq_fun : (fun x ↦ varGSeq f qs (r x) n) =
                fun x ↦ r x * Tn x - Cn x - fDivSubgrad f * (r x - 1) := by
              ext x; exact (heq x).symm
            have hCn_int : Integrable Cn Q := hconj_eq ▸ hTQ
            have h1_int : Integrable (fun x ↦ r x * Tn x - Cn x) Q := hrT_int.sub hCn_int
            have h2_int : Integrable (fun x ↦ fDivSubgrad f * (r x - 1)) Q :=
              (hr_int.sub (integrable_const 1)).const_mul _
            have hg_int : Integrable (fun x ↦ varGSeq f qs (r x) n) Q := by
              rw [hg_eq_fun]; exact h1_int.sub h2_int
            have hlint : ∫⁻ x, ENNReal.ofReal (varGSeq f qs (r x) n) ∂Q =
                ENNReal.ofReal (varDivObj f P Q Tn) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hg_int
                (Eventually.of_forall fun x ↦ varGSeq_nonneg f qs (r x) n)]
              congr 1
              rw [hg_eq_fun, integral_sub h1_int h2_int, integral_sub hrT_int hCn_int,
                hrT_eq, hshift_zero, sub_zero, varDivObj_def, hconj_eq]
            rw [hlint]
            exact le_iSup (fun T : varDivDomain f P Q ↦ ENNReal.ofReal (varDivObj f P Q T.1))
              ⟨Tn, hadm⟩
    · rw [fDiv_of_not_ac f hPQ]
      obtain ⟨s, hsQ, hsP⟩ : ∃ s, Q s = 0 ∧ P s ≠ 0 := by
        simpa [Measure.AbsolutelyContinuous] using hPQ
      obtain ⟨A, hsA, hA_meas, hQA⟩ := exists_measurable_superset_of_null hsQ
      have hPA_ne : P A ≠ 0 := fun h ↦ hsP (measure_mono_null hsA h)
      have hPA_pos : 0 < P.real A := ENNReal.toReal_pos hPA_ne (measure_ne_top P A)
      set a := fDivSubgrad f
      have hsub_a : ∀ u ≥ 0, f 1 + a * (u - 1) ≤ f u := by
        intro u hu; rw [hf1, zero_add]; exact fDivSubgrad_support_nonneg hf hf1 hcont0 u hu
      have hmul_a := mul_sub_fenchelConjNonneg_eq_of_subgrad zero_le_one hsub_a
      have hconj_a : fenchelConjNonneg f a = a := by simpa [hf1] using hmul_a.2.1
      have hQ_ae : ∀ᵐ x ∂Q, x ∉ A := ae_iff.mpr (by simpa using hQA)
      by_contra hne
      set S := ⨆ U : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q U.1)
      have hS_ne : S ≠ ⊤ := fun h ↦ hne (h ▸ le_rfl)
      set C : ℝ := max 0 S.toReal
      set M : ℝ := a + (C + 1) / P.real A
      set T : α → ℝ := fun x ↦ a + A.indicator (fun _ ↦ M - a) x
      have hind_int : Integrable (A.indicator fun _ ↦ M - a) P :=
        (integrable_const (M - a)).indicator hA_meas
      have hT_int : Integrable T P := (integrable_const a).add hind_int
      have hT_ae : T =ᵐ[Q] fun _ ↦ a :=
        hQ_ae.mono fun x hx ↦ by simp [T, Set.indicator_of_notMem hx]
      have hbdd_T : ∀ᵐ x ∂Q, BddAbove ((fun u ↦ u * T x - f u) '' Set.Ici 0) :=
        hT_ae.mono fun x hx ↦ by rw [hx]; exact hmul_a.1
      have hconj_ae : (fun x ↦ fenchelConjNonneg f (T x)) =ᵐ[Q] fun _ ↦ a :=
        hT_ae.mono fun x hx ↦ by dsimp only; rw [hx, hconj_a]
      have hTQ : Integrable (fun x ↦ fenchelConjNonneg f (T x)) Q :=
        (integrable_const a).congr hconj_ae.symm
      have hadm : T ∈ varDivDomain f P Q := ⟨hT_int, hTQ, hbdd_T⟩
      have hP_int : ∫ x, T x ∂P = a + (M - a) * P.real A := by
        rw [integral_add (integrable_const a) hind_int, integral_const, probReal_univ,
          smul_eq_mul, one_mul, integral_indicator hA_meas, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm (P A).toReal (M - a)]
      have hQ_int : ∫ x, fenchelConjNonneg f (T x) ∂Q = a := by
        rw [integral_congr_ae hconj_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hvar_eq : varDivObj f P Q T = C + 1 := by
        rw [varDivObj_def, hP_int, hQ_int]
        have hMa : M - a = (C + 1) / P.real A := add_sub_cancel_left a _
        rw [hMa, div_mul_cancel₀ _ hPA_pos.ne']
        ring
      have hle_S : ENNReal.ofReal (varDivObj f P Q T) ≤ S :=
        le_iSup (fun U : varDivDomain f P Q ↦ ENNReal.ofReal (varDivObj f P Q U.1)) ⟨T, hadm⟩
      have hreal_le := (ENNReal.ofReal_le_iff_le_toReal hS_ne).mp hle_S
      rw [hvar_eq] at hreal_le
      linarith [le_max_right (0 : ℝ) S.toReal]

/-- **General real-valued variational representation of $F$-divergences (Equation (5),
`main.tex:161`)**: for any probability measures `P, Q : Measure α` with `fDiv f P Q ≠ ⊤` and any
right-continuous convex generator `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0`,
`sSup (varDivObj f P Q '' varDivDomain f P Q) = (fDiv f P Q).toReal`. -/
theorem sSup_varDivObj_eq_toReal_fDiv {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) :
    sSup (varDivObj f P Q '' varDivDomain f P Q) = (fDiv f P Q).toReal := by
  have hconst_mem : (fun _ : α ↦ fDivSubgrad f) ∈ varDivDomain f P Q :=
    const_fDivSubgrad_mem_varDivDomain hf hf1 hcont0 P Q
  have hne : (varDivObj f P Q '' varDivDomain f P Q).Nonempty := ⟨_, _, hconst_mem, rfl⟩
  have hbdd : BddAbove (varDivObj f P Q '' varDivDomain f P Q) := by
    refine ⟨(fDiv f P Q).toReal, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact varDivObj_le_toReal_fDiv_of_mem_varDivDomain hf hf1 hcont0 hfin hT
  have hsub_a : ∀ u ≥ 0, f 1 + fDivSubgrad f * (u - 1) ≤ f u := by
    intro u hu; rw [hf1, zero_add]; exact fDivSubgrad_support_nonneg hf hf1 hcont0 u hu
  have hconj_a : fenchelConjNonneg f (fDivSubgrad f) = fDivSubgrad f := by
    simpa [hf1] using (mul_sub_fenchelConjNonneg_eq_of_subgrad zero_le_one hsub_a).2.1
  have h0 : varDivObj f P Q (fun _ ↦ fDivSubgrad f) = 0 := by
    rw [varDivObj_def, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hconj_a]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hsSup_nonneg : 0 ≤ sSup (varDivObj f P Q '' varDivDomain f P Q) :=
    h0 ▸ le_csSup hbdd ⟨_, hconst_mem, rfl⟩
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨T, hT, rfl⟩
    exact varDivObj_le_toReal_fDiv_of_mem_varDivDomain hf hf1 hcont0 hfin hT
  · rw [← ENNReal.ofReal_le_ofReal_iff hsSup_nonneg, ENNReal.ofReal_toReal hfin,
      ← iSup_ofReal_varDivObj_eq_fDiv hf hf1 hcont0 P Q]
    exact iSup_le fun T ↦ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨T.1, T.2, rfl⟩)

/-- **General `ℝ≥0∞` variational representation under Definition 1 hypotheses
(`main.tex:102, 161`)**: for `f : [0, ∞) → ℝ` convex and lower-semicontinuous on `[0, ∞)` with
`f 1 = 0` and any probability measures `P, Q : Measure α`,
`⨆ T : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q T.1) = fDiv f P Q`. -/
theorem iSup_ofReal_varDivObj_eq_fDiv_of_lsc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hlsc : LowerSemicontinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ⨆ T : varDivDomain f P Q, ENNReal.ofReal (varDivObj f P Q T.1) = fDiv f P Q :=
  iSup_ofReal_varDivObj_eq_fDiv (hf.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1
    (tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn hf hlsc hf1) P Q

/-- **General real-valued variational representation under Definition 1 hypotheses
(`main.tex:102, 161`)**: for `f : [0, ∞) → ℝ` convex and lower-semicontinuous on `[0, ∞)` with
`f 1 = 0` and probability measures `P, Q : Measure α` with `fDiv f P Q ≠ ⊤`,
`sSup (varDivObj f P Q '' varDivDomain f P Q) = (fDiv f P Q).toReal`. -/
theorem sSup_varDivObj_eq_toReal_fDiv_of_lsc {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hlsc : LowerSemicontinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {P Q : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfin : fDiv f P Q ≠ ⊤) :
    sSup (varDivObj f P Q '' varDivDomain f P Q) = (fDiv f P Q).toReal :=
  sSup_varDivObj_eq_toReal_fDiv (hf.subset Ioi_subset_Ici_self (convex_Ioi 0)) hf1
    (tendsto_nhdsGT_zero_of_convexOn_lowerSemicontinuousOn hf hlsc hf1) hfin

end VariationalRepresentation

section BoundaryWitness

private lemma bernoulli_half_singleton_eq (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} = 1 / 2 := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hreal : (bernoulliMeasure true false q).real {b} = 1 / 2 := by
    cases b
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
        (by simp) rfl]; norm_num [q]
    · rw [bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true)
        rfl (by simp)]
  rw [← ofReal_measureReal (μ := bernoulliMeasure true false q) (s := {b}), hreal,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

private lemma bernoulli_half_singleton_pos (b : Bool) :
    0 < bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩ {b} := by
  rw [bernoulli_half_singleton_eq]; norm_num

private lemma bernoulli_half_rnDeriv_dirac_true :
    let P : Measure Bool := bernoulliMeasure true false 1
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    P.rnDeriv Q false = 0 ∧ P.rnDeriv Q true = 2 := by
  intro P Q
  have hP_dirac : P = Measure.dirac true := bernoulliMeasure_one true false
  have hP_false : P {false} = 0 := by
    rw [hP_dirac, Measure.dirac_apply' _ (measurableSet_singleton false)]; simp
  have hP_true : P {true} = 1 := by
    rw [hP_dirac, Measure.dirac_apply' _ (measurableSet_singleton true)]; simp
  have hQ_false_pos := bernoulli_half_singleton_pos false
  have hQ_true_pos := bernoulli_half_singleton_pos true
  have hfalse : P.rnDeriv Q false = 0 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_false_pos.ne' (measure_ne_top Q {false}),
      hP_false, ENNReal.zero_div]
  have htrue : P.rnDeriv Q true = 2 := by
    rw [Measure.rnDeriv_eq_measure_singleton_div hQ_true_pos.ne' (measure_ne_top Q {true}),
      hP_true, bernoulli_half_singleton_eq true]
    norm_num [ENNReal.div_eq_inv_mul]
  exact ⟨hfalse, htrue⟩

/-- **Concrete boundary-zero variational representation witness for KL divergence on `Bool`**:
for `P = Ber(true, false, 1) = Measure.dirac true`, `Q = Ber(true, false, 1 / 2)`, and `klGen`:
1. `P ≪ Q`, `Q {x | P.rnDeriv Q x = 0} = 1 / 2`, and `0 < Q {x | P.rnDeriv Q x = 0}`.
2. `klGen` has no finite supporting slope at `0` (`klGen'(0⁺) = -∞`), so no real-valued test
   function `T : Bool → ℝ` attains pointwise subgradient equality on `{false}`.
3. Nevertheless, `fDiv klGen P Q = ENNReal.ofReal (Real.log 2) ≠ ⊤` and the general variational
   identities `iSup_ofReal_varDivObj_eq_fDiv` and `sSup_varDivObj_eq_toReal_fDiv` hold with exact
   value `Real.log 2`. -/
theorem exists_bool_klGen_boundary_sup_eq :
    let P : Measure Bool := bernoulliMeasure true false 1
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      Q {x | P.rnDeriv Q x = 0} = 1 / 2 ∧
      0 < Q {x | P.rnDeriv Q x = 0} ∧
      (¬ ∃ t : ℝ, ∀ u ≥ 0, klGen 0 + t * (u - 0) ≤ klGen u) ∧
      fDiv klGen P Q = ENNReal.ofReal (Real.log 2) ∧
      (fDiv klGen P Q).toReal = Real.log 2 ∧
      ⨆ T : varDivDomain klGen P Q, ENNReal.ofReal (varDivObj klGen P Q T.1) =
        fDiv klGen P Q ∧
      sSup (varDivObj klGen P Q '' varDivDomain klGen P Q) = (fDiv klGen P Q).toReal := by
  intro P Q
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (bernoulli_half_singleton_pos b).ne'
  obtain ⟨hrn_false, hrn_true⟩ := bernoulli_half_rnDeriv_dirac_true
  change P.rnDeriv Q false = 0 at hrn_false
  change P.rnDeriv Q true = 2 at hrn_true
  have hzero_set : {x : Bool | P.rnDeriv Q x = 0} = {false} := by
    ext x; cases x <;> simp [hrn_false, hrn_true]
  have hQ_zero_eq : Q {x | P.rnDeriv Q x = 0} = 1 / 2 := by
    rw [hzero_set, bernoulli_half_singleton_eq false]
  have hQ_zero_pos : 0 < Q {x | P.rnDeriv Q x = 0} := by
    rw [hQ_zero_eq]; norm_num
  have hno_sub : ¬ ∃ t : ℝ, ∀ u ≥ 0, klGen 0 + t * (u - 0) ≤ klGen u := by
    rintro ⟨t, ht⟩
    set u := Real.exp (t - 1)
    have hu : 0 < u := Real.exp_pos (t - 1)
    have hle := ht u hu.le
    simp only [sub_zero, klGen_apply, u, Real.log_exp] at hle
    linarith [hu, klGen_zero]
  have hcont0 : Tendsto klGen (𝓝[>] 0) (𝓝 (klGen 0)) := by
    rw [show klGen = fun x ↦ x * Real.log x from funext klGen_apply]
    exact continuous_mul_log.continuousWithinAt
  have hfQ : Integrable (fun x ↦ klGen (P.rnDeriv Q x).toReal) Q :=
    Integrable.of_finite
  have hint_eq : ∫ x, klGen (P.rnDeriv Q x).toReal ∂Q = Real.log 2 := by
    rw [integral_fintype hfQ, Fintype.sum_bool]
    have hQ_true_real : Q.real {true} = 1 / 2 := by
      rw [Measure.real_def, bernoulli_half_singleton_eq true]
      norm_num
    simp only [smul_eq_mul, hrn_false, hrn_true, ENNReal.toReal_zero, ENNReal.toReal_ofNat,
      hQ_true_real, klGen_apply]
    ring
  have hfDiv_eq : fDiv klGen P Q = ENNReal.ofReal (Real.log 2) := by
    rw [fDiv_eq_ofReal_integral convexOn_klGen klGen_one hcont0 hPQ hfQ, hint_eq]
  have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have htoReal_eq : (fDiv klGen P Q).toReal = Real.log 2 := by
    rw [hfDiv_eq, ENNReal.toReal_ofReal hlog2_pos]
  have hfin : fDiv klGen P Q ≠ ⊤ := by rw [hfDiv_eq]; exact ENNReal.ofReal_ne_top
  refine ⟨inferInstance, inferInstance, hPQ, hQ_zero_eq, hQ_zero_pos, hno_sub, hfDiv_eq,
    htoReal_eq,
    iSup_ofReal_varDivObj_eq_fDiv convexOn_klGen klGen_one hcont0 P Q,
    sSup_varDivObj_eq_toReal_fDiv convexOn_klGen klGen_one hcont0 hfin⟩

/-- **Concrete boundary-zero variational representation witness for Squared Hellinger divergence
on `Bool`**: for `P = Ber(true, false, 1) = Measure.dirac true`,
`Q = Ber(true, false, 1 / 2)`, and `sqHellingerGen`:
1. `P ≪ Q`, `Q {x | P.rnDeriv Q x = 0} = 1 / 2`, and `0 < Q {x | P.rnDeriv Q x = 0}`.
2. `sqHellingerGen` has no finite supporting slope at `0` (`sqHellingerGen'(0⁺) = -∞`).
3. Nevertheless, `fDiv sqHellingerGen P Q = ENNReal.ofReal (2 - √2) ≠ ⊤` and the general
   variational identities `iSup_ofReal_varDivObj_eq_fDiv` and `sSup_varDivObj_eq_toReal_fDiv` hold
   with exact value `2 - √2`. -/
theorem exists_bool_sqHellingerGen_boundary_sup_eq :
    let P : Measure Bool := bernoulliMeasure true false 1
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≪ Q ∧
      Q {x | P.rnDeriv Q x = 0} = 1 / 2 ∧
      0 < Q {x | P.rnDeriv Q x = 0} ∧
      (¬ ∃ t : ℝ, ∀ u ≥ 0, sqHellingerGen 0 + t * (u - 0) ≤ sqHellingerGen u) ∧
      fDiv sqHellingerGen P Q = ENNReal.ofReal (2 - √2) ∧
      (fDiv sqHellingerGen P Q).toReal = 2 - √2 ∧
      ⨆ T : varDivDomain sqHellingerGen P Q,
          ENNReal.ofReal (varDivObj sqHellingerGen P Q T.1) = fDiv sqHellingerGen P Q ∧
      sSup (varDivObj sqHellingerGen P Q '' varDivDomain sqHellingerGen P Q) =
        (fDiv sqHellingerGen P Q).toReal := by
  intro P Q
  have hPQ : P ≪ Q := TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦
    (bernoulli_half_singleton_pos b).ne'
  obtain ⟨hrn_false, hrn_true⟩ := bernoulli_half_rnDeriv_dirac_true
  change P.rnDeriv Q false = 0 at hrn_false
  change P.rnDeriv Q true = 2 at hrn_true
  have hzero_set : {x : Bool | P.rnDeriv Q x = 0} = {false} := by
    ext x; cases x <;> simp [hrn_false, hrn_true]
  have hQ_zero_eq : Q {x | P.rnDeriv Q x = 0} = 1 / 2 := by
    rw [hzero_set, bernoulli_half_singleton_eq false]
  have hQ_zero_pos : 0 < Q {x | P.rnDeriv Q x = 0} := by
    rw [hQ_zero_eq]; norm_num
  have hno_sub : ¬ ∃ t : ℝ, ∀ u ≥ 0,
      sqHellingerGen 0 + t * (u - 0) ≤ sqHellingerGen u := by
    rintro ⟨t, ht⟩
    set s : ℝ := max 0 (1 - t) + 1
    have hs_pos : 0 < s := by positivity
    have hs_gt : 1 - t < s := lt_of_le_of_lt (le_max_right 0 (1 - t)) (lt_add_one _)
    have hle := ht (s⁻¹ ^ 2) (sq_nonneg s⁻¹)
    simp only [sqHellingerGen_apply, Real.sqrt_zero, sub_zero,
      one_pow, Real.sqrt_sq (inv_pos.mpr hs_pos).le] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg s)
    field_simp [hs_pos.ne'] at hmul
    nlinarith
  have hcont0 : Tendsto sqHellingerGen (𝓝[>] 0) (𝓝 (sqHellingerGen 0)) := by
    have hc : Continuous sqHellingerGen := by
      rw [show sqHellingerGen = fun x ↦ (1 - √x) ^ 2 from funext sqHellingerGen_apply]
      fun_prop
    exact hc.continuousWithinAt
  have hfQ : Integrable (fun x ↦ sqHellingerGen (P.rnDeriv Q x).toReal) Q :=
    Integrable.of_finite
  have hint_eq : ∫ x, sqHellingerGen (P.rnDeriv Q x).toReal ∂Q = 2 - √2 := by
    rw [integral_fintype hfQ, Fintype.sum_bool]
    have hQ_false_real : Q.real {false} = 1 / 2 := by
      rw [Measure.real_def, bernoulli_half_singleton_eq false]
      norm_num
    have hQ_true_real : Q.real {true} = 1 / 2 := by
      rw [Measure.real_def, bernoulli_half_singleton_eq true]
      norm_num
    simp only [smul_eq_mul, hrn_false, hrn_true, ENNReal.toReal_zero, ENNReal.toReal_ofNat,
      hQ_false_real, hQ_true_real, sqHellingerGen_apply, Real.sqrt_zero]
    have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hfDiv_eq : fDiv sqHellingerGen P Q = ENNReal.ofReal (2 - √2) := by
    rw [fDiv_eq_ofReal_integral convexOn_sqHellingerGen sqHellingerGen_one hcont0 hPQ hfQ,
      hint_eq]
  have hnonneg : 0 ≤ 2 - √2 := by
    have hle : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have htoReal_eq : (fDiv sqHellingerGen P Q).toReal = 2 - √2 := by
    rw [hfDiv_eq, ENNReal.toReal_ofReal hnonneg]
  have hfin : fDiv sqHellingerGen P Q ≠ ⊤ := by rw [hfDiv_eq]; exact ENNReal.ofReal_ne_top
  refine ⟨inferInstance, inferInstance, hPQ, hQ_zero_eq, hQ_zero_pos, hno_sub, hfDiv_eq,
    htoReal_eq,
    iSup_ofReal_varDivObj_eq_fDiv convexOn_sqHellingerGen sqHellingerGen_one hcont0 P Q,
    sSup_varDivObj_eq_toReal_fDiv convexOn_sqHellingerGen sqHellingerGen_one hcont0 hfin⟩

end BoundaryWitness

end Papers.arxiv_2306_16552
