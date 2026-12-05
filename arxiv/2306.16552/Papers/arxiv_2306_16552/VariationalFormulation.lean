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

/-!
# Fenchel Conjugate and Variational Representation of $F$-Divergences

This module formalizes the Fenchel conjugate and variational representation of $F$-divergences
from Section III-A (, Equations (5)–(6),  and
) of Meiyu Zhong and Ravi Tandon, *Learning Fair Classifiers via Min-Max
F-divergence Regularization* (`arXiv:2306.16552v1`):

1. **Fenchel (convex) conjugate on `[0, ∞)`**: we define `fenchelConjNonneg f t` as
   $\sup_{x \ge 0} \{x t - f(x)\}$ (`main.tex:163`), establish the Fenchel–Young inequalities
   (`sub_le_fenchelConjNonneg`, `mul_sub_fenchelConjNonneg_le`), prove subgradient attainment
   (`fenchelConjNonneg_eq_of_subgrad`), show $t \le f^*(t)$ whenever $f(1) = 0$
   (`le_fenchelConjNonneg_of_map_one_zero`), and compute exact closed-form conjugates for the
   Pearson $\chi^2$ generator $f(x) = (x - 1)^2$ (`fenchelConjNonneg_sub_one_sq`,
   `fenchelConjNonneg_sub_one_sq_of_le`) and the Kullback–Leibler generator $f(x) = x \log x$
   (`fenchelConjNonneg_mul_log`).
2. **Variational representation of $F$-divergences (Equation (5))**: we define the variational
   objective $\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f^*(T(X))]$ (`varDivObj`), prove
   the variational lower bound $D_f(P \parallel Q) \ge \mathrm{varDivObj}\, f\, P\, Q\, T$ for
   arbitrary right-continuous convex generators with $f(1) = 0$ (`varDivObj_le_integral_rnDeriv`,
   `ofReal_varDivObj_le_fDiv`, `varDivObj_le_toReal_fDiv`), and prove variational equality
   attainment when $T(x)$ is a supporting slope of $f$ at $(dP/dQ)(x)$ for $Q$-almost all $x$
   (`varDivObj_eq_integral_of_subgrad`, `ofReal_varDivObj_eq_fDiv_of_subgrad`,
   `varDivObj_eq_toReal_fDiv_of_subgrad`).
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
  `Papers.arxiv_2306_16552.fenchelConjNonneg_mul_log`
* `Papers.arxiv_2306_16552.varDivObj`, `Papers.arxiv_2306_16552.varDivObj_def`,
  `Papers.arxiv_2306_16552.varDivObj_le_integral_rnDeriv`,
  `Papers.arxiv_2306_16552.ofReal_varDivObj_le_fDiv`,
  `Papers.arxiv_2306_16552.varDivObj_le_toReal_fDiv`,
  `Papers.arxiv_2306_16552.varDivObj_eq_integral_of_subgrad`,
  `Papers.arxiv_2306_16552.ofReal_varDivObj_eq_fDiv_of_subgrad`,
  `Papers.arxiv_2306_16552.varDivObj_eq_toReal_fDiv_of_subgrad`
* `Papers.arxiv_2306_16552.ciSup_varDivObj_le_integral_rnDeriv`,
  `Papers.arxiv_2306_16552.iSup_ofReal_varDivObj_le_fDiv`

## Source correspondence

* `main.tex`:
  Section III-A (, lines 158–168), Fenchel conjugate (`main.tex:163`),
  Equation (5) (, `main.tex:161`), and Equation (6)
  (, `main.tex:166`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16552

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Fenchel / Convex Conjugate on `[0, ∞)` (`main.tex:163`) -/

section FenchelConjugate

/-- Fenchel (convex) conjugate $f^*(t) = \sup_{x \in [0, \infty)} \{x t - f(x)\}$ of a generator
`f : ℝ → ℝ` over the nonnegative domain `dom_f = [0, ∞)` (`main.tex:163`). -/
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

end FenchelConjugate

/-! ### 2. Variational Representation & Parametric Lower Bound (`main.tex:158–168`) -/

section VariationalRepresentation

variable {α : Type*} [MeasurableSpace α]

/-- Variational divergence objective
$\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f^*(T(X))]$ for a generator `f : ℝ → ℝ`,
measures `P Q : Measure α`, and test function `T : α → ℝ` (`main.tex:161`,
). -/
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

/-- **Variational equality attainment (Equation (5), )**: if `P ≪ Q`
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

/-- **Variational equality attainment for `InformationTheory.fDiv` (Equation (5),
)**: under the subgradient optimality condition on `T`,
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

/-- **Real-valued variational equality attainment (Equation (5), )**:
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

/-- **Parametric variational lower bound in `ℝ` (Equation (6), ,
`main.tex:166`)**: for a nonempty parameter type `Θ` and parametric family `T : Θ → α → ℝ`,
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
, `main.tex:166`)**: for any parameter type `Θ` and parametric family
`T : Θ → α → ℝ`,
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

end VariationalRepresentation

end Papers.arxiv_2306_16552
