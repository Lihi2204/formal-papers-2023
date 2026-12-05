module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v1), https://arxiv.org/abs/2307.14290v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.BivariateExamples
public import Papers.arxiv_2307_14290.TransformationsAndEntropies

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Bivariate Cumulative Entropies and Derivative Identities

Formalizes the joint cumulative entropy measures, independence identities, and bivariate CIGF
derivative characterizations of Section 6 of
`paper_arXiv.tex` (`arXiv:2307.14290v1`) under standard Lean
axioms:

- **Eqs. `\eqref{CRE_(X,Y)}` and `\eqref{CE_(X,Y)}`**: `jointCumResEntropy` ($\mathcal{CRE}(X, Y)$)
  and `jointCumEntropy` ($\mathcal{CE}(X, Y)$), together with their nonnegativity.
- **Definitions 6.2–6.3**: `jointGenCumResEntropy`, `jointGenCumEntropy`,
  `jointFracCumResEntropy`, and `jointFracCumEntropy` (with $n = 1$ / $\nu = 1$ specializations).
- **Remark 6.1 (Eqs. `\eqref{CRE_(X,Y) when X,Y are independent}`,
  `\eqref{CE_(X,Y) when X,Y are independent}`)**: product-measure additivity formulas in terms of
  marginal `cumResInfoGen`/`cumInfoGen` and for bounded nonnegative supports $(0, r_1) \times
  (0, r_2)$ in terms of expectations $\mathbb{E}[X], \mathbb{E}[Y]$.
- **Remark 6.2**: explicit evaluations for `discreteSymmBivariateMeasure θ` showing the Remark 6.1
  product identities hold on $\theta \in (-1/4, 1/4)$ if and only if $\theta = 0$ (independence).
- **Proposition 6.2**: ordinary, $n$-th order, and right-sided Caputo fractional derivative
  representations of all six joint cumulative entropies from `bivariateCigf`.

## Main declarations

- `Papers.arxiv_2307_14290.jointCumResEntropy`, `Papers.arxiv_2307_14290.jointCumEntropy`,
  `Papers.arxiv_2307_14290.jointGenCumResEntropy`,
  `Papers.arxiv_2307_14290.jointGenCumEntropy`,
  `Papers.arxiv_2307_14290.jointFracCumResEntropy`,
  `Papers.arxiv_2307_14290.jointFracCumEntropy`
- `Papers.arxiv_2307_14290.jointCumResEntropy_prod`,
  `Papers.arxiv_2307_14290.jointCumEntropy_prod`,
  `Papers.arxiv_2307_14290.jointCumResEntropy_prod_of_support_Ioo`,
  `Papers.arxiv_2307_14290.jointCumEntropy_prod_of_support_Ioo`
- `Papers.arxiv_2307_14290.jointCumResEntropy_discreteSymmBivariateMeasure_eq_prod_iff`,
  `Papers.arxiv_2307_14290.jointCumEntropy_discreteSymmBivariateMeasure_eq_prod_iff`,
  `Papers.arxiv_2307_14290.discreteSymmBivariateMeasure_eq_prod_iff`
- `Papers.arxiv_2307_14290.jointCumResEntropy_eq_neg_deriv_bivariateCigf`,
  `Papers.arxiv_2307_14290.jointCumEntropy_eq_neg_deriv_bivariateCigf`,
  `Papers.arxiv_2307_14290.jointGenCumResEntropy_eq_iteratedDeriv_bivariateCigf`,
  `Papers.arxiv_2307_14290.jointGenCumEntropy_eq_iteratedDeriv_bivariateCigf`,
  `Papers.arxiv_2307_14290.jointFracCumResEntropy_eq_rightCaputoDeriv_bivariateCigf`,
  `Papers.arxiv_2307_14290.jointFracCumEntropy_eq_rightCaputoDeriv_bivariateCigf`

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v1`),
lines 1566–1695 (Eqs. `\eqref{CRE_(X,Y)}`, `\eqref{CE_(X,Y)}`, Remarks 6.1–6.2,
Definitions 6.2–6.3, and Proposition 6.2).

## Source notes

Proposition 6.2 (`paper_arXiv.tex`, lines 1661 and 1678) assumes $(0, 1) \in D_{(X,Y)}$ and
$(1, 0) \in D_{(X,Y)}$ for derivatives at $\beta = 1$ and $\alpha = 1$; we require the interior
margins $(0, 1 - \varepsilon) \in D_{(X,Y)}$ and $(1 - \varepsilon, 0) \in D_{(X,Y)}$ ($\varepsilon
> 0$) so the two-sided and right-sided fractional derivatives exist under standard Lebesgue
differentiation (witnessed on $(0, +\infty) \times (0, 1)$ by
`erratum_prop62_boundary_not_differentiable` in `BivariateEntropiesBoundary.lean`; see
`Papers/arxiv_2307_14290/README.md`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Joint cumulative entropies (Eqs. 40–41, Definitions 6.2–6.3) -/

section JointCumulativeEntropies

/-- Joint cumulative residual entropy
$\mathcal{CRE}(X, Y) =
-\iint_{\mathcal{S}_{(X,Y)}} \overline{F}(x, y) \log \overline{F}(x, y)\,\mathrm{d}x\,\mathrm{d}y$
(Eq. `\eqref{CRE_(X,Y)}`). -/
noncomputable def jointCumResEntropy (μ : Measure (ℝ × ℝ)) : ℝ :=
  -∫ p in bivariateSupportDomain μ,
    ProbabilityTheory.jointSurvival μ p.1 p.2 *
      Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)

/-- Definitional expansion of `jointCumResEntropy`. -/
theorem jointCumResEntropy_def (μ : Measure (ℝ × ℝ)) :
    jointCumResEntropy μ =
      -∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointSurvival μ p.1 p.2 *
          Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) := by rfl

/-- Joint cumulative entropy
$\mathcal{CE}(X, Y) =
-\iint_{\mathcal{S}_{(X,Y)}} F(x, y) \log F(x, y)\,\mathrm{d}x\,\mathrm{d}y$
(Eq. `\eqref{CE_(X,Y)}`). -/
noncomputable def jointCumEntropy (μ : Measure (ℝ × ℝ)) : ℝ :=
  -∫ p in bivariateSupportDomain μ,
    ProbabilityTheory.jointCdf μ p.1 p.2 * Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)

/-- Definitional expansion of `jointCumEntropy`. -/
theorem jointCumEntropy_def (μ : Measure (ℝ × ℝ)) :
    jointCumEntropy μ =
      -∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointCdf μ p.1 p.2 * Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) := by
  rfl

/-- Joint generalized cumulative residual entropy of order $n \in \mathbb{N}_0$:
$\mathcal{CRE}_n(X, Y) = \frac{1}{n!} \iint_{\mathcal{S}_{(X,Y)}}
\overline{F}(x, y) [-\log \overline{F}(x, y)]^n\,\mathrm{d}x\,\mathrm{d}y$
(Definition 6.2). -/
noncomputable def jointGenCumResEntropy (μ : Measure (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∫ p in bivariateSupportDomain μ,
      ProbabilityTheory.jointSurvival μ p.1 p.2 *
        (-Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)) ^ n

/-- Definitional expansion of `jointGenCumResEntropy`. -/
theorem jointGenCumResEntropy_def (μ : Measure (ℝ × ℝ)) (n : ℕ) :
    jointGenCumResEntropy μ n = ((n.factorial : ℝ)⁻¹) *
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointSurvival μ p.1 p.2 *
          (-Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)) ^ n := by rfl

/-- Joint generalized cumulative entropy of order $n \in \mathbb{N}$:
$\mathcal{CE}_n(X, Y) = \frac{1}{n!} \iint_{\mathcal{S}_{(X,Y)}}
F(x, y) [-\log F(x, y)]^n\,\mathrm{d}x\,\mathrm{d}y$
(Definition 6.2). -/
noncomputable def jointGenCumEntropy (μ : Measure (ℝ × ℝ)) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ)⁻¹) *
    ∫ p in bivariateSupportDomain μ,
      ProbabilityTheory.jointCdf μ p.1 p.2 *
        (-Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)) ^ n

/-- Definitional expansion of `jointGenCumEntropy`. -/
theorem jointGenCumEntropy_def (μ : Measure (ℝ × ℝ)) (n : ℕ) :
    jointGenCumEntropy μ n = ((n.factorial : ℝ)⁻¹) *
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointCdf μ p.1 p.2 *
          (-Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)) ^ n := by rfl

/-- Joint fractional cumulative residual entropy of order $\nu \ge 0$:
$\mathcal{CRE}_\nu(X, Y) = \frac{1}{\Gamma(\nu + 1)} \iint_{\mathcal{S}_{(X,Y)}}
\overline{F}(x, y) [-\log \overline{F}(x, y)]^\nu\,\mathrm{d}x\,\mathrm{d}y$
(Definition 6.3). -/
noncomputable def jointFracCumResEntropy (μ : Measure (ℝ × ℝ)) (ν : ℝ) : ℝ :=
  (Real.Gamma (ν + 1))⁻¹ *
    ∫ p in bivariateSupportDomain μ,
      ProbabilityTheory.jointSurvival μ p.1 p.2 *
        (-Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)) ^ ν

/-- Definitional expansion of `jointFracCumResEntropy`. -/
theorem jointFracCumResEntropy_def (μ : Measure (ℝ × ℝ)) (ν : ℝ) :
    jointFracCumResEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ *
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointSurvival μ p.1 p.2 *
          (-Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)) ^ ν := by rfl

/-- Joint fractional cumulative entropy of order $\nu > 0$:
$\mathcal{CE}_\nu(X, Y) = \frac{1}{\Gamma(\nu + 1)} \iint_{\mathcal{S}_{(X,Y)}}
F(x, y) [-\log F(x, y)]^\nu\,\mathrm{d}x\,\mathrm{d}y$
(Definition 6.3). -/
noncomputable def jointFracCumEntropy (μ : Measure (ℝ × ℝ)) (ν : ℝ) : ℝ :=
  (Real.Gamma (ν + 1))⁻¹ *
    ∫ p in bivariateSupportDomain μ,
      ProbabilityTheory.jointCdf μ p.1 p.2 *
        (-Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)) ^ ν

/-- Definitional expansion of `jointFracCumEntropy`. -/
theorem jointFracCumEntropy_def (μ : Measure (ℝ × ℝ)) (ν : ℝ) :
    jointFracCumEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ *
      ∫ p in bivariateSupportDomain μ,
        ProbabilityTheory.jointCdf μ p.1 p.2 *
          (-Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)) ^ ν := by rfl

/-- At $n = 1$, `jointGenCumResEntropy` agrees with `jointCumResEntropy`. -/
@[simp]
theorem jointGenCumResEntropy_one (μ : Measure (ℝ × ℝ)) :
    jointGenCumResEntropy μ 1 = jointCumResEntropy μ := by
  simp [jointGenCumResEntropy, jointCumResEntropy, ← integral_neg]

/-- At $n = 1$, `jointGenCumEntropy` agrees with `jointCumEntropy`. -/
@[simp]
theorem jointGenCumEntropy_one (μ : Measure (ℝ × ℝ)) :
    jointGenCumEntropy μ 1 = jointCumEntropy μ := by
  simp [jointGenCumEntropy, jointCumEntropy, ← integral_neg]

/-- At $\nu = 1$, `jointFracCumResEntropy` agrees with `jointCumResEntropy`. -/
@[simp]
theorem jointFracCumResEntropy_one (μ : Measure (ℝ × ℝ)) :
    jointFracCumResEntropy μ 1 = jointCumResEntropy μ := by
  rw [jointFracCumResEntropy_def, jointCumResEntropy_def]
  norm_num [Real.Gamma_two, ← integral_neg]

/-- At $\nu = 1$, `jointFracCumEntropy` agrees with `jointCumEntropy`. -/
@[simp]
theorem jointFracCumEntropy_one (μ : Measure (ℝ × ℝ)) :
    jointFracCumEntropy μ 1 = jointCumEntropy μ := by
  rw [jointFracCumEntropy_def, jointCumEntropy_def]
  norm_num [Real.Gamma_two, ← integral_neg]

/-- `jointCumResEntropy μ` is nonnegative for every probability measure `μ`. -/
theorem jointCumResEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    0 ≤ jointCumResEntropy μ := by
  rw [jointCumResEntropy_def, ← integral_neg]
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hs := jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) < 0 := Real.log_neg hs.1 hs.2
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hs.1.le hlog.le)

/-- `jointCumEntropy μ` is nonnegative for every probability measure `μ`. -/
theorem jointCumEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] :
    0 ≤ jointCumEntropy μ := by
  rw [jointCumEntropy_def, ← integral_neg]
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hc := jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) < 0 := Real.log_neg hc.1 hc.2
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.1.le hlog.le)

/-- `jointGenCumResEntropy μ n` is nonnegative for every probability measure `μ`. -/
theorem jointGenCumResEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    0 ≤ jointGenCumResEntropy μ n := by
  rw [jointGenCumResEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hs := jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : 0 ≤ -Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) :=
    neg_nonneg.mpr (Real.log_neg hs.1 hs.2).le
  exact mul_nonneg hs.1.le (pow_nonneg hlog n)

/-- `jointGenCumEntropy μ n` is nonnegative for every probability measure `μ`. -/
theorem jointGenCumEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (n : ℕ) :
    0 ≤ jointGenCumEntropy μ n := by
  rw [jointGenCumEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hc := jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : 0 ≤ -Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) :=
    neg_nonneg.mpr (Real.log_neg hc.1 hc.2).le
  exact mul_nonneg hc.1.le (pow_nonneg hlog n)

/-- `jointFracCumResEntropy μ ν` is nonnegative for every probability measure `μ` and
$\nu \ge 0$. -/
theorem jointFracCumResEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ jointFracCumResEntropy μ ν := by
  rw [jointFracCumResEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) ?_
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hs := jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : 0 ≤ -Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) :=
    neg_nonneg.mpr (Real.log_neg hs.1 hs.2).le
  exact mul_nonneg hs.1.le (Real.rpow_nonneg hlog ν)

/-- `jointFracCumEntropy μ ν` is nonnegative for every probability measure `μ` and $\nu > 0$. -/
theorem jointFracCumEntropy_nonneg (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν : 0 < ν) : 0 ≤ jointFracCumEntropy μ ν := by
  rw [jointFracCumEntropy_def]
  refine mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith)).le) ?_
  refine setIntegral_nonneg (measurableSet_bivariateSupportDomain μ) fun p hp ↦ ?_
  have hc := jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp
  have hlog : 0 ≤ -Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) :=
    neg_nonneg.mpr (Real.log_neg hc.1 hc.2).le
  exact mul_nonneg hc.1.le (Real.rpow_nonneg hlog ν)

end JointCumulativeEntropies

/-! ### Independence additivity (Remark 6.1) -/

section Remark61Independence

/-- General independence identity for $\mathcal{CRE}(X, Y)$ (Remark 6.1, Eq.
`\eqref{CRE_(X,Y) when X,Y are independent}`):
for independent random variables $\mu_1 \otimes \mu_2$,
$\mathcal{CRE}(X, Y) = K_Y(1)\,\mathcal{CRE}(X) + K_X(1)\,\mathcal{CRE}(Y)$. -/
theorem jointCumResEntropy_prod (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h₁ : IntegrableOn (survivalFun μ₁) (supportInterval μ₁))
    (h₂ : IntegrableOn (survivalFun μ₂) (supportInterval μ₂))
    (hcre₁ : IntegrableOn (fun x ↦ survivalFun μ₁ x * Real.log (survivalFun μ₁ x))
      (supportInterval μ₁))
    (hcre₂ : IntegrableOn (fun y ↦ survivalFun μ₂ y * Real.log (survivalFun μ₂ y))
      (supportInterval μ₂)) :
    jointCumResEntropy (μ₁.prod μ₂) =
      cumResInfoGen μ₂ 1 * InformationTheory.cumulativeResidualEntropy μ₁ +
        cumResInfoGen μ₁ 1 * InformationTheory.cumulativeResidualEntropy μ₂ := by
  rw [jointCumResEntropy_def, bivariateSupportDomain_prod, ← integral_neg]
  let g₁ : ℝ → ℝ := fun x ↦ -(survivalFun μ₁ x * Real.log (survivalFun μ₁ x))
  let g₂ : ℝ → ℝ := fun y ↦ -(survivalFun μ₂ y * Real.log (survivalFun μ₂ y))
  have hm₁ := measurableSet_supportInterval μ₁
  have hm₂ := measurableSet_supportInterval μ₂
  have heq : EqOn
      (fun p : ℝ × ℝ ↦ -(ProbabilityTheory.jointSurvival (μ₁.prod μ₂) p.1 p.2 *
        Real.log (ProbabilityTheory.jointSurvival (μ₁.prod μ₂) p.1 p.2)))
      (fun p : ℝ × ℝ ↦ g₁ p.1 * survivalFun μ₂ p.2 + survivalFun μ₁ p.1 * g₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := fun p hp ↦ by
    dsimp only [g₁, g₂]
    have hs1 : survivalFun μ₁ p.1 ≠ 0 := (mem_supportInterval_iff.mp hp.1).2.ne'
    have hs2 : survivalFun μ₂ p.2 ≠ 0 := (mem_supportInterval_iff.mp hp.2).2.ne'
    rw [ProbabilityTheory.jointSurvival_prod, ← survivalFun_def, ← survivalFun_def,
      Real.log_mul hs1 hs2]
    ring
  rw [setIntegral_congr_fun (hm₁.prod hm₂) heq]
  have hint_l : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * survivalFun μ₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hcre₁.neg.mul_prod h₂
  have hint_r : IntegrableOn (fun p : ℝ × ℝ ↦ survivalFun μ₁ p.1 * g₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h₁.mul_prod hcre₂.neg
  rw [integral_add hint_l hint_r, Measure.volume_eq_prod,
    setIntegral_prod_mul g₁ (survivalFun μ₂) (supportInterval μ₁) (supportInterval μ₂),
    setIntegral_prod_mul (survivalFun μ₁) g₂ (supportInterval μ₁) (supportInterval μ₂)]
  have h1_eq : ∫ x in supportInterval μ₁, g₁ x =
      InformationTheory.cumulativeResidualEntropy μ₁ := by
    rw [← genCumResEntropy_one, genCumResEntropy_def]
    simp [g₁]
  have h2_eq : ∫ y in supportInterval μ₂, g₂ y =
      InformationTheory.cumulativeResidualEntropy μ₂ := by
    rw [← genCumResEntropy_one, genCumResEntropy_def]
    simp [g₂]
  have hk1 : ∫ x in supportInterval μ₁, survivalFun μ₁ x = cumResInfoGen μ₁ 1 := by
    rw [cumResInfoGen_eq_integral]
    exact setIntegral_congr_fun hm₁ fun x _ ↦ (Real.rpow_one _).symm
  have hk2 : ∫ y in supportInterval μ₂, survivalFun μ₂ y = cumResInfoGen μ₂ 1 := by
    rw [cumResInfoGen_eq_integral]
    exact setIntegral_congr_fun hm₂ fun y _ ↦ (Real.rpow_one _).symm
  rw [h1_eq, h2_eq, hk1, hk2]
  ring

/-- General independence identity for $\mathcal{CE}(X, Y)$ (Remark 6.1, Eq.
`\eqref{CE_(X,Y) when X,Y are independent}`):
for independent random variables $\mu_1 \otimes \mu_2$,
$\mathcal{CE}(X, Y) = H_Y(1)\,\mathcal{CE}(X) + H_X(1)\,\mathcal{CE}(Y)$. -/
theorem jointCumEntropy_prod (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂]
    (h₁ : IntegrableOn (cdf μ₁) (supportInterval μ₁))
    (h₂ : IntegrableOn (cdf μ₂) (supportInterval μ₂))
    (hce₁ : IntegrableOn (fun x ↦ cdf μ₁ x * Real.log (cdf μ₁ x)) (supportInterval μ₁))
    (hce₂ : IntegrableOn (fun y ↦ cdf μ₂ y * Real.log (cdf μ₂ y)) (supportInterval μ₂)) :
    jointCumEntropy (μ₁.prod μ₂) =
      cumInfoGen μ₂ 1 * InformationTheory.cumulativeEntropy μ₁ +
        cumInfoGen μ₁ 1 * InformationTheory.cumulativeEntropy μ₂ := by
  rw [jointCumEntropy_def, bivariateSupportDomain_prod, ← integral_neg]
  let g₁ : ℝ → ℝ := fun x ↦ -(cdf μ₁ x * Real.log (cdf μ₁ x))
  let g₂ : ℝ → ℝ := fun y ↦ -(cdf μ₂ y * Real.log (cdf μ₂ y))
  have hm₁ := measurableSet_supportInterval μ₁
  have hm₂ := measurableSet_supportInterval μ₂
  have heq : EqOn
      (fun p : ℝ × ℝ ↦ -(ProbabilityTheory.jointCdf (μ₁.prod μ₂) p.1 p.2 *
        Real.log (ProbabilityTheory.jointCdf (μ₁.prod μ₂) p.1 p.2)))
      (fun p : ℝ × ℝ ↦ g₁ p.1 * cdf μ₂ p.2 + cdf μ₁ p.1 * g₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := fun p hp ↦ by
    dsimp only [g₁, g₂]
    have hc1 : cdf μ₁ p.1 ≠ 0 := (mem_supportInterval_iff.mp hp.1).1.ne'
    have hc2 : cdf μ₂ p.2 ≠ 0 := (mem_supportInterval_iff.mp hp.2).1.ne'
    rw [ProbabilityTheory.jointCdf_prod, Real.log_mul hc1 hc2]
    ring
  rw [setIntegral_congr_fun (hm₁.prod hm₂) heq]
  have hint_l : IntegrableOn (fun p : ℝ × ℝ ↦ g₁ p.1 * cdf μ₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hce₁.neg.mul_prod h₂
  have hint_r : IntegrableOn (fun p : ℝ × ℝ ↦ cdf μ₁ p.1 * g₂ p.2)
      (supportInterval μ₁ ×ˢ supportInterval μ₂) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact h₁.mul_prod hce₂.neg
  rw [integral_add hint_l hint_r, Measure.volume_eq_prod,
    setIntegral_prod_mul g₁ (cdf μ₂) (supportInterval μ₁) (supportInterval μ₂),
    setIntegral_prod_mul (cdf μ₁) g₂ (supportInterval μ₁) (supportInterval μ₂)]
  have h1_eq : ∫ x in supportInterval μ₁, g₁ x = InformationTheory.cumulativeEntropy μ₁ := by
    rw [← genCumEntropy_one, genCumEntropy_def]
    simp [g₁]
  have h2_eq : ∫ y in supportInterval μ₂, g₂ y = InformationTheory.cumulativeEntropy μ₂ := by
    rw [← genCumEntropy_one, genCumEntropy_def]
    simp [g₂]
  have hh1 : ∫ x in supportInterval μ₁, cdf μ₁ x = cumInfoGen μ₁ 1 := by
    rw [cumInfoGen_eq_integral]
    exact setIntegral_congr_fun hm₁ fun x _ ↦ (Real.rpow_one _).symm
  have hh2 : ∫ y in supportInterval μ₂, cdf μ₂ y = cumInfoGen μ₂ 1 := by
    rw [cumInfoGen_eq_integral]
    exact setIntegral_congr_fun hm₂ fun y _ ↦ (Real.rpow_one _).symm
  rw [h1_eq, h2_eq, hh1, hh2]
  ring

private lemma integrableOn_survivalFun_of_ae_Ioo {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (survivalFun μ) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (measurable_survivalFun μ).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
  rw [Real.norm_of_nonneg (survivalFun_nonneg μ x)]
  exact survivalFun_le_one μ x

private lemma integrableOn_cdf_of_ae_Ioo {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (cdf μ) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (monotone_cdf μ).measurable.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x _
  rw [Real.norm_of_nonneg (cdf_nonneg μ x)]
  exact cdf_le_one μ x

private lemma integrableOn_survivalFun_mul_log_of_ae_Ioo {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (fun x ↦ survivalFun μ x * Real.log (survivalFun μ x)) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (((measurable_survivalFun μ).mul (measurable_survivalFun μ).log).aestronglyMeasurable).restrict
      ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
  have hsf := survivalFun_mem_Ioo_of_mem_supportInterval hx
  have hle : -(survivalFun μ x * Real.log (survivalFun μ x)) ≤ 1 := by
    rw [← neg_mul]
    exact (Real.negMulLog_le_one_sub_self hsf.1.le).trans (by linarith [hsf.1])
  rw [Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hsf.1.le (Real.log_neg hsf.1 hsf.2).le)]
  exact hle

private lemma integrableOn_cdf_mul_log_of_ae_Ioo {μ : Measure ℝ}
    {r : ℝ} (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    IntegrableOn (fun x ↦ cdf μ x * Real.log (cdf μ x)) (supportInterval μ) := by
  have hfin : volume (supportInterval μ) ≠ ⊤ := by
    rw [measure_congr hs]
    exact measure_Ioo_lt_top.ne
  refine (integrableOn_const (C := 1) hfin).mono'
    (((monotone_cdf μ).measurable.mul
      (monotone_cdf μ).measurable.log).aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_supportInterval μ)] with x hx
  have hc := cdf_mem_Ioo_of_mem_supportInterval hx
  have hle : -(cdf μ x * Real.log (cdf μ x)) ≤ 1 := by
    rw [← neg_mul]
    exact (Real.negMulLog_le_one_sub_self hc.1.le).trans (by linarith [hc.1])
  rw [Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hc.1.le (Real.log_neg hc.1 hc.2).le)]
  exact hle

/-- For a probability measure supported on $[0, r]$ with `supportInterval μ =ᵐ Set.Ioo 0 r`,
$K_\mu(1) = \int_0^r \overline{F}(x)\,\mathrm{d}x = \mathbb{E}[X]$. -/
theorem cumResInfoGen_one_eq_expectation {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (h0 : μ (Set.Iio 0) = 0) (hr : μ (Set.Ioi r) = 0)
    (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    cumResInfoGen μ 1 = ∫ x, x ∂μ := by
  rw [cumResInfoGen_eq_integral]
  have h1 : ∫ x in supportInterval μ, survivalFun μ x ^ (1 : ℝ) =
      ∫ t in Set.Ioo (0 : ℝ) r, survivalFun μ t := by
    rw [setIntegral_congr_set hs]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ Real.rpow_one _
  rw [h1]
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) r)
  have : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top⟩
  let K : ℝ → ℝ → ℝ := fun t x ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K = fun p : ℝ × ℝ ↦ if p.1 < p.2 then (1 : ℝ) else 0 := by
      ext ⟨t, x⟩; simp [K, Set.indicator_apply]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
      measurable_const
  have hK_int : Integrable (Function.uncurry K) (ν.prod μ) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, K]
    by_cases hp : p.2 ∈ Set.Ioi p.1
    · simp [hp]
    · simp [hp]
  have h_lhs : ∫ t in Set.Ioo (0 : ℝ) r, survivalFun μ t = ∫ t, (∫ x, K t x ∂μ) ∂ν := by
    change ∫ t, survivalFun μ t ∂ν = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [K]
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, Measure.real,
      survivalFun_eq_measureReal_Ioi, measureReal_def, smul_eq_mul, mul_one]
  have h_ae_Icc : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) r := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.Iio 0 ∪ Set.Ioi r) (fun x hx ↦ ?_)
      (measure_union_null h0 hr)
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    exact hx
  have h_rhs : ∫ x, (∫ t, K t x ∂ν) ∂μ = ∫ x, x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae_Icc] with x hx
    change ∫ t in Set.Ioo (0 : ℝ) r, (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x = x
    have hK_ind : (fun t ↦ (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) x) =
        (Set.Iio x).indicator fun _ ↦ (1 : ℝ) := by
      ext t
      by_cases htx : t < x
      · have hxt : x ∈ Set.Ioi t := htx
        have ht' : t ∈ Set.Iio x := htx
        simp [hxt, ht']
      · have hxt : x ∉ Set.Ioi t := htx
        have ht' : t ∉ Set.Iio x := htx
        simp [hxt, ht']
    have hinter : Set.Ioo (0 : ℝ) r ∩ Set.Iio x = Set.Ioo (0 : ℝ) x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le hx.2⟩, h2⟩⟩
    rw [hK_ind, setIntegral_indicator measurableSet_Iio, hinter,
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx.1,
      smul_eq_mul, mul_one]
  rw [h_lhs, integral_integral_swap hK_int, h_rhs]

/-- For a probability measure supported on $[0, r]$ with $r > 0$ and
`supportInterval μ =ᵐ Set.Ioo 0 r`,
$H_\mu(1) = \int_0^r F(x)\,\mathrm{d}x = r - \mathbb{E}[X]$. -/
theorem cumInfoGen_one_eq_sub_expectation {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (hr_pos : 0 < r) (h0 : μ (Set.Iio 0) = 0) (hr : μ (Set.Ioi r) = 0)
    (hs : supportInterval μ =ᵐ[volume] Set.Ioo (0 : ℝ) r) :
    cumInfoGen μ 1 = r - ∫ x, x ∂μ := by
  have hcdf_eq : cumInfoGen μ 1 = ∫ t in Set.Ioo (0 : ℝ) r, cdf μ t := by
    rw [cumInfoGen_eq_integral, setIntegral_congr_set hs]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ Real.rpow_one _
  have hsf_eq : cumResInfoGen μ 1 = ∫ t in Set.Ioo (0 : ℝ) r, survivalFun μ t := by
    rw [cumResInfoGen_eq_integral, setIntegral_congr_set hs]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ Real.rpow_one _
  have hint_c : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) r) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_sf : IntegrableOn (survivalFun μ) (Set.Ioo (0 : ℝ) r) := by
    rw [← integrableOn_congr_set_ae hs]
    exact integrableOn_survivalFun_of_ae_Ioo hs
  have hsub : ∫ t in Set.Ioo (0 : ℝ) r, cdf μ t =
      (∫ _ in Set.Ioo (0 : ℝ) r, (1 : ℝ)) - ∫ t in Set.Ioo (0 : ℝ) r, survivalFun μ t := by
    have hfun : EqOn (cdf μ) (fun t ↦ 1 - survivalFun μ t) (Set.Ioo (0 : ℝ) r) := fun t _ ↦ by
      dsimp only
      rw [survivalFun_def]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hfun, integral_sub hint_c hint_sf]
  have hone : ∫ _ in Set.Ioo (0 : ℝ) r, (1 : ℝ) = r := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hr_pos.le, smul_eq_mul, mul_one]
  rw [hcdf_eq, hsub, hone, ← hsf_eq, cumResInfoGen_one_eq_expectation h0 hr hs]

/-- Remark 6.1 (Eq. `\eqref{CRE_(X,Y) when X,Y are independent}`): for independent nonnegative
bounded random variables supported on $(0, r_1) \times (0, r_2)$,
$\mathcal{CRE}(X, Y) = \mathbb{E}[Y]\,\mathcal{CRE}(X) + \mathbb{E}[X]\,\mathcal{CRE}(Y)$. -/
theorem jointCumResEntropy_prod_of_support_Ioo (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {r₁ r₂ : ℝ}
    (h1_0 : μ₁ (Set.Iio 0) = 0) (h1_r : μ₁ (Set.Ioi r₁) = 0)
    (hs₁ : supportInterval μ₁ =ᵐ[volume] Set.Ioo (0 : ℝ) r₁)
    (h2_0 : μ₂ (Set.Iio 0) = 0) (h2_r : μ₂ (Set.Ioi r₂) = 0)
    (hs₂ : supportInterval μ₂ =ᵐ[volume] Set.Ioo (0 : ℝ) r₂) :
    jointCumResEntropy (μ₁.prod μ₂) =
      (∫ y, y ∂μ₂) * InformationTheory.cumulativeResidualEntropy μ₁ +
        (∫ x, x ∂μ₁) * InformationTheory.cumulativeResidualEntropy μ₂ := by
  rw [jointCumResEntropy_prod μ₁ μ₂
      (integrableOn_survivalFun_of_ae_Ioo hs₁) (integrableOn_survivalFun_of_ae_Ioo hs₂)
      (integrableOn_survivalFun_mul_log_of_ae_Ioo hs₁)
      (integrableOn_survivalFun_mul_log_of_ae_Ioo hs₂),
    cumResInfoGen_one_eq_expectation h1_0 h1_r hs₁,
    cumResInfoGen_one_eq_expectation h2_0 h2_r hs₂]

/-- Remark 6.1 (Eq. `\eqref{CE_(X,Y) when X,Y are independent}`): for independent nonnegative
bounded random variables supported on $(0, r_1) \times (0, r_2)$,
$\mathcal{CE}(X, Y) = [r_2 - \mathbb{E}[Y]]\,\mathcal{CE}(X) +
[r_1 - \mathbb{E}[X]]\,\mathcal{CE}(Y)$. -/
theorem jointCumEntropy_prod_of_support_Ioo (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h1_0 : μ₁ (Set.Iio 0) = 0) (h1_r : μ₁ (Set.Ioi r₁) = 0)
    (hs₁ : supportInterval μ₁ =ᵐ[volume] Set.Ioo (0 : ℝ) r₁)
    (h2_0 : μ₂ (Set.Iio 0) = 0) (h2_r : μ₂ (Set.Ioi r₂) = 0)
    (hs₂ : supportInterval μ₂ =ᵐ[volume] Set.Ioo (0 : ℝ) r₂) :
    jointCumEntropy (μ₁.prod μ₂) =
      (r₂ - ∫ y, y ∂μ₂) * InformationTheory.cumulativeEntropy μ₁ +
        (r₁ - ∫ x, x ∂μ₁) * InformationTheory.cumulativeEntropy μ₂ := by
  rw [jointCumEntropy_prod μ₁ μ₂
      (integrableOn_cdf_of_ae_Ioo hs₁) (integrableOn_cdf_of_ae_Ioo hs₂)
      (integrableOn_cdf_mul_log_of_ae_Ioo hs₁) (integrableOn_cdf_mul_log_of_ae_Ioo hs₂),
    cumInfoGen_one_eq_sub_expectation hr₁ h1_0 h1_r hs₁,
    cumInfoGen_one_eq_sub_expectation hr₂ h2_0 h2_r hs₂]

end Remark61Independence

/-! ### Discrete four-point example characterization (Remark 6.2) -/

section Remark62DiscreteExample

private noncomputable def twoPointSymmMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

private instance instIsProbabilityMeasureTwoPointSymm :
    IsProbabilityMeasure twoPointSymmMeasure := by
  constructor
  simp only [twoPointSymmMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one]

private lemma twoPointSymmMeasure_apply_of_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    twoPointSymmMeasure S =
      ENNReal.ofReal (1 / 2) * S.indicator 1 0 + ENNReal.ofReal (1 / 2) * S.indicator 1 1 := by
  simp only [twoPointSymmMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hS, smul_eq_mul]

private lemma map_fst_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    (discreteSymmBivariateMeasure θ).map Prod.fst = twoPointSymmMeasure := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_fst hS,
    discreteSymmBivariateMeasure_apply_of_measurable (measurable_fst hS),
    twoPointSymmMeasure_apply_of_measurable hS]
  have h00 : ((0, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' S ↔ (0 : ℝ) ∈ S := by rfl
  have h01 : ((0, 1) : ℝ × ℝ) ∈ Prod.fst ⁻¹' S ↔ (0 : ℝ) ∈ S := by rfl
  have h10 : ((1, 0) : ℝ × ℝ) ∈ Prod.fst ⁻¹' S ↔ (1 : ℝ) ∈ S := by rfl
  have h11 : ((1, 1) : ℝ × ℝ) ∈ Prod.fst ⁻¹' S ↔ (1 : ℝ) ∈ S := by rfl
  have hadd : ENNReal.ofReal (1 / 4 + θ) + ENNReal.ofReal (1 / 4 - θ) =
      ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring_nf
  have hadd' : ENNReal.ofReal (1 / 4 - θ) + ENNReal.ofReal (1 / 4 + θ) =
      ENNReal.ofReal (1 / 2) := by
    rw [add_comm]
    exact hadd
  by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1 : (1 : ℝ) ∈ S <;>
    simp only [h0, h1, h00, h01, h10, h11, Set.indicator_of_mem, Set.indicator_of_notMem,
      Pi.one_apply, mul_one, mul_zero, add_zero, zero_add, not_false_eq_true]
  · rw [add_assoc (ENNReal.ofReal (1 / 4 + θ) + ENNReal.ofReal (1 / 4 - θ)), hadd, hadd']
  · exact hadd
  · exact hadd'

private lemma map_snd_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    (discreteSymmBivariateMeasure θ).map Prod.snd = twoPointSymmMeasure := by
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_snd hS,
    discreteSymmBivariateMeasure_apply_of_measurable (measurable_snd hS),
    twoPointSymmMeasure_apply_of_measurable hS]
  have h00 : ((0, 0) : ℝ × ℝ) ∈ Prod.snd ⁻¹' S ↔ (0 : ℝ) ∈ S := by rfl
  have h01 : ((0, 1) : ℝ × ℝ) ∈ Prod.snd ⁻¹' S ↔ (1 : ℝ) ∈ S := by rfl
  have h10 : ((1, 0) : ℝ × ℝ) ∈ Prod.snd ⁻¹' S ↔ (0 : ℝ) ∈ S := by rfl
  have h11 : ((1, 1) : ℝ × ℝ) ∈ Prod.snd ⁻¹' S ↔ (1 : ℝ) ∈ S := by rfl
  have hadd : ENNReal.ofReal (1 / 4 + θ) + ENNReal.ofReal (1 / 4 - θ) =
      ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by linarith [hθ.1]) (by linarith [hθ.2])]
    ring_nf
  have hadd' : ENNReal.ofReal (1 / 4 - θ) + ENNReal.ofReal (1 / 4 + θ) =
      ENNReal.ofReal (1 / 2) := by
    rw [add_comm]
    exact hadd
  by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1 : (1 : ℝ) ∈ S <;>
    simp only [h0, h1, h00, h01, h10, h11, Set.indicator_of_mem, Set.indicator_of_notMem,
      Pi.one_apply, mul_one, mul_zero, add_zero, zero_add, not_false_eq_true]
  · rw [add_assoc (ENNReal.ofReal (1 / 4 + θ) + ENNReal.ofReal (1 / 4 - θ)), hadd, hadd']
  · exact hadd
  · exact hadd'

private lemma cdf_twoPointSymmMeasure_of_lt_zero {x : ℝ} (hx : x < 0) :
    cdf twoPointSymmMeasure x = 0 := by
  rw [cdf_eq_real, measureReal_def, twoPointSymmMeasure_apply_of_measurable measurableSet_Iic]
  have h0 : (0 : ℝ) ∉ Set.Iic x := not_le.mpr hx
  have h1 : (1 : ℝ) ∉ Set.Iic x := not_le.mpr (by linarith)
  simp [h0, h1]

private lemma cdf_twoPointSymmMeasure_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    cdf twoPointSymmMeasure x = 1 / 2 := by
  rw [cdf_eq_real, measureReal_def, twoPointSymmMeasure_apply_of_measurable measurableSet_Iic]
  have h0 : (0 : ℝ) ∈ Set.Iic x := hx0
  have h1 : (1 : ℝ) ∉ Set.Iic x := not_le.mpr hx1
  simp [h0, h1]

private lemma survivalFun_twoPointSymmMeasure_of_mem_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    survivalFun twoPointSymmMeasure x = 1 / 2 := by
  rw [survivalFun_def, cdf_twoPointSymmMeasure_of_mem_Ico hx0 hx1]
  norm_num

private lemma survivalFun_twoPointSymmMeasure_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    survivalFun twoPointSymmMeasure x = 0 := by
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
    twoPointSymmMeasure_apply_of_measurable measurableSet_Ioi]
  have h0 : (0 : ℝ) ∉ Set.Ioi x := fun h ↦ not_lt.mpr (by linarith) h
  have h1 : (1 : ℝ) ∉ Set.Ioi x := fun h ↦ not_lt.mpr hx h
  simp [h0, h1]

private lemma supportInterval_twoPointSymmMeasure :
    supportInterval twoPointSymmMeasure = Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [mem_supportInterval_iff, Set.mem_Ico]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      exact hc.ne' (cdf_twoPointSymmMeasure_of_lt_zero (not_le.mp hlt))
    · by_contra hge
      exact hs.ne' (survivalFun_twoPointSymmMeasure_of_one_le (not_lt.mp hge))
  · rintro ⟨hx0, hx1⟩
    rw [cdf_twoPointSymmMeasure_of_mem_Ico hx0 hx1,
      survivalFun_twoPointSymmMeasure_of_mem_Ico hx0 hx1]
    norm_num

private lemma supportInterval_twoPointSymmMeasure_ae_eq :
    supportInterval twoPointSymmMeasure =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
  rw [supportInterval_twoPointSymmMeasure]
  exact Ioo_ae_eq_Ico.symm

private lemma integral_id_twoPointSymmMeasure :
    ∫ x : ℝ, x ∂twoPointSymmMeasure = 1 / 2 := by
  have h1 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable (fun x : ℝ ↦ x) (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  change ∫ x : ℝ, x ∂(ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 2) • Measure.dirac 1) = 1 / 2
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma cumulativeResidualEntropy_twoPointSymmMeasure :
    InformationTheory.cumulativeResidualEntropy twoPointSymmMeasure =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [← genCumResEntropy_one, genCumResEntropy_def,
    setIntegral_congr_set supportInterval_twoPointSymmMeasure_ae_eq]
  have heq : EqOn
      (fun x ↦ survivalFun twoPointSymmMeasure x *
        (-Real.log (survivalFun twoPointSymmMeasure x)) ^ 1)
      (fun _ ↦ -(1 / 2 : ℝ) * Real.log (1 / 2)) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    rw [survivalFun_twoPointSymmMeasure_of_mem_Ico hx.1.le hx.2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  norm_num

private lemma cumulativeEntropy_twoPointSymmMeasure :
    InformationTheory.cumulativeEntropy twoPointSymmMeasure =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [← genCumEntropy_one, genCumEntropy_def,
    setIntegral_congr_set supportInterval_twoPointSymmMeasure_ae_eq]
  have heq : EqOn
      (fun x ↦ cdf twoPointSymmMeasure x * (-Real.log (cdf twoPointSymmMeasure x)) ^ 1)
      (fun _ ↦ -(1 / 2 : ℝ) * Real.log (1 / 2)) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    rw [cdf_twoPointSymmMeasure_of_mem_Ico hx.1.le hx.2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul]
  norm_num

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the first
marginal cumulative residual entropy equals $-\frac{1}{2}\log\frac{1}{2}$. -/
theorem cumResEntropy_map_fst_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    InformationTheory.cumulativeResidualEntropy ((discreteSymmBivariateMeasure θ).map Prod.fst) =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [map_fst_discreteSymmBivariateMeasure hθ]
  exact cumulativeResidualEntropy_twoPointSymmMeasure

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the second
marginal cumulative residual entropy equals $-\frac{1}{2}\log\frac{1}{2}$. -/
theorem cumResEntropy_map_snd_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    InformationTheory.cumulativeResidualEntropy ((discreteSymmBivariateMeasure θ).map Prod.snd) =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [map_snd_discreteSymmBivariateMeasure hθ]
  exact cumulativeResidualEntropy_twoPointSymmMeasure

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the first
marginal cumulative entropy equals $-\frac{1}{2}\log\frac{1}{2}$. -/
theorem cumEntropy_map_fst_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    InformationTheory.cumulativeEntropy ((discreteSymmBivariateMeasure θ).map Prod.fst) =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [map_fst_discreteSymmBivariateMeasure hθ]
  exact cumulativeEntropy_twoPointSymmMeasure

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the second
marginal cumulative entropy equals $-\frac{1}{2}\log\frac{1}{2}$. -/
theorem cumEntropy_map_snd_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    InformationTheory.cumulativeEntropy ((discreteSymmBivariateMeasure θ).map Prod.snd) =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
  rw [map_snd_discreteSymmBivariateMeasure hθ]
  exact cumulativeEntropy_twoPointSymmMeasure

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$),
$\mathcal{CRE}(X, Y) = -(\frac{1}{4} + \theta)\log(\frac{1}{4} + \theta)$. -/
theorem jointCumResEntropy_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    jointCumResEntropy (discreteSymmBivariateMeasure θ) =
      -(1 / 4 + θ) * Real.log (1 / 4 + θ) := by
  rw [jointCumResEntropy_def,
    setIntegral_congr_set (bivariateSupportDomain_discreteSymmBivariateMeasure_ae_eq hθ)]
  have heq : EqOn
      (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2 *
        Real.log (ProbabilityTheory.jointSurvival (discreteSymmBivariateMeasure θ) p.1 p.2))
      (fun _ ↦ (1 / 4 + θ) * Real.log (1 / 4 + θ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦ by
    dsimp only
    rw [jointSurvival_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp]
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) heq,
    setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  ring

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$),
$\mathcal{CE}(X, Y) = -(\frac{1}{4} + \theta)\log(\frac{1}{4} + \theta)$. -/
theorem jointCumEntropy_discreteSymmBivariateMeasure {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    jointCumEntropy (discreteSymmBivariateMeasure θ) =
      -(1 / 4 + θ) * Real.log (1 / 4 + θ) := by
  rw [jointCumEntropy_def,
    setIntegral_congr_set (bivariateSupportDomain_discreteSymmBivariateMeasure_ae_eq hθ)]
  have heq : EqOn
      (fun p : ℝ × ℝ ↦ ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2 *
        Real.log (ProbabilityTheory.jointCdf (discreteSymmBivariateMeasure θ) p.1 p.2))
      (fun _ ↦ (1 / 4 + θ) * Real.log (1 / 4 + θ))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) := fun p hp ↦ by
    dsimp only
    rw [jointCdf_discreteSymmBivariateMeasure_of_mem_Ioo_prod hθ hp]
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) heq,
    setIntegral_const, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  ring

private lemma negMulLog_eq_half_log_two_iff {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    Real.negMulLog u = -(1 / 2 : ℝ) * Real.log (1 / 2) ↔ u = 1 / 4 := by
  have hf2 : Real.negMulLog (1 / 2 : ℝ) = -(1 / 2 : ℝ) * Real.log (1 / 2) := by
    rw [Real.negMulLog]
  have hf4 : Real.negMulLog (1 / 4 : ℝ) = -(1 / 2 : ℝ) * Real.log (1 / 2) := by
    rw [Real.negMulLog, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  constructor
  · intro h
    rcases lt_trichotomy u (1 / 4 : ℝ) with hu_lt | rfl | hu_gt
    · exfalso
      let a : ℝ := (1 / 2 - 1 / 4) / (1 / 2 - u)
      let b : ℝ := (1 / 4 - u) / (1 / 2 - u)
      have hden : 0 < 1 / 2 - u := by linarith
      have ha : 0 < a := div_pos (by norm_num) hden
      have hb : 0 < b := div_pos (by linarith) hden
      have hab : a + b = 1 := by
        dsimp [a, b]
        rw [← add_div, div_eq_one_iff_eq hden.ne']
        ring
      have hcomb : a • u + b • (1 / 2 : ℝ) = 1 / 4 := by
        simp only [smul_eq_mul, a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']
        ring
      have hlt := Real.strictConcaveOn_negMulLog.2 (Set.mem_Ici.mpr hu0.le)
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hu1.ne ha hb hab
      rw [hcomb, hf4, smul_eq_mul, smul_eq_mul, h, hf2, ← add_mul, hab, one_mul] at hlt
      exact lt_irrefl _ hlt
    · rfl
    · exfalso
      let a : ℝ := 4 * (1 / 2 - u)
      let b : ℝ := 4 * (u - 1 / 4)
      have ha : 0 < a := by dsimp [a]; linarith
      have hb : 0 < b := by dsimp [b]; linarith
      have hab : a + b = 1 := by dsimp [a, b]; ring
      have hcomb : a • (1 / 4 : ℝ) + b • (1 / 2 : ℝ) = u := by
        simp only [smul_eq_mul, a, b]; ring
      have hlt := Real.strictConcaveOn_negMulLog.2
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by norm_num) ha hb hab
      rw [hcomb, h, smul_eq_mul, smul_eq_mul, hf4, hf2, ← add_mul, hab, one_mul] at hlt
      exact lt_irrefl _ hlt
  · rintro rfl
    exact hf4

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the Remark 6.1
independence identity for $\mathcal{CRE}$ holds if and only if $\theta = 0$. -/
theorem jointCumResEntropy_discreteSymmBivariateMeasure_eq_prod_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    jointCumResEntropy (discreteSymmBivariateMeasure θ) =
      (∫ y : ℝ, y ∂(discreteSymmBivariateMeasure θ).map Prod.snd) *
        InformationTheory.cumulativeResidualEntropy
          ((discreteSymmBivariateMeasure θ).map Prod.fst) +
      (∫ x : ℝ, x ∂(discreteSymmBivariateMeasure θ).map Prod.fst) *
        InformationTheory.cumulativeResidualEntropy
          ((discreteSymmBivariateMeasure θ).map Prod.snd) ↔ θ = 0 := by
  rw [jointCumResEntropy_discreteSymmBivariateMeasure hθ,
    map_fst_discreteSymmBivariateMeasure hθ, map_snd_discreteSymmBivariateMeasure hθ,
    integral_id_twoPointSymmMeasure, cumulativeResidualEntropy_twoPointSymmMeasure]
  have hrhs : (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 / 2)) +
      (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Real.log (1 / 2)) = -(1 / 2 : ℝ) * Real.log (1 / 2) := by
    ring
  have hlhs : -(1 / 4 + θ) * Real.log (1 / 4 + θ) = Real.negMulLog (1 / 4 + θ) := by
    rw [Real.negMulLog]
  rw [hrhs, hlhs, negMulLog_eq_half_log_two_iff (by linarith [hθ.1]) (by linarith [hθ.2])]
  constructor <;> intro h <;> linarith

/-- Remark 6.2: for `discreteSymmBivariateMeasure θ` ($\theta \in (-1/4, 1/4)$), the Remark 6.1
independence identity for $\mathcal{CE}$ holds if and only if $\theta = 0$. -/
theorem jointCumEntropy_discreteSymmBivariateMeasure_eq_prod_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    jointCumEntropy (discreteSymmBivariateMeasure θ) =
      (1 - ∫ y : ℝ, y ∂(discreteSymmBivariateMeasure θ).map Prod.snd) *
        InformationTheory.cumulativeEntropy ((discreteSymmBivariateMeasure θ).map Prod.fst) +
      (1 - ∫ x : ℝ, x ∂(discreteSymmBivariateMeasure θ).map Prod.fst) *
        InformationTheory.cumulativeEntropy ((discreteSymmBivariateMeasure θ).map Prod.snd) ↔
      θ = 0 := by
  rw [jointCumEntropy_discreteSymmBivariateMeasure hθ,
    map_fst_discreteSymmBivariateMeasure hθ, map_snd_discreteSymmBivariateMeasure hθ,
    integral_id_twoPointSymmMeasure, cumulativeEntropy_twoPointSymmMeasure]
  have hrhs : (1 - (1 / 2 : ℝ)) * (-(1 / 2 : ℝ) * Real.log (1 / 2)) +
      (1 - (1 / 2 : ℝ)) * (-(1 / 2 : ℝ) * Real.log (1 / 2)) =
      -(1 / 2 : ℝ) * Real.log (1 / 2) := by
    ring
  have hlhs : -(1 / 4 + θ) * Real.log (1 / 4 + θ) = Real.negMulLog (1 / 4 + θ) := by
    rw [Real.negMulLog]
  rw [hrhs, hlhs, negMulLog_eq_half_log_two_iff (by linarith [hθ.1]) (by linarith [hθ.2])]
  constructor <;> intro h <;> linarith

/-- Remark 6.2 independence characterization: `discreteSymmBivariateMeasure θ` equals the
product of its marginals if and only if $\theta = 0$. -/
theorem discreteSymmBivariateMeasure_eq_prod_iff {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    discreteSymmBivariateMeasure θ =
      ((discreteSymmBivariateMeasure θ).map Prod.fst).prod
        ((discreteSymmBivariateMeasure θ).map Prod.snd) ↔ θ = 0 := by
  have : IsProbabilityMeasure (discreteSymmBivariateMeasure θ) :=
    isProbabilityMeasure_discreteSymmBivariateMeasure hθ
  rw [map_fst_discreteSymmBivariateMeasure hθ, map_snd_discreteSymmBivariateMeasure hθ]
  constructor
  · intro heq
    have hm : MeasurableSet ({(0 : ℝ)} ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) :=
      (MeasurableSet.singleton 0).prod (MeasurableSet.singleton 0)
    have happ := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν ({(0 : ℝ)} ×ˢ {(0 : ℝ)})) heq
    rw [discreteSymmBivariateMeasure_apply_of_measurable hm, Measure.prod_prod,
      twoPointSymmMeasure_apply_of_measurable (MeasurableSet.singleton 0)] at happ
    have h00 : ((0, 0) : ℝ × ℝ) ∈ ({(0 : ℝ)} ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) := by simp
    have h01 : ((0, 1) : ℝ × ℝ) ∉ ({(0 : ℝ)} ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) := by simp
    have h10 : ((1, 0) : ℝ × ℝ) ∉ ({(0 : ℝ)} ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) := by simp
    have h11 : ((1, 1) : ℝ × ℝ) ∉ ({(0 : ℝ)} ×ˢ {(0 : ℝ)} : Set (ℝ × ℝ)) := by simp
    have h0_mem : (0 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := rfl
    have h1_not : (1 : ℝ) ∉ ({(0 : ℝ)} : Set ℝ) := by simp
    simp only [h00, h01, h10, h11, h0_mem, h1_not, Set.indicator_of_mem, Set.indicator_of_notMem,
      Pi.one_apply, mul_one, mul_zero, add_zero, not_false_eq_true,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at happ
    rw [ENNReal.ofReal_eq_ofReal_iff (by linarith [hθ.1]) (by norm_num)] at happ
    linarith
  · rintro rfl
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [discreteSymmBivariateMeasure_apply_of_measurable (hA.prod hB), Measure.prod_prod,
      twoPointSymmMeasure_apply_of_measurable hA,
      twoPointSymmMeasure_apply_of_measurable hB]
    have hm : ENNReal.ofReal (1 / 4 + (0 : ℝ)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [add_zero, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)]; norm_num
    have hm' : ENNReal.ofReal (1 / 4 - (0 : ℝ)) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
      rw [sub_zero, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 2 by norm_num)]; norm_num
    rw [hm, hm']
    by_cases h0A : (0 : ℝ) ∈ A <;> by_cases h1A : (1 : ℝ) ∈ A <;>
      by_cases h0B : (0 : ℝ) ∈ B <;> by_cases h1B : (1 : ℝ) ∈ B <;>
      simp [Set.mem_prod, h0A, h1A, h0B, h1B] <;> ring

end Remark62DiscreteExample

/-! ### Derivatives of the bivariate CIGF and joint cumulative entropies (Proposition 6.2) -/

section Prop62BivariateDerivatives

private lemma bivariateCigf_fun_left_eq (μ : Measure (ℝ × ℝ)) (β : ℝ) :
    (fun α ↦ bivariateCigf μ α β) =
      fun α ↦
        ∫ p in bivariateSupportDomain μ,
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
            ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β :=
  funext fun α ↦ bivariateCigf_def μ α β

private lemma bivariateCigf_fun_right_eq (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (α : ℝ) :
    (fun β ↦ bivariateCigf μ α β) =
      fun β ↦
        ∫ p in bivariateSupportDomain μ,
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β *
            ProbabilityTheory.jointCdf μ p.1 p.2 ^ α := by
  ext β
  rw [bivariateCigf_def]
  exact setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p _ ↦ mul_comm _ _

private lemma bivariateDom_swap_integrableOn {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {α β : ℝ} (hdom : (α, β) ∈ bivariateCigfDomain μ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β *
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α)
      (bivariateSupportDomain μ) := by
  rw [mem_bivariateCigfDomain_iff] at hdom
  exact hdom.congr_fun (fun p _ ↦ mul_comm _ _) (measurableSet_bivariateSupportDomain μ)

/-- Proposition 6.2 (intermediate identity, $\alpha$-partial $n$-th derivative):
when $(\alpha_0 - \varepsilon, \beta) \in D_{(X,Y)}$ for some $\varepsilon > 0$,
$\frac{\partial^n}{\partial \alpha^n} G_{(X,Y)}(\alpha_0, \beta) =
\iint_{\mathcal{S}_{(X,Y)}} (\log F(x,y))^n [F(x,y)]^{\alpha_0}
[\overline{F}(x,y)]^\beta\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem iteratedDeriv_bivariateCigf_left (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {α₀ β ε : ℝ} (hε : 0 < ε) (hdom : (α₀ - ε, β) ∈ bivariateCigfDomain μ) (n : ℕ) :
    iteratedDeriv n (fun α ↦ bivariateCigf μ α β) α₀ =
      ∫ p in bivariateSupportDomain μ,
        Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) ^ n *
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α₀ *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β := by
  rw [bivariateCigf_fun_left_eq]
  exact iteratedDeriv_integral_rpow (measurableSet_bivariateSupportDomain μ)
    (measurable_jointCdf μ) (measurable_jointSurvival μ)
    (fun _ hp ↦ jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    (mem_bivariateCigfDomain_iff.mp hdom) (sub_lt_self α₀ hε) n

/-- Proposition 6.2 (intermediate identity, $\beta$-partial $n$-th derivative):
when $(\alpha, \beta_0 - \varepsilon) \in D_{(X,Y)}$ for some $\varepsilon > 0$,
$\frac{\partial^n}{\partial \beta^n} G_{(X,Y)}(\alpha, \beta_0) =
\iint_{\mathcal{S}_{(X,Y)}} (\log \overline{F}(x,y))^n [F(x,y)]^\alpha
[\overline{F}(x,y)]^{\beta_0}\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem iteratedDeriv_bivariateCigf_right (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {α β₀ ε : ℝ} (hε : 0 < ε) (hdom : (α, β₀ - ε) ∈ bivariateCigfDomain μ) (n : ℕ) :
    iteratedDeriv n (fun β ↦ bivariateCigf μ α β) β₀ =
      ∫ p in bivariateSupportDomain μ,
        Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) ^ n *
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β₀ := by
  rw [bivariateCigf_fun_right_eq, iteratedDeriv_integral_rpow
    (measurableSet_bivariateSupportDomain μ) (measurable_jointSurvival μ)
    (measurable_jointCdf μ)
    (fun _ hp ↦ jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    (bivariateDom_swap_integrableOn hdom) (sub_lt_self β₀ hε) n]
  exact setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦
    mul_right_comm _ _ _

/-- Proposition 6.2 (`\mathcal{CRE}(X,Y)` derivative form): when $(0, 1 - \varepsilon) \in
D_{(X,Y)}$ for some $\varepsilon > 0$, $\beta \mapsto G_{(X,Y)}(0, \beta)$ has derivative
$-\mathcal{CRE}(X, Y)$ at $\beta = 1$. -/
theorem hasDerivAt_bivariateCigf_right (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (hdom : (0, 1 - ε) ∈ bivariateCigfDomain μ) :
    HasDerivAt (fun β ↦ bivariateCigf μ 0 β) (-jointCumResEntropy μ) 1 := by
  have hd := hasDerivAt_integral_log_pow_mul_rpow (measurableSet_bivariateSupportDomain μ)
    (measurable_jointSurvival μ) (measurable_jointCdf μ)
    (fun _ hp ↦ jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    (bivariateDom_swap_integrableOn hdom) (sub_lt_self 1 hε) 0
  have heq : (fun β ↦ ∫ p in bivariateSupportDomain μ,
      Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) ^ 0 *
        ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β *
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ (0 : ℝ)) =
      fun β ↦ bivariateCigf μ 0 β := by
    ext β
    simp [bivariateCigf_def]
  rw [heq] at hd
  convert hd using 1
  rw [jointCumResEntropy_def, neg_neg]
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦ ?_
  simp [mul_comm]

/-- Proposition 6.2:
$\mathcal{CRE}(X, Y) = -\frac{\partial}{\partial \beta}
G_{(X,Y)}(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem jointCumResEntropy_eq_neg_deriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ bivariateCigfDomain μ) :
    jointCumResEntropy μ = -deriv (fun β ↦ bivariateCigf μ 0 β) 1 := by
  rw [(hasDerivAt_bivariateCigf_right μ hε hdom).deriv, neg_neg]

/-- Proposition 6.2 (`\mathcal{CE}(X,Y)` derivative form): when $(1 - \varepsilon, 0) \in
D_{(X,Y)}$ for some $\varepsilon > 0$, $\alpha \mapsto G_{(X,Y)}(\alpha, 0)$ has derivative
$-\mathcal{CE}(X, Y)$ at $\alpha = 1$. -/
theorem hasDerivAt_bivariateCigf_left (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (hdom : (1 - ε, 0) ∈ bivariateCigfDomain μ) :
    HasDerivAt (fun α ↦ bivariateCigf μ α 0) (-jointCumEntropy μ) 1 := by
  have hd := hasDerivAt_integral_log_pow_mul_rpow (measurableSet_bivariateSupportDomain μ)
    (measurable_jointCdf μ) (measurable_jointSurvival μ)
    (fun _ hp ↦ jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    (mem_bivariateCigfDomain_iff.mp hdom) (sub_lt_self 1 hε) 0
  have heq : (fun α ↦ ∫ p in bivariateSupportDomain μ,
      Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) ^ 0 *
        ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
        ProbabilityTheory.jointSurvival μ p.1 p.2 ^ (0 : ℝ)) =
      fun α ↦ bivariateCigf μ α 0 := by
    ext α
    simp [bivariateCigf_def]
  rw [heq] at hd
  convert hd using 1
  rw [jointCumEntropy_def, neg_neg]
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦ ?_
  simp [mul_comm]

/-- Proposition 6.2:
$\mathcal{CE}(X, Y) = -\frac{\partial}{\partial \alpha}
G_{(X,Y)}(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem jointCumEntropy_eq_neg_deriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ bivariateCigfDomain μ) :
    jointCumEntropy μ = -deriv (fun α ↦ bivariateCigf μ α 0) 1 := by
  rw [(hasDerivAt_bivariateCigf_left μ hε hdom).deriv, neg_neg]

/-- Proposition 6.2: for all $n \in \mathbb{N}_0$,
$\mathcal{CRE}_n(X, Y) = \frac{(-1)^n}{n!}
\frac{\partial^n}{\partial \beta^n} G_{(X,Y)}(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem jointGenCumResEntropy_eq_iteratedDeriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ bivariateCigfDomain μ) (n : ℕ) :
    jointGenCumResEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (fun β ↦ bivariateCigf μ 0 β) 1 := by
  rw [iteratedDeriv_bivariateCigf_right μ hε hdom n, jointGenCumResEntropy_def, div_eq_mul_inv,
    mul_comm ((-1 : ℝ) ^ n), mul_assoc, ← integral_const_mul (r := (-1 : ℝ) ^ n)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p _ ↦ ?_
  have hneg : -Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) =
      (-1 : ℝ) * Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2) := by
    ring
  rw [hneg, mul_pow]
  simp only [Real.rpow_zero, Real.rpow_one]
  ring

/-- Proposition 6.2: for all $n \in \mathbb{N}_0$,
$\mathcal{CE}_n(X, Y) = \frac{(-1)^n}{n!}
\frac{\partial^n}{\partial \alpha^n} G_{(X,Y)}(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem jointGenCumEntropy_eq_iteratedDeriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ bivariateCigfDomain μ) (n : ℕ) :
    jointGenCumEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (fun α ↦ bivariateCigf μ α 0) 1 := by
  rw [iteratedDeriv_bivariateCigf_left μ hε hdom n, jointGenCumEntropy_def, div_eq_mul_inv,
    mul_comm ((-1 : ℝ) ^ n), mul_assoc, ← integral_const_mul (r := (-1 : ℝ) ^ n)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun p _ ↦ ?_
  have hneg : -Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) =
      (-1 : ℝ) * Real.log (ProbabilityTheory.jointCdf μ p.1 p.2) := by ring
  rw [hneg, mul_pow]
  simp only [Real.rpow_zero, Real.rpow_one]
  ring

/-- Proposition 6.2 (intermediate identity, $\alpha$-Caputo fractional derivative):
for $\nu > 0$ non-integer and $(\alpha_0 - \varepsilon, \beta) \in D_{(X,Y)}$ ($\varepsilon > 0$),
$(\prescript{C}{}{D_{-,\alpha}^\nu G_{(X,Y)}})(\alpha_0, \beta) =
\iint_{\mathcal{S}_{(X,Y)}} (-\log F(x,y))^\nu [F(x,y)]^{\alpha_0}
[\overline{F}(x,y)]^\beta\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem rightCaputoDeriv_bivariateCigf_left (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ν α₀ β ε : ℝ} (hν : 0 < ν) (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ))
    (hε : 0 < ε) (hdom : (α₀ - ε, β) ∈ bivariateCigfDomain μ) :
    rightCaputoDeriv ν (fun α ↦ bivariateCigf μ α β) α₀ =
      ∫ p in bivariateSupportDomain μ,
        (-Real.log (ProbabilityTheory.jointCdf μ p.1 p.2)) ^ ν *
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α₀ *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β := by
  rw [bivariateCigf_fun_left_eq]
  exact rightCaputoDeriv_integral_rpow (measurableSet_bivariateSupportDomain μ)
    (measurable_jointCdf μ) (measurable_jointSurvival μ)
    (fun _ hp ↦ jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    hν hν_not_nat (sub_lt_self α₀ hε) (mem_bivariateCigfDomain_iff.mp hdom)

/-- Proposition 6.2 (intermediate identity, $\beta$-Caputo fractional derivative):
for $\nu > 0$ non-integer and $(\alpha, \beta_0 - \varepsilon) \in D_{(X,Y)}$ ($\varepsilon > 0$),
$(\prescript{C}{}{D_{-,\beta}^\nu G_{(X,Y)}})(\alpha, \beta_0) =
\iint_{\mathcal{S}_{(X,Y)}} (-\log \overline{F}(x,y))^\nu [F(x,y)]^\alpha
[\overline{F}(x,y)]^{\beta_0}\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem rightCaputoDeriv_bivariateCigf_right (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    {ν α β₀ ε : ℝ} (hν : 0 < ν) (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ))
    (hε : 0 < ε) (hdom : (α, β₀ - ε) ∈ bivariateCigfDomain μ) :
    rightCaputoDeriv ν (fun β ↦ bivariateCigf μ α β) β₀ =
      ∫ p in bivariateSupportDomain μ,
        (-Real.log (ProbabilityTheory.jointSurvival μ p.1 p.2)) ^ ν *
          ProbabilityTheory.jointCdf μ p.1 p.2 ^ α *
          ProbabilityTheory.jointSurvival μ p.1 p.2 ^ β₀ := by
  rw [bivariateCigf_fun_right_eq, rightCaputoDeriv_integral_rpow
    (measurableSet_bivariateSupportDomain μ) (measurable_jointSurvival μ)
    (measurable_jointCdf μ)
    (fun _ hp ↦ jointSurvival_mem_Ioo_of_mem_bivariateSupportDomain hp)
    (fun _ hp ↦ (jointCdf_mem_Ioo_of_mem_bivariateSupportDomain hp).1)
    hν hν_not_nat (sub_lt_self β₀ hε) (bivariateDom_swap_integrableOn hdom)]
  exact setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦
    mul_right_comm _ _ _

/-- Proposition 6.2: for $\nu > 0$ non-integer and $(0, 1 - \varepsilon) \in D_{(X,Y)}$
($\varepsilon > 0$), $\mathcal{CRE}_\nu(X, Y) = \frac{1}{\Gamma(\nu + 1)}
(\prescript{C}{}{D_{-,\beta}^\nu G_{(X,Y)}})(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem jointFracCumResEntropy_eq_rightCaputoDeriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ bivariateCigfDomain μ) :
    jointFracCumResEntropy μ ν =
      (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (fun β ↦ bivariateCigf μ 0 β) 1 := by
  rw [jointFracCumResEntropy_def, rightCaputoDeriv_bivariateCigf_right μ hν hν_not_nat hε hdom]
  congr 1
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦ ?_
  simp [mul_comm]

/-- Proposition 6.2: for $\nu > 0$ non-integer and $(1 - \varepsilon, 0) \in D_{(X,Y)}$
($\varepsilon > 0$), $\mathcal{CE}_\nu(X, Y) = \frac{1}{\Gamma(\nu + 1)}
(\prescript{C}{}{D_{-,\alpha}^\nu G_{(X,Y)}})(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem jointFracCumEntropy_eq_rightCaputoDeriv_bivariateCigf (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ bivariateCigfDomain μ) :
    jointFracCumEntropy μ ν =
      (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (fun α ↦ bivariateCigf μ α 0) 1 := by
  rw [jointFracCumEntropy_def, rightCaputoDeriv_bivariateCigf_left μ hν hν_not_nat hε hdom]
  congr 1
  refine setIntegral_congr_fun (measurableSet_bivariateSupportDomain μ) fun _ _ ↦ ?_
  simp [mul_comm]

end Prop62BivariateDerivatives

end Papers.arxiv_2307_14290
