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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2307_14290.Defs
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Affine Transformations, Symmetry, Quantile Form, and Cumulative Entropies

Formalizes Section 2 (Theorem 2.1, Remarks 2.1–2.4, and Propositions 2.1–2.3) of
Capaldo–Di Crescenzo–Meoli (`arXiv:2307.14290v1`).

## Main declarations

- `Papers.arxiv_2307_14290.mem_cigfDomain_map_affine_of_pos`,
  `Papers.arxiv_2307_14290.cigf_map_affine_of_pos`,
  `Papers.arxiv_2307_14290.mem_cigfDomain_map_affine_of_neg`,
  `Papers.arxiv_2307_14290.cigf_map_affine_of_neg`, `Papers.arxiv_2307_14290.cigf_map_affine`:
  Theorem 2.1, transformation of $G_X(\alpha, \beta)$ under $Y = \gamma X + \delta$.
- `Papers.arxiv_2307_14290.cigf_eq_integral_quantile_inv_pdf`: Remark 2.1, quantile and inverse
  density integral representation of $G_X(\alpha, \beta)$.
- `Papers.arxiv_2307_14290.cigf_one_one_eq_half_integral_abs_sub`: Remark 2.2, identification
  of $G_X(1, 1)$ with the Gini mean semi-difference $\frac{1}{2}\mathbb{E}[|X - X'|]$.
- `Papers.arxiv_2307_14290.cigf_swap_of_symmetric`,
  `Papers.arxiv_2307_14290.cumInfoGen_eq_cumResInfoGen_of_symmetric`,
  `Papers.arxiv_2307_14290.cigf_map_affine_of_symmetric`: Remark 2.3, symmetry properties.
- `Papers.arxiv_2307_14290.hasDerivAt_integral_log_pow_mul_rpow`,
  `Papers.arxiv_2307_14290.iteratedDeriv_integral_rpow`,
  `Papers.arxiv_2307_14290.rightCaputoDeriv_integral_rpow`: parametric differentiation and
  right-sided Caputo fractional differentiation under the integral sign on general spaces.
- `Papers.arxiv_2307_14290.hasDerivAt_cigf_right`,
  `Papers.arxiv_2307_14290.hasDerivAt_cigf_left`,
  `Papers.arxiv_2307_14290.cumResEntropy_eq_neg_deriv_cigf`,
  `Papers.arxiv_2307_14290.cumEntropy_eq_neg_deriv_cigf`: Proposition 2.1, recovery of
  $\mathcal{CRE}(X)$ and $\mathcal{CE}(X)$ from first partial derivatives of $G_X$.
- `Papers.arxiv_2307_14290.iteratedDeriv_cigf_left`,
  `Papers.arxiv_2307_14290.iteratedDeriv_cigf_right`,
  `Papers.arxiv_2307_14290.genCumResEntropy_eq_iteratedDeriv_cigf`,
  `Papers.arxiv_2307_14290.genCumEntropy_eq_iteratedDeriv_cigf`: Proposition 2.2, higher-order
  partial derivatives of $G_X$ and recovery of $\mathcal{CRE}_n(X)$ and $\mathcal{CE}_n(X)$.
- `Papers.arxiv_2307_14290.rightCaputoDeriv_cigf_right`,
  `Papers.arxiv_2307_14290.rightCaputoDeriv_cigf_left`,
  `Papers.arxiv_2307_14290.fracCumResEntropy_eq_rightCaputoDeriv_cigf`,
  `Papers.arxiv_2307_14290.fracCumEntropy_eq_rightCaputoDeriv_cigf`: Proposition 2.3, Caputo
  fractional partial derivatives of $G_X$ and recovery of $\mathcal{CRE}_\nu(X)$ and
  $\mathcal{CE}_\nu(X)$.
- `Papers.arxiv_2307_14290.cumResEntropy_eq_neg_deriv_cumResInfoGen`,
  `Papers.arxiv_2307_14290.cumEntropy_eq_neg_deriv_cumInfoGen`,
  `Papers.arxiv_2307_14290.genCumResEntropy_eq_iteratedDeriv_cumResInfoGen`,
  `Papers.arxiv_2307_14290.genCumEntropy_eq_iteratedDeriv_cumInfoGen`,
  `Papers.arxiv_2307_14290.fracCumResEntropy_eq_rightCaputoDeriv_cumResInfoGen`,
  `Papers.arxiv_2307_14290.fracCumEntropy_eq_rightCaputoDeriv_cumInfoGen`: Remark 2.4, marginal
  formulations via $K_X(\beta)$ and $H_X(\alpha)$.

## Source correspondence

Formalizes `paper_arXiv.tex` (`arXiv:2307.14290v1`), lines 355–612:
- Theorem 2.1 (`\label{theorematransformation}`, Eq. `\eqref{Glineartrasformation}`).
- Remark 2.1 (Eq. `\eqref{CIGF in Remark 1}`).
- Remark 2.2 (`\label{rem:Gini}`, Eq. `\eqref{eq:GiniX}`).
- Remark 2.3.
- Proposition 2.1.
- Proposition 2.2 (`\label{prop CE_n and CRE_n from G_X}`, Eqs. `\eqref{CRE_n from G_X}`,
  `\eqref{CE_n from G_X}`, `\eqref{useful for fractional case}`).
- Proposition 2.3 (`\label{prop fractional CRE CE from CIGF }`,
  Eqs. `\eqref{CRE_n fractional from G}`, `\eqref{CE_n fractional from G}`).
- Remark 2.4.

## Source notes

In Propositions 2.1–2.3 and Remark 2.4, differentiating $G_X(\alpha, \beta)$ under the integral
sign at $(\alpha, \beta) = (0, 1)$ (resp. $(1, 0)$) explicitly records the interior regularity
assumption $(0, 1 - \varepsilon) \in D_X$ (resp. $(1 - \varepsilon, 0) \in D_X$) for some
$\varepsilon > 0$. See `Papers/arxiv_2307_14290/README.md` (`## Formalization Notes`) for details.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Affine transformations and symmetry (Theorem 2.1 and Remark 2.3) -/

section AffineAndSymmetry

private lemma integrableOn_comp_affine_iff (g : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {γ : ℝ} (hγ : γ ≠ 0) (δ : ℝ) :
    IntegrableOn (fun y ↦ g ((y - δ) / γ)) {y | (y - δ) / γ ∈ S} ↔ IntegrableOn g S := by
  have hpre_m : MeasurableSet {y : ℝ | (y - δ) / γ ∈ S} :=
    hS.preimage (f := fun y : ℝ ↦ (y - δ) / γ) (by fun_prop)
  rw [← integrable_indicator_iff hpre_m, ← integrable_indicator_iff hS]
  have hind : ({y | (y - δ) / γ ∈ S}.indicator fun y ↦ g ((y - δ) / γ)) =
      fun y ↦ S.indicator g ((y - δ) / γ) := by
    ext y; by_cases hy : (y - δ) / γ ∈ S <;> simp [hy]
  rw [hind]
  have hshift : Integrable (fun y ↦ S.indicator g ((y - δ) / γ)) ↔
      Integrable (fun y ↦ S.indicator g ((y + δ - δ) / γ)) :=
    ⟨fun h ↦ h.comp_add_right δ, fun h ↦ by
      simpa [add_sub_cancel_right] using h.comp_add_right (-δ)⟩
  rw [hshift]
  have hsub : (fun y ↦ S.indicator g ((y + δ - δ) / γ)) = fun y ↦ S.indicator g (γ⁻¹ * y) := by
    ext y; rw [add_sub_cancel_right, div_eq_inv_mul]
  rw [hsub]
  exact integrable_comp_mul_left_iff (S.indicator g) (inv_ne_zero hγ)

private lemma setIntegral_comp_affine (g : ℝ → ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (γ δ : ℝ) :
    ∫ y in {y | (y - δ) / γ ∈ S}, g ((y - δ) / γ) = |γ| * ∫ x in S, g x := by
  have hpre_m : MeasurableSet {y : ℝ | (y - δ) / γ ∈ S} :=
    hS.preimage (f := fun y : ℝ ↦ (y - δ) / γ) (by fun_prop)
  rw [← integral_indicator hpre_m, ← integral_indicator hS]
  have hind : ({y | (y - δ) / γ ∈ S}.indicator fun y ↦ g ((y - δ) / γ)) =
      fun y ↦ S.indicator g ((y - δ) / γ) := by
    ext y; by_cases hy : (y - δ) / γ ∈ S <;> simp [hy]
  rw [hind, ← integral_add_right_eq_self (fun y ↦ S.indicator g ((y - δ) / γ)) δ]
  have hsub : (fun y ↦ S.indicator g ((y + δ - δ) / γ)) = fun y ↦ S.indicator g (y / γ) := by
    ext y; rw [add_sub_cancel_right]
  rw [hsub, Measure.integral_comp_div (S.indicator g) γ, smul_eq_mul]

private lemma cdf_map_affine_of_neg_of_atom_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ < 0) (δ y : ℝ) (hatom : μ {(y - δ) / γ} = 0) :
    cdf (μ.map (fun x ↦ γ * x + δ)) y = survivalFun μ ((y - δ) / γ) := by
  have hm : Measurable (fun x : ℝ ↦ γ * x + δ) := by fun_prop
  have _ : IsProbabilityMeasure (μ.map (fun x ↦ γ * x + δ)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, survivalFun_eq_measureReal_Ioi, measureReal_def,
    Measure.map_apply hm measurableSet_Iic, ← measureReal_def]
  have hpre : (fun x ↦ γ * x + δ) ⁻¹' Iic y = Ici ((y - δ) / γ) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici, div_le_iff_of_neg hγ]
    constructor <;> intro h <;> linarith
  rw [hpre, ← Ioi_union_left,
    measureReal_union (disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _)]
  simp only [measureReal_def, hatom, ENNReal.toReal_zero, add_zero]

private lemma ae_atom_zero_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ ≠ 0) (δ : ℝ) :
    ∀ᵐ y : ℝ, μ {(y - δ) / γ} = 0 := by
  have hcnt : Set.Countable {x : ℝ | 0 < μ {x}} :=
    Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  have hcnt_y : Set.Countable ((fun x ↦ γ * x + δ) '' {x : ℝ | 0 < μ {x}}) :=
    hcnt.image _
  filter_upwards [hcnt_y.ae_notMem volume] with y hy
  by_contra hne
  apply hy
  refine ⟨(y - δ) / γ, pos_iff_ne_zero.mpr hne, ?_⟩
  dsimp only
  rw [mul_div_cancel₀ _ hγ, sub_add_cancel]

/-- Domain equivalence for positive affine transformations $Y = \gamma X + \delta$ ($\gamma > 0$)
in Theorem 2.1. -/
theorem mem_cigfDomain_map_affine_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (δ α β : ℝ) :
    (α, β) ∈ cigfDomain (μ.map (fun x ↦ γ * x + δ)) ↔ (α, β) ∈ cigfDomain μ := by
  rw [mem_cigfDomain_iff, mem_cigfDomain_iff]
  dsimp only
  have hset : supportInterval (μ.map (fun x ↦ γ * x + δ)) =
      {y | (y - δ) / γ ∈ supportInterval μ} := by
    ext y
    simp only [mem_supportInterval_iff, InformationTheory.cdf_map_affine μ hγ δ y,
      InformationTheory.survivalFun_map_affine μ hγ δ y]
    rfl
  have hfun : (fun y ↦ cdf (μ.map (fun x ↦ γ * x + δ)) y ^ α *
      survivalFun (μ.map (fun x ↦ γ * x + δ)) y ^ β) =
      fun y ↦ cdf μ ((y - δ) / γ) ^ α * survivalFun μ ((y - δ) / γ) ^ β := by
    ext y
    rw [InformationTheory.cdf_map_affine μ hγ δ y,
      InformationTheory.survivalFun_map_affine μ hγ δ y]
  rw [hset, hfun]
  exact integrableOn_comp_affine_iff
    (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) (measurableSet_supportInterval μ) hγ.ne' δ

/-- Theorem 2.1 (`0 < γ` case, Eq. `\eqref{Glineartrasformation}`): for $Y = \gamma X + \delta$
with $\gamma > 0$, $G_Y(\alpha, \beta) = \gamma\,G_X(\alpha, \beta)$. -/
theorem cigf_map_affine_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : 0 < γ) (δ α β : ℝ) :
    cigf (μ.map (fun x ↦ γ * x + δ)) α β = γ * cigf μ α β := by
  rw [cigf_def, cigf_def]
  have hset : supportInterval (μ.map (fun x ↦ γ * x + δ)) =
      {y | (y - δ) / γ ∈ supportInterval μ} := by
    ext y
    simp only [mem_supportInterval_iff, InformationTheory.cdf_map_affine μ hγ δ y,
      InformationTheory.survivalFun_map_affine μ hγ δ y]
    rfl
  rw [hset]
  have hcongr : EqOn (fun y ↦ cdf (μ.map (fun x ↦ γ * x + δ)) y ^ α *
      survivalFun (μ.map (fun x ↦ γ * x + δ)) y ^ β)
      (fun y ↦ cdf μ ((y - δ) / γ) ^ α * survivalFun μ ((y - δ) / γ) ^ β)
      {y | (y - δ) / γ ∈ supportInterval μ} := by
    intro y _
    dsimp only
    rw [InformationTheory.cdf_map_affine μ hγ δ y,
      InformationTheory.survivalFun_map_affine μ hγ δ y]
  have hm : MeasurableSet {y : ℝ | (y - δ) / γ ∈ supportInterval μ} :=
    (measurableSet_supportInterval μ).preimage (f := fun y : ℝ ↦ (y - δ) / γ) (by fun_prop)
  rw [setIntegral_congr_fun hm hcongr]
  have hcomp := setIntegral_comp_affine
    (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) (measurableSet_supportInterval μ) γ δ
  simpa [abs_of_pos hγ] using hcomp

/-- Domain equivalence for negative affine transformations $Y = \gamma X + \delta$ ($\gamma < 0$)
in Theorem 2.1, swapping the exponents $(\alpha, \beta) \leftrightarrow (\beta, \alpha)$. -/
theorem mem_cigfDomain_map_affine_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ < 0) (δ α β : ℝ) :
    (α, β) ∈ cigfDomain (μ.map (fun x ↦ γ * x + δ)) ↔ (β, α) ∈ cigfDomain μ := by
  rw [mem_cigfDomain_iff, mem_cigfDomain_iff]
  have hae : ∀ᵐ y : ℝ, μ {(y - δ) / γ} = 0 := ae_atom_zero_affine μ hγ.ne δ
  have hset : (supportInterval (μ.map (fun x ↦ γ * x + δ)) : Set ℝ) =ᵐ[volume]
      {y | (y - δ) / γ ∈ supportInterval μ} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with y hy
    have hc := cdf_map_affine_of_neg_of_atom_zero μ hγ δ y hy
    have hs : survivalFun (μ.map (fun x ↦ γ * x + δ)) y = cdf μ ((y - δ) / γ) := by
      rw [survivalFun_def, hc, survivalFun_def, sub_sub_cancel]
    simp only [mem_supportInterval_iff, hc, hs, and_comm]
  have hfun : (fun y ↦ cdf (μ.map (fun x ↦ γ * x + δ)) y ^ α *
      survivalFun (μ.map (fun x ↦ γ * x + δ)) y ^ β) =ᵐ[volume]
      fun y ↦ cdf μ ((y - δ) / γ) ^ β * survivalFun μ ((y - δ) / γ) ^ α := by
    filter_upwards [hae] with y hy
    have hc := cdf_map_affine_of_neg_of_atom_zero μ hγ δ y hy
    have hs : survivalFun (μ.map (fun x ↦ γ * x + δ)) y = cdf μ ((y - δ) / γ) := by
      rw [survivalFun_def, hc, survivalFun_def, sub_sub_cancel]
    rw [hc, hs, mul_comm]
  dsimp only
  rw [integrableOn_congr_set_ae hset, integrableOn_congr_fun_ae (ae_restrict_of_ae hfun)]
  exact integrableOn_comp_affine_iff
    (fun x ↦ cdf μ x ^ β * survivalFun μ x ^ α) (measurableSet_supportInterval μ) hγ.ne δ

/-- Theorem 2.1 (`γ < 0` case, Eq. `\eqref{Glineartrasformation}`): for $Y = \gamma X + \delta$
with $\gamma < 0$, $G_Y(\alpha, \beta) = |\gamma|\,G_X(\beta, \alpha)$. -/
theorem cigf_map_affine_of_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ < 0) (δ α β : ℝ) :
    cigf (μ.map (fun x ↦ γ * x + δ)) α β = |γ| * cigf μ β α := by
  rw [cigf_def, cigf_def]
  have hae : ∀ᵐ y : ℝ, μ {(y - δ) / γ} = 0 := ae_atom_zero_affine μ hγ.ne δ
  have hset : (supportInterval (μ.map (fun x ↦ γ * x + δ)) : Set ℝ) =ᵐ[volume]
      {y | (y - δ) / γ ∈ supportInterval μ} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae] with y hy
    have hc := cdf_map_affine_of_neg_of_atom_zero μ hγ δ y hy
    have hs : survivalFun (μ.map (fun x ↦ γ * x + δ)) y = cdf μ ((y - δ) / γ) := by
      rw [survivalFun_def, hc, survivalFun_def, sub_sub_cancel]
    simp only [mem_supportInterval_iff, hc, hs, and_comm]
  have hfun : (fun y ↦ cdf (μ.map (fun x ↦ γ * x + δ)) y ^ α *
      survivalFun (μ.map (fun x ↦ γ * x + δ)) y ^ β) =ᵐ[volume]
      fun y ↦ cdf μ ((y - δ) / γ) ^ β * survivalFun μ ((y - δ) / γ) ^ α := by
    filter_upwards [hae] with y hy
    have hc := cdf_map_affine_of_neg_of_atom_zero μ hγ δ y hy
    have hs : survivalFun (μ.map (fun x ↦ γ * x + δ)) y = cdf μ ((y - δ) / γ) := by
      rw [survivalFun_def, hc, survivalFun_def, sub_sub_cancel]
    rw [hc, hs, mul_comm]
  rw [setIntegral_congr_set hset, integral_congr_ae (ae_restrict_of_ae hfun)]
  exact setIntegral_comp_affine
    (fun x ↦ cdf μ x ^ β * survivalFun μ x ^ α) (measurableSet_supportInterval μ) γ δ

/-- Theorem 2.1 (`\label{theorematransformation}`, Eq. `\eqref{Glineartrasformation}`):
for any affine transformation $Y = \gamma X + \delta$ with $\gamma \neq 0$,
$G_Y(\alpha, \beta) = \gamma G_X(\alpha, \beta)$ if $\gamma > 0$ and
$|\gamma| G_X(\beta, \alpha)$ if $\gamma < 0$. -/
theorem cigf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {γ : ℝ}
    (hγ : γ ≠ 0) (δ α β : ℝ) :
    cigf (μ.map (fun x ↦ γ * x + δ)) α β =
      if 0 < γ then γ * cigf μ α β else |γ| * cigf μ β α := by
  split_ifs with hpos
  · exact cigf_map_affine_of_pos μ hpos δ α β
  · exact cigf_map_affine_of_neg μ (lt_of_le_of_ne (not_lt.mp hpos) hγ) δ α β

/-- Remark 2.3(i) domain symmetry: if $F(m + x) = \overline{F}(m - x)$ for all $x \in \mathbb{R}$,
then $(\alpha, \beta) \in D_X \iff (\beta, \alpha) \in D_X$. -/
theorem mem_cigfDomain_swap_of_symmetric (μ : Measure ℝ)
    (hsymm : ∃ m : ℝ, ∀ x : ℝ, cdf μ (m + x) = survivalFun μ (m - x)) (α β : ℝ) :
    (α, β) ∈ cigfDomain μ ↔ (β, α) ∈ cigfDomain μ := by
  rcases hsymm with ⟨m, hm⟩
  have hcdf_ref : ∀ y : ℝ, cdf μ y = survivalFun μ ((y - 2 * m) / (-1)) := fun y ↦ by
    have h1 : (y - 2 * m) / (-1) = m - (y - m) := by ring
    have h2 : y = m + (y - m) := by ring
    rw [h1, ← hm (y - m), ← h2]
  have hsf_ref : ∀ y : ℝ, survivalFun μ y = cdf μ ((y - 2 * m) / (-1)) := fun y ↦ by
    rw [survivalFun_def, hcdf_ref y, survivalFun_def, sub_sub_cancel]
  rw [mem_cigfDomain_iff, mem_cigfDomain_iff]
  dsimp only
  have hset : supportInterval μ = {y | (y - 2 * m) / (-1) ∈ supportInterval μ} := by
    ext y
    simp only [mem_supportInterval_iff, hcdf_ref y, hsf_ref y, and_comm]
    rfl
  have hfun : (fun y ↦ cdf μ y ^ α * survivalFun μ y ^ β) =
      fun y ↦ cdf μ ((y - 2 * m) / (-1)) ^ β * survivalFun μ ((y - 2 * m) / (-1)) ^ α := by
    ext y
    rw [hcdf_ref y, hsf_ref y, mul_comm]
  conv_lhs => rw [hset, hfun]
  exact integrableOn_comp_affine_iff
    (fun x ↦ cdf μ x ^ β * survivalFun μ x ^ α) (measurableSet_supportInterval μ)
    (neg_ne_zero.mpr one_ne_zero) (2 * m)

/-- Remark 2.3(i): if $F(m + x) = \overline{F}(m - x)$ for all
$x \in \mathbb{R}$, then $G_X(\alpha, \beta) = G_X(\beta, \alpha)$. -/
theorem cigf_swap_of_symmetric (μ : Measure ℝ)
    (hsymm : ∃ m : ℝ, ∀ x : ℝ, cdf μ (m + x) = survivalFun μ (m - x)) (α β : ℝ) :
    cigf μ α β = cigf μ β α := by
  rcases hsymm with ⟨m, hm⟩
  have hcdf_ref : ∀ y : ℝ, cdf μ y = survivalFun μ ((y - 2 * m) / (-1)) := fun y ↦ by
    have h1 : (y - 2 * m) / (-1) = m - (y - m) := by ring
    have h2 : y = m + (y - m) := by ring
    rw [h1, ← hm (y - m), ← h2]
  have hsf_ref : ∀ y : ℝ, survivalFun μ y = cdf μ ((y - 2 * m) / (-1)) := fun y ↦ by
    rw [survivalFun_def, hcdf_ref y, survivalFun_def, sub_sub_cancel]
  rw [cigf_def, cigf_def]
  have hset : supportInterval μ = {y | (y - 2 * m) / (-1) ∈ supportInterval μ} := by
    ext y
    simp only [mem_supportInterval_iff, hcdf_ref y, hsf_ref y, and_comm]
    rfl
  conv_lhs => rw [hset]
  have hcongr : EqOn (fun y ↦ cdf μ y ^ α * survivalFun μ y ^ β)
      (fun y ↦ cdf μ ((y - 2 * m) / (-1)) ^ β * survivalFun μ ((y - 2 * m) / (-1)) ^ α)
      {y | (y - 2 * m) / (-1) ∈ supportInterval μ} := fun y _ ↦ by
    dsimp only
    rw [hcdf_ref y, hsf_ref y, mul_comm]
  have hmeas : MeasurableSet {y : ℝ | (y - 2 * m) / (-1) ∈ supportInterval μ} :=
    (measurableSet_supportInterval μ).preimage (f := fun y : ℝ ↦ (y - 2 * m) / (-1)) (by fun_prop)
  rw [setIntegral_congr_fun hmeas hcongr]
  have hcomp := setIntegral_comp_affine
    (fun x ↦ cdf μ x ^ β * survivalFun μ x ^ α) (measurableSet_supportInterval μ) (-1) (2 * m)
  simpa using hcomp

/-- Remark 2.3(ii): for a symmetric distribution,
$H_X(\alpha) = K_X(\alpha)$. -/
theorem cumInfoGen_eq_cumResInfoGen_of_symmetric (μ : Measure ℝ)
    (hsymm : ∃ m : ℝ, ∀ x : ℝ, cdf μ (m + x) = survivalFun μ (m - x)) (α : ℝ) :
    cumInfoGen μ α = cumResInfoGen μ α := by
  rw [cumInfoGen_def, cumResInfoGen_def]
  exact cigf_swap_of_symmetric μ hsymm α 0

/-- Remark 2.3(iii): for a symmetric distribution and any affine
transformation $Y = \gamma X + \delta$ ($\gamma \in \mathbb{R}$),
$G_Y(\alpha, \beta) = |\gamma|\,G_X(\alpha, \beta)$. -/
theorem cigf_map_affine_of_symmetric (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsymm : ∃ m : ℝ, ∀ x : ℝ, cdf μ (m + x) = survivalFun μ (m - x)) (γ δ α β : ℝ) :
    cigf (μ.map (fun x ↦ γ * x + δ)) α β = |γ| * cigf μ α β := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [Measure.map_const]
  · rw [cigf_map_affine μ hγ δ α β]
    split_ifs with hpos
    · rw [abs_of_pos hpos]
    · rw [cigf_swap_of_symmetric μ hsymm β α]

end AffineAndSymmetry

/-! ### Quantile representation and Gini mean semi-difference (Remarks 2.1 and 2.2) -/

section QuantileAndGini

/-- Remark 2.1 (Eq. `\eqref{CIGF in Remark 1}`): if $X$ has probability density $f$ with respect
to Lebesgue measure, strictly positive on `supportInterval μ`, then
$G_X(\alpha, \beta) = \int_0^1 u^\alpha (1 - u)^\beta \frac{1}{f(F^{-1}(u))}\,\mathrm{d}u$. -/
theorem cigf_eq_integral_quantile_inv_pdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hf_meas : Measurable f)
    (hf_pos : ∀ x ∈ supportInterval μ, 0 < f x) (α β : ℝ) :
    cigf μ α β = ∫ u in Set.Ioo (0 : ℝ) 1, u ^ α * (1 - u) ^ β * (f (μ.quantile u))⁻¹ := by
  have : NullSingletonClass μ := ⟨fun x ↦ by
    rw [hμ, withDensity_apply _ (MeasurableSet.singleton x)]
    exact setLIntegral_measure_zero {x} _ Real.volume_singleton⟩
  let g : ℝ → ℝ := (supportInterval μ).indicator
    fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹
  have hg_aem : AEStronglyMeasurable g μ := by
    have h1 : Measurable (fun x ↦ cdf μ x ^ α * survivalFun μ x ^ β) :=
      ((monotone_cdf μ).measurable.pow_const α).mul ((measurable_survivalFun μ).pow_const β)
    have h2 : AEStronglyMeasurable ((supportInterval μ).indicator fun x ↦ (f x)⁻¹) μ := by
      rw [aestronglyMeasurable_indicator_iff (measurableSet_supportInterval μ)]
      exact hf_meas.inv.aestronglyMeasurable
    have hprod : AEStronglyMeasurable
        (fun x ↦ (cdf μ x ^ α * survivalFun μ x ^ β) *
          (supportInterval μ).indicator (fun x ↦ (f x)⁻¹) x) μ :=
      h1.aemeasurable.aestronglyMeasurable.mul h2
    refine hprod.congr (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ supportInterval μ <;> simp [g, hx]
  have h_congr : EqOn (fun u ↦ u ^ α * (1 - u) ^ β * (f (μ.quantile u))⁻¹)
      (fun u ↦ g (μ.quantile u)) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hcdf_q : cdf μ (μ.quantile u) = u := Measure.cdf_quantile_of_noAtoms μ hu.1 hu.2
    have hsf_q : survivalFun μ (μ.quantile u) = 1 - u := by rw [survivalFun_def, hcdf_q]
    have hmem : μ.quantile u ∈ supportInterval μ := by
      rw [mem_supportInterval_iff, hcdf_q, hsf_q]
      exact ⟨hu.1, sub_pos.mpr hu.2⟩
    simp [g, hmem, hcdf_q, hsf_q]
  rw [setIntegral_congr_fun measurableSet_Ioo h_congr]
  have hmp := Measure.measurePreserving_quantile μ
  have hmap_int : ∫ u in Set.Ioo (0 : ℝ) 1, g (μ.quantile u) = ∫ x, g x ∂μ := by
    rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hg_aem), hmp.map_eq]
  rw [hmap_int, integral_indicator (measurableSet_supportInterval μ), cigf_def]
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x))
      (volume.restrict (supportInterval μ)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.aemeasurable
  have hdens : ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹ ∂μ =
      ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹
        ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    congrArg (fun ν ↦ ∫ x in supportInterval μ,
      cdf μ x ^ α * survivalFun μ x ^ β * (f x)⁻¹ ∂ν) hμ
  rw [hdens, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hf_aem
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ (measurableSet_supportInterval μ)]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hf_pos x hx).le, smul_eq_mul, mul_comm (f x), mul_assoc,
    inv_mul_cancel₀ (hf_pos x hx).ne', mul_one]

/-- Remark 2.2 (`\label{rem:Gini}`, Eq. `\eqref{eq:GiniX}`): if $X'$ is an independent copy of $X$,
$G_X(1, 1) = \int_l^r F(x)\overline{F}(x)\,\mathrm{d}x = \frac{1}{2}\,\mathbb{E}[|X - X'|]$. -/
theorem cigf_one_one_eq_half_integral_abs_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cigf μ 1 1 = (1 / 2 : ℝ) * ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) := by
  let S : Set ((ℝ × ℝ) × ℝ) :=
    {p | (p.1.1 ≤ p.2 ∧ p.2 < p.1.2) ∨ (p.1.2 ≤ p.2 ∧ p.2 < p.1.1)}
  have hS_meas : MeasurableSet S := by
    have hm1 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ p.2 ∧ p.2 < p.1.2} :=
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
    have hm2 : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.1.2 ≤ p.2 ∧ p.2 < p.1.1} :=
      (measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
    exact hm1.union hm2
  have h_lhs : ∫⁻ z : ℝ × ℝ, ∫⁻ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t) ∂volume
      ∂(μ.prod μ) = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1 - z.2| ∂(μ.prod μ) := by
    refine lintegral_congr fun z ↦ ?_
    have hslice : {t : ℝ | (z, t) ∈ S} = Set.Ico z.1 z.2 ∪ Set.Ico z.2 z.1 := by
      ext t; simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
    have hdisj : Disjoint (Set.Ico z.1 z.2) (Set.Ico z.2 z.1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ lt_irrefl t (ht1.2.trans_le ht2.1)
    have hind : (fun t : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t)) =
        {t : ℝ | (z, t) ∈ S}.indicator (fun _ ↦ 1) := by
      ext t; by_cases ht : (z, t) ∈ S <;> simp [ht]
    rw [hind, hslice, lintegral_indicator_const (measurableSet_Ico.union measurableSet_Ico),
      one_mul, measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]
    rcases le_total z.1 z.2 with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub,
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h12), add_zero]
    · rw [abs_of_nonneg (sub_nonneg.mpr h21),
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h21), zero_add]
  have h_rhs : ∫⁻ t : ℝ, ∫⁻ z : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t)
      ∂(μ.prod μ) ∂volume =
      ∫⁻ t : ℝ, ENNReal.ofReal (2 * (cdf μ t * survivalFun μ t)) ∂volume := by
    refine lintegral_congr fun t ↦ ?_
    have hslice : {z : ℝ × ℝ | (z, t) ∈ S} =
        (Set.Iic t ×ˢ Set.Ioi t) ∪ (Set.Ioi t ×ˢ Set.Iic t) := by
      ext z
      simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi]
      tauto
    have hdisj : Disjoint (Set.Iic t ×ˢ Set.Ioi t) (Set.Ioi t ×ˢ Set.Iic t) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_le.mpr hz2.1 hz1.1
    have hind : (fun z : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t)) =
        {z : ℝ × ℝ | (z, t) ∈ S}.indicator (fun _ ↦ 1) := by
      ext z; by_cases hz : (z, t) ∈ S <;> simp [hz]
    rw [hind, hslice, lintegral_indicator_const
      ((measurableSet_Iic.prod measurableSet_Ioi).union (measurableSet_Ioi.prod measurableSet_Iic)),
      one_mul, measure_union hdisj (measurableSet_Ioi.prod measurableSet_Iic),
      Measure.prod_prod, Measure.prod_prod, mul_comm (μ (Set.Ioi t)), ← two_mul,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (cdf_nonneg μ t),
      ofReal_cdf μ t, survivalFun_eq_measureReal_Ioi μ t, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ioi t)), ENNReal.ofReal_ofNat]
  have hswap : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal |z.1 - z.2| ∂(μ.prod μ) =
      ∫⁻ t : ℝ, ENNReal.ofReal (2 * (cdf μ t * survivalFun μ t)) ∂volume := by
    rw [← h_lhs, ← h_rhs]
    exact lintegral_lintegral_swap (measurable_const.indicator hS_meas).aemeasurable
  have hint_eq : ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(μ.prod μ) =
      ∫ t : ℝ, 2 * (cdf μ t * survivalFun μ t) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun t ↦
          mul_nonneg (by norm_num) (mul_nonneg (cdf_nonneg μ t) (survivalFun_nonneg μ t)))
        (((monotone_cdf μ).measurable.mul
          (measurable_survivalFun μ)).const_mul 2).aestronglyMeasurable,
      hswap]
  have hsupp_eq : ∫ t : ℝ, cdf μ t * survivalFun μ t = cigf μ 1 1 := by
    rw [cigf_def, ← integral_indicator (measurableSet_supportInterval μ)]
    congr 1
    ext t
    by_cases ht : t ∈ supportInterval μ
    · simp [ht]
    · simp only [mem_supportInterval_iff, not_and_or, not_lt] at ht
      rcases ht with hc | hs
      · have hc0 : cdf μ t = 0 := le_antisymm hc (cdf_nonneg μ t)
        simp [hc0]
      · have hs0 : survivalFun μ t = 0 := le_antisymm hs (survivalFun_nonneg μ t)
        simp [hs0]
  rw [hint_eq, integral_const_mul, hsupp_eq]
  ring

end QuantileAndGini

/-! ### Derivatives of the CIGF and cumulative entropies (Propositions 2.1–2.3, Remark 2.4) -/

section DerivativesAndEntropies

private lemma abs_log_pow_mul_rpow_le {u δ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hδ : 0 < δ)
    (k : ℕ) :
    |Real.log u| ^ k * u ^ δ ≤ ((k : ℝ) / δ) ^ k := by
  have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu1
  have hy_nonneg : 0 ≤ -Real.log u := neg_nonneg.mpr hlog_neg.le
  rw [abs_of_neg hlog_neg, Real.rpow_def_of_pos hu0]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Nat.cast_zero, zero_div, one_mul]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlog_neg.le hδ.le)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let t : ℝ := (δ / (k : ℝ)) * (-Real.log u)
    have ht_nonneg : 0 ≤ t := mul_nonneg (div_nonneg hδ.le hk_pos.le) hy_nonneg
    have hexp_t : t ^ k ≤ Real.exp (-(Real.log u * δ)) := by
      calc t ^ k ≤ Real.exp t ^ k := pow_le_pow_left₀ ht_nonneg
            ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp t)) k
        _ = Real.exp ((k : ℝ) * t) := (Real.exp_nat_mul t k).symm
        _ = Real.exp (-(Real.log u * δ)) := by
            congr 1; dsimp [t]; field_simp [hk_pos.ne']
    have hcoeff_pos : 0 < ((k : ℝ) / δ) ^ k := pow_pos (div_pos hk_pos hδ) k
    calc (-Real.log u) ^ k * Real.exp (Real.log u * δ)
        = (((k : ℝ) / δ) ^ k * t ^ k) * Real.exp (Real.log u * δ) := by
          congr 1; dsimp [t]; rw [← mul_pow]; congr 1; field_simp [hk_pos.ne', hδ.ne']
      _ ≤ (((k : ℝ) / δ) ^ k * Real.exp (-(Real.log u * δ))) * Real.exp (Real.log u * δ) := by
          gcongr
      _ = ((k : ℝ) / δ) ^ k := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma hasDerivAt_log_pow_mul_rpow {u : ℝ} (hu0 : 0 < u) (k : ℕ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log u ^ k * u ^ t) (Real.log u ^ (k + 1) * u ^ α) α := by
  have hd : HasDerivAt (fun t : ℝ ↦ u ^ t) (Real.log u * u ^ α) α := by
    simpa using (hasDerivAt_id α).const_rpow hu0
  convert hd.const_mul (Real.log u ^ k) using 1
  rw [pow_succ]
  ring

private lemma integrableOn_log_pow_mul_rpow {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {g h : E → ℝ} (hg_meas : Measurable g)
    (hh_meas : Measurable h) (hg_ioo : ∀ x ∈ S, g x ∈ Set.Ioo (0 : ℝ) 1)
    (hh_pos : ∀ x ∈ S, 0 < h x) {α_min α β : ℝ}
    (hdom : IntegrableOn (fun x ↦ g x ^ α_min * h x ^ β) S μ₀) (hα : α_min < α) (k : ℕ) :
    IntegrableOn (fun x ↦ Real.log (g x) ^ k * g x ^ α * h x ^ β) S μ₀ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.log (g x) ^ k * g x ^ α * h x ^ β)
      (μ₀.restrict S) :=
    (((hg_meas.log.pow_const k).mul (hg_meas.pow_const α)).mul
      (hh_meas.pow_const β)).aemeasurable.aestronglyMeasurable
  refine (hdom.const_mul (((k : ℝ) / (α - α_min)) ^ k)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  have hg := hg_ioo x hx
  have hh := hh_pos x hx
  have hsplit : g x ^ α = g x ^ (α - α_min) * g x ^ α_min := by
    rw [← Real.rpow_add hg.1, sub_add_cancel]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hg.1 α), abs_of_pos (Real.rpow_pos_of_pos hh β),
    hsplit, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_log_pow_mul_rpow_le hg.1 hg.2 (sub_pos.mpr hα) k)
      (Real.rpow_nonneg hg.1.le _))
    (Real.rpow_nonneg hh.le _)

/-- Differentiation under the integral sign of parametric CIGF-type integrals
$\alpha \mapsto \int_S (\log g(x))^k g(x)^\alpha h(x)^\beta\,\mathrm{d}\mu_0(x)$. -/
theorem hasDerivAt_integral_log_pow_mul_rpow {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {g h : E → ℝ} (hg_meas : Measurable g)
    (hh_meas : Measurable h) (hg_ioo : ∀ x ∈ S, g x ∈ Set.Ioo (0 : ℝ) 1)
    (hh_pos : ∀ x ∈ S, 0 < h x) {α_min α₀ β : ℝ}
    (hdom : IntegrableOn (fun x ↦ g x ^ α_min * h x ^ β) S μ₀) (hα : α_min < α₀) (k : ℕ) :
    HasDerivAt
      (fun α ↦ ∫ x in S, Real.log (g x) ^ k * g x ^ α * h x ^ β ∂μ₀)
      (∫ x in S, Real.log (g x) ^ (k + 1) * g x ^ α₀ * h x ^ β ∂μ₀) α₀ := by
  let r : ℝ := (α₀ - α_min) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hα)
  let bound : E → ℝ := fun x ↦ (((k + 1 : ℕ) : ℝ) / r) ^ (k + 1) * (g x ^ α_min * h x ^ β)
  have hmeas : ∀ α : ℝ, AEStronglyMeasurable (fun x ↦ Real.log (g x) ^ k * g x ^ α * h x ^ β)
      (μ₀.restrict S) := fun α ↦
    (((hg_meas.log.pow_const k).mul (hg_meas.pow_const α)).mul
      (hh_meas.pow_const β)).aemeasurable.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun x ↦ Real.log (g x) ^ (k + 1) * g x ^ α₀ * h x ^ β)
      (μ₀.restrict S) :=
    (((hg_meas.log.pow_const (k + 1)).mul (hg_meas.pow_const α₀)).mul
      (hh_meas.pow_const β)).aemeasurable.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂(μ₀.restrict S), ∀ α ∈ Metric.ball α₀ r,
      ‖Real.log (g x) ^ k.succ * g x ^ α * h x ^ β‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem hS] with x hx α hα_ball
    have hg := hg_ioo x hx
    have hh := hh_pos x hx
    have hα_gt : α_min + r < α := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα_ball
      dsimp [r] at hα_ball ⊢
      linarith
    have hsplit : g x ^ α = g x ^ (α - (α_min + r)) * (g x ^ r * g x ^ α_min) := by
      rw [← Real.rpow_add hg.1, ← Real.rpow_add hg.1]; congr 1; ring
    have hle1 : g x ^ (α - (α_min + r)) ≤ 1 :=
      Real.rpow_le_one hg.1.le hg.2.le (sub_nonneg.mpr hα_gt.le)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_pos (Real.rpow_pos_of_pos hg.1 α), abs_of_pos (Real.rpow_pos_of_pos hh β), hsplit]
    have hb := abs_log_pow_mul_rpow_le hg.1 hg.2 hr (k + 1)
    have hnn1 : 0 ≤ g x ^ r * g x ^ α_min :=
      mul_nonneg (Real.rpow_nonneg hg.1.le _) (Real.rpow_nonneg hg.1.le _)
    have hnn2 : 0 ≤ g x ^ α_min * h x ^ β :=
      mul_nonneg (Real.rpow_nonneg hg.1.le _) (Real.rpow_nonneg hh.le _)
    dsimp [bound]
    calc |Real.log (g x)| ^ (k + 1) * (g x ^ (α - (α_min + r)) * (g x ^ r * g x ^ α_min)) * h x ^ β
        ≤ |Real.log (g x)| ^ (k + 1) * (1 * (g x ^ r * g x ^ α_min)) * h x ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle1 hnn1) (by positivity))
            (Real.rpow_nonneg hh.le _)
      _ = (|Real.log (g x)| ^ (k + 1) * g x ^ r) * (g x ^ α_min * h x ^ β) := by ring
      _ ≤ (((k + 1 : ℕ) : ℝ) / r) ^ (k + 1) * (g x ^ α_min * h x ^ β) :=
          mul_le_mul_of_nonneg_right hb hnn2
  have h_diff : ∀ᵐ x ∂(μ₀.restrict S), ∀ α ∈ Metric.ball α₀ r,
      HasDerivAt (fun t ↦ Real.log (g x) ^ k * g x ^ t * h x ^ β)
        (Real.log (g x) ^ k.succ * g x ^ α * h x ^ β) α := by
    filter_upwards [ae_restrict_mem hS] with x hx α _
    exact (hasDerivAt_log_pow_mul_rpow (hg_ioo x hx).1 k α).mul_const (h x ^ β)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ hr)
    (Filter.Eventually.of_forall hmeas)
    (integrableOn_log_pow_mul_rpow hS hg_meas hh_meas hg_ioo hh_pos hdom hα k)
    hmeas' h_bound (hdom.const_mul _) h_diff).2

/-- $n$-th derivative under the integral sign of parametric CIGF-type integrals
$\alpha \mapsto \int_S g(x)^\alpha h(x)^\beta\,\mathrm{d}\mu_0(x)$. -/
theorem iteratedDeriv_integral_rpow {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    {S : Set E} (hS : MeasurableSet S) {g h : E → ℝ} (hg_meas : Measurable g)
    (hh_meas : Measurable h) (hg_ioo : ∀ x ∈ S, g x ∈ Set.Ioo (0 : ℝ) 1)
    (hh_pos : ∀ x ∈ S, 0 < h x) {α_min α₀ β : ℝ}
    (hdom : IntegrableOn (fun x ↦ g x ^ α_min * h x ^ β) S μ₀) (hα : α_min < α₀) (n : ℕ) :
    iteratedDeriv n (fun α ↦ ∫ x in S, g x ^ α * h x ^ β ∂μ₀) α₀ =
      ∫ x in S, Real.log (g x) ^ n * g x ^ α₀ * h x ^ β ∂μ₀ := by
  induction n generalizing α₀ with
  | zero => rw [iteratedDeriv_zero]; simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun α ↦ ∫ x in S, g x ^ α * h x ^ β ∂μ₀) =ᶠ[𝓝 α₀]
        fun α ↦ ∫ x in S, Real.log (g x) ^ n * g x ^ α * h x ^ β ∂μ₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds hα] with α hα'
      exact ih hα'
    exact ((hasDerivAt_integral_log_pow_mul_rpow hS hg_meas hh_meas hg_ioo hh_pos hdom hα
      n).congr_of_eventuallyEq hev).deriv

private lemma integrableOn_exp_neg_mul_div_rpow_Ioi {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (α₀ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r)) (Set.Ioi α₀) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hshift : Integrable ((Set.Ioi α₀).indicator
      (fun t : ℝ ↦ Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r))) ↔
      Integrable (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)) u) := by
    have heq : (fun u : ℝ ↦ (Set.Ioi α₀).indicator
        (fun t : ℝ ↦ Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r)) (u + α₀)) =
        fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)) u := by
      ext u
      by_cases hu : 0 < u
      · have hu' : u + α₀ ∈ Set.Ioi α₀ := by simp [hu]
        simp only [Set.mem_Ioi.mpr hu, Set.indicator_of_mem, hu', add_sub_cancel_right]
        rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub]; ring_nf
      · have hu' : u + α₀ ∉ Set.Ioi α₀ := by simp [hu]
        simp [hu, hu']
    rw [← heq]
    exact ⟨fun h ↦ h.comp_add_right α₀, fun h ↦ by
      simpa [add_sub_cancel_right] using h.comp_add_right (-α₀)⟩
  rw [hshift]
  have hscale : Integrable ((Set.Ioi (0 : ℝ)).indicator
      (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1))) ↔
      Integrable (fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun z : ℝ ↦ Real.exp (-z) * (L⁻¹ * z) ^ (r - 1)) z) := by
    have heq : (fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)) (L⁻¹ * z)) =
        fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun z : ℝ ↦ Real.exp (-z) * (L⁻¹ * z) ^ (r - 1)) z := by
      ext z
      by_cases hz : 0 < z
      · have hz' : L⁻¹ * z ∈ Set.Ioi (0 : ℝ) := mul_pos (inv_pos.mpr hL) hz
        simp only [Set.mem_Ioi.mpr hz, Set.indicator_of_mem, hz']
        congr 2; field_simp [hL.ne']
      · have hz' : L⁻¹ * z ∉ Set.Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi, not_lt] at hz ⊢
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL.le) hz
        simp [hz, hz']
    rw [← heq]
    exact (integrable_comp_mul_left_iff
      ((Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)))
      (inv_ne_zero hL.ne')).symm
  rw [hscale, integrable_indicator_iff measurableSet_Ioi]
  refine ((Real.GammaIntegral_convergent hr).const_mul ((L⁻¹) ^ (r - 1))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [Real.mul_rpow (inv_nonneg.mpr hL.le) (Set.mem_Ioi.mp hz).le]
  ring

private lemma setIntegral_exp_neg_mul_div_rpow_Ioi {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (α₀ : ℝ) :
    ∫ t in Set.Ioi α₀, Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r) = L ^ (-r) * Real.Gamma r := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self
      ((Set.Ioi α₀).indicator (fun t : ℝ ↦ Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r))) α₀]
  have hind : (fun u : ℝ ↦ (Set.Ioi α₀).indicator
      (fun t : ℝ ↦ Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r)) (u + α₀)) =
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)) := by
    ext u
    by_cases hu : 0 < u
    · have hu' : u + α₀ ∈ Set.Ioi α₀ := by simp [hu]
      simp only [Set.mem_Ioi.mpr hu, Set.indicator_of_mem, hu', add_sub_cancel_right]
      rw [div_eq_mul_inv, ← Real.rpow_neg hu.le, neg_sub]; ring_nf
    · have hu' : u + α₀ ∉ Set.Ioi α₀ := by simp [hu]
      simp [hu, hu']
  rw [hind, integral_indicator measurableSet_Ioi]
  have h1 := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-L * u) * u ^ (r - 1)) 0 (inv_pos.mpr hL)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h1
  have hscale : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-L * u) * u ^ (r - 1) =
      L⁻¹ * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (L⁻¹ * z) ^ (r - 1) := by
    calc ∫ u in Set.Ioi (0 : ℝ), Real.exp (-L * u) * u ^ (r - 1)
        = L⁻¹ * (L * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-L * u) * u ^ (r - 1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      _ = L⁻¹ * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-L * (L⁻¹ * z)) * (L⁻¹ * z) ^ (r - 1) := by
          rw [← h1]
      _ = L⁻¹ * ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (L⁻¹ * z) ^ (r - 1) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
          congr 2; field_simp [hL.ne']
  rw [hscale]
  have hcongr : EqOn (fun z : ℝ ↦ Real.exp (-z) * (L⁻¹ * z) ^ (r - 1))
      (fun z : ℝ ↦ (L⁻¹) ^ (r - 1) * (Real.exp (-z) * z ^ (r - 1))) (Set.Ioi (0 : ℝ)) := by
    intro z hz
    dsimp only
    rw [Real.mul_rpow (inv_nonneg.mpr hL.le) (Set.mem_Ioi.mp hz).le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, ← mul_assoc,
    ← Real.Gamma_eq_integral hr, Real.inv_rpow hL.le]
  have hpow : (L ^ (1 : ℝ))⁻¹ * (L ^ (r - 1))⁻¹ = L ^ (-r) := by
    rw [← Real.rpow_neg hL.le, ← Real.rpow_neg hL.le, ← Real.rpow_add hL]
    congr 1; ring
  simpa using congrArg (· * Real.Gamma r) hpow

private lemma caputo_order_bounds {ν : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) :
    0 < ((Nat.floor ν + 1 : ℕ) : ℝ) - ν ∧ ((Nat.floor ν + 1 : ℕ) : ℝ) - ν < 1 := by
  refine ⟨by push_cast; exact sub_pos.mpr (Nat.lt_floor_add_one ν), ?_⟩
  have hfl_lt : (Nat.floor ν : ℝ) < ν :=
    lt_of_le_of_ne (Nat.floor_le hν.le) fun heq ↦ hν_not_nat ⟨Nat.floor ν, heq⟩
  push_cast
  linarith

/-- Right-sided Caputo fractional derivative of order $\nu \in (0, \infty) \setminus \mathbb{N}$
of parametric CIGF-type integrals
$\alpha \mapsto \int_S g(x)^\alpha h(x)^\beta\,\mathrm{d}\mu_0(x)$. -/
theorem rightCaputoDeriv_integral_rpow {E : Type*} [MeasurableSpace E] {μ₀ : Measure E}
    [SigmaFinite μ₀] {S : Set E} (hS : MeasurableSet S) {g h : E → ℝ} (hg_meas : Measurable g)
    (hh_meas : Measurable h) (hg_ioo : ∀ x ∈ S, g x ∈ Set.Ioo (0 : ℝ) 1)
    (hh_pos : ∀ x ∈ S, 0 < h x) {ν α₀ α_min β : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hα : α_min < α₀)
    (hdom : IntegrableOn (fun x ↦ g x ^ α_min * h x ^ β) S μ₀) :
    rightCaputoDeriv ν (fun α ↦ ∫ x in S, g x ^ α * h x ^ β ∂μ₀) α₀ =
      ∫ x in S, (-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β ∂μ₀ := by
  let n : ℕ := Nat.floor ν + 1
  obtain ⟨hr_pos, _⟩ := caputo_order_bounds hν hν_not_nat
  let r : ℝ := (n : ℝ) - ν
  have hexp_eq : ν + 1 - (n : ℝ) = 1 - r := by dsimp [r]; ring
  rw [rightCaputoDeriv_def]
  change ((-1 : ℝ) ^ n / Real.Gamma r) *
    ∫ t in Set.Ioi α₀, iteratedDeriv n (fun α ↦ ∫ x in S, g x ^ α * h x ^ β ∂μ₀) t /
      (t - α₀) ^ (ν + 1 - (n : ℝ)) = _
  have hinner : EqOn
      (fun t ↦ iteratedDeriv n (fun α ↦ ∫ x in S, g x ^ α * h x ^ β ∂μ₀) t /
        (t - α₀) ^ (ν + 1 - (n : ℝ)))
      (fun t ↦ (-1 : ℝ) ^ n * ∫ x in S,
        ((-Real.log (g x)) ^ n * g x ^ t * h x ^ β) / (t - α₀) ^ (1 - r) ∂μ₀)
      (Set.Ioi α₀) := by
    intro t ht
    dsimp only
    have hpt : (fun x ↦ Real.log (g x) ^ n * g x ^ t * h x ^ β * ((t - α₀) ^ (1 - r))⁻¹) =
        fun x ↦ (-1 : ℝ) ^ n *
          (((-Real.log (g x)) ^ n * g x ^ t * h x ^ β) / (t - α₀) ^ (1 - r)) := by
      ext x
      have hlog : Real.log (g x) = (-1 : ℝ) * (-Real.log (g x)) := by ring
      rw [hlog, mul_pow, div_eq_mul_inv]; ring
    rw [iteratedDeriv_integral_rpow hS hg_meas hh_meas hg_ioo hh_pos hdom
      (lt_trans hα (Set.mem_Ioi.mp ht)) n, hexp_eq, div_eq_mul_inv,
      ← integral_mul_const ((t - α₀) ^ (1 - r))⁻¹
        (fun x ↦ Real.log (g x) ^ n * g x ^ t * h x ^ β),
      hpt, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, ← mul_assoc,
    div_mul_eq_mul_div, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n), one_div]
  let Φ : ℝ → E → ℝ := fun t x ↦
    ((-Real.log (g x)) ^ n * g x ^ t * h x ^ β) / (t - α₀) ^ (1 - r)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioi α₀)
  let μ₂ : Measure E := μ₀.restrict S
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    unfold Function.uncurry Φ
    exact (((((hg_meas.comp measurable_snd).log.neg).pow_const n).mul
      ((hg_meas.comp measurable_snd).pow measurable_fst)).mul
      ((hh_meas.comp measurable_snd).pow_const β)).div
      ((measurable_fst.sub measurable_const).pow_const (1 - r))
  have hΦ_nonneg : ∀ t ∈ Set.Ioi α₀, ∀ x ∈ S, 0 ≤ Φ t x := by
    intro t ht x hx
    dsimp [Φ]
    have hg := hg_ioo x hx
    have hlog_pos : 0 < -Real.log (g x) := neg_pos.mpr (Real.log_neg hg.1 hg.2)
    exact div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hlog_pos.le n) (Real.rpow_nonneg hg.1.le t))
        (Real.rpow_nonneg (hh_pos x hx).le β))
      (Real.rpow_nonneg (sub_pos.mpr (Set.mem_Ioi.mp ht)).le _)
  have h_inner_x : ∀ x ∈ S, Integrable (fun t ↦ Φ t x) μ₁ ∧
      ∫ t, Φ t x ∂μ₁ = Real.Gamma r * ((-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β) := by
    intro x hx
    have hg := hg_ioo x hx
    have hlog_pos : 0 < -Real.log (g x) := neg_pos.mpr (Real.log_neg hg.1 hg.2)
    let L := -Real.log (g x)
    let c := L ^ n * g x ^ α₀ * h x ^ β
    have hΦ_eq : ∀ t : ℝ, Φ t x = c * (Real.exp (-(t - α₀) * L) / (t - α₀) ^ (1 - r)) := by
      intro t
      dsimp [Φ, c, L]
      have hpow : g x ^ t = g x ^ α₀ * Real.exp (-(t - α₀) * (-Real.log (g x))) := by
        rw [Real.rpow_def_of_pos hg.1, Real.rpow_def_of_pos hg.1, ← Real.exp_add]; congr 1; ring
      rw [hpow]; ring
    refine ⟨?_, ?_⟩
    · simp_rw [hΦ_eq]
      exact (integrableOn_exp_neg_mul_div_rpow_Ioi hlog_pos hr_pos α₀).const_mul c
    · simp_rw [hΦ_eq]
      rw [integral_const_mul, setIntegral_exp_neg_mul_div_rpow_Ioi hlog_pos hr_pos α₀]
      dsimp [c, L, r]
      have hL_pow : (-Real.log (g x)) ^ n * (-Real.log (g x)) ^ (-((n : ℝ) - ν)) =
          (-Real.log (g x)) ^ ν := by
        rw [← Real.rpow_natCast (-Real.log (g x)) n, ← Real.rpow_add hlog_pos]; congr 1; ring
      calc (-Real.log (g x)) ^ n * g x ^ α₀ * h x ^ β *
            ((-Real.log (g x)) ^ (-((n : ℝ) - ν)) * Real.Gamma ((n : ℝ) - ν))
          = Real.Gamma ((n : ℝ) - ν) *
              (((-Real.log (g x)) ^ n * (-Real.log (g x)) ^ (-((n : ℝ) - ν))) *
                g x ^ α₀ * h x ^ β) := by ring
        _ = Real.Gamma ((n : ℝ) - ν) * ((-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β) := by
            rw [hL_pow]
  have hint_g : Integrable (fun x ↦ (-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β) μ₂ := by
    have h0 := integrableOn_log_pow_mul_rpow hS hg_meas hh_meas hg_ioo hh_pos hdom hα 0
    have hn := integrableOn_log_pow_mul_rpow hS hg_meas hh_meas hg_ioo hh_pos hdom hα n
    have hmeas_g : AEStronglyMeasurable
        (fun x ↦ (-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β) μ₂ :=
      (((hg_meas.log.neg.pow_const ν).mul (hg_meas.pow_const α₀)).mul
        (hh_meas.pow_const β)).aemeasurable.aestronglyMeasurable
    refine (IntegrableOn.congr_fun (hn.norm.add h0)
      (g := fun x ↦ (-Real.log (g x)) ^ n * g x ^ α₀ * h x ^ β + g x ^ α₀ * h x ^ β)
      ?_ hS).mono' hmeas_g ?_
    · intro x hx
      have hg := hg_ioo x hx
      have hh := hh_pos x hx
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_neg (Real.log_neg hg.1 hg.2),
        abs_of_pos (Real.rpow_pos_of_pos hg.1 α₀),
        abs_of_pos (Real.rpow_pos_of_pos hh β), pow_zero, one_mul]
    · filter_upwards [ae_restrict_mem hS] with x hx
      have hg := hg_ioo x hx
      have hh := hh_pos x hx
      have hlog_pos : 0 < -Real.log (g x) := neg_pos.mpr (Real.log_neg hg.1 hg.2)
      have hle_L : (-Real.log (g x)) ^ ν ≤ (-Real.log (g x)) ^ n + 1 := by
        rcases le_or_gt (-Real.log (g x)) 1 with hle1 | hgt1
        · exact (Real.rpow_le_one hlog_pos.le hle1 hν.le).trans
            (le_add_of_nonneg_left (pow_nonneg hlog_pos.le n))
        · have hle_n : (-Real.log (g x)) ^ ν ≤ (-Real.log (g x)) ^ n := by
            rw [← Real.rpow_natCast (-Real.log (g x)) n]
            refine Real.rpow_le_rpow_of_exponent_le hgt1.le ?_
            dsimp [n]; push_cast; exact (Nat.lt_floor_add_one ν).le
          exact hle_n.trans (le_add_of_nonneg_right zero_le_one)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hlog_pos.le ν) (Real.rpow_nonneg hg.1.le α₀))
        (Real.rpow_nonneg hh.le β))]
      calc (-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β
          ≤ ((-Real.log (g x)) ^ n + 1) * g x ^ α₀ * h x ^ β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_L (Real.rpow_nonneg hg.1.le _))
              (Real.rpow_nonneg hh.le _)
        _ = (-Real.log (g x)) ^ n * g x ^ α₀ * h x ^ β + g x ^ α₀ * h x ^ β := by ring
  have hΦ_int : Integrable (Function.uncurry Φ) (μ₁.prod μ₂) := by
    rw [integrable_prod_iff' hΦ_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hS] with x hx; exact (h_inner_x x hx).1
    · refine (hint_g.const_mul (Real.Gamma r)).congr ?_
      filter_upwards [ae_restrict_mem hS] with x hx
      dsimp only [Function.uncurry]
      have hnorm : (fun t ↦ ‖Φ t x‖) =ᶠ[ae μ₁] fun t ↦ Φ t x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg t ht x hx)]
      rw [integral_congr_ae hnorm, (h_inner_x x hx).2]
  change (Real.Gamma r)⁻¹ * (∫ t, (∫ x, Φ t x ∂μ₂) ∂μ₁) = _
  rw [integral_integral_swap hΦ_int]
  have houter : (fun x ↦ ∫ t, Φ t x ∂μ₁) =ᶠ[ae μ₂]
      fun x ↦ Real.Gamma r * ((-Real.log (g x)) ^ ν * g x ^ α₀ * h x ^ β) := by
    filter_upwards [ae_restrict_mem hS] with x hx; exact (h_inner_x x hx).2
  rw [integral_congr_ae houter, integral_const_mul,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hr_pos).ne']

private lemma cigf_fun_left_eq (μ : Measure ℝ) (β : ℝ) :
    (fun α ↦ cigf μ α β) =
      fun α ↦ ∫ x in supportInterval μ, cdf μ x ^ α * survivalFun μ x ^ β :=
  funext fun α ↦ cigf_def μ α β

private lemma cigf_fun_right_eq (μ : Measure ℝ) (α : ℝ) :
    (fun β ↦ cigf μ α β) =
      fun β ↦ ∫ x in supportInterval μ, survivalFun μ x ^ β * cdf μ x ^ α := by
  ext β
  rw [cigf_def]
  exact setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ mul_comm _ _

private lemma dom_swap_integrableOn {μ : Measure ℝ} {α β : ℝ} (hdom : (α, β) ∈ cigfDomain μ) :
    IntegrableOn (fun x ↦ survivalFun μ x ^ β * cdf μ x ^ α) (supportInterval μ) := by
  rw [mem_cigfDomain_iff] at hdom
  exact hdom.congr_fun (fun x _ ↦ mul_comm _ _) (measurableSet_supportInterval μ)

/-- Proposition 2.2 (Eq. `\eqref{useful for fractional case}`, $\alpha$-partial derivatives):
when $(\alpha_0 - \varepsilon, \beta) \in D_X$ for some $\varepsilon > 0$,
$\frac{\partial^n}{\partial \alpha^n} G_X(\alpha_0, \beta) =
\int_l^r (\log F(x))^n [F(x)]^{\alpha_0} [\overline{F}(x)]^\beta\,\mathrm{d}x$. -/
theorem iteratedDeriv_cigf_left (μ : Measure ℝ) {α₀ β ε : ℝ} (hε : 0 < ε)
    (hdom : (α₀ - ε, β) ∈ cigfDomain μ) (n : ℕ) :
    iteratedDeriv n (fun α ↦ cigf μ α β) α₀ =
      ∫ x in supportInterval μ, Real.log (cdf μ x) ^ n * cdf μ x ^ α₀ * survivalFun μ x ^ β := by
  rw [cigf_fun_left_eq]
  exact iteratedDeriv_integral_rpow (measurableSet_supportInterval μ) (monotone_cdf μ).measurable
    (measurable_survivalFun μ) (fun _ hx ↦ cdf_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (survivalFun_mem_Ioo_of_mem_supportInterval hx).1)
    (mem_cigfDomain_iff.mp hdom) (sub_lt_self α₀ hε) n

/-- Proposition 2.2 ($\beta$-partial derivatives): when $(\alpha, \beta_0 - \varepsilon) \in D_X$
for some $\varepsilon > 0$,
$\frac{\partial^n}{\partial \beta^n} G_X(\alpha, \beta_0) =
\int_l^r (\log \overline{F}(x))^n [F(x)]^\alpha [\overline{F}(x)]^{\beta_0}\,\mathrm{d}x$. -/
theorem iteratedDeriv_cigf_right (μ : Measure ℝ) {α β₀ ε : ℝ} (hε : 0 < ε)
    (hdom : (α, β₀ - ε) ∈ cigfDomain μ) (n : ℕ) :
    iteratedDeriv n (fun β ↦ cigf μ α β) β₀ =
      ∫ x in supportInterval μ, Real.log (survivalFun μ x) ^ n * cdf μ x ^ α *
        survivalFun μ x ^ β₀ := by
  rw [cigf_fun_right_eq, iteratedDeriv_integral_rpow (measurableSet_supportInterval μ)
    (measurable_survivalFun μ) (monotone_cdf μ).measurable
    (fun _ hx ↦ survivalFun_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (cdf_mem_Ioo_of_mem_supportInterval hx).1)
    (dom_swap_integrableOn hdom) (sub_lt_self β₀ hε) n]
  exact setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ mul_right_comm _ _ _

/-- Proposition 2.1 (`\label{prop CE_X and CRE_X from G_X}`, derivative form for
$\mathcal{CRE}(X)$): when $(0, 1 - \varepsilon) \in D_X$ for some $\varepsilon > 0$,
$\beta \mapsto G_X(0, \beta)$ has derivative $-\mathcal{CRE}(X)$ at $\beta = 1$. -/
theorem hasDerivAt_cigf_right (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) :
    HasDerivAt (fun β ↦ cigf μ 0 β) (-InformationTheory.cumulativeResidualEntropy μ) 1 := by
  have hd := hasDerivAt_integral_log_pow_mul_rpow (measurableSet_supportInterval μ)
    (measurable_survivalFun μ) (monotone_cdf μ).measurable
    (fun _ hx ↦ survivalFun_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (cdf_mem_Ioo_of_mem_supportInterval hx).1)
    (dom_swap_integrableOn hdom) (sub_lt_self 1 hε) 0
  have heq : (fun β ↦ ∫ x in supportInterval μ, Real.log (survivalFun μ x) ^ 0 *
      survivalFun μ x ^ β * cdf μ x ^ (0 : ℝ)) = fun β ↦ cigf μ 0 β := by
    ext β; simp [cigf_def]
  rw [heq] at hd
  convert hd using 1
  rw [← genCumResEntropy_one, genCumResEntropy_def, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  simp only [pow_one, Real.rpow_one, Real.rpow_zero, zero_add]
  ring

/-- Proposition 2.1:
$\mathcal{CRE}(X) = -\frac{\partial}{\partial \beta} G_X(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem cumResEntropy_eq_neg_deriv_cigf (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) :
    InformationTheory.cumulativeResidualEntropy μ = -deriv (fun β ↦ cigf μ 0 β) 1 := by
  rw [(hasDerivAt_cigf_right μ hε hdom).deriv, neg_neg]

/-- Proposition 2.1 (`\label{prop CE_X and CRE_X from G_X}`, derivative form for
$\mathcal{CE}(X)$): when $(1 - \varepsilon, 0) \in D_X$ for some $\varepsilon > 0$,
$\alpha \mapsto G_X(\alpha, 0)$ has derivative $-\mathcal{CE}(X)$ at $\alpha = 1$. -/
theorem hasDerivAt_cigf_left (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) :
    HasDerivAt (fun α ↦ cigf μ α 0) (-InformationTheory.cumulativeEntropy μ) 1 := by
  have hd := hasDerivAt_integral_log_pow_mul_rpow (measurableSet_supportInterval μ)
    (monotone_cdf μ).measurable (measurable_survivalFun μ)
    (fun _ hx ↦ cdf_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (survivalFun_mem_Ioo_of_mem_supportInterval hx).1)
    (mem_cigfDomain_iff.mp hdom) (sub_lt_self 1 hε) 0
  have heq : (fun α ↦ ∫ x in supportInterval μ, Real.log (cdf μ x) ^ 0 *
      cdf μ x ^ α * survivalFun μ x ^ (0 : ℝ)) = fun α ↦ cigf μ α 0 := by
    ext α; simp [cigf_def]
  rw [heq] at hd
  convert hd using 1
  rw [← genCumEntropy_one, genCumEntropy_def, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  simp only [pow_one, Real.rpow_one, Real.rpow_zero, zero_add]
  ring

/-- Proposition 2.1:
$\mathcal{CE}(X) = -\frac{\partial}{\partial \alpha} G_X(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem cumEntropy_eq_neg_deriv_cigf (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) :
    InformationTheory.cumulativeEntropy μ = -deriv (fun α ↦ cigf μ α 0) 1 := by
  rw [(hasDerivAt_cigf_left μ hε hdom).deriv, neg_neg]

/-- Proposition 2.2 (Eq. `\eqref{CRE_n from G_X}`): for all $n \in \mathbb{N}_0$,
$\mathcal{CRE}_n(X) = \frac{(-1)^n}{n!}
\frac{\partial^n}{\partial \beta^n} G_X(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem genCumResEntropy_eq_iteratedDeriv_cigf (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) (n : ℕ) :
    genCumResEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (fun β ↦ cigf μ 0 β) 1 := by
  rw [iteratedDeriv_cigf_right μ hε hdom n, genCumResEntropy_def, div_eq_mul_inv,
    mul_comm ((-1 : ℝ) ^ n), mul_assoc, ← integral_const_mul (r := (-1 : ℝ) ^ n)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  have hneg : -Real.log (survivalFun μ x) = (-1 : ℝ) * Real.log (survivalFun μ x) := by ring
  rw [hneg, mul_pow]
  simp only [Real.rpow_zero, Real.rpow_one]
  ring

/-- Proposition 2.2 (Eq. `\eqref{CE_n from G_X}`): for all $n \in \mathbb{N}_0$,
$\mathcal{CE}_n(X) = \frac{(-1)^n}{n!}
\frac{\partial^n}{\partial \alpha^n} G_X(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem genCumEntropy_eq_iteratedDeriv_cigf (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) (n : ℕ) :
    genCumEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (fun α ↦ cigf μ α 0) 1 := by
  rw [iteratedDeriv_cigf_left μ hε hdom n, genCumEntropy_def, div_eq_mul_inv,
    mul_comm ((-1 : ℝ) ^ n), mul_assoc, ← integral_const_mul (r := (-1 : ℝ) ^ n)]
  congr 1
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  have hneg : -Real.log (cdf μ x) = (-1 : ℝ) * Real.log (cdf μ x) := by ring
  rw [hneg, mul_pow]
  simp only [Real.rpow_zero, Real.rpow_one]
  ring

/-- Proposition 2.3 (intermediate identity, Eq. at line 586, $\alpha$-Caputo derivative):
for $\nu > 0$ non-integer and $(\alpha_0 - \varepsilon, \beta) \in D_X$ ($\varepsilon > 0$),
$(\prescript{C}{}{D_{-,\alpha}^\nu G_X})(\alpha_0, \beta) =
\int_l^r (-\log F(x))^\nu [F(x)]^{\alpha_0} [\overline{F}(x)]^\beta\,\mathrm{d}x$. -/
theorem rightCaputoDeriv_cigf_left (μ : Measure ℝ) {ν α₀ β ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (α₀ - ε, β) ∈ cigfDomain μ) :
    rightCaputoDeriv ν (fun α ↦ cigf μ α β) α₀ =
      ∫ x in supportInterval μ, (-Real.log (cdf μ x)) ^ ν * cdf μ x ^ α₀ * survivalFun μ x ^ β := by
  rw [cigf_fun_left_eq]
  exact rightCaputoDeriv_integral_rpow (measurableSet_supportInterval μ)
    (monotone_cdf μ).measurable (measurable_survivalFun μ)
    (fun _ hx ↦ cdf_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (survivalFun_mem_Ioo_of_mem_supportInterval hx).1)
    hν hν_not_nat (sub_lt_self α₀ hε) (mem_cigfDomain_iff.mp hdom)

/-- Proposition 2.3 (intermediate identity, $\beta$-Caputo derivative): for $\nu > 0$ non-integer
and $(\alpha, \beta_0 - \varepsilon) \in D_X$ ($\varepsilon > 0$),
$(\prescript{C}{}{D_{-,\beta}^\nu G_X})(\alpha, \beta_0) =
\int_l^r (-\log \overline{F}(x))^\nu [F(x)]^\alpha [\overline{F}(x)]^{\beta_0}\,\mathrm{d}x$. -/
theorem rightCaputoDeriv_cigf_right (μ : Measure ℝ) {ν α β₀ ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (α, β₀ - ε) ∈ cigfDomain μ) :
    rightCaputoDeriv ν (fun β ↦ cigf μ α β) β₀ =
      ∫ x in supportInterval μ, (-Real.log (survivalFun μ x)) ^ ν * cdf μ x ^ α *
        survivalFun μ x ^ β₀ := by
  rw [cigf_fun_right_eq, rightCaputoDeriv_integral_rpow (measurableSet_supportInterval μ)
    (measurable_survivalFun μ) (monotone_cdf μ).measurable
    (fun _ hx ↦ survivalFun_mem_Ioo_of_mem_supportInterval hx)
    (fun _ hx ↦ (cdf_mem_Ioo_of_mem_supportInterval hx).1)
    hν hν_not_nat (sub_lt_self β₀ hε) (dom_swap_integrableOn hdom)]
  exact setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ mul_right_comm _ _ _

/-- Proposition 2.3 (Eq. `\eqref{CRE_n fractional from G}`): for $\nu > 0$ non-integer and
$(0, 1 - \varepsilon) \in D_X$ ($\varepsilon > 0$),
$\mathcal{CRE}_\nu(X) = \frac{1}{\Gamma(\nu + 1)}
(\prescript{C}{}{D_{-,\beta}^\nu G_X})(\alpha, \beta)\big|_{\alpha=0,\beta=1}$. -/
theorem fracCumResEntropy_eq_rightCaputoDeriv_cigf (μ : Measure ℝ) {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) :
    fracCumResEntropy μ ν =
      (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (fun β ↦ cigf μ 0 β) 1 := by
  rw [fracCumResEntropy_def, rightCaputoDeriv_cigf_right μ hν hν_not_nat hε hdom]
  congr 1
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  simp [mul_comm]

/-- Proposition 2.3 (Eq. `\eqref{CE_n fractional from G}`): for $\nu > 0$ non-integer and
$(1 - \varepsilon, 0) \in D_X$ ($\varepsilon > 0$),
$\mathcal{CE}_\nu(X) = \frac{1}{\Gamma(\nu + 1)}
(\prescript{C}{}{D_{-,\alpha}^\nu G_X})(\alpha, \beta)\big|_{\alpha=1,\beta=0}$. -/
theorem fracCumEntropy_eq_rightCaputoDeriv_cigf (μ : Measure ℝ) {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) :
    fracCumEntropy μ ν =
      (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (fun α ↦ cigf μ α 0) 1 := by
  rw [fracCumEntropy_def, rightCaputoDeriv_cigf_left μ hν hν_not_nat hε hdom]
  congr 1
  refine setIntegral_congr_fun (measurableSet_supportInterval μ) fun x _ ↦ ?_
  simp [mul_comm]

/-- Remark 2.4:
$\mathcal{CRE}(X) = -\frac{\mathrm{d}}{\mathrm{d}\beta} K_X(\beta)\big|_{\beta=1}$. -/
theorem cumResEntropy_eq_neg_deriv_cumResInfoGen (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) :
    InformationTheory.cumulativeResidualEntropy μ = -deriv (cumResInfoGen μ) 1 := by
  have hK : cumResInfoGen μ = fun β ↦ cigf μ 0 β := funext fun β ↦ cumResInfoGen_def μ β
  rw [hK]
  exact cumResEntropy_eq_neg_deriv_cigf μ hε hdom

/-- Remark 2.4:
$\mathcal{CE}(X) = -\frac{\mathrm{d}}{\mathrm{d}\alpha} H_X(\alpha)\big|_{\alpha=1}$. -/
theorem cumEntropy_eq_neg_deriv_cumInfoGen (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) :
    InformationTheory.cumulativeEntropy μ = -deriv (cumInfoGen μ) 1 := by
  have hH : cumInfoGen μ = fun α ↦ cigf μ α 0 := funext fun α ↦ cumInfoGen_def μ α
  rw [hH]
  exact cumEntropy_eq_neg_deriv_cigf μ hε hdom

/-- Remark 2.4:
$\mathcal{CRE}_n(X) = \frac{(-1)^n}{n!} \frac{\mathrm{d}^n}{\mathrm{d}\beta^n}
K_X(\beta)\big|_{\beta=1}$. -/
theorem genCumResEntropy_eq_iteratedDeriv_cumResInfoGen (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) (n : ℕ) :
    genCumResEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (cumResInfoGen μ) 1 := by
  have hK : cumResInfoGen μ = fun β ↦ cigf μ 0 β := funext fun β ↦ cumResInfoGen_def μ β
  rw [hK]
  exact genCumResEntropy_eq_iteratedDeriv_cigf μ hε hdom n

/-- Remark 2.4:
$\mathcal{CE}_n(X) = \frac{(-1)^n}{n!} \frac{\mathrm{d}^n}{\mathrm{d}\alpha^n}
H_X(\alpha)\big|_{\alpha=1}$. -/
theorem genCumEntropy_eq_iteratedDeriv_cumInfoGen (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) (n : ℕ) :
    genCumEntropy μ n =
      ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * iteratedDeriv n (cumInfoGen μ) 1 := by
  have hH : cumInfoGen μ = fun α ↦ cigf μ α 0 := funext fun α ↦ cumInfoGen_def μ α
  rw [hH]
  exact genCumEntropy_eq_iteratedDeriv_cigf μ hε hdom n

/-- Remark 2.4:
$\mathcal{CRE}_\nu(X) = \frac{1}{\Gamma(\nu + 1)} (\prescript{C}{}{D_-^\nu K_X})(1)$. -/
theorem fracCumResEntropy_eq_rightCaputoDeriv_cumResInfoGen (μ : Measure ℝ) {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (0, 1 - ε) ∈ cigfDomain μ) :
    fracCumResEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (cumResInfoGen μ) 1 := by
  have hK : cumResInfoGen μ = fun β ↦ cigf μ 0 β := funext fun β ↦ cumResInfoGen_def μ β
  rw [hK]
  exact fracCumResEntropy_eq_rightCaputoDeriv_cigf μ hν hν_not_nat hε hdom

/-- Remark 2.4:
$\mathcal{CE}_\nu(X) = \frac{1}{\Gamma(\nu + 1)} (\prescript{C}{}{D_-^\nu H_X})(1)$. -/
theorem fracCumEntropy_eq_rightCaputoDeriv_cumInfoGen (μ : Measure ℝ) {ν ε : ℝ} (hν : 0 < ν)
    (hν_not_nat : ν ∉ Set.range (Nat.cast : ℕ → ℝ)) (hε : 0 < ε)
    (hdom : (1 - ε, 0) ∈ cigfDomain μ) :
    fracCumEntropy μ ν = (Real.Gamma (ν + 1))⁻¹ * rightCaputoDeriv ν (cumInfoGen μ) 1 := by
  have hH : cumInfoGen μ = fun α ↦ cigf μ α 0 := funext fun α ↦ cumInfoGen_def μ α
  rw [hH]
  exact fracCumEntropy_eq_rightCaputoDeriv_cigf μ hν hν_not_nat hε hdom

end DerivativesAndEntropies

end Papers.arxiv_2307_14290
