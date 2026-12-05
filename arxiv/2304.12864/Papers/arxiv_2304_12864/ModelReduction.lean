module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2304_12864.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Incidence Calculus, Planar SIR Reduction, Jacobian, and Endemic Equilibrium (`arXiv:2304.12864v1`)

Analytical properties of the non-monotone contact rate $g(I) = \frac{\beta I}{1 + \alpha I^2}$,
constant-population conservation and dimensionless planar reduction of the three-dimensional SIR
system, Fréchet differentiability of the planar vector field, and algebraic properties of the
basic reproduction number $R_0$ and endemic equilibrium $x^* = (S^*, I^*)$ from Sections 1–3 and 5
of Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall, *Stability analysis of SIR and SIRS models
with non monotone incidence function and various mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`).

## Main declarations

* **Incidence and contact rate calculus (Section 1)**: `nonmonotoneContact_nonneg`,
  `nonmonotoneContact_pos`, `hasDerivAt_nonmonotoneContact`, `deriv_nonmonotoneContact_zero`,
  `strictMonoOn_nonmonotoneContact`, `strictAntiOn_nonmonotoneContact`,
  `nonmonotoneContact_inv_sqrt`, `nonmonotoneContact_le_max`,
  `nonmonotoneIncidence_eq_contact_mul`.
* **Three-dimensional SIR conservation and planar reduction (Section 2)**:
  `sirField3D_eq_sirBalancedField3D`, `sum_eq_const_of_isLocalForwardODESol_sirBalancedField3D`,
  `sum_eq_const_of_isGlobalForwardODESol_sirBalancedField3D`,
  `isGlobalForwardODESol_sirUnnormalizedPlanarField_of_sirBalancedField3D`,
  `isGlobalForwardODESol_sirBalancedField3D_of_sirUnnormalizedPlanarField`,
  `isGlobalForwardODESol_sirPlanarField_rescale_iff`.
* **Jacobian Fréchet derivative (Section 3)**: `hasFDerivAt_sirPlanarField`.
* **Reproduction number and endemic equilibrium algebra (Sections 3 & 5)**:
  `sirBasicReproductionNumber_pos`, `sirEndemicI_pos`, `sirEndemicI_quad_eq`, `sirEndemicS_pos`,
  `sirEndemic_linear_eq`, `sirEndemicS_lt_one`, `sirEndemic_sum_le_one`, `sirEndemic_sum_lt_one`,
  `sirEndemic_contact_eq`, `sirEndemicEquilibrium_mem_sirPositiveDomain`,
  `sirEndemicEquilibrium_mem_sirBiologicalDomain`, `sirPlanarField_sirEndemicEquilibrium`,
  `sirEndemicEquilibrium_ne_sirDFE`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 1: non-monotone contact function $g(I) = \frac{\beta I}{1 + \alpha I^2}$, monotonicity
  intervals $[0, \alpha^{-1/2}]$ and $[\alpha^{-1/2}, \infty)$, and global maximum at
  $I = \alpha^{-1/2}$.
* Section 2: reduction of `\eqref{a}`–`\eqref{b}` to the normalized planar system `\eqref{dd}`
  via total population conservation $S + I + R = N$.
* Section 3 & Section 5: Jacobian matrix $J(S, I)$, positivity of $R_0$, and algebraic
  characterization of $x^* = (S^*, I^*) \in D_+$ when $R_0 > 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Matrix Metric ODE Set Topology
open scoped NNReal

/-! ### Incidence and Contact Rate Calculus -/

/-- Nonnegativity of the non-monotone contact rate for $\beta \ge 0$, $\alpha \ge 0$, and
$I \ge 0$. -/
theorem nonmonotoneContact_nonneg {β α I : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hI : 0 ≤ I) :
    0 ≤ nonmonotoneContact β α I := by
  rw [nonmonotoneContact_def]
  exact div_nonneg (mul_nonneg hβ hI)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα (sq_nonneg I))).le

/-- Strict positivity of the non-monotone contact rate for $\beta > 0$, $\alpha \ge 0$, and
$I > 0$. -/
theorem nonmonotoneContact_pos {β α I : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) (hI : 0 < I) :
    0 < nonmonotoneContact β α I := by
  rw [nonmonotoneContact_def]
  exact div_pos (mul_pos hβ hI) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα (sq_nonneg I)))

private lemma hasDerivAt_nonmonotoneContact_of_ne_zero {β α I : ℝ} (hden : 1 + α * I ^ 2 ≠ 0) :
    HasDerivAt (nonmonotoneContact β α) (β * (1 - α * I ^ 2) / (1 + α * I ^ 2) ^ 2) I := by
  have hnum : HasDerivAt (fun x : ℝ ↦ β * x) β I := by simpa using (hasDerivAt_id' I).const_mul β
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * I) I := by
    simpa using (hasDerivAt_pow 2 I).congr_deriv (by ring)
  have hdenom : HasDerivAt (fun x : ℝ ↦ 1 + α * x ^ 2) (2 * α * I) I := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hsq.const_mul α).const_add 1
  exact ((hnum.div hdenom hden).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ nonmonotoneContact_def β α _)

/-- Derivative of $g(I) = \frac{\beta I}{1 + \alpha I^2}$ for $\alpha > 0$:
$g'(I) = \frac{\beta (1 - \alpha I^2)}{(1 + \alpha I^2)^2}$. -/
theorem hasDerivAt_nonmonotoneContact {β α I : ℝ} (hα : 0 < α) :
    HasDerivAt (nonmonotoneContact β α) (β * (1 - α * I ^ 2) / (1 + α * I ^ 2) ^ 2) I :=
  hasDerivAt_nonmonotoneContact_of_ne_zero
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg I))).ne'

/-- At $I = 0$, the contact function $g(I) = \frac{\beta I}{1 + \alpha I^2}$ has derivative
$g'(0) = \beta$. -/
@[simp, grind =] theorem deriv_nonmonotoneContact_zero (β α : ℝ) :
    deriv (nonmonotoneContact β α) 0 = β := by
  rw [(hasDerivAt_nonmonotoneContact_of_ne_zero (β := β) (α := α) (I := 0) (by norm_num)).deriv]
  ring

private lemma nonmonotoneContact_sub_eq {β α x y : ℝ} (hα : 0 < α) :
    nonmonotoneContact β α y - nonmonotoneContact β α x =
      β * (y - x) * (1 - α * x * y) / ((1 + α * x ^ 2) * (1 + α * y ^ 2)) := by
  have hx : 1 + α * x ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg x))).ne'
  have hy : 1 + α * y ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg y))).ne'
  rw [nonmonotoneContact_def, nonmonotoneContact_def]
  field_simp [hx, hy]
  ring

/-- For $\beta > 0$ and $\alpha > 0$, the contact function $g(I) = \frac{\beta I}{1 + \alpha I^2}$
is strictly increasing on $\left[0, \frac{1}{\sqrt{\alpha}}\right]$. -/
theorem strictMonoOn_nonmonotoneContact {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    StrictMonoOn (nonmonotoneContact β α) (Icc 0 (1 / Real.sqrt α)) := by
  intro x hx y hy hxy
  rw [← sub_pos, nonmonotoneContact_sub_eq hα]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hx_lt : x * Real.sqrt α < 1 := (lt_div_iff₀ hs).mp (hxy.trans_le hy.2)
  have hy_le : y * Real.sqrt α ≤ 1 := (le_div_iff₀ hs).mp hy.2
  have hy_pos : 0 < y * Real.sqrt α := mul_pos (hx.1.trans_lt hxy) hs
  have hprod : (x * Real.sqrt α) * (y * Real.sqrt α) < 1 :=
    (mul_lt_mul_of_pos_right hx_lt hy_pos).trans_le (by linarith)
  have hsq : (x * Real.sqrt α) * (y * Real.sqrt α) = α * x * y := by
    calc (x * Real.sqrt α) * (y * Real.sqrt α) = Real.sqrt α ^ 2 * x * y := by ring
      _ = α * x * y := by rw [Real.sq_sqrt hα.le]
  exact div_pos (mul_pos (mul_pos hβ (sub_pos.mpr hxy)) (by linarith)) (by positivity)

/-- For $\beta > 0$ and $\alpha > 0$, the contact function $g(I) = \frac{\beta I}{1 + \alpha I^2}$
is strictly decreasing on $\left[\frac{1}{\sqrt{\alpha}}, \infty\right)$. -/
theorem strictAntiOn_nonmonotoneContact {β α : ℝ} (hβ : 0 < β) (hα : 0 < α) :
    StrictAntiOn (nonmonotoneContact β α) (Ici (1 / Real.sqrt α)) := by
  intro x hx y _ hxy
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hx_ge : 1 ≤ x * Real.sqrt α := (div_le_iff₀ hs).mp hx
  have hy_gt : 1 < y * Real.sqrt α := (div_lt_iff₀ hs).mp (hx.trans_lt hxy)
  have hsq : (x * Real.sqrt α) * (y * Real.sqrt α) = α * x * y := by
    calc (x * Real.sqrt α) * (y * Real.sqrt α) = Real.sqrt α ^ 2 * x * y := by ring
      _ = α * x * y := by rw [Real.sq_sqrt hα.le]
  have hsub : nonmonotoneContact β α y - nonmonotoneContact β α x < 0 := by
    rw [nonmonotoneContact_sub_eq hα]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hβ (sub_pos.mpr hxy)) (by nlinarith)) (by positivity)
  linarith

/-- Peak value of the non-monotone contact function at $I = (\sqrt{\alpha})^{-1}$ when
$\alpha > 0$: $g((\sqrt{\alpha})^{-1}) = \frac{\beta}{2 \sqrt{\alpha}}$. -/
@[simp, grind =] theorem nonmonotoneContact_inv_sqrt {β α : ℝ} (hα : 0 < α) :
    nonmonotoneContact β α (Real.sqrt α)⁻¹ = β / (2 * Real.sqrt α) := by
  have hs : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [nonmonotoneContact_def, inv_pow, Real.sq_sqrt hα.le, mul_inv_cancel₀ hα.ne']
  field_simp [hs]
  ring

/-- Global upper bound for the non-monotone contact function when $\beta \ge 0$ and $\alpha > 0$:
$g(I) \le \frac{\beta}{2 \sqrt{\alpha}}$, attained at $I = \frac{1}{\sqrt{\alpha}}$. -/
theorem nonmonotoneContact_le_max {β α I : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) :
    nonmonotoneContact β α I ≤ β / (2 * Real.sqrt α) := by
  have hs : 0 < 2 * Real.sqrt α := by positivity
  have hden : 0 < 1 + α * I ^ 2 := by positivity
  rw [nonmonotoneContact_def, div_le_div_iff₀ hden hs]
  have hsq : 0 ≤ β * (1 - Real.sqrt α * I) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have hexp : β * (1 - Real.sqrt α * I) ^ 2 =
      β * (1 + α * I ^ 2) - β * I * (2 * Real.sqrt α) := by
    calc β * (1 - Real.sqrt α * I) ^ 2
      _ = β * (1 + Real.sqrt α ^ 2 * I ^ 2) - β * I * (2 * Real.sqrt α) := by ring
      _ = β * (1 + α * I ^ 2) - β * I * (2 * Real.sqrt α) := by rw [Real.sq_sqrt hα.le]
  linarith

/-- Factorization of `nonmonotoneIncidence` as contact rate times susceptible population:
$\frac{\beta S I}{1 + \alpha I^2} = g(I) S$. -/
theorem nonmonotoneIncidence_eq_contact_mul (β α S I : ℝ) :
    nonmonotoneIncidence β α S I = nonmonotoneContact β α I * S := by
  rw [nonmonotoneIncidence_def, nonmonotoneContact_def]; ring

/-! ### Three-Dimensional SIR Population Conservation and Planar Reduction -/

/-- Under balanced recruitment $b = \mu_1 S + \mu_2 I + \mu_3 R$, `sirField3D` coincides with
`sirBalancedField3D`. -/
theorem sirField3D_eq_sirBalancedField3D {b μ₁ μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ × ℝ}
    (hb : b = sirRecruitment μ₁ μ₂ μ₃ p.1 p.2.1 p.2.2) :
    sirField3D b μ₁ μ₂ μ₃ γ β α p = sirBalancedField3D μ₂ μ₃ γ β α p := by
  rw [hb, sirRecruitment_def, sirField3D_def, sirBalancedField3D_def]
  simp only [Prod.mk.injEq, and_true]
  ring

private def sumTripleCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Conservation of total population $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ along any local
forward solution of `sirBalancedField3D`. -/
theorem sum_eq_const_of_isLocalForwardODESol_sirBalancedField3D {μ₂ μ₃ γ β α : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {x₀ : ℝ × ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsLocalForwardODESol (sirBalancedField3D μ₂ μ₃ γ β α) Ω x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 + (x t).2.1 + (x t).2.2 = (x 0).1 + (x 0).2.1 + (x 0).2.2 := by
  have hd : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun r ↦ (x r).1 + (x r).2.1 + (x r).2.2) 0 (Icc 0 T) s := fun s hs ↦ by
    have hc := sumTripleCLM.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
    simpa only [Function.comp_def, sumTripleCLM, add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      sum_sirBalancedField3D_eq_zero] using hc
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd (fun _ _ ↦ norm_zero.le)
    (convex_Icc 0 T) ⟨le_rfl, hx.nonneg⟩ ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

/-- Conservation of total population $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ along any global
forward solution of `sirBalancedField3D`. -/
theorem sum_eq_const_of_isGlobalForwardODESol_sirBalancedField3D {μ₂ μ₃ γ β α : ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsGlobalForwardODESol (sirBalancedField3D μ₂ μ₃ γ β α) Ω x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (x t).1 + (x t).2.1 + (x t).2.2 = (x 0).1 + (x 0).2.1 + (x 0).2.2 :=
  sum_eq_const_of_isLocalForwardODESol_sirBalancedField3D (hx.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Projecting any global forward solution of `sirBalancedField3D` with initial total
population $S_0 + I_0 + R_0 = N$ onto $(S, I)$ yields a global forward solution of
`sirUnnormalizedPlanarField N`. -/
theorem isGlobalForwardODESol_sirUnnormalizedPlanarField_of_sirBalancedField3D
    {N μ₂ μ₃ γ β α : ℝ} {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ}
    (hx : IsGlobalForwardODESol (sirBalancedField3D μ₂ μ₃ γ β α) univ x₀ x)
    (hN : x₀.1 + x₀.2.1 + x₀.2.2 = N) :
    IsGlobalForwardODESol (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α) univ
      (x₀.1, x₀.2.1) (fun t ↦ ((x t).1, (x t).2.1)) := by
  let proj : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  refine ⟨by dsimp; rw [hx.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hsum : (x t).1 + (x t).2.1 + (x t).2.2 = N := by
    rw [sum_eq_const_of_isGlobalForwardODESol_sirBalancedField3D hx ht, hx.apply_zero, hN]
  have hR : (x t).2.2 = N - (x t).1 - (x t).2.1 := by linarith
  refine (proj.hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)).congr_deriv ?_
  simp only [proj, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', sirBalancedField3D_def,
    sirUnnormalizedPlanarField_def, hR]

/-- Lifting any global forward solution $(S(t), I(t))$ of `sirUnnormalizedPlanarField N` via
$R(t) := N - S(t) - I(t)$ yields a global forward solution of `sirBalancedField3D` on the
constant-population hyperplane $\{p \mid p_1 + p_{2,1} + p_{2,2} = N\}$. -/
theorem isGlobalForwardODESol_sirBalancedField3D_of_sirUnnormalizedPlanarField
    {N μ₂ μ₃ γ β α : ℝ} {y₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ}
    (hy : IsGlobalForwardODESol (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α) univ y₀ y) :
    IsGlobalForwardODESol (sirBalancedField3D μ₂ μ₃ γ β α)
      {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = N}
      (y₀.1, y₀.2, N - y₀.1 - y₀.2)
      (fun t ↦ ((y t).1, (y t).2, N - (y t).1 - (y t).2)) := by
  refine ⟨by dsimp; rw [hy.apply_zero], fun t _ ↦ by dsimp; ring, fun t ht ↦ ?_⟩
  have h1 : HasDerivWithinAt (fun r ↦ (y r).1)
      (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α (y t)).1 (Ici 0) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)
  have h2 : HasDerivWithinAt (fun r ↦ (y r).2)
      (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α (y t)).2 (Ici 0) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)
  have h3 := ((hasDerivWithinAt_const t (Ici 0) N).sub h1).sub h2
  refine (h1.prodMk (h2.prodMk h3)).congr_deriv ?_
  rw [sirUnnormalizedPlanarField_def, sirBalancedField3D_def]
  simp only [Prod.mk.injEq, true_and]
  ring

private lemma sirPlanarField_rescale_eq {N μ₂ μ₃ γ β α : ℝ} (hN : N ≠ 0) (p : ℝ × ℝ) :
    sirPlanarField μ₂ μ₃ γ (N * β) (N ^ 2 * α) (p.1 / N, p.2 / N) =
      ((sirUnnormalizedPlanarField N μ₂ μ₃ γ β α p).1 / N,
       (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α p).2 / N) := by
  have hden : 1 + N ^ 2 * α * (p.2 / N) ^ 2 = 1 + α * p.2 ^ 2 := by field_simp [hN]
  rw [sirPlanarField_def, sirUnnormalizedPlanarField_def]
  simp only [Prod.mk.injEq, hden]
  exact ⟨by field_simp [hN]; ring, by field_simp [hN]⟩

/-- Dimensionless rescaling equivalence ($N > 0$): $(S(t) / N, I(t) / N)$ is a global forward
solution of `sirPlanarField μ₂ μ₃ γ (N * β) (N ^ 2 * α)` if and only if $(S(t), I(t))$ is a
global forward solution of `sirUnnormalizedPlanarField N μ₂ μ₃ γ β α`. -/
theorem isGlobalForwardODESol_sirPlanarField_rescale_iff {N μ₂ μ₃ γ β α : ℝ} (hN : 0 < N)
    {y₀ : ℝ × ℝ} {y : ℝ → ℝ × ℝ} :
    IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ (N * β) (N ^ 2 * α)) univ
      (y₀.1 / N, y₀.2 / N) (fun t ↦ ((y t).1 / N, (y t).2 / N)) ↔
      IsGlobalForwardODESol (sirUnnormalizedPlanarField N μ₂ μ₃ γ β α) univ y₀ y := by
  have hN0 : N ≠ 0 := hN.ne'
  let scale : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (1 / N) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let unscale : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := N • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  constructor
  · intro hz
    refine ⟨?_, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    · have h0 := hz.apply_zero
      ext <;> [have h := congrArg Prod.fst h0; have h := congrArg Prod.snd h0] <;>
        (dsimp at h ⊢; exact (div_left_inj₀ hN0).mp h)
    · have hd := unscale.hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
      refine (hd.congr (fun s _ ↦ by ext <;> simp [unscale, mul_div_cancel₀ _ hN0])
        (by ext <;> simp [unscale, mul_div_cancel₀ _ hN0])).congr_deriv ?_
      rw [sirPlanarField_rescale_eq hN0 (y t)]
      ext <;> simp [unscale, mul_div_cancel₀ _ hN0]
  · intro hy
    refine ⟨by dsimp; rw [hy.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    have hd := scale.hasFDerivAt.comp_hasDerivWithinAt t (hy.hasDerivWithinAt ht)
    refine (hd.congr (fun s _ ↦ by ext <;> simp [scale, div_eq_inv_mul])
      (by ext <;> simp [scale, div_eq_inv_mul])).congr_deriv ?_
    rw [sirPlanarField_rescale_eq hN0 (y t)]
    ext <;> simp [scale, div_eq_inv_mul]

/-! ### Jacobian Fréchet Derivative -/

/-- For $\alpha > 0$, `sirPlanarField` has Fréchet derivative
`prodMatrixCLM (sirJacobian μ₂ μ₃ γ β α p)` at every $p \in \mathbb{R}^2$. -/
theorem hasFDerivAt_sirPlanarField {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ} (hα : 0 < α) :
    HasFDerivAt (sirPlanarField μ₂ μ₃ γ β α)
      (prodMatrixCLM (sirJacobian μ₂ μ₃ γ β α p)) p := by
  let fstCLM := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hS : HasFDerivAt Prod.fst fstCLM p := fstCLM.hasFDerivAt
  have hI : HasFDerivAt Prod.snd sndCLM p := sndCLM.hasFDerivAt
  have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ nonmonotoneContact β α q.2)
      ((β * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2) • sndCLM) p :=
    (hasDerivAt_nonmonotoneContact (β := β) (I := p.2) hα).comp_hasFDerivAt p hI
  have hinc : HasFDerivAt (fun q : ℝ × ℝ ↦ β * q.1 * q.2 / (1 + α * q.2 ^ 2))
      (p.1 • ((β * (1 - α * p.2 ^ 2) / (1 + α * p.2 ^ 2) ^ 2) • sndCLM) +
        nonmonotoneContact β α p.2 • fstCLM) p :=
    (hS.mul hg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; rw [nonmonotoneContact_def]; ring)
  have hf1 := (((hasFDerivAt_const μ₃ p).add (hI.const_mul (μ₂ - μ₃))).sub
    (hS.const_mul μ₃)).sub hinc
  have hf2 := hinc.sub (hI.const_mul (μ₂ + γ))
  refine ((hf1.prodMk hf2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ sirPlanarField_def μ₂ μ₃ γ β α _)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext <;> simp [fstCLM, sndCLM, nonmonotoneContact_def] <;> ring

/-! ### Reproduction Number and Endemic Equilibrium Algebraic Properties -/

/-- Strict positivity of the basic reproduction number $R_0$ when $\mu_2 + \gamma > 0$ and
$\beta > 0$. -/
theorem sirBasicReproductionNumber_pos {μ₂ γ β : ℝ} (hμγ : 0 < μ₂ + γ) (hβ : 0 < β) :
    0 < sirBasicReproductionNumber μ₂ γ β := by
  rw [sirBasicReproductionNumber_def]
  exact div_pos hβ hμγ

/-- When $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$, the endemic infected fraction $I^*$ is strictly
positive. -/
theorem sirEndemicI_pos {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    0 < sirEndemicI μ₂ μ₃ γ β α := by
  let A : ℝ := (μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β
  have hterm : 0 < 4 * α * μ₃ ^ 2 * (sirBasicReproductionNumber μ₂ γ β - 1) :=
    mul_pos (by positivity) (sub_pos.mpr hR₀)
  have hlt : |A| <
      Real.sqrt (A ^ 2 + 4 * α * μ₃ ^ 2 * (sirBasicReproductionNumber μ₂ γ β - 1)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  rw [sirEndemicI_def]
  exact div_pos (by linarith [le_abs_self A]) (by positivity)

/-- Defining quadratic equation satisfied by $I^*$ when $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$:
$\alpha \mu_3 (I^*)^2 + (\mu_3 + \gamma) R_0 I^* - \mu_3 (R_0 - 1) = 0$. -/
theorem sirEndemicI_quad_eq {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    α * μ₃ * sirEndemicI μ₂ μ₃ γ β α ^ 2 +
      (μ₃ + γ) * sirBasicReproductionNumber μ₂ γ β * sirEndemicI μ₂ μ₃ γ β α -
      μ₃ * (sirBasicReproductionNumber μ₂ γ β - 1) = 0 := by
  rw [sirEndemicI_def]
  set R₀ := sirBasicReproductionNumber μ₂ γ β
  set D : ℝ := ((μ₃ + γ) * R₀) ^ 2 + 4 * α * μ₃ ^ 2 * (R₀ - 1)
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_pos.mpr hR₀).le)
  have hs_sq : Real.sqrt D ^ 2 = ((μ₃ + γ) * R₀) ^ 2 + 4 * α * μ₃ ^ 2 * (R₀ - 1) :=
    Real.sq_sqrt hD
  have hden : 2 * α * μ₃ ≠ 0 := (by positivity : 0 < 2 * α * μ₃).ne'
  field_simp [hden]
  linear_combination hs_sq

/-- When $\alpha > 0$ and $R_0 > 1$, the endemic susceptible fraction $S^*$ is strictly positive. -/
theorem sirEndemicS_pos {μ₂ μ₃ γ β α : ℝ}
    (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    0 < sirEndemicS μ₂ μ₃ γ β α := by
  rw [sirEndemicS_def]
  exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _)))
    (zero_lt_one.trans hR₀)

/-- Linear balance relation $\mu_3 (1 - S^*) = (\mu_3 + \gamma) I^*$ at the endemic equilibrium
when $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem sirEndemic_linear_eq {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    μ₃ * (1 - sirEndemicS μ₂ μ₃ γ β α) = (μ₃ + γ) * sirEndemicI μ₂ μ₃ γ β α := by
  have hR₀_ne : sirBasicReproductionNumber μ₂ γ β ≠ 0 := (zero_lt_one.trans hR₀).ne'
  have hquad := sirEndemicI_quad_eq hμ₃ hα hR₀
  rw [sirEndemicS_def]; field_simp [hR₀_ne]; linarith

/-- When $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the endemic susceptible fraction
satisfies $S^* < 1$. -/
theorem sirEndemicS_lt_one {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicS μ₂ μ₃ γ β α < 1 := by
  have hlin := sirEndemic_linear_eq hμ₃ hα hR₀
  have hpos : 0 < (μ₃ + γ) * sirEndemicI μ₂ μ₃ γ β α :=
    mul_pos (by linarith) (sirEndemicI_pos hμ₃ hα hR₀)
  linarith [pos_of_mul_pos_right (by linarith : 0 < μ₃ * (1 - sirEndemicS μ₂ μ₃ γ β α)) hμ₃.le]

/-- When $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the endemic fractions satisfy
$S^* + I^* \le 1$. -/
theorem sirEndemic_sum_le_one {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicS μ₂ μ₃ γ β α + sirEndemicI μ₂ μ₃ γ β α ≤ 1 := by
  have hlin := sirEndemic_linear_eq hμ₃ hα hR₀
  have hI : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hdiff : μ₃ * (1 - sirEndemicS μ₂ μ₃ γ β α - sirEndemicI μ₂ μ₃ γ β α) =
      γ * sirEndemicI μ₂ μ₃ γ β α := by linarith
  linarith [nonneg_of_mul_nonneg_right (by rw [hdiff]; exact mul_nonneg hγ hI.le) hμ₃]

/-- When $\mu_3 > 0$, $\gamma > 0$, $\alpha > 0$, and $R_0 > 1$, the endemic fractions satisfy
the strict simplex bound $S^* + I^* < 1$. -/
theorem sirEndemic_sum_lt_one {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 < γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicS μ₂ μ₃ γ β α + sirEndemicI μ₂ μ₃ γ β α < 1 := by
  have hlin := sirEndemic_linear_eq hμ₃ hα hR₀
  have hI : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hdiff : μ₃ * (1 - sirEndemicS μ₂ μ₃ γ β α - sirEndemicI μ₂ μ₃ γ β α) =
      γ * sirEndemicI μ₂ μ₃ γ β α := by linarith
  linarith [pos_of_mul_pos_right (by rw [hdiff]; exact mul_pos hγ hI) hμ₃.le]

/-- Endemic force-of-infection identity $\frac{\beta S^*}{1 + \alpha (I^*)^2} = \mu_2 + \gamma$
for $\mu_2 + \gamma > 0$, $\beta > 0$, and $\alpha > 0$. -/
theorem sirEndemic_contact_eq {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hβ : 0 < β) (hα : 0 < α) :
    β * sirEndemicS μ₂ μ₃ γ β α / (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) = μ₂ + γ := by
  have hden : 1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _))).ne'
  rw [sirEndemicS_def, sirBasicReproductionNumber_def]
  field_simp [hden, hβ.ne', hμγ.ne']

/-- For $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the endemic equilibrium lies in
the infective domain $D_+$. -/
theorem sirEndemicEquilibrium_mem_sirPositiveDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicEquilibrium μ₂ μ₃ γ β α ∈ sirPositiveDomain := by
  simp only [mem_sirPositiveDomain_iff, mem_sirBiologicalDomain_iff, sirEndemicEquilibrium_fst,
    sirEndemicEquilibrium_snd]
  exact ⟨⟨(sirEndemicS_pos hα hR₀).le, (sirEndemicI_pos hμ₃ hα hR₀).le,
    sirEndemic_sum_le_one hμ₃ hγ hα hR₀⟩, sirEndemicI_pos hμ₃ hα hR₀⟩

/-- For $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the endemic equilibrium lies in
the biological simplex $D$. -/
theorem sirEndemicEquilibrium_mem_sirBiologicalDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicEquilibrium μ₂ μ₃ γ β α ∈ sirBiologicalDomain := by
  simp only [mem_sirBiologicalDomain_iff, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd]
  exact ⟨(sirEndemicS_pos hα hR₀).le, (sirEndemicI_pos hμ₃ hα hR₀).le,
    sirEndemic_sum_le_one hμ₃ hγ hα hR₀⟩

/-- For $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$, `sirEndemicEquilibrium`
is an equilibrium of `sirPlanarField`. -/
theorem sirPlanarField_sirEndemicEquilibrium {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirPlanarField μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) = 0 := by
  have hβ : 0 < β := by
    have hgt : μ₂ + γ < β := (one_lt_div hμγ).mp (by rwa [← sirBasicReproductionNumber_def])
    linarith
  have hcontact := sirEndemic_contact_eq (μ₃ := μ₃) hμγ hβ hα
  have hlin := sirEndemic_linear_eq hμ₃ hα hR₀
  have hfrac : β * sirEndemicS μ₂ μ₃ γ β α * sirEndemicI μ₂ μ₃ γ β α /
      (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) = (μ₂ + γ) * sirEndemicI μ₂ μ₃ γ β α := by
    calc β * sirEndemicS μ₂ μ₃ γ β α * sirEndemicI μ₂ μ₃ γ β α /
          (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2)
      _ = (β * sirEndemicS μ₂ μ₃ γ β α / (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2)) *
            sirEndemicI μ₂ μ₃ γ β α := by ring
      _ = (μ₂ + γ) * sirEndemicI μ₂ μ₃ γ β α := by rw [hcontact]
  ext
  · simp only [sirPlanarField_fst, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd,
      Prod.fst_zero, hfrac]
    linarith
  · simp only [sirPlanarField_snd, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd,
      Prod.snd_zero, hfrac]
    ring

/-- For $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$, the endemic equilibrium is distinct from the
disease-free equilibrium $(1, 0)$. -/
theorem sirEndemicEquilibrium_ne_sirDFE {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicEquilibrium μ₂ μ₃ γ β α ≠ sirDFE := by
  intro heq
  have hI := congrArg Prod.snd heq
  simp only [sirEndemicEquilibrium_snd, sirDFE_snd] at hI
  exact (sirEndemicI_pos hμ₃ hα hR₀).ne' hI

end Papers.arxiv_2304_12864

end
