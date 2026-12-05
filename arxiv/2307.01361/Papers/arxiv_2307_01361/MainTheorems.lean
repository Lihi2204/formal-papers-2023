module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_01361.Merging
public import Papers.arxiv_2307_01361.ParametricUpper
public import Papers.arxiv_2307_01361.QuadrupleDefs

import Mathlib.Analysis.Convex.Deriv
import Papers.arxiv_2307_01361.ParametricLower
import Papers.arxiv_2307_01361.Parametrization
import Papers.arxiv_2307_01361.SmoothApprox
import TauCeti.Analysis.Convex.FourPoint

/-!
# Main Parametric and Metric Quadruple Inequalities

This module completes the proof of the main parametric and metric quadruple inequalities from
Sections 1, 4, and Appendix B of Christof Schötz, *Quadruple Inequalities: Between
Cauchy--Schwarz and Triangle* (`arXiv:2307.01361`).

Combining the $c \le a$ and $a \le c$ branches of the $r$-elimination reduction with convexity of
$F_\tau(a, b, c, r, s)$ in $r$ and boundary maximization of $\ell_\tau(a, b, c, r, s)$ for
$r a - s c \le |a - c|$, we establish the parametric inequality
$\ell_\tau(a, b, c, r, s) \le 2 b \tau'(\max(r a - s c, |a - c|))$ on $\mathcal{S}_0^3$ and extend
it to $\mathcal{S}_0$ by smooth mollification. Via the three-point Euclidean cosine parametrization
and constant-shift invariance, we deduce the strengthened metric quadruple inequality for all
$L \ge 2$ and $\tau \in \mathcal{S}$, the main quadruple inequality for $L = 2$, the inclusion
$\mathcal{S} \subseteq \mathcal{T}$, and the sharp interval $L^*_\tau \in [1, 2]$ for nonconstant
$\tau \in \mathcal{S}$.

## Main declarations

* Elimination of $r$:
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mem_Icc_min`.
* Linear boundary equivalences for $r$ and $s$:
  `sub_le_sub_mul_iff_le_div`, `sub_le_sub_mul_iff_div_le`,
  `neg_sub_le_sub_mul_iff_le_div`, `neg_sub_le_sub_mul_iff_div_le`.
* Convexity and second derivative of $r \mapsto F_\tau(a, b, c, r, s)$:
  `IsZeroConvexConcaveDeriv.convexOn_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.convexOn_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.contDiffAt_two_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff_nonneg`.
* Maximization of $\ell_\tau$ for $r a - s c \le |a - c|$:
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_right`,
  `maxlhs_three_source_counterexample`, `not_maxlhs_three_source`.
* Main parametric inequality on $\mathcal{S}_0^3$ and $\mathcal{S}_0$:
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max`.
* Strengthened and main metric quadruple inequalities, $\mathcal{S} \subseteq \mathcal{T}$, and
  $L^*_\tau \in [1, 2]$:
  `quadruple_le_of_isConvexConcaveDeriv_of_two_le`,
  `quadruple_le_deriv_of_isConvexConcaveDeriv_of_two_le`,
  `quadruple_le_two_mul_of_isConvexConcaveDeriv`,
  `quadruple_le_two_mul_of_differentiableOn_Ici`,
  `IsCosqQuadruple.quadruple_le_two_mul`,
  `quadruple_le_two_mul_deriv_of_isConvexConcaveDeriv`,
  `isQuadrupleTransformationWith_two_of_isConvexConcaveDeriv`,
  `isQuadrupleTransformation_of_isConvexConcaveDeriv`,
  `convexConcaveDerivSet_subset_quadrupleTransformationSet`,
  `quadrupleConstant_le_two_of_isConvexConcaveDeriv`,
  `quadrupleConstant_mem_Icc_of_isConvexConcaveDeriv`,
  `quadruple_huberLoss_euclidean_example`.

## Source correspondence

* `\label{lmm:param:firstreduction}` (i) (`proof.tex:79–87`):
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mul_le`,
  `IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mem_Icc_min`. Part (ii)
  (`\label{lmm:param:firstreduction:b}`, `proof.tex:88–94`) is
  `IsZeroSmoothConvexConcaveDeriv.sub_sqrtComp_add_le_derivWithin` in
  `Papers.arxiv_2307_01361.ParametricLower`.
* `\label{lmm:srbound}` (`proof.tex:104–128`):
  `sub_le_sub_mul_iff_le_div`, `sub_le_sub_mul_iff_div_le`,
  `neg_sub_le_sub_mul_iff_le_div`, `neg_sub_le_sub_mul_iff_div_le`.
* `\label{lmm:ddr}` (`proof.tex:140–162`):
  `IsZeroConvexConcaveDeriv.convexOn_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.convexOn_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.contDiffAt_two_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff`,
  `IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff_nonneg`.
* `\label{lmm:maxlhs}` (`proof.tex:166–248`):
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_right`,
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_right`,
  `maxlhs_three_source_counterexample`, `not_maxlhs_three_source`.
* `\label{thm:main:param}` (`parametrization.tex:157–166`, proved in `proof.tex:250–291`):
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max`,
  `IsZeroConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max`.
* `\label{thm:strong}` (`parametrization.tex:173–203`):
  `quadruple_le_of_isConvexConcaveDeriv_of_two_le`,
  `quadruple_le_deriv_of_isConvexConcaveDeriv_of_two_le`.
* `\label{thm:main}` and consequences $\mathcal{S} \subseteq \mathcal{T}$, $L^*_\tau \in [1, 2]$
  (`intro.tex:71–107`, `parametrization.tex:205`):
  `quadruple_le_two_mul_of_isConvexConcaveDeriv`,
  `quadruple_le_two_mul_of_differentiableOn_Ici`,
  `IsCosqQuadruple.quadruple_le_two_mul`,
  `quadruple_le_two_mul_deriv_of_isConvexConcaveDeriv`,
  `isQuadrupleTransformationWith_two_of_isConvexConcaveDeriv`,
  `isQuadrupleTransformation_of_isConvexConcaveDeriv`,
  `convexConcaveDerivSet_subset_quadrupleTransformationSet`,
  `quadrupleConstant_le_two_of_isConvexConcaveDeriv` (holding for all $\tau \in \mathcal{S}$,
  including constants where $L^*_\tau = 0$), and
  `quadrupleConstant_mem_Icc_of_isConvexConcaveDeriv` (for nonconstant
  $\tau \in \mathcal{S}$, matching `\label{lmm:constLowerBoundOne}`).

## Formalization notes

* `\label{lmm:maxlhs}` (iii) (`proof.tex`, lines 181, 244, and 267):
  when evaluating $f(1) = \ell_\tau(a, b, c, 1, 2(a / c) - 1)$ (`proof.tex`, lines 228 and 244),
  the term $-\tau_{\sqrt{}}(a^2 - 2 a b + b^2) = -\tau_{\sqrt{}}((a - b)^2) = -\tau(|a - b|)$ is
  written as $-\tau_{\sqrt{}}(|a - b|)$ in lines 181, 244, and 267 (compare `\label{lmm:maxlhs}` (i)
  on line 171 and `\label{lmm:param:firstreduction}` (i) on line 85, both of which write
  $-\tau(|a - b|)$). The verbatim expression with $-\tau_{\sqrt{}}(|a - b|)$ can fail under all
  stated hypotheses with strictly positive radicands (witnessed by
  `maxlhs_three_source_counterexample` at $\tau(x) = x^2$, $a = 1 / 2$, $b = 1 / 4$, $c = 1$,
  $r = 1$, $s = 0$, where $\ell_\tau = 1 / 4 > 1 / 16$; negated universally in
  `not_maxlhs_three_source`). Formalized with $-\tau(|a - b|)$ as
  `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_right` and
  `IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_right`.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology

/-! ### Elimination of $r$ -/

/-- Unified $r$-eliminated parametric inequality in multiplication-cleared form: for
$\tau \in \mathcal{S}_0^3$, $a, b, c \ge 0$, and $s \in [-1, 1]$ satisfying $(s + 1) c \le 2 a$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le
  2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mul_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (-1) 1)
    (hsac : (s + 1) * c ≤ 2 * a) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  rcases le_total a c with hac | hca
  · exact hτ.param_abs_le_of_le_right ha hb hc hac hs hsac
  · have hhalf := hτ.param_abs_half_le_of_le ha hb hc hca hs
    have hasc : 0 ≤ a - s * c := by nlinarith [hs.2]
    have hmono := hτ.isConvexConcaveDeriv.monotoneOn_derivWithin
      (div_nonneg hasc zero_le_two) hasc (half_le_self hasc)
    exact hhalf.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

/-- Quotient-interval form of the $r$-eliminated parametric inequality: for
$\tau \in \mathcal{S}_0^3$, $a, b \ge 0$, $c > 0$, and
$s \in [-1, \min(1, 2 (a / c) - 1)]$,
$\tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le
  2 b \tau'(a - s c)$. -/
theorem IsZeroSmoothConvexConcaveDeriv.param_abs_le_of_mem_Icc_min {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hs : s ∈ Set.Icc (-1) (min 1 (2 * (a / c) - 1))) :
    τ a - τ c - τ |a - b| + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (a - s * c) := by
  have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hsdiv : s + 1 ≤ 2 * a / c := by
    have h := hs.2.trans (min_le_right _ _)
    linarith [mul_div_assoc' 2 a c]
  have hsac : (s + 1) * c ≤ 2 * a := (le_div_iff₀ hc).mp hsdiv
  exact hτ.param_abs_le_of_mul_le ha hb hc.le ⟨hs.1, hs1⟩ hsac

/-! ### Linear Boundary Equivalences for $r$ and $s$ -/

/-- For $c > 0$, the inequality $a - c \le r a - s c$ is equivalent to
$s \le (r - 1) (a / c) + 1$. -/
theorem sub_le_sub_mul_iff_le_div {a c r s : ℝ} (hc : 0 < c) :
    a - c ≤ r * a - s * c ↔ s ≤ (r - 1) * (a / c) + 1 := by
  rw [show (r - 1) * (a / c) + 1 = ((r - 1) * a + c) / c by field_simp, le_div_iff₀ hc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $a > 0$, the inequality $a - c \le r a - s c$ is equivalent to
$(s - 1) (c / a) + 1 \le r$. -/
theorem sub_le_sub_mul_iff_div_le {a c r s : ℝ} (ha : 0 < a) :
    a - c ≤ r * a - s * c ↔ (s - 1) * (c / a) + 1 ≤ r := by
  rw [show (s - 1) * (c / a) + 1 = ((s - 1) * c + a) / a by field_simp, div_le_iff₀ ha]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $c > 0$, the inequality $c - a \le r a - s c$ is equivalent to
$s \le (r + 1) (a / c) - 1$. -/
theorem neg_sub_le_sub_mul_iff_le_div {a c r s : ℝ} (hc : 0 < c) :
    c - a ≤ r * a - s * c ↔ s ≤ (r + 1) * (a / c) - 1 := by
  rw [show (r + 1) * (a / c) - 1 = ((r + 1) * a - c) / c by field_simp, le_div_iff₀ hc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $a > 0$, the inequality $c - a \le r a - s c$ is equivalent to
$(s + 1) (c / a) - 1 \le r$. -/
theorem neg_sub_le_sub_mul_iff_div_le {a c r s : ℝ} (ha : 0 < a) :
    c - a ≤ r * a - s * c ↔ (s + 1) * (c / a) - 1 ≤ r := by
  rw [show (s + 1) * (c / a) - 1 = ((s + 1) * c - a) / a by field_simp, div_le_iff₀ ha]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Convexity and Second Derivative of $r \mapsto F_\tau(a, b, c, r, s)$ -/

private lemma quad_radicand_nonneg {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr1 : r ≤ 1) :
    0 ≤ a ^ 2 - 2 * r * a * b + b ^ 2 := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  rw [show a ^ 2 - 2 * r * a * b + b ^ 2 = (a - b) ^ 2 + 2 * (1 - r) * a * b by ring]
  positivity

/-- For $\tau \in \mathcal{S}_0$ and $a, b \ge 0$, the function
$r \mapsto F_\tau(a, b, c, r, s)$ is convex on $\{r \in [-1, 1] \mid 0 \le r a - s c\}$. -/
theorem IsZeroConvexConcaveDeriv.convexOn_paramDiff {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ {r ∈ Set.Icc (-1) 1 | 0 ≤ r * a - s * c}
      (fun r ↦ paramDiff τ a b c r s) := by
  have hD : Convex ℝ {r ∈ Set.Icc (-1) 1 | 0 ≤ r * a - s * c} := by
    intro r₁ hr₁ r₂ hr₂ u v hu hv huv
    refine ⟨(convex_Icc (-1) 1) hr₁.1 hr₂.1 hu hv huv, ?_⟩
    simp only [smul_eq_mul]
    have hlin : (u * r₁ + v * r₂) * a - s * c =
        u * (r₁ * a - s * c) + v * (r₂ * a - s * c) := by
      calc (u * r₁ + v * r₂) * a - s * c
          = (u * r₁ + v * r₂) * a - (u + v) * (s * c) := by rw [huv, one_mul]
        _ = u * (r₁ * a - s * c) + v * (r₂ * a - s * c) := by ring
    rw [hlin]
    exact add_nonneg (mul_nonneg hu hr₁.2) (mul_nonneg hv hr₂.2)
  refine ⟨hD, fun r₁ hr₁ r₂ hr₂ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, paramDiff_apply, paramLHS_apply]
  have hq₁ : 0 ≤ a ^ 2 - 2 * r₁ * a * b + b ^ 2 := quad_radicand_nonneg ha hb hr₁.1.2
  have hq₂ : 0 ≤ a ^ 2 - 2 * r₂ * a * b + b ^ 2 := quad_radicand_nonneg ha hb hr₂.1.2
  have hq_comb : a ^ 2 - 2 * (u * r₁ + v * r₂) * a * b + b ^ 2 =
      u • (a ^ 2 - 2 * r₁ * a * b + b ^ 2) + v • (a ^ 2 - 2 * r₂ * a * b + b ^ 2) := by
    simp only [smul_eq_mul]
    calc a ^ 2 - 2 * (u * r₁ + v * r₂) * a * b + b ^ 2
        = (u + v) * (a ^ 2 + b ^ 2) - 2 * (u * r₁ + v * r₂) * a * b := by
            rw [huv, one_mul]; ring
      _ = u * (a ^ 2 - 2 * r₁ * a * b + b ^ 2) +
            v * (a ^ 2 - 2 * r₂ * a * b + b ^ 2) := by ring
  have hsq_conc := hτ.concaveOn_sqrtComp.2 hq₁ hq₂ hu hv huv
  rw [← hq_comb] at hsq_conc
  have hl_comb : (u * r₁ + v * r₂) * a - s * c =
      u • (r₁ * a - s * c) + v • (r₂ * a - s * c) := by
    simp only [smul_eq_mul]
    calc (u * r₁ + v * r₂) * a - s * c
        = (u * r₁ + v * r₂) * a - (u + v) * (s * c) := by rw [huv, one_mul]
      _ = u * (r₁ * a - s * c) + v * (r₂ * a - s * c) := by ring
  have hd_conc := hτ.isConvexConcaveDeriv.concaveOn_derivWithin.2 hr₁.2 hr₂.2 hu hv huv
  rw [← hl_comb] at hd_conc
  simp only [smul_eq_mul] at hsq_conc hd_conc
  have hd_mul := mul_le_mul_of_nonneg_left hd_conc (show 0 ≤ 2 * b by positivity)
  let C : ℝ := τ a - τ c + sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2)
  have hC : u * C + v * C = C := by
    calc u * C + v * C = (u + v) * C := by ring
      _ = C := by rw [huv, one_mul]
  dsimp only [C] at hC
  linarith

/-- Specialization of `IsZeroConvexConcaveDeriv.convexOn_paramDiff` to
$\tau \in \mathcal{S}_0^3$. -/
theorem IsZeroSmoothConvexConcaveDeriv.convexOn_paramDiff {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ConvexOn ℝ {r ∈ Set.Icc (-1) 1 | 0 ≤ r * a - s * c}
      (fun r ↦ paramDiff τ a b c r s) :=
  hτ.isZeroConvexConcaveDeriv.convexOn_paramDiff ha hb

private lemma hasDerivAt_quad_r (a b r : ℝ) :
    HasDerivAt (fun r' : ℝ ↦ a ^ 2 - 2 * r' * a * b + b ^ 2) (-2 * a * b) r := by
  have hlin : HasDerivAt (fun r' : ℝ ↦ 2 * r' * a * b) (2 * a * b) r := by
    simpa only [id_eq] using
      ((((hasDerivAt_id r).const_mul 2).mul_const a).mul_const b).congr_deriv (by ring)
  exact (((hasDerivAt_const r (a ^ 2)).sub hlin).add_const (b ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_aff_r (a c s r : ℝ) :
    HasDerivAt (fun r' : ℝ ↦ r' * a - s * c) a r := by
  simpa only [id_eq, one_mul, sub_zero] using
    ((hasDerivAt_id r).mul_const a).sub_const (s * c)

private lemma hasDerivAt_derivWithin_Ici_two {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (derivWithin τ (Set.Ici 0)) (iteratedDerivWithin 2 τ (Set.Ici 0) x) x := by
  have hdiff : DifferentiableOn ℝ (derivWithin τ (Set.Ici 0)) (Set.Ici 0) := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        (uniqueDiffOn_Ici 0)
  have hda : DifferentiableAt ℝ (derivWithin τ (Set.Ici 0)) x :=
    (hdiff x hx.le).differentiableAt (Ici_mem_nhds hx)
  have h := hda.hasDerivAt
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h
  have hi2 : iteratedDerivWithin 2 τ (Set.Ici 0) x =
      derivWithin (derivWithin τ (Set.Ici 0)) (Set.Ici 0) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  rwa [hi2]

private lemma hasDerivAt_iteratedDerivWithin_Ici_three {τ : ℝ → ℝ}
    (hτ : IsSmoothConvexConcaveDeriv 3 τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDerivWithin 2 τ (Set.Ici 0))
      (iteratedDerivWithin 3 τ (Set.Ici 0) x) x := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) :=
    hτ.contDiffOn.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num)
      (uniqueDiffOn_Ici 0)
  have hda : DifferentiableAt ℝ (iteratedDerivWithin 2 τ (Set.Ici 0)) x :=
    (hdiff x hx.le).differentiableAt (Ici_mem_nhds hx)
  have h := hda.hasDerivAt
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h
  have hi3 : iteratedDerivWithin 3 τ (Set.Ici 0) x =
      derivWithin (iteratedDerivWithin 2 τ (Set.Ici 0)) (Set.Ici 0) x := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDerivWithin_succ]
  rwa [hi3]

private lemma hasDerivAt_deriv_sqrtComp_pos {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 2 τ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (sqrtComp τ)) (iteratedDeriv 2 (sqrtComp τ) x) x := by
  have hdwa : DifferentiableWithinAt ℝ (derivWithin (sqrtComp τ) (Set.Ioi 0)) (Set.Ioi 0) x := by
    simpa only [iteratedDerivWithin_one] using
      hτ.contDiffOn_two_sqrtComp.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
        isOpen_Ioi.uniqueDiffOn x hx
  have hda : DifferentiableAt ℝ (deriv (sqrtComp τ)) x := by
    refine (hdwa.differentiableAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (derivWithin_of_mem_nhds (Ioi_mem_nhds hz)).symm
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact hda.hasDerivAt

private lemma contDiffAt_comp_eval {f g : ℝ → ℝ} {k : WithTop ℕ∞} {x y : ℝ}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g y) (hy : f x = y) :
    ContDiffAt ℝ k (fun z ↦ g (f z)) x := by
  rw [← hy] at hg
  exact ContDiffAt.comp x hg hf

private lemma hasDerivAt_comp_eval {f g : ℝ → ℝ} {x y f' g' : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' y) (hy : f x = y) :
    HasDerivAt (fun z ↦ g (f z)) (g' * f') x := by
  rw [← hy] at hg
  exact hg.comp x hf

/-- For $\tau \in \mathcal{S}_0^3$, the function $r' \mapsto F_\tau(a, b, c, r', s)$ is $C^2$ at
any $r$ where $a^2 - 2 r a b + b^2 > 0$ and $r a - s c > 0$. -/
theorem IsZeroSmoothConvexConcaveDeriv.contDiffAt_two_paramDiff {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (hq : 0 < a ^ 2 - 2 * r * a * b + b ^ 2) (hrasc : 0 < r * a - s * c) :
    ContDiffAt ℝ 2 (fun r' ↦ paramDiff τ a b c r' s) r := by
  have hτ2 : IsZeroSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hsq_cd : ContDiffAt ℝ 2 (sqrtComp τ) (a ^ 2 - 2 * r * a * b + b ^ 2) :=
    (hτ2.contDiffOn_two_sqrtComp _ hq).contDiffAt (Ioi_mem_nhds hq)
  have hq_cd : ContDiffAt ℝ 2 (fun r' : ℝ ↦ a ^ 2 - 2 * r' * a * b + b ^ 2) r := by fun_prop
  have hg₁ := contDiffAt_comp_eval hq_cd hsq_cd rfl
  have h21 : (2 : WithTop ℕ∞) + 1 ≤ ((3 : ℕ∞) : WithTop ℕ∞) := by decide
  have hd_on : ContDiffOn ℝ 2 (derivWithin τ (Set.Ici 0)) (Set.Ici 0) :=
    hτ.contDiffOn.derivWithin (uniqueDiffOn_Ici 0) h21
  have hd_cd : ContDiffAt ℝ 2 (derivWithin τ (Set.Ici 0)) (r * a - s * c) :=
    (hd_on _ hrasc.le).contDiffAt (Ici_mem_nhds hrasc)
  have hl_cd : ContDiffAt ℝ 2 (fun r' : ℝ ↦ r' * a - s * c) r := by fun_prop
  have hg₂ := contDiffAt_comp_eval hl_cd hd_cd rfl
  have hconst1 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ τ a - τ c) r := contDiffAt_const
  have hconst2 : ContDiffAt ℝ 2 (fun _ : ℝ ↦ sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2)) r :=
    contDiffAt_const
  have hsum := ((hconst1.sub hg₁).add hconst2).sub ((contDiffAt_const (c := 2 * b)).mul hg₂)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun r' ↦ by
    simp only [paramDiff_apply, paramLHS_apply])

/-- Explicit second-derivative formula for $r' \mapsto F_\tau(a, b, c, r', s)$ when
$\tau \in \mathcal{S}_0^3$, $a^2 - 2 r a b + b^2 > 0$, and $r a - s c > 0$. -/
theorem IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (hq : 0 < a ^ 2 - 2 * r * a * b + b ^ 2) (hrasc : 0 < r * a - s * c) :
    iteratedDeriv 2 (fun r' ↦ paramDiff τ a b c r' s) r =
      -4 * a ^ 2 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (a ^ 2 - 2 * r * a * b + b ^ 2) -
        2 * a ^ 2 * b * iteratedDerivWithin 3 τ (Set.Ici 0) (r * a - s * c) := by
  have hτ2 : IsZeroSmoothConvexConcaveDeriv 2 τ := hτ.of_le (by norm_num)
  have hs3 : IsSmoothConvexConcaveDeriv 3 τ := hτ.isSmoothConvexConcaveDeriv
  have hs2 : IsSmoothConvexConcaveDeriv 2 τ := hs3.of_le (by norm_num)
  have hq_cont : Continuous (fun r' : ℝ ↦ a ^ 2 - 2 * r' * a * b + b ^ 2) := by fun_prop
  have hl_cont : Continuous (fun r' : ℝ ↦ r' * a - s * c) := by fun_prop
  have hq_ev : ∀ᶠ r' in 𝓝 r, 0 < a ^ 2 - 2 * r' * a * b + b ^ 2 :=
    hq_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hq)
  have hl_ev : ∀ᶠ r' in 𝓝 r, 0 < r' * a - s * c :=
    hl_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hrasc)
  have hderiv1 : deriv (fun r' ↦ paramDiff τ a b c r' s) =ᶠ[𝓝 r]
      fun r' ↦ 2 * a * b * deriv (sqrtComp τ) (a ^ 2 - 2 * r' * a * b + b ^ 2) -
        2 * a * b * iteratedDerivWithin 2 τ (Set.Ici 0) (r' * a - s * c) := by
    filter_upwards [hq_ev, hl_ev] with r' hq' hl'
    have hd_sq := hasDerivAt_comp_eval (hasDerivAt_quad_r a b r')
      (hτ.isZeroConvexConcaveDeriv.differentiableAt_sqrtComp hq').hasDerivAt rfl
    have hd_dw := hasDerivAt_comp_eval (hasDerivAt_aff_r a c s r')
      (hasDerivAt_derivWithin_Ici_two hs2 hl') rfl
    have hfull : HasDerivAt
        (fun z ↦ τ a - τ c - sqrtComp τ (a ^ 2 - 2 * z * a * b + b ^ 2) +
          sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
          2 * b * derivWithin τ (Set.Ici 0) (z * a - s * c))
        (2 * a * b * deriv (sqrtComp τ) (a ^ 2 - 2 * r' * a * b + b ^ 2) -
          2 * a * b * iteratedDerivWithin 2 τ (Set.Ici 0) (r' * a - s * c)) r' :=
      ((((hasDerivAt_const r' (τ a - τ c)).sub hd_sq).add_const
        (sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2))).sub (hd_dw.const_mul (2 * b))).congr_deriv
        (by ring)
    have hcongr : (fun z ↦ paramDiff τ a b c z s) =
        fun z ↦ τ a - τ c - sqrtComp τ (a ^ 2 - 2 * z * a * b + b ^ 2) +
          sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) -
          2 * b * derivWithin τ (Set.Ici 0) (z * a - s * c) := by
      ext z
      simp only [paramDiff_apply, paramLHS_apply]
    rw [hcongr]
    exact hfull.deriv
  have hd2_sq : HasDerivAt
      (fun r' ↦ 2 * a * b * deriv (sqrtComp τ) (a ^ 2 - 2 * r' * a * b + b ^ 2))
      (-4 * a ^ 2 * b ^ 2 * iteratedDeriv 2 (sqrtComp τ) (a ^ 2 - 2 * r * a * b + b ^ 2)) r :=
    ((hasDerivAt_comp_eval (hasDerivAt_quad_r a b r)
      (hasDerivAt_deriv_sqrtComp_pos hτ2 hq) rfl).const_mul (2 * a * b)).congr_deriv (by ring)
  have hd2_dw : HasDerivAt
      (fun r' ↦ 2 * a * b * iteratedDerivWithin 2 τ (Set.Ici 0) (r' * a - s * c))
      (2 * a ^ 2 * b * iteratedDerivWithin 3 τ (Set.Ici 0) (r * a - s * c)) r :=
    ((hasDerivAt_comp_eval (hasDerivAt_aff_r a c s r)
      (hasDerivAt_iteratedDerivWithin_Ici_three hs3 hrasc) rfl).const_mul
      (2 * a * b)).congr_deriv (by ring)
  have hi2 : iteratedDeriv 2 (fun r' ↦ paramDiff τ a b c r' s) r =
      deriv (deriv (fun r' ↦ paramDiff τ a b c r' s)) r := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hi2, hderiv1.deriv_eq]
  exact (hd2_sq.sub hd2_dw).deriv

/-- Nonnegativity of $\partial_r^2 F_\tau(a, b, c, r, s)$ for $\tau \in \mathcal{S}_0^3$, $b \ge 0$,
$a^2 - 2 r a b + b^2 > 0$, and $r a - s c > 0$. -/
theorem IsZeroSmoothConvexConcaveDeriv.iteratedDeriv_two_paramDiff_nonneg {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (hb : 0 ≤ b) (hq : 0 < a ^ 2 - 2 * r * a * b + b ^ 2) (hrasc : 0 < r * a - s * c) :
    0 ≤ iteratedDeriv 2 (fun r' ↦ paramDiff τ a b c r' s) r := by
  rw [hτ.iteratedDeriv_two_paramDiff hq hrasc]
  have h1 : iteratedDeriv 2 (sqrtComp τ) (a ^ 2 - 2 * r * a * b + b ^ 2) ≤ 0 :=
    (hτ.of_le (by norm_num)).iteratedDeriv_two_sqrtComp_nonpos hq
  have h2 : iteratedDerivWithin 3 τ (Set.Ici 0) (r * a - s * c) ≤ 0 :=
    hτ.isSmoothConvexConcaveDeriv.iteratedDerivWithin_three_nonpos hrasc.le
  have hc1 : 0 ≤ 4 * a ^ 2 * b ^ 2 := by positivity
  have hc2 : 0 ≤ 2 * a ^ 2 * b := by positivity
  nlinarith

/-! ### Maximizing $\ell_\tau$ for $r a - s c \le |a - c|$ -/

private lemma sub_le_sub_of_concaveOn_Ici {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    {x y d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    f (y + d) - f y ≤ f (x + d) - f x := by
  have h := TauCeti.add_le_add_of_convexOn_of_add_eq hf.neg
    (a := x + d) (b := y) (c := x) (d := y + d)
    hx (show 0 ≤ y + d by linarith) (by linarith) (by linarith) (by ring)
  simp only [Pi.neg_apply] at h
  linarith

/-- Boundary upper bound on $\ell_\tau$ for $\tau \in \mathcal{S}_0$ when $r a - s c \le |a - c|$,
$c \le a$, and $a^2 \le c^2 + 2 a b - 2 c b$:
$\ell_\tau(a, b, c, r, s) \le \tau(a) - \tau(c) - \tau(|a - b|) + \tau(|c - b|)$. -/
theorem IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hca : c ≤ a)
    (hsq : a ^ 2 ≤ c ^ 2 + 2 * a * b - 2 * c * b) :
    paramLHS τ a b c r s ≤ τ a - τ c - τ |a - b| + τ |c - b| := by
  rw [abs_of_nonneg (sub_nonneg.mpr hca)] at hrasc
  rw [paramLHS_apply, ← sqrtComp_sq τ (a - b), ← sqrtComp_sq τ (c - b)]
  let y : ℝ := a ^ 2 - 2 * r * a * b + b ^ 2
  let d : ℝ := c ^ 2 + 2 * a * b - 2 * c * b - a ^ 2
  have hxy : (a - b) ^ 2 ≤ y := by
    dsimp [y]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) ha) hb]
  have hconc := sub_le_sub_of_concaveOn_Ici hτ.concaveOn_sqrtComp (sq_nonneg (a - b)) hxy
    (sub_nonneg.mpr hsq)
  have hqc_le : c ^ 2 - 2 * s * c * b + b ^ 2 ≤ y + d := by
    dsimp [y, d]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hrasc)]
  have hmono := hτ.monotoneOn_sqrtComp (quad_radicand_nonneg hc hb hs.2)
    ((quad_radicand_nonneg hc hb hs.2).trans hqc_le) hqc_le
  rw [show (a - b) ^ 2 + d = (c - b) ^ 2 by dsimp [d]; ring] at hconc
  linarith

/-- Specialization of `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le` to
$\tau \in \mathcal{S}_0^3$. -/
theorem IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hca : c ≤ a)
    (hsq : a ^ 2 ≤ c ^ 2 + 2 * a * b - 2 * c * b) :
    paramLHS τ a b c r s ≤ τ a - τ c - τ |a - b| + τ |c - b| :=
  hτ.isZeroConvexConcaveDeriv.paramLHS_le_of_le_of_sq_le ha hb hc hr hs hrasc hca hsq

/-- Boundary upper bound on $\ell_\tau$ for $\tau \in \mathcal{S}_0$ when $r a - s c \le |a - c|$,
$c \le a$, and $c^2 + 2 a b - 2 c b \le a^2$:
$\ell_\tau(a, b, c, r, s) \le
  \tau(a) - \tau(c) - \tau_{\sqrt{}}((a - b)^2 + 4 c b) + \tau(c + b)$. -/
theorem IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hca : c ≤ a)
    (hsq : c ^ 2 + 2 * a * b - 2 * c * b ≤ a ^ 2) :
    paramLHS τ a b c r s ≤
      τ a - τ c - sqrtComp τ ((a - b) ^ 2 + 4 * c * b) + τ (c + b) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hca)] at hrasc
  rw [paramLHS_apply, ← sqrtComp_sq_of_nonneg τ (add_nonneg hc hb)]
  let x : ℝ := c ^ 2 - 2 * s * c * b + b ^ 2
  let d : ℝ := a ^ 2 - (c ^ 2 + 2 * a * b - 2 * c * b)
  have hx_nn : 0 ≤ x := quad_radicand_nonneg hc hb hs.2
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hsq
  have hxy : x ≤ (c + b) ^ 2 := by
    dsimp [x]; nlinarith [mul_nonneg (mul_nonneg (by linarith [hs.1] : 0 ≤ 1 + s) hc) hb]
  have hconc := sub_le_sub_of_concaveOn_Ici hτ.concaveOn_sqrtComp hx_nn hxy hd_nn
  have hxd_le : x + d ≤ a ^ 2 - 2 * r * a * b + b ^ 2 := by
    dsimp [x, d]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hrasc)]
  have hmono := hτ.monotoneOn_sqrtComp (add_nonneg hx_nn hd_nn)
    (quad_radicand_nonneg ha hb hr.2) hxd_le
  rw [show (c + b) ^ 2 + d = (a - b) ^ 2 + 4 * c * b by dsimp [d]; ring] at hconc
  linarith

/-- Specialization of `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq` to
$\tau \in \mathcal{S}_0^3$. -/
theorem IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hca : c ≤ a)
    (hsq : c ^ 2 + 2 * a * b - 2 * c * b ≤ a ^ 2) :
    paramLHS τ a b c r s ≤
      τ a - τ c - sqrtComp τ ((a - b) ^ 2 + 4 * c * b) + τ (c + b) :=
  hτ.isZeroConvexConcaveDeriv.paramLHS_le_of_le_of_le_sq ha hb hc hr hs hrasc hca hsq

/-- Boundary upper bound on $\ell_\tau$ for $\tau \in \mathcal{S}_0$ when $r a - s c \le |a - c|$
and $a \le c$:
$\ell_\tau(a, b, c, r, s) \le
  \tau(a) - \tau(c) - \tau(|a - b|) + \tau_{\sqrt{}}((c + b)^2 - 4 a b)$. -/
theorem IsZeroConvexConcaveDeriv.paramLHS_le_of_le_right {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hac : a ≤ c) :
    paramLHS τ a b c r s ≤
      τ a - τ c - τ |a - b| + sqrtComp τ ((c + b) ^ 2 - 4 * a * b) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hac), neg_sub] at hrasc
  rw [paramLHS_apply, ← sqrtComp_sq τ (a - b)]
  let y : ℝ := a ^ 2 - 2 * r * a * b + b ^ 2
  let d : ℝ := (c - a) * (c + a + 2 * b)
  have hd_nn : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hac) (by positivity)
  have hxy : (a - b) ^ 2 ≤ y := by
    dsimp [y]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) ha) hb]
  have hconc := sub_le_sub_of_concaveOn_Ici hτ.concaveOn_sqrtComp (sq_nonneg (a - b)) hxy hd_nn
  have hqc_le : c ^ 2 - 2 * s * c * b + b ^ 2 ≤ y + d := by
    dsimp [y, d]; nlinarith [mul_nonneg hb (sub_nonneg.mpr hrasc)]
  have hmono := hτ.monotoneOn_sqrtComp (quad_radicand_nonneg hc hb hs.2)
    ((quad_radicand_nonneg hc hb hs.2).trans hqc_le) hqc_le
  rw [show (a - b) ^ 2 + d = (c + b) ^ 2 - 4 * a * b by dsimp [d]; ring] at hconc
  linarith

/-- Specialization of `IsZeroConvexConcaveDeriv.paramLHS_le_of_le_right` to
$\tau \in \mathcal{S}_0^3$. -/
theorem IsZeroSmoothConvexConcaveDeriv.paramLHS_le_of_le_right {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) (hac : a ≤ c) :
    paramLHS τ a b c r s ≤
      τ a - τ c - τ |a - b| + sqrtComp τ ((c + b) ^ 2 - 4 * a * b) :=
  hτ.isZeroConvexConcaveDeriv.paramLHS_le_of_le_right ha hb hc hr hs hrasc hac

/-- Explicit counterexample to the unadjusted upper bound with `sqrtComp τ |a - b|` in place of
`τ |a - b|`: for `τ(x) = x ^ 2`, `a = 1 / 2`, `b = 1 / 4`, `c = 1`, `r = 1`, and `s = 0`, all
hypotheses hold with strictly positive radicands, yet `paramLHS = 1 / 4` exceeds `1 / 16`. -/
theorem maxlhs_three_source_counterexample :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ x ^ 2) ∧
      (0 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) ≤ 1 / 4 ∧ (0 : ℝ) ≤ 1 ∧
      (1 : ℝ) ∈ Set.Icc (-1) 1 ∧ (0 : ℝ) ∈ Set.Icc (-1) 1 ∧
      (1 : ℝ) * (1 / 2) - 0 * 1 ≤ |1 / 2 - 1| ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (0 : ℝ) < |(1 / 2 : ℝ) - 1 / 4| ∧
      (0 : ℝ) < (1 + (1 / 4 : ℝ)) ^ 2 - 4 * (1 / 2) * (1 / 4) ∧
      paramLHS (fun x : ℝ ↦ x ^ 2) (1 / 2) (1 / 4) 1 1 0 >
        (1 / 2 : ℝ) ^ 2 - (1 : ℝ) ^ 2 -
          sqrtComp (fun x : ℝ ↦ x ^ 2) |(1 / 2 : ℝ) - 1 / 4| +
          sqrtComp (fun x : ℝ ↦ x ^ 2) ((1 + 1 / 4) ^ 2 - 4 * (1 / 2) * (1 / 4)) := by
  refine ⟨isZeroSmoothConvexConcaveDeriv_sq, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rw [paramLHS_apply, sqrtComp_apply, sqrtComp_apply, sqrtComp_apply, sqrtComp_apply,
    show |(1 / 2 : ℝ) - 1 / 4| = 1 / 4 by norm_num,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Negation of the universal upper bound with `sqrtComp τ |a - b|` in place of `τ |a - b|` in the
$a \le c$ regime. -/
theorem not_maxlhs_three_source :
    ¬ ∀ (τ : ℝ → ℝ) (a b c r s : ℝ),
        IsZeroSmoothConvexConcaveDeriv 3 τ →
        0 ≤ a → 0 ≤ b → 0 ≤ c →
        r ∈ Set.Icc (-1) 1 → s ∈ Set.Icc (-1) 1 →
        r * a - s * c ≤ |a - c| → a ≤ c →
        paramLHS τ a b c r s ≤
          τ a - τ c - sqrtComp τ |a - b| + sqrtComp τ ((c + b) ^ 2 - 4 * a * b) := by
  intro hforall
  obtain ⟨hsq, ha, hb, hc, hr, hs, hrasc, hac, _, _, hgt⟩ := maxlhs_three_source_counterexample
  have hle := hforall (fun x : ℝ ↦ x ^ 2) (1 / 2) (1 / 4) 1 1 0
    (hsq.of_le (by norm_num)) ha hb hc hr hs hrasc hac
  linarith

/-! ### Main Parametric Inequality on $\mathcal{S}_0^3$ and $\mathcal{S}_0$ -/

private lemma paramLHS_le_of_le_abs {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1)
    (hrasc : r * a - s * c ≤ |a - c|) :
    paramLHS τ a b c r s ≤ 2 * b * derivWithin τ (Set.Ici 0) |a - c| := by
  rcases le_total c a with hca | hac
  · have habs : |a - c| = a - c := abs_of_nonneg (sub_nonneg.mpr hca)
    rw [habs]
    rcases le_total (a ^ 2) (c ^ 2 + 2 * a * b - 2 * c * b) with hsq_le | hsq_ge
    · have hmax := hτ.paramLHS_le_of_le_of_sq_le ha hb hc hr hs hrasc hca hsq_le
      have hred := hτ.param_abs_le_of_mul_le ha hb hc (s := 1) ⟨by norm_num, le_rfl⟩ (by linarith)
      rw [show c ^ 2 - 2 * 1 * c * b + b ^ 2 = (c - b) ^ 2 by ring, sqrtComp_sq, one_mul] at hred
      exact hmax.trans hred
    · exact (hτ.paramLHS_le_of_le_of_le_sq ha hb hc hr hs hrasc hca hsq_ge).trans
        (hτ.sub_sqrtComp_add_le_derivWithin ha hb hc hca)
  · have habs : |a - c| = c - a := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hac)]
    rw [habs]
    have hmax := hτ.paramLHS_le_of_le_right ha hb hc hr hs hrasc hac
    rcases hc.eq_or_lt with rfl | hc_pos
    · have ha0 : a = 0 := le_antisymm hac ha
      rw [ha0] at hmax ⊢
      have h0 : τ 0 - τ 0 - τ |0 - b| + sqrtComp τ ((0 + b) ^ 2 - 4 * 0 * b) = 0 := by
        rw [show (0 + b) ^ 2 - 4 * 0 * b = (0 - b) ^ 2 by ring, sqrtComp_sq]; ring
      rw [h0] at hmax
      exact hmax.trans (mul_nonneg (by positivity) (hτ.isConvexConcaveDeriv.derivWithin_nonneg
        (by norm_num)))
    · let s' : ℝ := 2 * (a / c) - 1
      have hs'_mem : s' ∈ Set.Icc (-1) 1 := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ 2 * (a / c) := by positivity
          dsimp [s']; linarith
        · have : a / c ≤ 1 := (div_le_one hc_pos).mpr hac
          dsimp [s']; linarith
      have hs'c : s' * c = 2 * a - c := by dsimp [s']; field_simp [hc_pos.ne']
      have hs'ac : (s' + 1) * c ≤ 2 * a := by linarith
      have hred := hτ.param_abs_le_of_mul_le ha hb hc_pos.le hs'_mem hs'ac
      have hq_eq : c ^ 2 - 2 * s' * c * b + b ^ 2 = (c + b) ^ 2 - 4 * a * b := by
        calc c ^ 2 - 2 * s' * c * b + b ^ 2
            = c ^ 2 - 2 * (s' * c) * b + b ^ 2 := by ring
          _ = c ^ 2 - 2 * (2 * a - c) * b + b ^ 2 := by rw [hs'c]
          _ = (c + b) ^ 2 - 4 * a * b := by ring
      rw [hq_eq, show a - s' * c = c - a by linarith] at hred
      exact hmax.trans hred

/-- Main parametric quadruple inequality on $\mathcal{S}_0^3$: for $\tau \in \mathcal{S}_0^3$,
$a, b, c \ge 0$, and $r, s \in [-1, 1]$,
$\tau(a) - \tau(c) - \tau_{\sqrt{}}(a^2 - 2 r a b + b^2) +
  \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(\max(r a - s c, |a - c|))$. -/
theorem IsZeroSmoothConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max {τ : ℝ → ℝ}
    (hτ : IsZeroSmoothConvexConcaveDeriv 3 τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1) :
    τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
        sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (max (r * a - s * c) |a - c|) := by
  rw [← paramLHS_apply]
  rcases le_total (r * a - s * c) |a - c| with hle | hge
  · rw [max_eq_right hle]
    exact paramLHS_le_of_le_abs hτ ha hb hc hr hs hle
  · rcases ha.eq_or_lt with rfl | ha_pos
    · have hle0 : r * 0 - s * c ≤ |0 - c| := by
        rw [zero_sub, abs_neg, abs_of_nonneg hc, mul_zero, zero_sub]
        nlinarith [hs.1]
      rw [max_eq_right hle0]
      exact paramLHS_le_of_le_abs hτ le_rfl hb hc hr hs hle0
    · rw [max_eq_left hge]
      let r₀ : ℝ := (|a - c| + s * c) / a
      have hr₀_mul : r₀ * a - s * c = |a - c| := by
        dsimp [r₀]; rw [div_mul_cancel₀ _ ha_pos.ne']; ring
      have hr₀_le_r : r₀ ≤ r := (div_le_iff₀ ha_pos).mpr (by linarith)
      have hr₀_ge : -1 ≤ r₀ := by
        rw [le_div_iff₀ ha_pos]
        have h1 : c - a ≤ |a - c| := by
          simpa only [neg_sub] using neg_le_abs (a - c)
        have h2 : -c ≤ s * c := by nlinarith [hs.1]
        linarith
      have hr₀_mem : r₀ ∈ Set.Icc (-1) 1 := ⟨hr₀_ge, hr₀_le_r.trans hr.2⟩
      have hF_r₀ : paramDiff τ a b c r₀ s ≤ 0 := by
        rw [paramDiff_apply, hr₀_mul, sub_nonpos]
        exact paramLHS_le_of_le_abs hτ ha_pos.le hb hc hr₀_mem hs (by linarith)
      have hsac : (s + 1) * c ≤ 2 * a := by
        have h1 : c - a ≤ |a - c| := by
          simpa only [neg_sub] using neg_le_abs (a - c)
        have h2 : r * a ≤ a := by nlinarith [hr.2]
        linarith
      have hF_one : paramDiff τ a b c 1 s ≤ 0 := by
        rw [paramDiff_apply, paramLHS_apply,
          show a ^ 2 - 2 * 1 * a * b + b ^ 2 = (a - b) ^ 2 by ring, sqrtComp_sq, one_mul,
          sub_nonpos]
        exact hτ.param_abs_le_of_mul_le ha_pos.le hb hc hs hsac
      rcases (hr₀_le_r.trans hr.2).eq_or_lt with hr₀_eq | hr₀_lt
      · have hr_eq : r = 1 := le_antisymm hr.2 (hr₀_eq ▸ hr₀_le_r)
        rw [hr_eq]
        rw [paramDiff_apply, sub_nonpos] at hF_one
        exact hF_one
      · let u : ℝ := (1 - r) / (1 - r₀)
        let v : ℝ := (r - r₀) / (1 - r₀)
        have hden : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
        have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hr.2) hden.le
        have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hr₀_le_r) hden.le
        have huv : u + v = 1 := by dsimp [u, v]; field_simp [hden.ne']; ring
        have hr_comb : u • r₀ + v • (1 : ℝ) = r := by
          simp only [smul_eq_mul]; dsimp [u, v]; field_simp [hden.ne']; ring
        have hr₀_D : r₀ ∈ {r' ∈ Set.Icc (-1) 1 | 0 ≤ r' * a - s * c} :=
          ⟨hr₀_mem, by rw [hr₀_mul]; exact abs_nonneg _⟩
        have h1_D : (1 : ℝ) ∈ {r' ∈ Set.Icc (-1) 1 | 0 ≤ r' * a - s * c} :=
          ⟨⟨by norm_num, le_rfl⟩, by nlinarith [abs_nonneg (a - c), hr.2]⟩
        have hconv := (hτ.convexOn_paramDiff ha_pos.le hb).2 hr₀_D h1_D hu hv huv
        rw [hr_comb] at hconv
        simp only [smul_eq_mul] at hconv
        have hF_r : paramDiff τ a b c r s ≤ 0 := by nlinarith
        rwa [paramDiff_apply, sub_nonpos] at hF_r

/-- Extension of the main parametric quadruple inequality to all $\tau \in \mathcal{S}_0$ via
smooth mollification: for $\tau \in \mathcal{S}_0$, $a, b, c \ge 0$, and $r, s \in [-1, 1]$,
$\tau(a) - \tau(c) - \tau_{\sqrt{}}(a^2 - 2 r a b + b^2) +
  \tau_{\sqrt{}}(c^2 - 2 s c b + b^2) \le 2 b \tau'(\max(r a - s c, |a - c|))$. -/
theorem IsZeroConvexConcaveDeriv.paramLHS_le_two_mul_derivWithin_max {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) {a b c r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1) 1) (hs : s ∈ Set.Icc (-1) 1) :
    τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
        sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) ≤
      2 * b * derivWithin τ (Set.Ici 0) (max (r * a - s * c) |a - c|) := by
  obtain ⟨τseq, hsmooth, hlim, hdlim⟩ := hτ.exists_smooth_tendsto
  have hlhs_tend : Tendsto
      (fun n ↦ τseq n a - τseq n c - sqrtComp (τseq n) (a ^ 2 - 2 * r * a * b + b ^ 2) +
        sqrtComp (τseq n) (c ^ 2 - 2 * s * c * b + b ^ 2))
      atTop (𝓝 (τ a - τ c - sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) +
        sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2))) := by
    simp only [sqrtComp_apply]
    exact (((hlim a ha).sub (hlim c hc)).sub (hlim _ (Real.sqrt_nonneg _))).add
      (hlim _ (Real.sqrt_nonneg _))
  have hrhs_tend : Tendsto
      (fun n ↦ 2 * b * derivWithin (τseq n) (Set.Ici 0) (max (r * a - s * c) |a - c|))
      atTop (𝓝 (2 * b * derivWithin τ (Set.Ici 0) (max (r * a - s * c) |a - c|))) :=
    tendsto_const_nhds.mul (hdlim _ ((abs_nonneg _).trans (le_max_right _ _)))
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall fun n ↦ ?_)
  exact ((hsmooth n).of_le (by norm_num)).paramLHS_le_two_mul_derivWithin_max ha hb hc hr hs

/-! ### Strengthened and Main Metric Quadruple Inequalities, $\mathcal{S} \subseteq \mathcal{T}$,
and $L^*_\tau \in [1, 2]$ -/

private lemma quadruple_le_of_isZeroConvexConcaveDeriv_of_two_le {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : Q) {L : ℝ} (hL : 2 ≤ L)
    (hquad : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      L * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      L * dist q p * derivWithin τ (Set.Ici 0) (dist y z) := by
  let a : ℝ := dist z p
  let b : ℝ := dist q p
  let c : ℝ := dist y p
  obtain ⟨r, hr, hzq_sq⟩ := three_point_parametrization z q p
  obtain ⟨s, hs, hyq_sq⟩ := three_point_parametrization y q p
  have hparam := hτ.paramLHS_le_two_mul_derivWithin_max (a := a) (b := b) (c := c)
    dist_nonneg dist_nonneg dist_nonneg hr hs
  have hzq_eq : sqrtComp τ (a ^ 2 - 2 * r * a * b + b ^ 2) = τ (dist z q) := by
    rw [show a ^ 2 - 2 * r * a * b + b ^ 2 = dist z q ^ 2 by dsimp [a, b]; linarith,
      sqrtComp_sq_of_nonneg τ dist_nonneg]
  have hyq_eq : sqrtComp τ (c ^ 2 - 2 * s * c * b + b ^ 2) = τ (dist y q) := by
    rw [show c ^ 2 - 2 * s * c * b + b ^ 2 = dist y q ^ 2 by dsimp [b, c]; linarith,
      sqrtComp_sq_of_nonneg τ dist_nonneg]
  rw [hzq_eq, hyq_eq] at hparam
  have hlhs_eq : τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) =
      τ a - τ c - τ (dist z q) + τ (dist y q) := by dsimp [a, c]; ring
  rw [hlhs_eq]
  rcases (dist_nonneg (x := q) (y := p)).eq_or_lt with hb0 | hb_pos
  · have hb0' : b = 0 := hb0.symm
    rw [hb0'] at hparam
    rw [← hb0]
    simpa only [mul_zero, zero_mul] using hparam
  · change 0 < b at hb_pos
    have hsq_id : 2 * b * (r * a - s * c) =
        dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 := by
      dsimp [a, b, c]; linarith
    have hrasc_le : r * a - s * c ≤ L / 2 * dist y z := by
      rw [← mul_le_mul_iff_right₀ (show 0 < 2 * b by positivity)]
      calc 2 * b * (r * a - s * c)
          = dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 := hsq_id
        _ ≤ L * b * dist y z := hquad
        _ = 2 * b * (L / 2 * dist y z) := by ring
    have habs_le : |a - c| ≤ L / 2 * dist y z := by
      have ht1 : dist z p ≤ dist z y + dist y p := dist_triangle z y p
      have ht2 : dist y p ≤ dist y z + dist z p := dist_triangle y z p
      rw [dist_comm z y] at ht1
      have h1 : |a - c| ≤ dist y z := abs_sub_le_iff.mpr ⟨by dsimp [a, c]; linarith,
        by dsimp [a, c]; linarith⟩
      have h2 : dist y z ≤ L / 2 * dist y z := by
        have : 1 ≤ L / 2 := by linarith
        nlinarith [dist_nonneg (x := y) (y := z)]
      exact h1.trans h2
    have hmax_le : max (r * a - s * c) |a - c| ≤ L / 2 * dist y z := max_le hrasc_le habs_le
    have hmono := hτ.isConvexConcaveDeriv.monotoneOn_derivWithin
      ((abs_nonneg _).trans (le_max_right _ _))
      (mul_nonneg (by positivity) (dist_nonneg (x := y) (y := z))) hmax_le
    have hscale := hτ.isConvexConcaveDeriv.derivWithin_mul_le_mul_derivWithin_of_one_le
      (show 1 ≤ L / 2 by linarith) (dist_nonneg (x := y) (y := z))
    have hrhs : 2 * b * derivWithin τ (Set.Ici 0) (max (r * a - s * c) |a - c|) ≤
        L * b * derivWithin τ (Set.Ici 0) (dist y z) := by
      have hm := mul_le_mul_of_nonneg_left (hmono.trans hscale) (show 0 ≤ 2 * b by positivity)
      linarith
    exact hparam.trans hrhs

/-- Strengthened metric quadruple inequality: for any pseudometric space $Q$, function
$\tau \in \mathcal{S}$, points $y, z, q, p \in Q$, and constant $L \ge 2$ satisfying
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le L\, d(q, p)\, d(y, z)$, one has
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
  L\, d(q, p)\, \tau'(d(y, z))$, where $\tau'$ is the right-extended derivative
`derivWithin τ (Set.Ici 0)`. -/
theorem quadruple_le_of_isConvexConcaveDeriv_of_two_le {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (y z q p : Q) {L : ℝ} (hL : 2 ≤ L)
    (hquad : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      L * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      L * dist q p * derivWithin τ (Set.Ici 0) (dist y z) := by
  have h0 := quadruple_le_of_isZeroConvexConcaveDeriv_of_two_le hτ.sub_apply_zero y z q p hL hquad
  have hdw : derivWithin (fun x ↦ τ x - τ 0) (Set.Ici 0) (dist y z) =
      derivWithin τ (Set.Ici 0) (dist y z) :=
    ((hτ.differentiableOn (dist y z) dist_nonneg).hasDerivWithinAt.sub_const
      (τ 0)).derivWithin (uniqueDiffOn_Ici 0 (dist y z) dist_nonneg)
  rw [hdw] at h0
  linarith

/-- Classical-derivative form of `quadruple_le_of_isConvexConcaveDeriv_of_two_le` in a metric space
when $y \ne z$. -/
theorem quadruple_le_deriv_of_isConvexConcaveDeriv_of_two_le {Q : Type*} [MetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) {y z : Q} (hyz : y ≠ z) (q p : Q)
    {L : ℝ} (hL : 2 ≤ L)
    (hquad : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      L * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      L * dist q p * deriv τ (dist y z) := by
  rw [← hτ.derivWithin_eq_deriv (dist_pos.mpr hyz)]
  exact quadruple_le_of_isConvexConcaveDeriv_of_two_le hτ y z q p hL hquad

/-- Main metric quadruple inequality: for any pseudometric space $Q$, function
$\tau \in \mathcal{S}$, and points $y, z, q, p \in Q$ satisfying
$d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le 2\, d(q, p)\, d(y, z)$, one has
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
  2\, d(q, p)\, \tau'(d(y, z))$, where $\tau'$ is `derivWithin τ (Set.Ici 0)`. -/
theorem quadruple_le_two_mul_of_isConvexConcaveDeriv {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * dist q p * derivWithin τ (Set.Ici 0) (dist y z) :=
  quadruple_le_of_isConvexConcaveDeriv_of_two_le hτ y z q p le_rfl hcosq

/-- Main metric quadruple inequality in the direct `DifferentiableOn ℝ τ (Set.Ici 0)` form
of `\label{thm:main}` (`intro.tex:71–82`): if `τ` is differentiable, nondecreasing, and convex on
`[0, ∞)` with concave right-extended derivative `derivWithin τ (Set.Ici 0)` on `[0, ∞)`, then
every four-point cosq quadruple in a pseudometric space satisfies the quadruple inequality. -/
theorem quadruple_le_two_mul_of_differentiableOn_Ici {Q : Type*} [PseudoMetricSpace Q]
    {τ : ℝ → ℝ} (hdiff : DifferentiableOn ℝ τ (Set.Ici 0))
    (hmono : MonotoneOn τ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) τ)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (derivWithin τ (Set.Ici 0)))
    (y z q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * dist q p * derivWithin τ (Set.Ici 0) (dist y z) :=
  quadruple_le_two_mul_of_isConvexConcaveDeriv
    (isConvexConcaveDeriv_iff_differentiableOn_Ici.mpr ⟨hdiff, hmono, hconv, hconc⟩)
    y z q p hcosq

/-- Dot-notation form of the main metric quadruple inequality from `IsCosqQuadruple y z q p`. -/
theorem IsCosqQuadruple.quadruple_le_two_mul {Q : Type*} [PseudoMetricSpace Q]
    {y z q p : Q} (hcosq : IsCosqQuadruple y z q p)
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * dist q p * derivWithin τ (Set.Ici 0) (dist y z) :=
  quadruple_le_two_mul_of_isConvexConcaveDeriv hτ y z q p (isCosqQuadruple_iff.mp hcosq)

/-- Classical-derivative form of the main metric quadruple inequality in a metric space when
$y \ne z$. -/
theorem quadruple_le_two_mul_deriv_of_isConvexConcaveDeriv {Q : Type*} [MetricSpace Q]
    {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) {y z : Q} (hyz : y ≠ z) (q p : Q)
    (hcosq : dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      2 * dist q p * dist y z) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      2 * dist q p * deriv τ (dist y z) :=
  quadruple_le_deriv_of_isConvexConcaveDeriv_of_two_le hτ hyz q p le_rfl hcosq

/-- Every function $\tau \in \mathcal{S}$ is a quadruple transformation with constant $L = 2$. -/
theorem isQuadrupleTransformationWith_two_of_isConvexConcaveDeriv {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) :
    IsQuadrupleTransformationWith τ 2 := by
  refine isQuadrupleTransformationWith_iff_forall.{0}.mpr
    ⟨hτ.differentiableOn_Ioi, zero_le_two, fun Q _ y z q p hyz _ _ _ _ _ hcosq ↦ ?_⟩
  exact quadruple_le_two_mul_deriv_of_isConvexConcaveDeriv hτ hyz q p hcosq

/-- Every function $\tau \in \mathcal{S}$ is a quadruple transformation. -/
theorem isQuadrupleTransformation_of_isConvexConcaveDeriv {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) :
    IsQuadrupleTransformation τ :=
  isQuadrupleTransformation_iff.mpr
    ⟨2, isQuadrupleTransformationWith_two_of_isConvexConcaveDeriv hτ⟩

/-- The class $\mathcal{S}$ of nondecreasing convex functions with concave derivative is contained
in the class $\mathcal{T}$ of quadruple transformations. -/
theorem convexConcaveDerivSet_subset_quadrupleTransformationSet :
    convexConcaveDerivSet ⊆ quadrupleTransformationSet := by
  intro τ hτ
  rw [mem_quadrupleTransformationSet_iff]
  exact isQuadrupleTransformation_of_isConvexConcaveDeriv
    (mem_convexConcaveDerivSet_iff.mp hτ)

/-- For every $\tau \in \mathcal{S}$, the quadruple constant satisfies $L^*_\tau \le 2$. -/
theorem quadrupleConstant_le_two_of_isConvexConcaveDeriv {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) :
    quadrupleConstant τ ≤ 2 :=
  quadrupleConstant_le (isQuadrupleTransformationWith_two_of_isConvexConcaveDeriv hτ)

/-- For every nonconstant $\tau \in \mathcal{S}$ on $(0, \infty)$, the quadruple constant lies in
$[1, 2]$. -/
theorem quadrupleConstant_mem_Icc_of_isConvexConcaveDeriv {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ)
    (hnc : ¬ ∃ c : ℝ, Set.EqOn τ (Function.const ℝ c) (Set.Ioi 0)) :
    quadrupleConstant τ ∈ Set.Icc 1 2 :=
  ⟨one_le_quadrupleConstant (isQuadrupleTransformation_of_isConvexConcaveDeriv hτ) hnc,
    quadrupleConstant_le_two_of_isConvexConcaveDeriv hτ⟩

/-- Concrete non-collinear Euclidean witness applying the main quadruple inequality to the
non-$C^2$ Huber loss `huberLoss 1` on four vertices of a planar rectangle spanning both the
quadratic and linear regimes of `huberLoss 1`. -/
theorem quadruple_huberLoss_euclidean_example :
    let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 3 / 4]
    let z : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 3 / 4]
    Function.Injective ![y, z, q, p] ∧
      dist y q < dist y z + dist z q ∧
      0 < huberLoss 1 (dist y q) - huberLoss 1 (dist y p) -
        huberLoss 1 (dist z q) + huberLoss 1 (dist z p) ∧
      huberLoss 1 (dist y q) - huberLoss 1 (dist y p) -
          huberLoss 1 (dist z q) + huberLoss 1 (dist z p) ≤
        2 * dist q p * deriv (huberLoss 1) (dist y z) := by
  intro y z q p
  have hdist (a₁ a₂ b₁ b₂ : ℝ) :
      dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
        Real.sqrt ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  have dyq : dist y q = 5 / 4 := by
    change dist (!₂[0, 3 / 4] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 5 / 4
    rw [hdist, show (0 - 1 : ℝ) ^ 2 + (3 / 4 - 0) ^ 2 = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have dyp : dist y p = 1 := by
    change dist (!₂[0, 3 / 4] : EuclideanSpace ℝ (Fin 2)) !₂[1, 3 / 4] = 1
    rw [hdist, show (0 - 1 : ℝ) ^ 2 + (3 / 4 - 3 / 4) ^ 2 = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have dzq : dist z q = 1 := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1
    rw [hdist, show (0 - 1 : ℝ) ^ 2 + (0 - 0) ^ 2 = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have dzp : dist z p = 5 / 4 := by
    change dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 3 / 4] = 5 / 4
    rw [hdist, show (0 - 1 : ℝ) ^ 2 + (0 - 3 / 4) ^ 2 = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have dyz : dist y z = 3 / 4 := by
    change dist (!₂[0, 3 / 4] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = 3 / 4
    rw [hdist, show (0 - 0 : ℝ) ^ 2 + (3 / 4 - 0) ^ 2 = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have dqp : dist q p = 3 / 4 := by
    change dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 3 / 4] = 3 / 4
    rw [hdist, show (1 - 1 : ℝ) ^ 2 + (0 - 3 / 4) ^ 2 = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hne {u v : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist u v) : u ≠ v :=
    fun h ↦ by rw [h, dist_self] at hd; exact lt_irrefl 0 hd
  have hyz : y ≠ z := hne (by rw [dyz]; norm_num)
  have hyq : y ≠ q := hne (by rw [dyq]; norm_num)
  have hyp : y ≠ p := hne (by rw [dyp]; norm_num)
  have hzq : z ≠ q := hne (by rw [dzq]; norm_num)
  have hzp : z ≠ p := hne (by rw [dzp]; norm_num)
  have hqp : q ≠ p := hne (by rw [dqp]; norm_num)
  have hinj : Function.Injective ![y, z, q, p] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have hlhs : huberLoss 1 (dist y q) - huberLoss 1 (dist y p) -
      huberLoss 1 (dist z q) + huberLoss 1 (dist z p) = 1 / 2 := by
    rw [dyq, dyp, dzq, dzp, huberLoss_of_gt (by norm_num),
      huberLoss_of_le (by norm_num)]
    norm_num
  have hmain := quadruple_le_two_mul_deriv_of_isConvexConcaveDeriv
    (isZeroSmoothConvexConcaveDeriv_huberLoss zero_lt_one).isConvexConcaveDeriv
    hyz q p (isCosqQuadruple_iff.mp (isCosqQuadruple_of_innerProductSpace y z q p))
  exact ⟨hinj, by rw [dyq, dyz, dzq]; norm_num, by rw [hlhs]; norm_num, hmain⟩

end Papers.arxiv_2307_01361
