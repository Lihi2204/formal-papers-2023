module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Sun, Jin Xu, Junjie Zhou, "Effort
   Discrimination and Curvature of Contest Technology in Conflict Networks", arXiv:2302.09861
   (v2), https://arxiv.org/abs/2302.09861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09861.Equilibrium
public import Papers.arxiv_2302_09861.Examples
public import Papers.arxiv_2302_09861.UniformEquilibrium

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvature of Contest Technology and Effort-Discrimination Comparison

This module formalizes the second-derivative curvature formula and global convexity/concavity
equivalences for $h = f / f'$, Theorem 1 comparing discriminatory-effort (DE) and uniform-effort
(UE) equilibrium total efforts via the curvature of $h$, Corollary 1 (weak and strict) comparing
individual equilibrium payoffs, Corollary 2 (weak and strict) characterizing a designer's
aggregate-effort preference, and the closed-form UE specializations and comparisons on the
triangle and simplicial conflict networks in Lean with standard axioms.

## Main declarations

- **Curvature formula for $h = f / f'$**: `deriv_deriv_invSemiElast_eq`,
  `deriv_deriv_invSemiElast_nonneg_iff`, `deriv_deriv_invSemiElast_nonpos_iff`,
  `convexOn_invSemiElast_iff`, `concaveOn_invSemiElast_iff`.
- **Effort comparison (Theorem 1)**: `deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn`,
  `deTotalEffort_le_ueTotalEffort_of_convexOn`, `ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn`,
  `ueTotalEffort_le_deTotalEffort_of_concaveOn`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_of_convexOn_and_concaveOn`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear`, `deTotalEffort_eq_ueTotalEffort_of_linear`,
  `deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn`,
  `ueEqmTotalEffort_lt_deEqmTotalEffort_of_strictConcaveOn`.
- **Payoff comparison (Corollary 1)**: `ueEqmPayoff_le_deEqmPayoff_of_convexOn`,
  `deEqmPayoff_le_ueEqmPayoff_of_concaveOn`, `deEqmPayoff_eq_ueEqmPayoff_of_linear`,
  `ueEqmPayoff_lt_deEqmPayoff_of_strictConvexOn`, `deEqmPayoff_lt_ueEqmPayoff_of_strictConcaveOn`.
- **Designer aggregate-effort preference (Corollary 2)**: `deAggregateEffort`,
  `ueAggregateEffort`, `deAggregateEffort_le_ueAggregateEffort_of_convexOn`,
  `ueAggregateEffort_le_deAggregateEffort_of_concaveOn`,
  `deAggregateEffort_eq_ueAggregateEffort_of_linear`,
  `deAggregateEffort_lt_ueAggregateEffort_of_strictConvexOn`,
  `ueAggregateEffort_lt_deAggregateEffort_of_strictConcaveOn`.
- **Triangle and simplicial UE specializations**: `triangleNetwork_ueEqm_foc`,
  `deEqmEffort_triangleNetwork_two_ne_three`,
  `deEqmTotalEffort_le_ueEqmTotalEffort_triangleNetwork_prodFn1`,
  `deEqmTotalEffort_lt_ueEqmTotalEffort_triangleNetwork_prodFn1`,
  `ueEqmTotalEffort_triangleNetwork_prodFn2`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_triangleNetwork_prodFn2`,
  `ueEqmTotalEffort_le_deEqmTotalEffort_triangleNetwork_prodFn3`,
  `ueEqmTotalEffort_triangleNetwork_prodFn3`,
  `ueEqmTotalEffort_lt_deEqmTotalEffort_triangleNetwork_prodFn3`,
  `simplicialTullockNetwork_ueEqm_foc`, `ueEqmTotalEffort_simplicialTullockNetwork`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_simplicialTullockNetwork`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v2`):

- `\label{sec:example}` (Table 1): `deEqmEffort_triangleNetwork_two_ne_three`,
  `deEqmTotalEffort_le_ueEqmTotalEffort_triangleNetwork_prodFn1`,
  `deEqmTotalEffort_lt_ueEqmTotalEffort_triangleNetwork_prodFn1`,
  `ueEqmTotalEffort_triangleNetwork_prodFn2`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_triangleNetwork_prodFn2`,
  `ueEqmTotalEffort_le_deEqmTotalEffort_triangleNetwork_prodFn3`,
  `ueEqmTotalEffort_triangleNetwork_prodFn3`,
  `ueEqmTotalEffort_lt_deEqmTotalEffort_triangleNetwork_prodFn3`.
- `\label{eq:UE}`: `triangleNetwork_ueEqm_foc`, `ueEqmTotalEffort_triangleNetwork_prodFn2`.
- `\label{thm:comparison-h}`: `deriv_deriv_invSemiElast_eq`,
  `deriv_deriv_invSemiElast_nonneg_iff`, `deriv_deriv_invSemiElast_nonpos_iff`,
  `convexOn_invSemiElast_iff`, `concaveOn_invSemiElast_iff`,
  `deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn`,
  `ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear`,
  `deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn`,
  `ueEqmTotalEffort_lt_deEqmTotalEffort_of_strictConcaveOn`.
- Corollary 1: `ueEqmPayoff_le_deEqmPayoff_of_convexOn`,
  `deEqmPayoff_le_ueEqmPayoff_of_concaveOn`, `deEqmPayoff_eq_ueEqmPayoff_of_linear`,
  `ueEqmPayoff_lt_deEqmPayoff_of_strictConvexOn`, `deEqmPayoff_lt_ueEqmPayoff_of_strictConcaveOn`.
- Corollary 2: `deAggregateEffort`, `ueAggregateEffort`,
  `deAggregateEffort_le_ueAggregateEffort_of_convexOn`,
  `ueAggregateEffort_le_deAggregateEffort_of_concaveOn`,
  `deAggregateEffort_eq_ueAggregateEffort_of_linear`,
  `deAggregateEffort_lt_ueAggregateEffort_of_strictConvexOn`,
  `ueAggregateEffort_lt_deAggregateEffort_of_strictConcaveOn`.
- `\label{eq:sim-ue}`: `simplicialTullockNetwork_ueEqm_foc`,
  `ueEqmTotalEffort_simplicialTullockNetwork`,
  `deEqmTotalEffort_eq_ueEqmTotalEffort_simplicialTullockNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section CurvatureFormula

/-- Second derivative formula for $h(x) = f(x) / f'(x)$ when $f$ is three-times differentiable at
$x$ with $f'(x) \ne 0$:
$$h''(x) = \frac{2 f(x) (f''(x))^2 - (f'(x))^2 f''(x) - f(x) f'(x) f'''(x)}{(f'(x))^3}.$$ -/
theorem deriv_deriv_invSemiElast_eq {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (deriv f) y)
    (hf3 : DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : deriv f x ≠ 0) :
    deriv (deriv (invSemiElast f)) x =
      (2 * f x * (deriv (deriv f) x) ^ 2 - (deriv f x) ^ 2 * deriv (deriv f) x -
        f x * deriv f x * deriv (deriv (deriv f)) x) / (deriv f x) ^ 3 := by
  have hfp_ev : ∀ᶠ y in nhds x, deriv f y ≠ 0 :=
    (hf2.self_of_nhds.continuousAt).ne_iff_eventually_ne continuousAt_const |>.mp hfp
  have hh_deriv_ev : ∀ᶠ y in nhds x,
      deriv (invSemiElast f) y = 1 - f y * deriv (deriv f) y / (deriv f y) ^ 2 := by
    filter_upwards [hf1, hf2, hfp_ev] with y hy1 hy2 hyp
    have hdiv : HasDerivAt (invSemiElast f)
        ((deriv f y * deriv f y - f y * deriv (deriv f) y) / (deriv f y) ^ 2) y :=
      hy1.hasDerivAt.div hy2.hasDerivAt hyp
    rw [hdiv.deriv]
    field_simp
  have hd_num : HasDerivAt (fun y ↦ f y * deriv (deriv f) y)
      (deriv f x * deriv (deriv f) x + f x * deriv (deriv (deriv f)) x) x :=
    (hf1.self_of_nhds.hasDerivAt).mul hf3.hasDerivAt
  have hd_den : HasDerivAt (fun y ↦ (deriv f y) ^ 2)
      (2 * deriv f x * deriv (deriv f) x) x :=
    ((hf2.self_of_nhds.hasDerivAt).pow 2).congr_deriv (by ring)
  have hden_ne : (deriv f x) ^ 2 ≠ 0 := pow_ne_zero 2 hfp
  have hd_rhs : HasDerivAt (fun y ↦ 1 - f y * deriv (deriv f) y / (deriv f y) ^ 2)
      (0 - ((deriv f x * deriv (deriv f) x + f x * deriv (deriv (deriv f)) x) * (deriv f x) ^ 2 -
        f x * deriv (deriv f) x * (2 * deriv f x * deriv (deriv f) x)) /
        ((deriv f x) ^ 2) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hd_num.div hd_den hden_ne)
  rw [(hd_rhs.congr_of_eventuallyEq hh_deriv_ev).deriv]
  field_simp
  ring

/-- Sign equivalence $h''(x) \ge 0 \iff 2 f(x)(f''(x))^2 - (f'(x))^2 f''(x) - f(x) f'(x) f'''(x)
\ge 0$ when $f'(x) > 0$. -/
theorem deriv_deriv_invSemiElast_nonneg_iff {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (deriv f) y)
    (hf3 : DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : 0 < deriv f x) :
    0 ≤ deriv (deriv (invSemiElast f)) x ↔
      0 ≤ 2 * f x * (deriv (deriv f) x) ^ 2 - (deriv f x) ^ 2 * deriv (deriv f) x -
        f x * deriv f x * deriv (deriv (deriv f)) x := by
  rw [deriv_deriv_invSemiElast_eq hf1 hf2 hf3 hfp.ne']
  exact div_nonneg_iff.trans ⟨fun h ↦ h.elim (fun h1 ↦ h1.1)
      (fun h2 ↦ absurd h2.2 (not_le.mpr (pow_pos hfp 3))),
    fun h ↦ Or.inl ⟨h, (pow_pos hfp 3).le⟩⟩

/-- Sign equivalence $h''(x) \le 0 \iff 2 f(x)(f''(x))^2 - (f'(x))^2 f''(x) - f(x) f'(x) f'''(x)
\le 0$ when $f'(x) > 0$. -/
theorem deriv_deriv_invSemiElast_nonpos_iff {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y)
    (hf2 : ∀ᶠ y in nhds x, DifferentiableAt ℝ (deriv f) y)
    (hf3 : DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : 0 < deriv f x) :
    deriv (deriv (invSemiElast f)) x ≤ 0 ↔
      2 * f x * (deriv (deriv f) x) ^ 2 - (deriv f x) ^ 2 * deriv (deriv f) x -
        f x * deriv f x * deriv (deriv (deriv f)) x ≤ 0 := by
  rw [deriv_deriv_invSemiElast_eq hf1 hf2 hf3 hfp.ne']
  exact div_nonpos_iff.trans ⟨fun h ↦ h.elim
      (fun h1 ↦ absurd h1.2 (not_le.mpr (pow_pos hfp 3)))
      (fun h2 ↦ h2.1),
    fun h ↦ Or.inr ⟨h, (pow_pos hfp 3).le⟩⟩

private lemma differentiableOn_invSemiElast_Ioi {f : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x)
    (hfp : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    DifferentiableOn ℝ (invSemiElast f) (Set.Ioi 0) := by
  intro x hx
  have heq : invSemiElast f = fun y ↦ f y / deriv f y := funext fun y ↦ invSemiElast_apply
  rw [heq]
  exact ((hf1 x hx).div (hf2 x hx) (hfp x hx).ne').differentiableWithinAt

private lemma differentiableOn_deriv_invSemiElast_Ioi {f : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x)
    (hf3 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    DifferentiableOn ℝ (deriv (invSemiElast f)) (Set.Ioi 0) := by
  intro x hx
  have hh_deriv_ev : ∀ᶠ y in nhds x,
      deriv (invSemiElast f) y = 1 - f y * deriv (deriv f) y / (deriv f y) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hfp_ne : deriv f y ≠ 0 := (hfp y hy).ne'
    have hdiv : HasDerivAt (invSemiElast f)
        ((deriv f y * deriv f y - f y * deriv (deriv f) y) / (deriv f y) ^ 2) y :=
      (hf1 y hy).hasDerivAt.div (hf2 y hy).hasDerivAt hfp_ne
    rw [hdiv.deriv]
    field_simp
  have hdiff_rhs :
      DifferentiableAt ℝ (fun y ↦ 1 - f y * deriv (deriv f) y / (deriv f y) ^ 2) x :=
    (differentiableAt_const (1 : ℝ)).sub
      (((hf1 x hx).mul (hf3 x hx)).div ((hf2 x hx).pow 2) (pow_ne_zero 2 (hfp x hx).ne'))
  exact (hdiff_rhs.congr_of_eventuallyEq hh_deriv_ev).differentiableWithinAt

/-- Global convexity equivalence on $(0, \infty)$ for $h = f / f'$ (Footnote 6 of Theorem 1):
when $f$ is three-times differentiable with $f'(x) > 0$ on
$(0, \infty)$, $h$ is convex on $(0, \infty)$ if and only if
$2 f(x)(f''(x))^2 - (f'(x))^2 f''(x) - f(x) f'(x) f'''(x) \ge 0$ for all $x > 0$. -/
theorem convexOn_invSemiElast_iff {f : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x)
    (hf3 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    ConvexOn ℝ (Set.Ioi 0) (invSemiElast f) ↔
      ∀ x ∈ Set.Ioi (0 : ℝ),
        0 ≤ 2 * f x * (deriv (deriv f) x) ^ 2 - (deriv f x) ^ 2 * deriv (deriv f) x -
          f x * deriv f x * deriv (deriv (deriv f)) x := by
  have hdiff1 := differentiableOn_invSemiElast_Ioi hf1 hf2 hfp
  have hdiff2 := differentiableOn_deriv_invSemiElast_Ioi hf1 hf2 hf3 hfp
  constructor
  · intro hconv x hx
    have hmono_within : MonotoneOn (derivWithin (invSemiElast f) (Set.Ioi 0)) (Set.Ioi 0) :=
      hconv.monotoneOn_derivWithin hdiff1
    have hmono : MonotoneOn (deriv (invSemiElast f)) (Set.Ioi 0) :=
      hmono_within.congr fun y hy ↦ derivWithin_of_mem_nhds (Ioi_mem_nhds hy)
    have hnonneg : 0 ≤ deriv (deriv (invSemiElast f)) x := by
      have h0 : 0 ≤ derivWithin (deriv (invSemiElast f)) (Set.Ioi 0) x :=
        hmono.derivWithin_nonneg
      rwa [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)] at h0
    exact (deriv_deriv_invSemiElast_nonneg_iff
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf1)
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf2)
      (hf3 x hx) (hfp x hx)).mp hnonneg
  · intro hnonneg
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hdiff1.continuousOn
      (by rwa [interior_Ioi]) (by rwa [interior_Ioi]) fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    exact (deriv_deriv_invSemiElast_nonneg_iff
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf1)
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf2)
      (hf3 x hx) (hfp x hx)).mpr (hnonneg x hx)

/-- Global concavity equivalence on $(0, \infty)$ for $h = f / f'$ (Footnote 6 of Theorem 1):
when $f$ is three-times differentiable with $f'(x) > 0$ on
$(0, \infty)$, $h$ is concave on $(0, \infty)$ if and only if
$2 f(x)(f''(x))^2 - (f'(x))^2 f''(x) - f(x) f'(x) f'''(x) \le 0$ for all $x > 0$. -/
theorem concaveOn_invSemiElast_iff {f : ℝ → ℝ}
    (hf1 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf2 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x)
    (hf3 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv (deriv f)) x)
    (hfp : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < deriv f x) :
    ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f) ↔
      ∀ x ∈ Set.Ioi (0 : ℝ),
        2 * f x * (deriv (deriv f) x) ^ 2 - (deriv f x) ^ 2 * deriv (deriv f) x -
          f x * deriv f x * deriv (deriv (deriv f)) x ≤ 0 := by
  have hdiff1 := differentiableOn_invSemiElast_Ioi hf1 hf2 hfp
  have hdiff2 := differentiableOn_deriv_invSemiElast_Ioi hf1 hf2 hf3 hfp
  have hneg_deriv : deriv (-invSemiElast f) = fun y ↦ -deriv (invSemiElast f) y :=
    funext fun y ↦ deriv.neg
  constructor
  · intro hconc x hx
    have hconv : ConvexOn ℝ (Set.Ioi 0) (-invSemiElast f) := neg_convexOn_iff.mpr hconc
    have hmono_within : MonotoneOn (derivWithin (-invSemiElast f) (Set.Ioi 0)) (Set.Ioi 0) :=
      hconv.monotoneOn_derivWithin hdiff1.neg
    have hmono : MonotoneOn (fun y ↦ -deriv (invSemiElast f) y) (Set.Ioi 0) := by
      refine hmono_within.congr fun y hy ↦ ?_
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hy), hneg_deriv]
    have hnonpos : deriv (deriv (invSemiElast f)) x ≤ 0 := by
      have h0 : 0 ≤ derivWithin (fun y ↦ -deriv (invSemiElast f) y) (Set.Ioi 0) x :=
        hmono.derivWithin_nonneg
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)] at h0
      have hd_neg : deriv (fun y ↦ -deriv (invSemiElast f) y) x =
          -deriv (deriv (invSemiElast f)) x := deriv.neg
      linarith
    exact (deriv_deriv_invSemiElast_nonpos_iff
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf1)
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf2)
      (hf3 x hx) (hfp x hx)).mp hnonpos
  · intro hnonpos
    refine neg_convexOn_iff.mp ?_
    refine convexOn_of_deriv2_nonneg (convex_Ioi 0) hdiff1.neg.continuousOn
      (by rw [interior_Ioi]; exact hdiff1.neg)
      (by rw [interior_Ioi, hneg_deriv]; exact hdiff2.neg) fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    have hd2_le : deriv (deriv (invSemiElast f)) x ≤ 0 :=
      (deriv_deriv_invSemiElast_nonpos_iff
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf1)
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) hf2)
        (hf3 x hx) (hfp x hx)).mpr (hnonpos x hx)
    change 0 ≤ deriv (deriv (-invSemiElast f)) x
    rw [hneg_deriv]
    have hd_neg : deriv (fun y ↦ -deriv (invSemiElast f) y) x =
        -deriv (deriv (invSemiElast f)) x := deriv.neg
    linarith

end CurvatureFormula

section EffortComparison

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

private lemma weighted_invSemiElast_deEqm_eq
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)] :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    (∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * invSemiElast f (deEqmEffort net k)) /
        totalDeg cs =
      ueWeightedPrizeSum net / (deEqmMarginalCost net * totalDeg cs) := by
  intro net
  have : IsSemiRegular cs := hnet.semiRegular
  have hmc_ne : deEqmMarginalCost net ≠ 0 := (deEqmMarginalCost_pos net).ne'
  have hdeg_ne : totalDeg cs ≠ 0 := (totalDeg_pos cs).ne'
  have hsum : ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * invSemiElast f (deEqmEffort net k) =
      ueWeightedPrizeSum net / deEqmMarginalCost net := by
    rw [ueWeightedPrizeSum_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfoc := deEqmEffort_invSemiElast_foc net hk
    simp only [net, SemiSymmetricNetwork.ofCommon_toConflictStructure,
      SemiSymmetricNetwork.ofCommon_prize, SemiSymmetricNetwork.ofCommon_prodFn] at hfoc ⊢
    rw [← hfoc, mul_div_assoc']
    ring
  rw [hsum, div_div]

private lemma weighted_deEqmEffort_mem_Ioi
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)] :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    deEqmTotalEffort net / totalDeg cs ∈ Set.Ioi (0 : ℝ) := by
  intro net
  have : IsSemiRegular cs := hnet.semiRegular
  exact Set.mem_Ioi.mpr (div_pos (deEqmTotalEffort_pos net) (totalDeg_pos cs))

private lemma degree_weights_nonneg (cs : ConflictStructure ι τ) (k : ℕ) :
    0 ≤ (cs.deg k : ℝ) / totalDeg cs :=
  div_nonneg (Nat.cast_nonneg _) (by
    rw [totalDeg_apply]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

private lemma degree_weights_sum_eq_one (cs : ConflictStructure ι τ) [IsSemiRegular cs] :
    ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) / totalDeg cs = 1 := by
  rw [← Finset.sum_div, ← totalDeg_apply, div_self (totalDeg_pos cs).ne']

private lemma weighted_sum_deEqmEffort
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)] :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    (∑ k ∈ cs.battleSizes, ((cs.deg k : ℝ) / totalDeg cs) • deEqmEffort net k) =
      deEqmTotalEffort net / totalDeg cs := by
  intro net
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  exact (deEqmTotalEffort_eq net).symm

private lemma weighted_sum_invSemiElast_deEqmEffort
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ) :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • invSemiElast f (deEqmEffort net k)) =
      (∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * invSemiElast f (deEqmEffort net k)) /
        totalDeg cs := by
  simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]

/-- **Theorem 1(1)**: If $h = f / f'$ is convex on $(0, \infty)$,
then each player's discriminatory-effort equilibrium total effort does not exceed her uniform-effort
equilibrium total effort: $\mu^* \le \mu^u$. -/
theorem deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f)) :
    deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) ≤
      ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have : IsSemiRegular cs := hnet.semiRegular
  have : IsCostFn C := hnet.cost_valid
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hf : IsWeakContestProdFn f := by
    simpa only [SemiSymmetricNetwork.ofCommon_prodFn] using hnet.prodFn_weak k₀ hk₀
  by_contra hlt
  push Not at hlt
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have havg_gt : ueEqmEffort net < deEqmTotalEffort net / totalDeg cs := by
    rw [lt_div_iff₀ hdeg_pos, mul_comm]
    exact hlt
  have hh_lt : invSemiElast f (ueEqmEffort net) <
      invSemiElast f (deEqmTotalEffort net / totalDeg cs) :=
    (@strictMonoOn_invSemiElast _ hf) (Set.mem_Ioi.mpr (ueEqmEffort_pos net))
      (weighted_deEqmEffort_mem_Ioi cs f v C) havg_gt
  have hjensen := hconv.map_sum_le (t := cs.battleSizes)
    (w := fun k ↦ (cs.deg k : ℝ) / totalDeg cs) (p := fun k ↦ deEqmEffort net k)
    (fun k _ ↦ degree_weights_nonneg cs k) (degree_weights_sum_eq_one cs)
    (fun k hk ↦ Set.mem_Ioi.mpr (deEqmEffort_pos net hk))
  rw [weighted_sum_deEqmEffort cs f v C, weighted_sum_invSemiElast_deEqmEffort cs f v C,
    weighted_invSemiElast_deEqm_eq cs f v C] at hjensen
  rw [← ueEqmEffort_invSemiElast_foc_common cs f v C] at hh_lt
  have hW_pos : 0 < ueWeightedPrizeSum net := ueWeightedPrizeSum_pos net
  have hmc_de_pos : 0 < deEqmMarginalCost net := deEqmMarginalCost_pos net
  have hmc_ue_pos : 0 < ueEqmMarginalCost net := ueEqmMarginalCost_pos net
  have hcomb : ueWeightedPrizeSum net / ueEqmMarginalCost net <
      ueWeightedPrizeSum net / (deEqmMarginalCost net * totalDeg cs) :=
    lt_of_lt_of_le hh_lt hjensen
  have hmc_lt : deEqmMarginalCost net * totalDeg cs < ueEqmMarginalCost net := by
    rw [div_lt_div_iff₀ hmc_ue_pos (mul_pos hmc_de_pos hdeg_pos)] at hcomb
    nlinarith
  have hderiv_le : deriv C (ueEqmTotalEffort net) ≤ deriv C (deEqmTotalEffort net) := by
    rw [← derivWithin_cost_eq_deriv (ueEqmTotalEffort_pos net),
      ← derivWithin_cost_eq_deriv (deEqmTotalEffort_pos net)]
    exact monotoneOn_derivWithin_cost
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le) hlt.le
  have hmc_ge : ueEqmMarginalCost net ≤ deEqmMarginalCost net * totalDeg cs := by
    rw [ueEqmMarginalCost_apply, deEqmMarginalCost_apply]
    simp only [net, SemiSymmetricNetwork.ofCommon_cost]
    exact mul_le_mul_of_nonneg_right hderiv_le hdeg_pos.le
  linarith

/-- Player-indexed form of **Theorem 1(1)**: when $h$ is convex on
$(0, \infty)$, every player $i \in \mathcal{N}$ exerts no more total effort in DE than in UE. -/
theorem deTotalEffort_le_ueTotalEffort_of_convexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f)) (i : ι) :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    deTotalEffort net.toConflictStructure (deEqmProfile net) i ≤
      deTotalEffort net.toConflictStructure
        (ueEmbed net.toConflictStructure (ueEqmProfile net)) i := by
  intro net
  have : IsSemiRegular net.toConflictStructure := hnet.semiRegular
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply]
  exact deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn cs f v C hconv

/-- **Theorem 1(2)**: If $h = f / f'$ is concave on $(0, \infty)$,
then each player's discriminatory-effort equilibrium total effort is at least her uniform-effort
equilibrium total effort: $\mu^u \le \mu^*$. -/
theorem ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f)) :
    ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) ≤
      deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have : IsSemiRegular cs := hnet.semiRegular
  have : IsCostFn C := hnet.cost_valid
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hf : IsWeakContestProdFn f := by
    simpa only [SemiSymmetricNetwork.ofCommon_prodFn] using hnet.prodFn_weak k₀ hk₀
  by_contra hlt
  push Not at hlt
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have havg_lt : deEqmTotalEffort net / totalDeg cs < ueEqmEffort net := by
    rw [div_lt_iff₀ hdeg_pos, mul_comm]
    exact hlt
  have hh_lt : invSemiElast f (deEqmTotalEffort net / totalDeg cs) <
      invSemiElast f (ueEqmEffort net) :=
    (@strictMonoOn_invSemiElast _ hf) (weighted_deEqmEffort_mem_Ioi cs f v C)
      (Set.mem_Ioi.mpr (ueEqmEffort_pos net)) havg_lt
  have hjensen := hconc.le_map_sum (t := cs.battleSizes)
    (w := fun k ↦ (cs.deg k : ℝ) / totalDeg cs) (p := fun k ↦ deEqmEffort net k)
    (fun k _ ↦ degree_weights_nonneg cs k) (degree_weights_sum_eq_one cs)
    (fun k hk ↦ Set.mem_Ioi.mpr (deEqmEffort_pos net hk))
  rw [weighted_sum_deEqmEffort cs f v C, weighted_sum_invSemiElast_deEqmEffort cs f v C,
    weighted_invSemiElast_deEqm_eq cs f v C] at hjensen
  rw [← ueEqmEffort_invSemiElast_foc_common cs f v C] at hh_lt
  have hW_pos : 0 < ueWeightedPrizeSum net := ueWeightedPrizeSum_pos net
  have hmc_de_pos : 0 < deEqmMarginalCost net := deEqmMarginalCost_pos net
  have hmc_ue_pos : 0 < ueEqmMarginalCost net := ueEqmMarginalCost_pos net
  have hcomb : ueWeightedPrizeSum net / (deEqmMarginalCost net * totalDeg cs) <
      ueWeightedPrizeSum net / ueEqmMarginalCost net :=
    lt_of_le_of_lt hjensen hh_lt
  have hmc_gt : ueEqmMarginalCost net < deEqmMarginalCost net * totalDeg cs := by
    rw [div_lt_div_iff₀ (mul_pos hmc_de_pos hdeg_pos) hmc_ue_pos] at hcomb
    nlinarith
  have hderiv_le : deriv C (deEqmTotalEffort net) ≤ deriv C (ueEqmTotalEffort net) := by
    rw [← derivWithin_cost_eq_deriv (deEqmTotalEffort_pos net),
      ← derivWithin_cost_eq_deriv (ueEqmTotalEffort_pos net)]
    exact monotoneOn_derivWithin_cost
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le) hlt.le
  have hmc_le : deEqmMarginalCost net * totalDeg cs ≤ ueEqmMarginalCost net := by
    rw [ueEqmMarginalCost_apply, deEqmMarginalCost_apply]
    simp only [net, SemiSymmetricNetwork.ofCommon_cost]
    exact mul_le_mul_of_nonneg_right hderiv_le hdeg_pos.le
  linarith

/-- Player-indexed form of **Theorem 1(2)**: when $h$ is concave on
$(0, \infty)$, every player $i \in \mathcal{N}$ exerts at least as much total effort in DE as in
UE. -/
theorem ueTotalEffort_le_deTotalEffort_of_concaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f)) (i : ι) :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure (ueEqmProfile net)) i ≤
      deTotalEffort net.toConflictStructure (deEqmProfile net) i := by
  intro net
  have : IsSemiRegular net.toConflictStructure := hnet.semiRegular
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply]
  exact ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn cs f v C hconc

/-- **Theorem 1(3)**: If $h = f / f'$ is both convex and concave on
$(0, \infty)$ (i.e. affine/linear), then DE and UE induce the exact same equilibrium total effort
$\mu^* = \mu^u$. -/
theorem deEqmTotalEffort_eq_ueEqmTotalEffort_of_convexOn_and_concaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f))
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f)) :
    deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) =
      ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) :=
  le_antisymm
    (deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn cs f v C hconv)
    (ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn cs f v C hconc)

/-- **Theorem 1(3)** for linear $h(x) = c x$: DE and UE induce the
exact same equilibrium total effort $\mu^* = \mu^u$. -/
theorem deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    {c : ℝ} (hlin : ∀ x ∈ Set.Ioi (0 : ℝ), invSemiElast f x = c * x) :
    deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) =
      ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  have : IsSemiRegular cs := hnet.semiRegular
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hf : IsWeakContestProdFn f := by
    simpa only [SemiSymmetricNetwork.ofCommon_prodFn] using hnet.prodFn_weak k₀ hk₀
  have hc_pos : 0 < c := by
    have h1 := hlin 1 (Set.mem_Ioi.mpr zero_lt_one)
    have hp := @invSemiElast_pos _ hf _ zero_lt_one
    linarith
  have hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f) :=
    ((convexOn_id (convex_Ioi 0)).smul hc_pos.le).congr fun x hx ↦ (hlin x hx).symm
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f) :=
    ((concaveOn_id (convex_Ioi 0)).smul hc_pos.le).congr fun x hx ↦ (hlin x hx).symm
  exact deEqmTotalEffort_eq_ueEqmTotalEffort_of_convexOn_and_concaveOn cs f v C hconv hconc

/-- Player-indexed form of **Theorem 1(3)** for linear $h(x) = c x$.
-/
theorem deTotalEffort_eq_ueTotalEffort_of_linear
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    {c : ℝ} (hlin : ∀ x ∈ Set.Ioi (0 : ℝ), invSemiElast f x = c * x) (i : ι) :
    let net := SemiSymmetricNetwork.ofCommon cs f v C
    deTotalEffort net.toConflictStructure (deEqmProfile net) i =
      deTotalEffort net.toConflictStructure
        (ueEmbed net.toConflictStructure (ueEqmProfile net)) i := by
  intro net
  have : IsSemiRegular net.toConflictStructure := hnet.semiRegular
  rw [deTotalEffort_deEqmProfile net, deTotalEffort_ueEmbed net, ueEqmProfile_apply]
  exact deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear cs f v C hlin

/-- Strict form of **Theorem 1(1)**: when $h$ is strictly convex on
$(0, \infty)$ and the DE equilibrium efforts across battle sizes are not all equal, DE induces
strictly less equilibrium total effort than UE ($\mu^* < \mu^u$). -/
theorem deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconv : StrictConvexOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) :
    deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) <
      ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have : IsSemiRegular cs := hnet.semiRegular
  have hle : deEqmTotalEffort net ≤ ueEqmTotalEffort net :=
    deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn cs f v C hsconv.convexOn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have havg_eq : deEqmTotalEffort net / totalDeg cs = ueEqmEffort net := by
    rw [div_eq_iff hdeg_pos.ne', mul_comm]
    exact heq
  have hmc_eq : deEqmMarginalCost net * totalDeg cs = ueEqmMarginalCost net := by
    rw [deEqmMarginalCost_apply, ueEqmMarginalCost_apply, heq]
    rfl
  have hw_eq : (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • invSemiElast f (deEqmEffort net k)) =
      invSemiElast f (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • deEqmEffort net k) := by
    rw [weighted_sum_deEqmEffort cs f v C, weighted_sum_invSemiElast_deEqmEffort cs f v C,
      weighted_invSemiElast_deEqm_eq cs f v C, havg_eq, hmc_eq,
      ueEqmEffort_invSemiElast_foc_common cs f v C]
  have hw_pos : ∀ k ∈ cs.battleSizes, 0 < (cs.deg k : ℝ) / totalDeg cs := fun k hk ↦
    div_pos (Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hk)) hdeg_pos
  have hall_eq := hsconv.eq_of_le_map_sum hw_pos (degree_weights_sum_eq_one cs)
    (fun k hk ↦ Set.mem_Ioi.mpr (deEqmEffort_pos net hk)) hw_eq.le
  exact hne (hall_eq hk₁ hk₂)

/-- Strict form of **Theorem 1(2)**: when $h$ is strictly concave on
$(0, \infty)$ and the DE equilibrium efforts across battle sizes are not all equal, DE induces
strictly more equilibrium total effort than UE ($\mu^u < \mu^*$). -/
theorem ueEqmTotalEffort_lt_deEqmTotalEffort_of_strictConcaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconc : StrictConcaveOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) :
    ueEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) <
      deEqmTotalEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have : IsSemiRegular cs := hnet.semiRegular
  have hle : ueEqmTotalEffort net ≤ deEqmTotalEffort net :=
    ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn cs f v C hsconc.concaveOn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdeg_pos : 0 < totalDeg cs := totalDeg_pos cs
  have havg_eq : deEqmTotalEffort net / totalDeg cs = ueEqmEffort net := by
    rw [div_eq_iff hdeg_pos.ne', mul_comm]
    exact heq.symm
  have hmc_eq : deEqmMarginalCost net * totalDeg cs = ueEqmMarginalCost net := by
    rw [deEqmMarginalCost_apply, ueEqmMarginalCost_apply, heq]
    rfl
  have hw_eq : (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • invSemiElast f (deEqmEffort net k)) =
      invSemiElast f (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • deEqmEffort net k) := by
    rw [weighted_sum_deEqmEffort cs f v C, weighted_sum_invSemiElast_deEqmEffort cs f v C,
      weighted_invSemiElast_deEqm_eq cs f v C, havg_eq, hmc_eq,
      ueEqmEffort_invSemiElast_foc_common cs f v C]
  have hw_pos : ∀ k ∈ cs.battleSizes, 0 < (cs.deg k : ℝ) / totalDeg cs := fun k hk ↦
    div_pos (Nat.cast_pos.mpr (mem_battleSizes_iff_deg_pos.mp hk)) hdeg_pos
  have hneg : StrictConvexOn ℝ (Set.Ioi 0) (-invSemiElast f) := hsconc.neg
  have hneg_eq : (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • (-invSemiElast f) (deEqmEffort net k)) ≤
      (-invSemiElast f) (∑ k ∈ cs.battleSizes,
        ((cs.deg k : ℝ) / totalDeg cs) • deEqmEffort net k) := by
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    exact hw_eq.ge
  have hall_eq := hneg.eq_of_le_map_sum hw_pos (degree_weights_sum_eq_one cs)
    (fun k hk ↦ Set.mem_Ioi.mpr (deEqmEffort_pos net hk)) hneg_eq
  exact hne (hall_eq hk₁ hk₂)

end EffortComparison

section PayoffAndDesignerCorollaries

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- **Corollary 1(1)**: If $h = f / f'$ is convex on $(0, \infty)$, then each
player's expected payoff in DE is not less than her expected payoff in UE. -/
theorem ueEqmPayoff_le_deEqmPayoff_of_convexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f)) (i : ι) :
    uePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (ueEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) ≤
      dePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (deEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have hcost := hnet.cost_valid
  rw [ueEqmPayoff_eq net i, deEqmPayoff_eq net i]
  have htot_le : deEqmTotalEffort net ≤ ueEqmTotalEffort net :=
    deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn cs f v C hconv
  have hcost_le : C (deEqmTotalEffort net) ≤ C (ueEqmTotalEffort net) :=
    hcost.strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le) htot_le
  dsimp only [net]
  simp only [SemiSymmetricNetwork.ofCommon_cost]
  linarith

/-- **Corollary 1(2)**: If $h = f / f'$ is concave on $(0, \infty)$, then each
player's expected payoff in DE does not exceed her expected payoff in UE. -/
theorem deEqmPayoff_le_ueEqmPayoff_of_concaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f)) (i : ι) :
    dePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (deEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) ≤
      uePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (ueEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have hcost := hnet.cost_valid
  rw [ueEqmPayoff_eq net i, deEqmPayoff_eq net i]
  have htot_le : ueEqmTotalEffort net ≤ deEqmTotalEffort net :=
    ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn cs f v C hconc
  have hcost_le : C (ueEqmTotalEffort net) ≤ C (deEqmTotalEffort net) :=
    hcost.strictMonoOn.monotoneOn
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le) htot_le
  dsimp only [net]
  simp only [SemiSymmetricNetwork.ofCommon_cost]
  linarith

/-- **Corollary 1(3)**: If $h = f / f'$ is linear on $(0, \infty)$, then DE
and UE yield the exact same expected payoff for every player. -/
theorem deEqmPayoff_eq_ueEqmPayoff_of_linear
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    {c : ℝ} (hlin : ∀ x ∈ Set.Ioi (0 : ℝ), invSemiElast f x = c * x) (i : ι) :
    dePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (deEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) =
      uePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (ueEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  have : IsSemiRegular cs := hnet.semiRegular
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hf : IsWeakContestProdFn f := by
    simpa only [SemiSymmetricNetwork.ofCommon_prodFn] using hnet.prodFn_weak k₀ hk₀
  have hc_pos : 0 < c := by
    have h1 := hlin 1 (Set.mem_Ioi.mpr zero_lt_one)
    have hp := @invSemiElast_pos _ hf _ zero_lt_one
    linarith
  have hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f) :=
    ((convexOn_id (convex_Ioi 0)).smul hc_pos.le).congr fun x hx ↦ (hlin x hx).symm
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f) :=
    ((concaveOn_id (convex_Ioi 0)).smul hc_pos.le).congr fun x hx ↦ (hlin x hx).symm
  exact le_antisymm
    (deEqmPayoff_le_ueEqmPayoff_of_concaveOn cs f v C hconc i)
    (ueEqmPayoff_le_deEqmPayoff_of_convexOn cs f v C hconv i)

/-- Strict form of **Corollary 1(1)**: if $h = f / f'$ is strictly convex on
$(0, \infty)$ and the DE equilibrium efforts across battle sizes are not all equal, then each
player's expected payoff in DE is strictly greater than her expected payoff in UE. -/
theorem ueEqmPayoff_lt_deEqmPayoff_of_strictConvexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconv : StrictConvexOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) (i : ι) :
    uePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (ueEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) <
      dePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (deEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have hcost := hnet.cost_valid
  rw [ueEqmPayoff_eq net i, deEqmPayoff_eq net i]
  have htot_lt : deEqmTotalEffort net < ueEqmTotalEffort net :=
    deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn cs f v C hsconv hk₁ hk₂ hne
  have hcost_lt : C (deEqmTotalEffort net) < C (ueEqmTotalEffort net) :=
    hcost.strictMonoOn
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le) htot_lt
  dsimp only [net]
  simp only [SemiSymmetricNetwork.ofCommon_cost]
  linarith

/-- Strict form of **Corollary 1(2)**: if $h = f / f'$ is strictly concave on
$(0, \infty)$ and the DE equilibrium efforts across battle sizes are not all equal, then each
player's expected payoff in DE is strictly less than her expected payoff in UE. -/
theorem deEqmPayoff_lt_ueEqmPayoff_of_strictConcaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconc : StrictConcaveOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) (i : ι) :
    dePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (deEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) <
      uePayoff (SemiSymmetricNetwork.ofCommon cs f v C) i
        (ueEqmProfile (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  let net := SemiSymmetricNetwork.ofCommon cs f v C
  have hcost := hnet.cost_valid
  rw [ueEqmPayoff_eq net i, deEqmPayoff_eq net i]
  have htot_lt : ueEqmTotalEffort net < deEqmTotalEffort net :=
    ueEqmTotalEffort_lt_deEqmTotalEffort_of_strictConcaveOn cs f v C hsconc hk₁ hk₂ hne
  have hcost_lt : C (ueEqmTotalEffort net) < C (deEqmTotalEffort net) :=
    hcost.strictMonoOn
      (Set.mem_Ici.mpr (ueEqmTotalEffort_pos net).le)
      (Set.mem_Ici.mpr (deEqmTotalEffort_pos net).le) htot_lt
  dsimp only [net]
  simp only [SemiSymmetricNetwork.ofCommon_cost]
  linarith

/-- Aggregate total effort across all players in the discriminatory-effort equilibrium:
$\sum_{i \in \mathcal{N}} X^*_i$. -/
noncomputable def deAggregateEffort (net : SemiSymmetricNetwork ι τ) : ℝ :=
  ∑ i : ι, deTotalEffort net.toConflictStructure (deEqmProfile net) i

/-- Definitional equality for `deAggregateEffort`. -/
theorem deAggregateEffort_def (net : SemiSymmetricNetwork ι τ) :
    deAggregateEffort net =
      ∑ i : ι, deTotalEffort net.toConflictStructure (deEqmProfile net) i :=
  rfl

/-- Evaluation lemma for `deAggregateEffort`. -/
@[simp, grind =]
theorem deAggregateEffort_apply {net : SemiSymmetricNetwork ι τ} :
    deAggregateEffort net =
      ∑ i : ι, deTotalEffort net.toConflictStructure (deEqmProfile net) i :=
  rfl

/-- Closed-form identity `deAggregateEffort net = Fintype.card ι * deEqmTotalEffort net`. -/
theorem deAggregateEffort_eq (net : SemiSymmetricNetwork ι τ)
    [IsWeakSemiSymmetricNetwork net] :
    deAggregateEffort net = (Fintype.card ι : ℝ) * deEqmTotalEffort net := by
  rw [deAggregateEffort_apply]
  simp only [deTotalEffort_deEqmProfile net, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Aggregate total effort across all players in the uniform-effort equilibrium:
$\sum_{i \in \mathcal{N}} X^u_i$. -/
noncomputable def ueAggregateEffort (net : SemiSymmetricNetwork ι τ) : ℝ :=
  ∑ i : ι,
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure (ueEqmProfile net)) i

/-- Definitional equality for `ueAggregateEffort`. -/
theorem ueAggregateEffort_def (net : SemiSymmetricNetwork ι τ) :
    ueAggregateEffort net =
      ∑ i : ι, deTotalEffort net.toConflictStructure
        (ueEmbed net.toConflictStructure (ueEqmProfile net)) i :=
  rfl

/-- Evaluation lemma for `ueAggregateEffort`. -/
@[simp, grind =]
theorem ueAggregateEffort_apply {net : SemiSymmetricNetwork ι τ} :
    ueAggregateEffort net =
      ∑ i : ι, deTotalEffort net.toConflictStructure
        (ueEmbed net.toConflictStructure (ueEqmProfile net)) i :=
  rfl

/-- Closed-form identity `ueAggregateEffort net = Fintype.card ι * ueEqmTotalEffort net`. -/
theorem ueAggregateEffort_eq (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    ueAggregateEffort net = (Fintype.card ι : ℝ) * ueEqmTotalEffort net := by
  have := hnet.semiRegular
  rw [ueAggregateEffort_apply]
  simp only [deTotalEffort_ueEmbed net, ueEqmProfile_apply, ← ueEqmTotalEffort_apply,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Corollary 2(1)**: A designer maximizing aggregate total efforts prefers
UE to DE when $h = f / f'$ is convex on $(0, \infty)$. -/
theorem deAggregateEffort_le_ueAggregateEffort_of_convexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconv : ConvexOn ℝ (Set.Ioi 0) (invSemiElast f)) :
    deAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) ≤
      ueAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  rw [deAggregateEffort_eq, ueAggregateEffort_eq]
  exact mul_le_mul_of_nonneg_left
    (deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn cs f v C hconv) (Nat.cast_nonneg _)

/-- **Corollary 2(2)**: A designer maximizing aggregate total efforts prefers
DE to UE when $h = f / f'$ is concave on $(0, \infty)$. -/
theorem ueAggregateEffort_le_deAggregateEffort_of_concaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hconc : ConcaveOn ℝ (Set.Ioi 0) (invSemiElast f)) :
    ueAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) ≤
      deAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  rw [deAggregateEffort_eq, ueAggregateEffort_eq]
  exact mul_le_mul_of_nonneg_left
    (ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn cs f v C hconc) (Nat.cast_nonneg _)

/-- **Corollary 2(3)**: A designer maximizing aggregate total efforts is
indifferent between DE and UE when $h = f / f'$ is linear on $(0, \infty)$. -/
theorem deAggregateEffort_eq_ueAggregateEffort_of_linear
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    {c : ℝ} (hlin : ∀ x ∈ Set.Ioi (0 : ℝ), invSemiElast f x = c * x) :
    deAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) =
      ueAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  rw [deAggregateEffort_eq, ueAggregateEffort_eq,
    deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear cs f v C hlin]

/-- Strict form of **Corollary 2(1)**: a designer maximizing aggregate total
efforts strictly prefers UE to DE when $h = f / f'$ is strictly convex on $(0, \infty)$ and the DE
equilibrium efforts across battle sizes are not all equal. -/
theorem deAggregateEffort_lt_ueAggregateEffort_of_strictConvexOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconv : StrictConvexOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) :
    deAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) <
      ueAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hnet.semiRegular.two_le_card_players)
  rw [deAggregateEffort_eq, ueAggregateEffort_eq]
  exact mul_lt_mul_of_pos_left
    (deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn cs f v C hsconv hk₁ hk₂ hne) hcard

/-- Strict form of **Corollary 2(2)**: a designer maximizing aggregate total
efforts strictly prefers DE to UE when $h = f / f'$ is strictly concave on $(0, \infty)$ and the DE
equilibrium efforts across battle sizes are not all equal. -/
theorem ueAggregateEffort_lt_deAggregateEffort_of_strictConcaveOn
    (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)]
    (hsconc : StrictConcaveOn ℝ (Set.Ioi 0) (invSemiElast f))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ cs.battleSizes) (hk₂ : k₂ ∈ cs.battleSizes)
    (hne : deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₁ ≠
      deEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C) k₂) :
    ueAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) <
      deAggregateEffort (SemiSymmetricNetwork.ofCommon cs f v C) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hnet.semiRegular.two_le_card_players)
  rw [deAggregateEffort_eq, ueAggregateEffort_eq]
  exact mul_lt_mul_of_pos_left
    (ueEqmTotalEffort_lt_deEqmTotalEffort_of_strictConcaveOn cs f v C hsconc hk₁ hk₂ hne) hcard

end PayoffAndDesignerCorollaries

section ExampleSpecializations

/-- Uniform-effort equilibrium first-order condition in the triangle conflict:
$$\frac{v_2}{2} \cdot \frac{1}{h(x^u)} + \frac{2 v_3}{9} \cdot \frac{1}{h(x^u)} = \lambda^u,$$
where $\lambda^u = 9 x^u = 3 X^u$. -/
theorem triangleNetwork_ueEqm_foc {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    (v₂ / 2) * (1 / invSemiElast f (ueEqmEffort (triangleNetwork f v₂ v₃))) +
        (2 * v₃ / 9) * (1 / invSemiElast f (ueEqmEffort (triangleNetwork f v₂ v₃))) =
      ueEqmMarginalCost (triangleNetwork f v₂ v₃) ∧
    ueEqmMarginalCost (triangleNetwork f v₂ v₃) =
      9 * ueEqmEffort (triangleNetwork f v₂ v₃) ∧
    ueEqmTotalEffort (triangleNetwork f v₂ v₃) =
      3 * ueEqmEffort (triangleNetwork f v₂ v₃) := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := f) hv₂ hv₃
  set net := triangleNetwork f v₂ v₃
  set xu := ueEqmEffort net
  have hdeg : totalDeg net.toConflictStructure = 3 := by
    rw [totalDeg_apply]
    change ∑ k ∈ triangleConflict.battleSizes, (triangleConflict.deg k : ℝ) = 3
    rw [battleSizes_triangleConflict, Finset.sum_insert (by decide), Finset.sum_singleton,
      deg_triangleConflict_two, deg_triangleConflict_three]
    norm_num
  have htot : ueEqmTotalEffort net = 3 * xu := by
    rw [ueEqmTotalEffort_apply, hdeg]
  have hmc : ueEqmMarginalCost net = 9 * xu := by
    rw [ueEqmMarginalCost_apply, htot, hdeg]
    simp only [net, triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_cost, deriv_quadCost]
    ring
  have hfoc := ueEqmEffort_invSemiElast_foc net
  change ∑ k ∈ triangleConflict.battleSizes,
      (triangleConflict.deg k : ℝ) * trianglePrizes v₂ v₃ k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast ((triangleNetwork f v₂ v₃).prodFn k) xu =
      ueEqmMarginalCost net at hfoc
  rw [battleSizes_triangleConflict, Finset.sum_insert (by decide), Finset.sum_singleton,
    deg_triangleConflict_two, deg_triangleConflict_three] at hfoc
  simp only [triangleNetwork_apply, SemiSymmetricNetwork.ofCommon_prodFn, trianglePrizes_apply,
    Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat] at hfoc
  refine ⟨?_, hmc, htot⟩
  rw [← hfoc]
  ring

/-- Distinctness of discriminatory-effort equilibrium efforts $x^*_2 \ne x^*_3$ across battle
sizes $2$ and $3$ in the triangle conflict whenever $9 v_2 \ne 8 v_3$. -/
theorem deEqmEffort_triangleNetwork_two_ne_three {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hne : 9 * v₂ ≠ 8 * v₃) :
    deEqmEffort (triangleNetwork f v₂ v₃) 2 ≠ deEqmEffort (triangleNetwork f v₂ v₃) 3 := by
  intro heq
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := f) hv₂ hv₃
  have hk2 : (2 : ℕ) ∈ (triangleNetwork f v₂ v₃).toConflictStructure.battleSizes := by
    simp [triangleNetwork_apply, battleSizes_triangleConflict]
  have hx2_pos : 0 < deEqmEffort (triangleNetwork f v₂ v₃) 2 :=
    deEqmEffort_pos (triangleNetwork f v₂ v₃) hk2
  have hh_ne : invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2) ≠ 0 :=
    (invSemiElast_pos hx2_pos).ne'
  have hfoc2 := triangleNetwork_deEqm_foc_two (f := f) hv₂ hv₃
  have hfoc3 := triangleNetwork_deEqm_foc_three (f := f) hv₂ hv₃
  rw [← heq] at hfoc3
  have hrat : v₂ * (1 / 4) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2)) =
      v₃ * (2 / 9) * (1 / invSemiElast f (deEqmEffort (triangleNetwork f v₂ v₃) 2)) :=
    hfoc2.trans hfoc3.symm
  have hmul := mul_right_cancel₀ (one_div_ne_zero hh_ne) hrat
  apply hne
  linarith

/-- Section 2 comparison for $f_1(x) = \frac{x}{x+1}$ (where $h_1(x) = x(x+1)$ is convex):
DE equilibrium total effort does not exceed UE equilibrium total effort. -/
theorem deEqmTotalEffort_le_ueEqmTotalEffort_triangleNetwork_prodFn1
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    deEqmTotalEffort (triangleNetwork prodFn1 v₂ v₃) ≤
      ueEqmTotalEffort (triangleNetwork prodFn1 v₂ v₃) := by
  have : IsWeakSemiSymmetricNetwork
      (SemiSymmetricNetwork.ofCommon triangleConflict prodFn1 (trianglePrizes v₂ v₃) quadCost) :=
    isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn1) hv₂ hv₃
  exact deEqmTotalEffort_le_ueEqmTotalEffort_of_convexOn triangleConflict prodFn1
    (trianglePrizes v₂ v₃) quadCost convexOn_invSemiElast_prodFn1

/-- Section 2 strict comparison (Table 1) for $f_1(x) = \frac{x}{x+1}$ (where $h_1(x) = x(x+1)$ is
strictly convex): DE equilibrium total effort is strictly less than UE equilibrium total effort
whenever $9 v_2 \ne 8 v_3$ (in particular, for $v_2 = 5, v_3 = 72$). -/
theorem deEqmTotalEffort_lt_ueEqmTotalEffort_triangleNetwork_prodFn1
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hne : 9 * v₂ ≠ 8 * v₃) :
    deEqmTotalEffort (triangleNetwork prodFn1 v₂ v₃) <
      ueEqmTotalEffort (triangleNetwork prodFn1 v₂ v₃) := by
  have : IsWeakSemiSymmetricNetwork
      (SemiSymmetricNetwork.ofCommon triangleConflict prodFn1 (trianglePrizes v₂ v₃) quadCost) :=
    isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn1) hv₂ hv₃
  have hk2 : (2 : ℕ) ∈ triangleConflict.battleSizes := by
    simp [battleSizes_triangleConflict]
  have hk3 : (3 : ℕ) ∈ triangleConflict.battleSizes := by
    simp [battleSizes_triangleConflict]
  exact deEqmTotalEffort_lt_ueEqmTotalEffort_of_strictConvexOn triangleConflict prodFn1
    (trianglePrizes v₂ v₃) quadCost strictConvexOn_invSemiElast_prodFn1 hk2 hk3
    (deEqmEffort_triangleNetwork_two_ne_three hv₂ hv₃ hne)

/-- Section 2 neutrality and closed-form UE equilibrium total effort for $f_2(x) = 2 x^{1/2}$
($v_2 = 5, v_3 = 72$): $X^u = X^* = \sqrt{37} / 2$. -/
theorem ueEqmTotalEffort_triangleNetwork_prodFn2 :
    ueEqmTotalEffort (triangleNetwork prodFn2 5 72) = Real.sqrt 37 / 2 := by
  have : IsWeakSemiSymmetricNetwork
      (SemiSymmetricNetwork.ofCommon triangleConflict prodFn2 (trianglePrizes 5 72) quadCost) :=
    isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn2)
      (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 72)
  have heq : deEqmTotalEffort (triangleNetwork prodFn2 5 72) =
      ueEqmTotalEffort (triangleNetwork prodFn2 5 72) :=
    deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear triangleConflict prodFn2
      (trianglePrizes 5 72) quadCost (c := 2) fun x hx ↦ invSemiElast_prodFn2 hx
  rw [← heq]
  exact deEqmTotalEffort_triangleNetwork_prodFn2

/-- Section 2 neutrality on the triangle network for $f_2(x) = 2 x^{1/2}$ and arbitrary positive
prizes $(v_2, v_3)$: $X^* = X^u$. -/
theorem deEqmTotalEffort_eq_ueEqmTotalEffort_triangleNetwork_prodFn2
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    deEqmTotalEffort (triangleNetwork prodFn2 v₂ v₃) =
      ueEqmTotalEffort (triangleNetwork prodFn2 v₂ v₃) := by
  have : IsWeakSemiSymmetricNetwork
      (SemiSymmetricNetwork.ofCommon triangleConflict prodFn2 (trianglePrizes v₂ v₃) quadCost) :=
    isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn2) hv₂ hv₃
  exact deEqmTotalEffort_eq_ueEqmTotalEffort_of_linear triangleConflict prodFn2
    (trianglePrizes v₂ v₃) quadCost (c := 2) fun x hx ↦ invSemiElast_prodFn2 hx

/-- Section 2 comparison for piecewise $f_3$ (where $h_3$ is concave): UE equilibrium total
effort does not exceed DE equilibrium total effort. -/
theorem ueEqmTotalEffort_le_deEqmTotalEffort_triangleNetwork_prodFn3
    {v₂ v₃ : ℝ} (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    ueEqmTotalEffort (triangleNetwork prodFn3 v₂ v₃) ≤
      deEqmTotalEffort (triangleNetwork prodFn3 v₂ v₃) := by
  have : IsWeakSemiSymmetricNetwork
      (SemiSymmetricNetwork.ofCommon triangleConflict prodFn3 (trianglePrizes v₂ v₃) quadCost) :=
    isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn3) hv₂ hv₃
  exact ueEqmTotalEffort_le_deEqmTotalEffort_of_concaveOn triangleConflict prodFn3
    (trianglePrizes v₂ v₃) quadCost concaveOn_invSemiElast_prodFn3

/-- Closed-form UE equilibrium total effort in Section 2 (Table 1) for piecewise $f_3$, $v_2 = 5$,
and $v_3 = 72$: $X^u = (\sqrt{83} - 3) / 2 \approx 3.05522$. -/
theorem ueEqmTotalEffort_triangleNetwork_prodFn3 :
    ueEqmTotalEffort (triangleNetwork prodFn3 5 72) = (Real.sqrt 83 - 3) / 2 := by
  have := isWeakSemiSymmetricNetwork_triangleNetwork (f := prodFn3)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 72)
  set net := triangleNetwork prodFn3 5 72
  set xu := ueEqmEffort net
  set Xu := ueEqmTotalEffort net
  have hxu_pos : 0 < xu := ueEqmEffort_pos net
  have hXu_pos : 0 < Xu := ueEqmTotalEffort_pos net
  obtain ⟨hfoc, hmc, htot⟩ := triangleNetwork_ueEqm_foc (f := prodFn3)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 72)
  rw [hmc] at hfoc
  change (5 / 2) * (1 / invSemiElast prodFn3 xu) +
      (2 * 72 / 9) * (1 / invSemiElast prodFn3 xu) = 9 * xu at hfoc
  change Xu = 3 * xu at htot
  have hh_pos : 0 < invSemiElast prodFn3 xu := invSemiElast_pos hxu_pos
  have hh_ne : invSemiElast prodFn3 xu ≠ 0 := hh_pos.ne'
  have hrel : 9 * xu * invSemiElast prodFn3 xu = 37 / 2 := by
    field_simp at hfoc
    linarith
  have hxu_gt : 1 < xu := by
    by_contra hle
    push Not at hle
    rw [invSemiElast_prodFn3_of_le hxu_pos hle] at hrel
    nlinarith [sq_nonneg (xu - 1)]
  rw [invSemiElast_prodFn3_of_gt hxu_gt] at hrel
  have hsq : (Xu + 3 / 2) ^ 2 = 83 / 4 := by
    rw [htot]
    linarith
  have hsqrt : Xu + 3 / 2 = Real.sqrt 83 / 2 := by
    calc
      Xu + 3 / 2 = Real.sqrt ((Xu + 3 / 2) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ = Real.sqrt (83 / 4) := by rw [hsq]
      _ = Real.sqrt 83 / Real.sqrt 4 := Real.sqrt_div (by norm_num) 4
      _ = Real.sqrt 83 / 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Strict comparison in Section 2 (Table 1) for piecewise $f_3$, $v_2 = 5$, and $v_3 = 72$:
$X^u = (\sqrt{83} - 3) / 2 < (\sqrt{70} - 1) / 2 = X^*$. -/
theorem ueEqmTotalEffort_lt_deEqmTotalEffort_triangleNetwork_prodFn3 :
    ueEqmTotalEffort (triangleNetwork prodFn3 5 72) <
      deEqmTotalEffort (triangleNetwork prodFn3 5 72) := by
  rw [ueEqmTotalEffort_triangleNetwork_prodFn3, deEqmTotalEffort_triangleNetwork_prodFn3]
  have hsq70 : Real.sqrt 70 ^ 2 = 70 := Real.sq_sqrt (by norm_num)
  have hsq83 : Real.sqrt 83 ^ 2 = 83 := Real.sq_sqrt (by norm_num)
  have hpos70 : 0 ≤ Real.sqrt 70 := Real.sqrt_nonneg 70
  have hpos83 : 0 ≤ Real.sqrt 83 := Real.sqrt_nonneg 83
  have hlt : Real.sqrt 83 < Real.sqrt 70 + 2 := by
    nlinarith [sq_nonneg (Real.sqrt 70 - 8), sq_nonneg (Real.sqrt 83 - Real.sqrt 70 - 2)]
  linarith

/-- Uniform-effort equilibrium first-order condition on the simplicial
conflict network with Tullock technologies $f_k(x) = A_k x^{r_k}$:
$$\sum_{k \in \{2, 3, 4\}} d_k v_k \frac{k - 1}{k^2} \frac{r_k}{x^u} =
  \Big(\sum_{\ell \in \{2, 3, 4\}} d_\ell\Big) \cdot
  \Big(\sum_{\ell \in \{2, 3, 4\}} d_\ell x^u\Big).$$
-/
theorem simplicialTullockNetwork_ueEqm_foc
    {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ}
    (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    (hr₃0 : 0 < r₃) (hr₃1 : r₃ ≤ 1)
    (hr₄0 : 0 < r₄) (hr₄1 : r₄ ≤ 1)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    let net := simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄
    (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) / ueEqmEffort net =
      36 * ueEqmEffort net := by
  have := isSemiSymmetricNetwork_simplicialTullockNetwork hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1
    hr₄0 hr₄1 hv₂ hv₃ hv₄
  set net := simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄
  set xu := ueEqmEffort net
  have hxu_pos : 0 < xu := ueEqmEffort_pos net
  have hxu_ne : xu ≠ 0 := hxu_pos.ne'
  have hr₂_ne : r₂ ≠ 0 := hr₂0.ne'
  have hr₃_ne : r₃ ≠ 0 := hr₃0.ne'
  have hr₄_ne : r₄ ≠ 0 := hr₄0.ne'
  have hdeg : totalDeg net.toConflictStructure = 6 := by
    rw [totalDeg_apply]
    change ∑ k ∈ simplicialConflict.battleSizes, (simplicialConflict.deg k : ℝ) = 6
    rw [battleSizes_simplicialConflict, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, deg_simplicialConflict_two,
      deg_simplicialConflict_three, deg_simplicialConflict_four]
    norm_num
  have hmc : ueEqmMarginalCost net = 36 * xu := by
    dsimp only [xu, net]
    rw [ueEqmMarginalCost_apply, ueEqmTotalEffort_apply, hdeg]
    simp only [simplicialTullockNetwork_apply, deriv_quadCost]
    ring
  have hfoc := ueEqmEffort_invSemiElast_foc (net := net)
  rw [hmc] at hfoc
  change ∑ k ∈ simplicialConflict.battleSizes,
      (simplicialConflict.deg k : ℝ) * simplicialPrizes v₂ v₃ v₄ k *
        (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast (simplicialTullockProdFn A₂ A₃ A₄ r₂ r₃ r₄ k) xu = 36 * xu at hfoc
  rw [battleSizes_simplicialConflict, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, deg_simplicialConflict_two,
    deg_simplicialConflict_three, deg_simplicialConflict_four] at hfoc
  simp only [simplicialPrizes_apply, simplicialTullockProdFn_apply, Nat.reduceEqDiff,
    ↓reduceIte, Nat.cast_ofNat] at hfoc
  rw [invSemiElast_tullockProdFn hA₂ hr₂0 hxu_pos,
    invSemiElast_tullockProdFn hA₃ hr₃0 hxu_pos,
    invSemiElast_tullockProdFn hA₄ hr₄0 hxu_pos] at hfoc
  change (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) / xu = 36 * xu
  field_simp at hfoc ⊢
  norm_num at hfoc ⊢
  linarith

/-- Closed-form uniform-effort equilibrium total effort on the simplicial
conflict network with Tullock technologies $f_k(x) = A_k x^{r_k}$:
$$X^u = \sqrt{\frac{v_2 r_2}{2} + \frac{2 v_3 r_3}{3} + \frac{3 v_4 r_4}{16}}.$$ -/
theorem ueEqmTotalEffort_simplicialTullockNetwork
    {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ}
    (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    (hr₃0 : 0 < r₃) (hr₃1 : r₃ ≤ 1)
    (hr₄0 : 0 < r₄) (hr₄1 : r₄ ≤ 1)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    ueEqmTotalEffort (simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄) =
      Real.sqrt (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) := by
  have := isSemiSymmetricNetwork_simplicialTullockNetwork hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1
    hr₄0 hr₄1 hv₂ hv₃ hv₄
  set net := simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄
  set xu := ueEqmEffort net
  set Xu := ueEqmTotalEffort net
  have hxu_pos : 0 < xu := ueEqmEffort_pos net
  have hXu_pos : 0 < Xu := ueEqmTotalEffort_pos net
  have hdeg : totalDeg net.toConflictStructure = 6 := by
    rw [totalDeg_apply]
    change ∑ k ∈ simplicialConflict.battleSizes, (simplicialConflict.deg k : ℝ) = 6
    rw [battleSizes_simplicialConflict, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, deg_simplicialConflict_two,
      deg_simplicialConflict_three, deg_simplicialConflict_four]
    norm_num
  have hXu_eq : Xu = 6 * xu := by
    rw [show Xu = ueEqmTotalEffort net from rfl, ueEqmTotalEffort_apply, hdeg]
  have hfoc := simplicialTullockNetwork_ueEqm_foc hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1
    hr₄0 hr₄1 hv₂ hv₃ hv₄
  change (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) / xu = 36 * xu at hfoc
  have hxu_ne : xu ≠ 0 := hxu_pos.ne'
  have hsq : Xu ^ 2 = v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16 := by
    have hmul : 36 * xu ^ 2 = v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16 := by
      field_simp at hfoc
      linarith
    rw [hXu_eq]
    linarith
  calc
    Xu = Real.sqrt (Xu ^ 2) := (Real.sqrt_sq hXu_pos.le).symm
    _ = Real.sqrt (v₂ * r₂ / 2 + 2 * v₃ * r₃ / 3 + 3 * v₄ * r₄ / 16) := by rw [hsq]

/-- Effort neutrality on the simplicial conflict network with heterogeneous Tullock technologies
$f_k(x) = A_k x^{r_k}$: $X^* = X^u$. -/
theorem deEqmTotalEffort_eq_ueEqmTotalEffort_simplicialTullockNetwork
    {A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄ : ℝ}
    (hA₂ : 0 < A₂) (hA₃ : 0 < A₃) (hA₄ : 0 < A₄)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ ≤ 1)
    (hr₃0 : 0 < r₃) (hr₃1 : r₃ ≤ 1)
    (hr₄0 : 0 < r₄) (hr₄1 : r₄ ≤ 1)
    (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) (hv₄ : 0 < v₄) :
    deEqmTotalEffort (simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄) =
      ueEqmTotalEffort (simplicialTullockNetwork A₂ A₃ A₄ r₂ r₃ r₄ v₂ v₃ v₄) := by
  rw [deEqmTotalEffort_simplicialTullockNetwork hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1 hr₄0 hr₄1
      hv₂ hv₃ hv₄,
    ueEqmTotalEffort_simplicialTullockNetwork hA₂ hA₃ hA₄ hr₂0 hr₂1 hr₃0 hr₃1 hr₄0 hr₄1
      hv₂ hv₃ hv₄]

end ExampleSpecializations

end Papers.arxiv_2302_09861
