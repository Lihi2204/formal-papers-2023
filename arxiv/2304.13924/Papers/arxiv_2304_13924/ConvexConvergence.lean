module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Liu, Zhihai Zhang, "Solving
   Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect", arXiv:2304.13924
   (v1), https://arxiv.org/abs/2304.13924. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13924.NewsvendorModel
public import Papers.arxiv_2304_13924.WassersteinSensitivity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Convergence Analysis and Price-Only Newsvendor Model

This module formalizes the convex convergence analysis for the Approximate Gradient Descent (AGD)
algorithm under `ε`-sensitive decision-dependent distributions and its application to the
price-only newsvendor pricing model.

## Main declarations

- `convergence_convex_projected`: projected AGD best-iterate suboptimality bound on a closed
  convex set `X` in a real Hilbert space (`theo::convergence-convex`).
- `convergence_convex_projected_of_hasFDerivAt`: Fréchet-differentiable convex specialization of
  `convergence_convex_projected`.
- `convergence_convex_projected_diam`: diameter-bounded decision-dependent error corollary when
  `‖xStar - x r‖ ≤ D_X`.
- `convergence_convex`: unconstrained minimization specialization (`agdDescentStep`).
- `convergence_concave`: unconstrained maximization specialization for concave profits
  (`agdAscentStep`).
- `price_only_convergence`: repaired best-iterate convergence bound for the price-only newsvendor
  model (`coro::price-only-converge`) with exact demand Lipschitz constant `pStar - s`.
- `price_only_convergence_of_margin_le_one`: recovery of the unscaled formula when `pStar - s ≤ 1`.

## Source correspondence

Formalizes Assumption `assum::conv-lip-cont` (`analysis.tex:193-200`), Theorem
`theo::convergence-convex` (`analysis.tex:204-213`, `appendix.tex:373-442`), the decision-space
diameter remark (`analysis.tex:216`), and Corollary `coro::price-only-converge`
(`analysis.tex:222-231`, `appendix.tex:444-446`) of `arXiv:2304.13924v1`.

## Formalization notes

In `coro::price-only-converge` (`analysis.tex:222-231`, `appendix.tex:444-446`), the demand
Lipschitz constant of `π(p, q, d) = (p - c) * q - (p - s) * max (q - d) 0` is taken to be `1`
rather than `|p - s|`. `price_only_convergence` establishes the sharp bound with factor
`pStar - s` (for `s ≤ pStar`), and `price_only_convergence_of_margin_le_one` recovers the
unscaled bound when `pStar - s ≤ 1`.
-/

public section

open MeasureTheory Set Finset BigOperators
open scoped InnerProductSpace

namespace Papers.arxiv_2304_13924

/-! ### 1. General Convex AGD Convergence (`theo::convergence-convex`) -/

section Helpers

private lemma sum_range_sub_self_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range n, (a r - a (r + 1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma norm_integral_le_const_of_ae {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace V]
    {μ : Measure V} (hμ : IsProbabilityMeasure μ)
    {f : V → E} {B : ℝ} (hf : Integrable f μ) (hbd : ∀ᵐ v ∂μ, ‖f v‖ ≤ B) :
    ‖∫ v, f v ∂μ‖ ≤ B := by
  calc ‖∫ v, f v ∂μ‖
      ≤ ∫ v, ‖f v‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ _v, B ∂μ := integral_mono_ae hf.norm (integrable_const B) hbd
    _ = B := by simp [integral_const]

private lemma sub_integral_le_inner_integral_of_ae {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace V]
    {μ : Measure V} {l : E → V → ℝ} {gradL : E → V → E} {x xStar : E}
    (hlx : Integrable (l x) μ) (hlStar : Integrable (l xStar) μ)
    (hgrad : Integrable (gradL x) μ)
    (hsub : ∀ᵐ v ∂μ, l x v + ⟪gradL x v, xStar - x⟫_ℝ ≤ l xStar v) :
    (∫ v, l x v ∂μ) - (∫ v, l xStar v ∂μ) ≤ ⟪∫ v, gradL x v ∂μ, x - xStar⟫_ℝ := by
  have hinner_eq : ⟪∫ v, gradL x v ∂μ, x - xStar⟫_ℝ =
      ∫ v, ⟪gradL x v, x - xStar⟫_ℝ ∂μ := by
    rw [real_inner_comm]
    have hcomm := ((innerSL ℝ (x - xStar)).integral_comp_comm hgrad).symm
    rw [innerSL_apply_apply] at hcomm
    refine hcomm.trans (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_))
    simp only [innerSL_apply_apply, real_inner_comm]
  rw [hinner_eq, ← integral_sub hlx hlStar]
  have hint_in : Integrable (fun v ↦ ⟪gradL x v, x - xStar⟫_ℝ) μ := by
    have hfun : (fun v ↦ (innerSL ℝ (x - xStar)) (gradL x v)) =
        fun v ↦ ⟪gradL x v, x - xStar⟫_ℝ := by
      ext v
      simp only [innerSL_apply_apply, real_inner_comm]
    exact hfun ▸ (innerSL ℝ (x - xStar)).integrable_comp hgrad
  refine integral_mono_ae (hlx.sub hlStar) hint_in ?_
  filter_upwards [hsub] with v hv
  have hneg : ⟪gradL x v, xStar - x⟫_ℝ = -⟪gradL x v, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
  linarith

end Helpers

section ConvexAGD

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [PseudoMetricSpace V] [MeasurableSpace V]

private lemma convergence_convex_projected_core
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {ε L₂ L₃ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hxStar : xStar ∈ X)
    (hsub : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), l (x r) v + ⟪gradL (x r) v, xStar - x r⟫_ℝ ≤ l xStar v)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ r ≤ k, IsProbabilityMeasure (D (x r)))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradL (x r) v‖ ≤ L₃)
    (hlx_int : ∀ r ≤ k, Integrable (l (x r)) (D (x r)))
    (hlStar_int : ∀ r ≤ k, Integrable (l xStar) (D (x r)))
    (hlStar_star_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradL (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = Optimization.projSubgradStep X (η r) (∫ v, gradL (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hper_step : ∀ r ∈ Finset.range (k + 1),
      2 * η r * ((∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
        2 * ε * L₂ * (η r * ‖xStar - x r‖) +
          (‖x r - xStar‖ ^ 2 - ‖x (r + 1) - xStar‖ ^ 2) + L₃ ^ 2 * (η r) ^ 2 := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set g : E := ∫ v, gradL (x r) v ∂(D (x r))
    have hproj : ‖x (r + 1) - xStar‖ ≤ ‖x r - η r • g - xStar‖ := by
      rw [hstep r hrk]
      exact Optimization.norm_projSubgradStep_sub_le (η r) g (x r) hxStar
    have hsq_proj : ‖x (r + 1) - xStar‖ ^ 2 ≤ ‖x r - η r • g - xStar‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x (r + 1) - xStar)]) hproj
    have hexp : ‖x r - η r • g - xStar‖ ^ 2 =
        ‖x r - xStar‖ ^ 2 - 2 * η r * ⟪g, x r - xStar⟫_ℝ + (η r) ^ 2 * ‖g‖ ^ 2 := by
      rw [show x r - η r • g - xStar = (x r - xStar) - η r • g by abel,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm]
      ring
    have hg_norm : ‖g‖ ≤ L₃ :=
      norm_integral_le_const_of_ae (hprob r hrk) (hgrad_int r hrk) (hgrad_bd r hrk)
    have hg_sq : ‖g‖ ^ 2 ≤ L₃ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg g) hL₃).mpr hg_norm
    have hconv_in : (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D (x r))) ≤
        ⟪g, x r - xStar⟫_ℝ :=
      sub_integral_le_inner_integral_of_ae (hlx_int r hrk) (hlStar_int r hrk)
        (hgrad_int r hrk) (hsub r hrk)
    have hkr : |(∫ v, l xStar v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))| ≤
        L₂ * ε * ‖xStar - x r‖ := by
      have h := abs_integral_sub_integral_le_of_isEpsSensitive hD hL₂ hlip_v
        (hlStar_int r hrk) hlStar_star_int
      rwa [dist_eq_norm, norm_sub_rev] at h
    have hkr_le : (∫ v, l xStar v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar)) ≤
        L₂ * ε * ‖xStar - x r‖ := (le_abs_self _).trans hkr
    have hηr : 0 ≤ η r := hη r hrk
    have hmul_in : 2 * η r * ((∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
        2 * η r * (⟪g, x r - xStar⟫_ℝ + L₂ * ε * ‖xStar - x r‖) := by
      have hdiff : (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar)) ≤
          ⟪g, x r - xStar⟫_ℝ + L₂ * ε * ‖xStar - x r‖ := by linarith
      exact mul_le_mul_of_nonneg_left hdiff (by linarith)
    have hg_term : (η r) ^ 2 * ‖g‖ ^ 2 ≤ L₃ ^ 2 * (η r) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hg_sq (sq_nonneg (η r))
      linarith
    linarith
  have hsum_le : ∑ r ∈ Finset.range (k + 1),
      2 * η r * ((∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
        ‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2 := by
    calc ∑ r ∈ Finset.range (k + 1),
            2 * η r * ((∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar)))
        ≤ ∑ r ∈ Finset.range (k + 1),
            (2 * ε * L₂ * (η r * ‖xStar - x r‖) +
              (‖x r - xStar‖ ^ 2 - ‖x (r + 1) - xStar‖ ^ 2) + L₃ ^ 2 * (η r) ^ 2) :=
          Finset.sum_le_sum hper_step
      _ = 2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
            (‖x 0 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) +
            L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_range_sub_self_succ (fun r ↦ ‖x r - xStar‖ ^ 2) (k + 1)]
      _ ≤ 2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
            ‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2 := by
          linarith [sq_nonneg ‖x (k + 1) - xStar‖]
  set M : ℝ := (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))
  set S : ℝ := ∑ r ∈ Finset.range (k + 1), η r
  have hM_mul : (2 * S) * M ≤
      ∑ r ∈ Finset.range (k + 1),
        2 * η r * ((∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) := by
    have hrew : (2 * S) * M = ∑ r ∈ Finset.range (k + 1), 2 * η r * M := by
      simp only [S, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [hrew]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hr) (by linarith [hη r hrk])
  have h2S_pos : 0 < 2 * S := by linarith
  have hcomb : (2 * S) * M ≤
      2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
        (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) := by
    linarith
  have hdiv : M ≤
      (2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
        (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2)) / (2 * S) :=
    (le_div_iff₀' h2S_pos).mpr hcomb
  have hS_ne : S ≠ 0 := ne_of_gt hη_pos
  have hrhs_eq :
      (2 * ε * L₂ * (∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) +
        (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2)) / (2 * S) =
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) / S +
        (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) / (2 * S) := by
    field_simp [hS_ne]
  linarith

/-- **Theorem `theo::convergence-convex` (projected form)**: for projected AGD on a closed convex
set `X` in a real Hilbert space with `ε`-sensitive decision-dependent distributions, subgradients
`gradL` bounded a.e. by `L₃`, and `l xStar` `L₂`-Lipschitz in `v`, the best-iterate optimality gap
over `0 ≤ r ≤ k` is bounded by the sum of the decision-dependent error and the classical
gradient-descent error. -/
theorem convergence_convex_projected
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {ε L₂ L₃ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hclosed : IsClosed X) (hconvX : Convex ℝ X)
    (hx0 : x 0 ∈ X) (hxStar : xStar ∈ X)
    (hsub : ∀ v, ∀ u ∈ X, ∀ y ∈ X, l u v + ⟪gradL u v, y - u⟫_ℝ ≤ l y v)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ u, IsProbabilityMeasure (D u))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradL (x r) v‖ ≤ L₃)
    (hlx_int : ∀ r ≤ k, Integrable (l (x r)) (D (x r)))
    (hlStar_int : ∀ r ≤ k, Integrable (l xStar) (D (x r)))
    (hlStar_star_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradL (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = Optimization.projSubgradStep X (η r) (∫ v, gradL (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hx_mem : ∀ r ≤ k, x r ∈ X := by
    intro r hr
    induction r with
    | zero => exact hx0
    | succ m _ =>
      rw [hstep m (Nat.le_of_succ_le hr)]
      exact Optimization.projSubgradStep_mem ⟨xStar, hxStar⟩ hclosed hconvX _ _ _
  refine convergence_convex_projected_core hxStar
    (fun r hr ↦ Filter.Eventually.of_forall fun v ↦ hsub v (x r) (hx_mem r hr) xStar hxStar)
    hD (fun r _ ↦ hprob (x r)) hL₂ hlip_v hL₃ hgrad_bd
    hlx_int hlStar_int hlStar_star_int hgrad_int hstep hη hη_pos

/-- Differentiable convex wrapper for `convergence_convex_projected`: derives the supporting
hyperplane inequality from `ConvexOn ℝ Set.univ` and `HasFDerivAt` via
`ConvexOn.add_inner_le_of_hasFDerivAt`. -/
theorem convergence_convex_projected_of_hasFDerivAt
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {ε L₂ L₃ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hxStar : xStar ∈ X)
    (hconv : ∀ v, ConvexOn ℝ Set.univ (fun u ↦ l u v))
    (hdiff : ∀ u v, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ u, IsProbabilityMeasure (D u))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradL (x r) v‖ ≤ L₃)
    (hlx_int : ∀ r ≤ k, Integrable (l (x r)) (D (x r)))
    (hlStar_int : ∀ r ≤ k, Integrable (l xStar) (D (x r)))
    (hlStar_star_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradL (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = Optimization.projSubgradStep X (η r) (∫ v, gradL (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) :=
  convergence_convex_projected_core hxStar
    (fun r _ ↦ Filter.Eventually.of_forall fun v ↦
      (hconv v).add_inner_le_of_hasFDerivAt (g := fun u ↦ gradL u v) (hdiff (x r) v) xStar)
    hD (fun r _ ↦ hprob (x r)) hL₂ hlip_v hL₃ hgrad_bd
    hlx_int hlStar_int hlStar_star_int hgrad_int hstep hη hη_pos

/-- Decision-space diameter corollary (`analysis.tex:216`): when `‖xStar - x r‖ ≤ D_X` for all
`r ≤ k`, the decision-dependent error term simplifies to `ε * L₂ * D_X`. -/
theorem convergence_convex_projected_diam
    {X : Set E} {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {ε L₂ L₃ D_X : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hclosed : IsClosed X) (hconvX : Convex ℝ X)
    (hx0 : x 0 ∈ X) (hxStar : xStar ∈ X)
    (hsub : ∀ v, ∀ u ∈ X, ∀ y ∈ X, l u v + ⟪gradL u v, y - u⟫_ℝ ≤ l y v)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ u, IsProbabilityMeasure (D u))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradL (x r) v‖ ≤ L₃)
    (hlx_int : ∀ r ≤ k, Integrable (l (x r)) (D (x r)))
    (hlStar_int : ∀ r ≤ k, Integrable (l xStar) (D (x r)))
    (hlStar_star_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradL (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = Optimization.projSubgradStep X (η r) (∫ v, gradL (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r)
    (hdiam : ∀ r ≤ k, ‖xStar - x r‖ ≤ D_X) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      ε * L₂ * D_X +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hbase := convergence_convex_projected hclosed hconvX hx0 hxStar hsub hD hprob hL₂ hlip_v
    hL₃ hgrad_bd hlx_int hlStar_int hlStar_star_int hgrad_int hstep hη hη_pos
  have hsum_le : ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖ ≤
      (∑ r ∈ Finset.range (k + 1), η r) * D_X := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact mul_le_mul_of_nonneg_left (hdiam r hrk) (hη r hrk)
  have hcoef : 0 ≤ ε * L₂ := mul_nonneg hD.nonneg hL₂
  have hterm : (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
      (∑ r ∈ Finset.range (k + 1), η r) ≤ ε * L₂ * D_X := by
    rw [div_le_iff₀ hη_pos]
    have hmul := mul_le_mul_of_nonneg_left hsum_le hcoef
    linarith
  linarith

/-- **Theorem `theo::convergence-convex` (unconstrained minimization)**: best-iterate suboptimality
bound for unconstrained AGD descent (`agdDescentStep`) on differentiable convex `l(·, v)`. -/
theorem convergence_convex
    {D : E → Measure V} {l : E → V → ℝ} {gradL : E → V → E}
    {ε L₂ L₃ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hconv : ∀ v, ConvexOn ℝ Set.univ (fun u ↦ l u v))
    (hdiff : ∀ u v, HasFDerivAt (fun y ↦ l y v) (innerSL ℝ (gradL u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ u, IsProbabilityMeasure (D u))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |l xStar v₁ - l xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradL (x r) v‖ ≤ L₃)
    (hlx_int : ∀ r ≤ k, Integrable (l (x r)) (D (x r)))
    (hlStar_int : ∀ r ≤ k, Integrable (l xStar) (D (x r)))
    (hlStar_star_int : Integrable (l xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradL (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = agdDescentStep (η r) (∫ v, gradL (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, l (x r) v ∂(D (x r))) - (∫ v, l xStar v ∂(D xStar))) ≤
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  refine convergence_convex_projected_of_hasFDerivAt (X := Set.univ) (Set.mem_univ xStar)
    hconv hdiff hD hprob hL₂ hlip_v hL₃ hgrad_bd hlx_int hlStar_int hlStar_star_int
    hgrad_int (fun r hr ↦ ?_) hη hη_pos
  rw [Optimization.projSubgradStep_univ, ← agdDescentStep_apply]
  exact hstep r hr

/-- **Theorem `theo::convergence-convex` (concave maximization form)**: best-iterate optimality gap
bound `f(xStar) - f(x r)` for unconstrained AGD ascent (`agdAscentStep`) on differentiable concave
profit functions `π(·, v)`. -/
theorem convergence_concave
    {D : E → Measure V} {π : E → V → ℝ} {gradPi : E → V → E}
    {ε L₂ L₃ : ℝ} {x : ℕ → E} {η : ℕ → ℝ} {xStar : E} {k : ℕ}
    (hconc : ∀ v, ConcaveOn ℝ Set.univ (fun u ↦ π u v))
    (hdiff : ∀ u v, HasFDerivAt (fun y ↦ π y v) (innerSL ℝ (gradPi u v)) u)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ u, IsProbabilityMeasure (D u))
    (hL₂ : 0 ≤ L₂)
    (hlip_v : ∀ v₁ v₂, |π xStar v₁ - π xStar v₂| ≤ L₂ * dist v₁ v₂)
    (hL₃ : 0 ≤ L₃)
    (hgrad_bd : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖gradPi (x r) v‖ ≤ L₃)
    (hπx_int : ∀ r ≤ k, Integrable (π (x r)) (D (x r)))
    (hπStar_int : ∀ r ≤ k, Integrable (π xStar) (D (x r)))
    (hπStar_star_int : Integrable (π xStar) (D xStar))
    (hgrad_int : ∀ r ≤ k, Integrable (gradPi (x r)) (D (x r)))
    (hstep : ∀ r ≤ k,
      x (r + 1) = agdAscentStep (η r) (∫ v, gradPi (x r) v ∂(D (x r))) (x r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ (∫ v, π xStar v ∂(D xStar)) - (∫ v, π (x r) v ∂(D (x r)))) ≤
      (ε * L₂ * ∑ r ∈ Finset.range (k + 1), η r * ‖xStar - x r‖) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      (‖x 0 - xStar‖ ^ 2 + L₃ ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hconv : ∀ v, ConvexOn ℝ Set.univ (fun u ↦ -π u v) := fun v ↦ (hconc v).neg
  have hdiff_neg : ∀ u v, HasFDerivAt (fun y ↦ -π y v) (innerSL ℝ (-gradPi u v)) u := by
    intro u v
    have h := (hdiff u v).neg
    convert h using 1
    rw [map_neg]
  have hlip_neg : ∀ v₁ v₂, |(-π xStar v₁) - (-π xStar v₂)| ≤ L₂ * dist v₁ v₂ := by
    intro v₁ v₂
    have hsub : (-π xStar v₁) - (-π xStar v₂) = -(π xStar v₁ - π xStar v₂) := by ring
    rw [hsub, abs_neg]
    exact hlip_v v₁ v₂
  have hgrad_bd_neg : ∀ r ≤ k, ∀ᵐ v ∂(D (x r)), ‖-gradPi (x r) v‖ ≤ L₃ := by
    intro r hr
    filter_upwards [hgrad_bd r hr] with v hv
    simpa only [norm_neg] using hv
  have hstep_neg : ∀ r ≤ k,
      x (r + 1) = agdDescentStep (η r) (∫ v, -gradPi (x r) v ∂(D (x r))) (x r) := by
    intro r hr
    rw [hstep r hr, agdAscentStep_apply, agdDescentStep_apply, integral_neg, smul_neg,
      sub_neg_eq_add]
  have hres := convergence_convex (l := fun u v ↦ -π u v) (gradL := fun u v ↦ -gradPi u v)
    hconv hdiff_neg hD hprob hL₂ hlip_neg hL₃ hgrad_bd_neg
    (fun r hr ↦ (hπx_int r hr).neg) (fun r hr ↦ (hπStar_int r hr).neg) hπStar_star_int.neg
    (fun r hr ↦ (hgrad_int r hr).neg) hstep_neg hη hη_pos
  have hfun_eq : (fun r ↦ (∫ v, -π (x r) v ∂(D (x r))) - (∫ v, -π xStar v ∂(D xStar))) =
      fun r ↦ (∫ v, π xStar v ∂(D xStar)) - (∫ v, π (x r) v ∂(D (x r))) := by
    ext r
    simp only [integral_neg]
    ring
  rwa [hfun_eq] at hres

end ConvexAGD

/-! ### 2. Price-Only Newsvendor Model (`coro::price-only-converge`) -/

section PriceOnlyNewsvendor

private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {g x : ℝ}
    (hf : HasDerivAt f g x) : HasFDerivAt f (innerSL ℝ g) x := by
  refine hf.hasFDerivAt.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h ↦ by simp [mul_comm]

private lemma integrable_min_of_ae_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q D_m : ℝ} (hq : 0 ≤ q) (hsupp : ∀ᵐ d ∂μ, d ∈ Set.Icc 0 D_m) :
    Integrable (fun d : ℝ ↦ min d q) μ := by
  have hmeas : AEStronglyMeasurable (fun d : ℝ ↦ min d q) μ :=
    (continuous_id.min continuous_const).aestronglyMeasurable
  refine Integrable.of_bound hmeas (min D_m q) ?_
  filter_upwards [hsupp] with d hd
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd.1 hq)]
  exact min_le_min_right q hd.2

private lemma integrable_newsvendorProfit_of_ae_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c s p q D_m : ℝ} (hq : 0 ≤ q) (hsupp : ∀ᵐ d ∂μ, d ∈ Set.Icc 0 D_m) :
    Integrable (fun d : ℝ ↦ newsvendorProfit c s p q d) μ := by
  have hcont : Continuous (fun d : ℝ ↦ newsvendorProfit c s p q d) := by
    simp_rw [newsvendorProfit_apply]
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (|p| * (min D_m q) + |c * q| + |s| * q) ?_
  filter_upwards [hsupp] with d hd
  rw [newsvendorProfit_apply, Real.norm_eq_abs]
  have hmin_nn : 0 ≤ min d q := le_min hd.1 hq
  have hmin_le : min d q ≤ min D_m q := min_le_min_right q hd.2
  have hmax_nn : 0 ≤ max (q - d) 0 := le_max_right _ _
  have hmax_le : max (q - d) 0 ≤ q := max_le (by linarith [hd.1]) hq
  calc |p * min d q - c * q + s * max (q - d) 0|
      ≤ |p * min d q - c * q| + |s * max (q - d) 0| := abs_add_le _ _
    _ ≤ (|p * min d q| + |c * q|) + |s * max (q - d) 0| := by
        linarith [abs_sub (p * min d q) (c * q)]
    _ = |p| * min d q + |c * q| + |s| * max (q - d) 0 := by
        rw [abs_mul p, abs_mul s, abs_of_nonneg hmin_nn, abs_of_nonneg hmax_nn]
    _ ≤ |p| * min D_m q + |c * q| + |s| * q := by
        have h1 : |p| * min d q ≤ |p| * min D_m q :=
          mul_le_mul_of_nonneg_left hmin_le (abs_nonneg p)
        have h2 : |s| * max (q - d) 0 ≤ |s| * q :=
          mul_le_mul_of_nonneg_left hmax_le (abs_nonneg s)
        linarith

/-- **Corollary `coro::price-only-converge` (repaired)**: best-iterate optimality gap bound for the
price-only newsvendor model under `ε`-sensitive demand distributions supported in `[0, D_m]`, with
the exact demand Lipschitz factor `pStar - s`. -/
theorem price_only_convergence
    {c s q D_m ε pStar : ℝ} {D : ℝ → Measure ℝ} {p η : ℕ → ℝ} {k : ℕ}
    (hsp : s ≤ pStar) (hq : 0 ≤ q) (hDm : 0 ≤ D_m)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ p', IsProbabilityMeasure (D p'))
    (hsupp : ∀ p', ∀ᵐ d ∂(D p'), d ∈ Set.Icc 0 D_m)
    (hstep : ∀ r ≤ k, p (r + 1) = agdAscentStep (η r) (∫ d, min d q ∂(D (p r))) (p r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ trueNewsvendorObj c s D pStar q - trueNewsvendorObj c s D (p r) q) ≤
      (ε * (pStar - s) * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r|) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      ((p 0 - pStar) ^ 2 + (min D_m q) ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hL₂ : 0 ≤ pStar - s := sub_nonneg.mpr hsp
  have hL₃ : 0 ≤ min D_m q := le_min hDm hq
  have hlip_v : ∀ d₁ d₂,
      |newsvendorProfit c s pStar q d₁ - newsvendorProfit c s pStar q d₂| ≤
        (pStar - s) * dist d₁ d₂ := by
    intro d₁ d₂
    have h := abs_newsvendorProfit_sub_le_demand c s pStar q d₁ d₂
    rwa [abs_of_nonneg hL₂, ← Real.dist_eq] at h
  have hgrad_bd : ∀ r ≤ k, ∀ᵐ d ∂(D (p r)), ‖min d q‖ ≤ min D_m q := by
    intro r _
    filter_upwards [hsupp (p r)] with d hd
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd.1 hq)]
    exact min_le_min_right q hd.2
  have hres := convergence_concave
    (D := D) (π := fun p' d ↦ newsvendorProfit c s p' q d) (gradPi := fun _ d ↦ min d q)
    (ε := ε) (L₂ := pStar - s) (L₃ := min D_m q) (x := p) (η := η) (xStar := pStar) (k := k)
    (fun d ↦ concaveOn_newsvendorProfit_p c s q d)
    (fun p' d ↦ hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_newsvendorProfit_p c s p' q d))
    hD hprob hL₂ hlip_v hL₃ hgrad_bd
    (fun r _ ↦ @integrable_newsvendorProfit_of_ae_Icc (D (p r)) (hprob (p r)) c s (p r) q D_m
      hq (hsupp (p r)))
    (fun r _ ↦ @integrable_newsvendorProfit_of_ae_Icc (D (p r)) (hprob (p r)) c s pStar q D_m
      hq (hsupp (p r)))
    (@integrable_newsvendorProfit_of_ae_Icc (D pStar) (hprob pStar) c s pStar q D_m
      hq (hsupp pStar))
    (fun r _ ↦ @integrable_min_of_ae_Icc (D (p r)) (hprob (p r)) q D_m hq (hsupp (p r)))
    hstep hη hη_pos
  simpa only [trueNewsvendorObj_apply, Real.norm_eq_abs, sq_abs] using hres

/-- When the optimal unit margin satisfies `pStar - s ≤ 1`, `price_only_convergence` recovers the
unscaled bound stated in `coro::price-only-converge` (`analysis.tex:222-231`). -/
theorem price_only_convergence_of_margin_le_one
    {c s q D_m ε pStar : ℝ} {D : ℝ → Measure ℝ} {p η : ℕ → ℝ} {k : ℕ}
    (hsp : s ≤ pStar) (hmargin : pStar - s ≤ 1) (hq : 0 ≤ q) (hDm : 0 ≤ D_m)
    (hD : IsEpsSensitive D ε)
    (hprob : ∀ p', IsProbabilityMeasure (D p'))
    (hsupp : ∀ p', ∀ᵐ d ∂(D p'), d ∈ Set.Icc 0 D_m)
    (hstep : ∀ r ≤ k, p (r + 1) = agdAscentStep (η r) (∫ d, min d q ∂(D (p r))) (p r))
    (hη : ∀ r ≤ k, 0 ≤ η r)
    (hη_pos : 0 < ∑ r ∈ Finset.range (k + 1), η r) :
    ((Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
      fun r ↦ trueNewsvendorObj c s D pStar q - trueNewsvendorObj c s D (p r) q) ≤
      (ε * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r|) /
        (∑ r ∈ Finset.range (k + 1), η r) +
      ((p 0 - pStar) ^ 2 + (min D_m q) ^ 2 * ∑ r ∈ Finset.range (k + 1), (η r) ^ 2) /
        (2 * ∑ r ∈ Finset.range (k + 1), η r) := by
  have hbase := price_only_convergence (c := c) (s := s) (q := q) (D_m := D_m) (ε := ε)
    (pStar := pStar) hsp hq hDm hD hprob hsupp hstep hη hη_pos
  have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r| :=
    Finset.sum_nonneg fun r hr ↦
      mul_nonneg (hη r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) (abs_nonneg _)
  have hnum : ε * (pStar - s) * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r| ≤
      ε * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r| := by
    have hmul := mul_le_mul_of_nonneg_left hmargin hD.nonneg
    have hmul2 := mul_le_mul_of_nonneg_right hmul hsum_nn
    linarith
  have hdiv : (ε * (pStar - s) * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r|) /
      (∑ r ∈ Finset.range (k + 1), η r) ≤
      (ε * ∑ r ∈ Finset.range (k + 1), η r * |pStar - p r|) /
        (∑ r ∈ Finset.range (k + 1), η r) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hη_pos)
  linarith

end PriceOnlyNewsvendor

end Papers.arxiv_2304_13924
