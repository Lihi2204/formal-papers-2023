module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreRegularizer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.Framework
public import Papers.arxiv_2310_04954.InstancesHOC
public import Papers.arxiv_2310_04954.InstancesHOW
public import Papers.arxiv_2310_04954.MoreauProximity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2310_04954.PiecewiseTail

/-!
# Hybrid Ordinary–GMC (HOG) Sparsity-Inducing Regularizer and Figure 1 Witness

This module formalizes the Hybrid Ordinary–GMC (HOG) column of Table 1
(`\label{regularization-funs}`), its Section 3.1 strict-concavity and bias-reduction
conditions, and the Figure 1 (`\label{proximity_curves}`) boundary parameter witness across HOW,
HOC, and HOG in Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing
regularizers for enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`), under standard Lean
axioms.

## Main declarations

- **HOG definitions**: `hogLoss`, `hogGen`, `hogReg`, `hogProx`, with `_def`, `_apply`, symmetry,
  and `hogReg_zero`.
- **HOG framework instantiation & duality**: `hogLoss_eq_phiLoss`, `contDiff_one_hogLoss`,
  `convexOn_hogGen`, `monotoneOn_Ioi_hogLoss`, `bddAbove_hog_conjugate`,
  `exists_max_hog_conjugate`, `deriv_hogGen`, `hog_moreau_duality`.
- **HOG sparsity, nonconvexity, and strict bias reduction**: `hogProx_isSparsityInducing`,
  `hogReg_isSparsityInducingReg`, `not_convexOn_hogReg`, `strictConcaveOn_hogLoss_iff`,
  `hog_less_bias`.
- **Figure 1 boundary parameter witness**: `fig1_boundary_parameters_witness`.

## Source correspondence

- **Table 1 (`\label{regularization-funs}`, HOG column)**: `hogLoss`, `hogReg`, `hogProx`,
  `hog_moreau_duality`.
- **Section 3.1 strict-concavity & bias threshold ($\tau \le \frac{\sqrt{3}}{2}\lambda$)**:
  `strictConcaveOn_hogLoss_iff`, `hog_less_bias`.
- **Figure 1 (`\label{proximity_curves}`)**: `fig1_boundary_parameters_witness`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

/-- Hybrid Ordinary–GMC (HOG) loss function:
$\frac{1}{2} x^2$ for $|x| \le \lambda$, and
$\frac{(\lambda^2 + 4\tau^2)^2 x^2}{8\tau^2(x^2 + 4\tau^2)} - \frac{\lambda^4}{8\tau^2}$ for
$|x| > \lambda$. -/
noncomputable def hogLoss (τ lam x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 / 2
  else (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) -
    lam ^ 4 / (8 * τ ^ 2)

/-- Definitional unfolding of `hogLoss`. -/
theorem hogLoss_def (τ lam x : ℝ) :
    hogLoss τ lam x =
      if |x| ≤ lam then x ^ 2 / 2
      else (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) -
        lam ^ 4 / (8 * τ ^ 2) :=
  rfl

/-- Evaluation of `hogLoss` on the quadratic core $|x| \le \lambda$. -/
@[simp, grind =]
theorem hogLoss_apply_le (τ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    hogLoss τ lam x = x ^ 2 / 2 :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Evaluation of `hogLoss` on the outer tail $|x| > \lambda$. -/
@[simp, grind =]
theorem hogLoss_apply_gt (τ : ℝ) {lam x : ℝ} (hx : lam < |x|) :
    hogLoss τ lam x =
      (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) -
        lam ^ 4 / (8 * τ ^ 2) :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)

/-- Evenness of `hogLoss τ lam`. -/
theorem hogLoss_even (τ lam x : ℝ) : hogLoss τ lam (-x) = hogLoss τ lam x := by
  simp only [hogLoss_def, abs_neg, neg_sq]

/-- Half-quadratic residual of `hogLoss τ lam`. -/
noncomputable def hogGen (τ lam x : ℝ) : ℝ :=
  Optimization.halfQuadResidual (hogLoss τ lam) x

/-- Definitional unfolding of `hogGen`. -/
theorem hogGen_def (τ lam x : ℝ) :
    hogGen τ lam x = Optimization.halfQuadResidual (hogLoss τ lam) x := rfl

/-- Evaluation formula for `hogGen`. -/
@[simp, grind =]
theorem hogGen_apply (τ lam x : ℝ) :
    hogGen τ lam x = x ^ 2 / 2 - hogLoss τ lam x := rfl

/-- Vanishing of `hogGen` on the quadratic core $|x| \le \lambda$. -/
theorem hogGen_apply_le (τ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    hogGen τ lam x = 0 := by
  rw [hogGen_apply, hogLoss_apply_le τ hx, sub_self]

/-- Evenness of `hogGen τ lam`. -/
theorem hogGen_even (τ lam x : ℝ) : hogGen τ lam (-x) = hogGen τ lam x := by
  simp only [hogGen_apply, hogLoss_even, neg_sq]

/-- Generated Hybrid Ordinary–GMC (HOG) regularizer via Legendre–Fenchel transform. -/
noncomputable def hogReg (τ lam y : ℝ) : ℝ :=
  Optimization.legendreRegReal (hogLoss τ lam) lam y

/-- Definitional unfolding of `hogReg`. -/
theorem hogReg_def (τ lam y : ℝ) :
    hogReg τ lam y = Optimization.legendreRegReal (hogLoss τ lam) lam y := rfl

/-- Closed-form proximity operator of the HOG regularizer:
$\max\bigl\{0, |x| - \frac{(\lambda^2 + 4\tau^2)^2 |x|}{(x^2 + 4\tau^2)^2}\bigr\} \cdot
\mathrm{sign}(x)$. -/
noncomputable def hogProx (τ lam x : ℝ) : ℝ :=
  max 0 (|x| - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * |x| / (x ^ 2 + 4 * τ ^ 2) ^ 2) * Real.sign x

/-- Definitional unfolding of `hogProx`. -/
theorem hogProx_def (τ lam x : ℝ) :
    hogProx τ lam x =
      max 0 (|x| - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * |x| / (x ^ 2 + 4 * τ ^ 2) ^ 2) * Real.sign x :=
  rfl

/-- Evaluation formula for `hogProx`. -/
@[simp, grind =]
theorem hogProx_apply (τ lam x : ℝ) :
    hogProx τ lam x =
      max 0 (|x| - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * |x| / (x ^ 2 + 4 * τ ^ 2) ^ 2) * Real.sign x :=
  rfl

/-- Identification of `hogLoss` as an instance of the general framework loss `phiLoss`. -/
theorem hogLoss_eq_phiLoss (τ lam : ℝ) :
    hogLoss τ lam =
      phiLoss (fun t ↦ t ^ 2 / (t ^ 2 + 4 * τ ^ 2))
        lam ((lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2)) (-lam ^ 4 / (8 * τ ^ 2)) := by
  ext x
  simp only [hogLoss_def, phiLoss_def, sq_abs]
  split_ifs
  · rfl
  · rw [div_mul_div_comm]
    ring

private noncomputable def hogTail (τ lam x : ℝ) : ℝ :=
  (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) - lam ^ 4 / (8 * τ ^ 2)

private noncomputable def hogTailDeriv (τ lam x : ℝ) : ℝ :=
  (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x / (x ^ 2 + 4 * τ ^ 2) ^ 2

private lemma hasDerivAt_hogTail {τ : ℝ} (hτ : 0 < τ) (lam x : ℝ) :
    HasDerivAt (hogTail τ lam) (hogTailDeriv τ lam x) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (lam ^ 2 + 4 * τ ^ 2) ^ 2 * t ^ 2)
      ((lam ^ 2 + 4 * τ ^ 2) ^ 2 * (2 * x)) x := by
    convert (hasDerivAt_pow 2 x).const_mul ((lam ^ 2 + 4 * τ ^ 2) ^ 2) using 1
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ 8 * τ ^ 2 * (t ^ 2 + 4 * τ ^ 2))
      (8 * τ ^ 2 * (2 * x)) x := by
    convert ((hasDerivAt_pow 2 x).add_const (4 * τ ^ 2)).const_mul (8 * τ ^ 2) using 1
    ring
  have hden_pos : 0 < 8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2) := by positivity
  have hxc : 0 < x ^ 2 + 4 * τ ^ 2 := by positivity
  refine ((hnum.div hden hden_pos.ne').sub_const _).congr_deriv ?_
  rw [hogTailDeriv]
  field_simp [hτ.ne', hxc.ne']
  ring

private lemma hogTail_even (τ lam x : ℝ) : hogTail τ lam (-x) = hogTail τ lam x := by
  simp only [hogTail, neg_sq]

private lemma hogTail_lam {τ : ℝ} (hτ : 0 < τ) (lam : ℝ) : hogTail τ lam lam = lam ^ 2 / 2 := by
  have hpos : 0 < lam ^ 2 + 4 * τ ^ 2 := by positivity
  rw [hogTail]
  field_simp [hτ.ne', hpos.ne']
  ring

private lemma hogTailDeriv_lam {τ : ℝ} (hτ : 0 < τ) (lam : ℝ) :
    hogTailDeriv τ lam lam = lam := by
  have hpos : 0 < lam ^ 2 + 4 * τ ^ 2 := by positivity
  rw [hogTailDeriv]
  field_simp [hpos.ne']

private lemma hogLoss_le_bound {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (x : ℝ) :
    hogLoss τ lam x ≤ (lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2) + lam ^ 2 / 2 := by
  by_cases hx : |x| ≤ lam
  · rw [hogLoss_apply_le τ hx]
    have hx2 : x ^ 2 ≤ lam ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hlam])
    linarith [show 0 ≤ (lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2) by positivity]
  · rw [hogLoss_apply_gt τ (lt_of_not_ge hx)]
    have halg : (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) =
        (lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2) * (x ^ 2 / (x ^ 2 + 4 * τ ^ 2)) := by
      field_simp
    have hfrac : x ^ 2 / (x ^ 2 + 4 * τ ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hfrac
      (by positivity : 0 ≤ (lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2))
    rw [mul_one, ← halg] at hmul
    linarith [show 0 ≤ lam ^ 4 / (8 * τ ^ 2) by positivity, sq_nonneg lam]

/-- For $\tau > 0$ and $\lambda > 0$, `hogLoss τ lam` is continuously differentiable on
$\mathbb{R}$. -/
theorem contDiff_one_hogLoss {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ContDiff ℝ 1 (hogLoss τ lam) := by
  change ContDiff ℝ 1 (pieceLoss lam (hogTail τ lam))
  refine contDiff_one_pieceLoss hlam (hogTail_even τ lam) (hogTail_lam hτ lam)
    (hogTailDeriv_lam hτ lam) (hasDerivAt_hogTail hτ lam) ?_
  change Continuous (fun x : ℝ ↦ (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x / (x ^ 2 + 4 * τ ^ 2) ^ 2)
  fun_prop (disch := intro x; positivity)

/-- For $\tau > 0$ and $\lambda > 0$, the half-quadratic residual `hogGen τ lam` is convex on
$\mathbb{R}$. -/
theorem convexOn_hogGen {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (hogGen τ lam) := by
  change ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (pieceLoss lam (hogTail τ lam)))
  refine convexOn_halfQuadResidual_pieceLoss hlam (hogTail_even τ lam) (hogTail_lam hτ lam)
    (hogTailDeriv_lam hτ lam) (hasDerivAt_hogTail hτ lam) ?_ ?_
  · intro t ht
    rw [hogTailDeriv, sub_nonneg, div_le_iff₀ (by positivity), mul_comm t _]
    have ht2 : lam ^ 2 + 4 * τ ^ 2 ≤ t ^ 2 + 4 * τ ^ 2 :=
      by linarith [pow_le_pow_left₀ hlam.le ht 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht2 2) (hlam.trans_le ht).le
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only [hogTailDeriv]
    have h1 : t₁ ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
    have h2 : t₂ ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
    rw [← sub_nonneg, (by field_simp [h1, h2]; ring :
      (t₂ - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * t₂ / (t₂ ^ 2 + 4 * τ ^ 2) ^ 2) -
        (t₁ - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * t₁ / (t₁ ^ 2 + 4 * τ ^ 2) ^ 2) =
        (t₂ - t₁) *
          (((t₁ ^ 2 + 4 * τ ^ 2) ^ 2 * (t₂ ^ 2 + 4 * τ ^ 2) ^ 2 -
            (lam ^ 2 + 4 * τ ^ 2) ^ 2 * (4 * τ ^ 2) ^ 2) +
          (lam ^ 2 + 4 * τ ^ 2) ^ 2 * t₁ * t₂ * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + 8 * τ ^ 2)) /
          ((t₁ ^ 2 + 4 * τ ^ 2) ^ 2 * (t₂ ^ 2 + 4 * τ ^ 2) ^ 2))]
    have ht1_pos : 0 < t₁ := hlam.trans_le ht₁
    have ht2_pos : 0 < t₂ := hlam.trans_le ht₂
    have hsq1 : lam ^ 2 + 4 * τ ^ 2 ≤ t₁ ^ 2 + 4 * τ ^ 2 := by
      linarith [pow_le_pow_left₀ hlam.le ht₁ 2]
    have hprod_sq : (lam ^ 2 + 4 * τ ^ 2) ^ 2 * (4 * τ ^ 2) ^ 2 ≤
        (t₁ ^ 2 + 4 * τ ^ 2) ^ 2 * (t₂ ^ 2 + 4 * τ ^ 2) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hsq1 2)
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg t₂)) 2)
        (by positivity) (by positivity)
    exact div_nonneg (mul_nonneg (sub_nonneg.2 ht₁₂)
      (add_nonneg (sub_nonneg.2 hprod_sq) (by positivity))) (by positivity)

/-- Vanishing of `hogReg τ lam` at the origin for $\tau > 0$ and $\lambda > 0$. -/
theorem hogReg_zero {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    hogReg τ lam 0 = 0 := by
  have hdiff : Differentiable ℝ (hogLoss τ lam) :=
    (contDiff_one_hogLoss hτ hlam).differentiable one_ne_zero
  have hd0 : deriv (Optimization.halfQuadResidual (hogLoss τ lam)) 0 = 0 :=
    Optimization.deriv_halfQuadResidual_zero (hogLoss_even τ lam) hdiff
  have hval := Optimization.legendreRegReal_deriv_eq hlam (convexOn_hogGen hτ hlam) hdiff 0
  rw [hd0, hogLoss_apply_le τ (by simpa only [abs_zero] using hlam.le)] at hval
  simpa [hogReg_def] using hval

/-- For $\tau > 0$ and $\lambda > 0$, `hogLoss τ lam` is nondecreasing on $(\lambda, \infty)$.
-/
theorem monotoneOn_Ioi_hogLoss {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    MonotoneOn (hogLoss τ lam) (Set.Ioi lam) := by
  intro x (hx : lam < x) y (hy : lam < y) hxy
  rw [hogLoss_apply_gt τ (hx.trans_le (le_abs_self x)),
    hogLoss_apply_gt τ (hy.trans_le (le_abs_self y)), ← sub_nonneg]
  have h1 : x ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
  have h2 : y ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
  rw [(by field_simp [hτ.ne', h1, h2]; ring :
    ((lam ^ 2 + 4 * τ ^ 2) ^ 2 * y ^ 2 / (8 * τ ^ 2 * (y ^ 2 + 4 * τ ^ 2)) -
      lam ^ 4 / (8 * τ ^ 2)) -
      ((lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) -
        lam ^ 4 / (8 * τ ^ 2)) =
      (lam ^ 2 + 4 * τ ^ 2) ^ 2 * (y ^ 2 - x ^ 2) /
        (2 * (x ^ 2 + 4 * τ ^ 2) * (y ^ 2 + 4 * τ ^ 2)))]
  have hxy2 : 0 ≤ y ^ 2 - x ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (hlam.trans hx).le hxy 2)
  positivity

/-- Global upper bound on $x \mapsto \mathrm{hogLoss}(\tau, \lambda, x) - \frac{1}{2}(x - y)^2$
for all $y \in \mathbb{R}$. -/
theorem bddAbove_hog_conjugate {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (y : ℝ) :
    BddAbove (Set.range fun x ↦ hogLoss τ lam x - (x - y) ^ 2 / 2) :=
  ⟨(lam ^ 2 + 4 * τ ^ 2) ^ 2 / (8 * τ ^ 2) + lam ^ 2 / 2,
    Set.forall_mem_range.2 fun x ↦
      (sub_le_self _ (by positivity)).trans (hogLoss_le_bound hτ hlam x)⟩

/-- Exact derivative formula $\mathrm{hogGen}'(\tau, \lambda, x) = \mathrm{hogProx}(\tau,
\lambda, x)$ on $\mathbb{R}$. -/
theorem deriv_hogGen {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (x : ℝ) :
    deriv (hogGen τ lam) x = hogProx τ lam x := by
  change deriv (Optimization.halfQuadResidual (pieceLoss lam (hogTail τ lam))) x = _
  rw [hogProx_apply]
  have hd := deriv_halfQuadResidual_pieceLoss hlam (hogTail_even τ lam) (hogTail_lam hτ lam)
    (hogTailDeriv_lam hτ lam) (hasDerivAt_hogTail hτ lam) ?_ ?_ x
  · simpa only [hogTailDeriv, sq_abs] using hd
  · intro t ht0 htlam
    rw [hogTailDeriv, le_div_iff₀ (by positivity), mul_comm t _]
    have ht2 : t ^ 2 + 4 * τ ^ 2 ≤ lam ^ 2 + 4 * τ ^ 2 :=
      by linarith [pow_le_pow_left₀ ht0.le htlam 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht2 2) ht0.le
  · intro t ht
    rw [hogTailDeriv, sub_nonneg, div_le_iff₀ (by positivity), mul_comm t _]
    have ht2 : lam ^ 2 + 4 * τ ^ 2 ≤ t ^ 2 + 4 * τ ^ 2 :=
      by linarith [pow_le_pow_left₀ hlam.le ht 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht2 2) (hlam.trans_le ht).le

/-- Attainment of the conjugate supremum defining `hogReg τ lam y` for every $y \in \mathbb{R}$. -/
theorem exists_max_hog_conjugate {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (y : ℝ) :
    ∃ x : ℝ,
      IsMaxOn (fun z ↦ hogLoss τ lam z / lam - (z - y) ^ 2 / (2 * lam)) Set.univ x ∧
      hogReg τ lam y = hogLoss τ lam x / lam - (x - y) ^ 2 / (2 * lam) := by
  refine exists_max_conjugate_of_pieceLoss hlam (hogTail_even τ lam) (hogTail_lam hτ lam)
    (hogTailDeriv_lam hτ lam) (hasDerivAt_hogTail hτ lam)
    (by change Continuous (fun x : ℝ ↦ (lam ^ 2 + 4 * τ ^ 2) ^ 2 * x / (x ^ 2 + 4 * τ ^ 2) ^ 2);
        fun_prop (disch := intro x; positivity))
    (convexOn_hogGen hτ hlam) (bddAbove_hog_conjugate hτ hlam) (fun z _ ↦ ?_) y
  let M : ℝ := max lam (z + (lam ^ 2 + 4 * τ ^ 2) ^ 2 / lam ^ 3)
  have hM_lam : lam ≤ M := le_max_left _ _
  have hMpos : 0 < M := hlam.trans_le hM_lam
  refine ⟨M, hM_lam, ?_⟩
  dsimp only [hogTailDeriv]
  have hfrac : (lam ^ 2 + 4 * τ ^ 2) ^ 2 * M / (M ^ 2 + 4 * τ ^ 2) ^ 2 ≤
      (lam ^ 2 + 4 * τ ^ 2) ^ 2 / lam ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    have hM4 : M ^ 4 ≤ (M ^ 2 + 4 * τ ^ 2) ^ 2 :=
      (by ring : M ^ 4 = (M ^ 2) ^ 2).trans_le
        (pow_le_pow_left₀ (sq_nonneg M) (le_add_of_nonneg_right (by positivity)) 2)
    have hM_le : M * lam ^ 3 ≤ (M ^ 2 + 4 * τ ^ 2) ^ 2 :=
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam.le hM_lam 3) hMpos.le).trans_eq
        (by ring)).trans hM4
    exact mul_le_mul_of_nonneg_left hM_le (sq_nonneg _)
  linarith [le_max_right lam (z + (lam ^ 2 + 4 * τ ^ 2) ^ 2 / lam ^ 3)]

/-- Moreau–Fenchel envelope representation of `hogLoss` and unique characterization of the
proximity operator `hogProx`. -/
theorem hog_moreau_duality {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (x y : ℝ) :
    hogLoss τ lam x = moreauEnvReal (hogReg τ lam) lam x ∧
      (IsProxMinimizerReal (hogReg τ lam) lam x y ↔ y = hogProx τ lam x) :=
  moreau_duality_of_loss hlam ((contDiff_one_hogLoss hτ hlam).differentiable one_ne_zero)
    (convexOn_hogGen hτ hlam) (bddAbove_hog_conjugate hτ hlam) (deriv_hogGen hτ hlam) x y

/-- For $\tau > 0$ and $\lambda > 0$, `hogProx τ lam` is sparsity-inducing. -/
theorem hogProx_isSparsityInducing {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    IsSparsityInducing (hogProx τ lam) :=
  isSparsityInducing_of_loss hlam ((contDiff_one_hogLoss hτ hlam).differentiable one_ne_zero)
    (fun _ hz ↦ hogLoss_apply_le τ hz) (deriv_hogGen hτ hlam)

/-- For $\tau > 0$ and $\lambda > 0$, the extended-real HOG regularizer is sparsity-inducing at
scale $\lambda$. -/
theorem hogReg_isSparsityInducingReg {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    IsSparsityInducingReg (Optimization.legendreReg (hogLoss τ lam) lam) lam :=
  isSparsityInducingReg_of_loss hlam ((contDiff_one_hogLoss hτ hlam).differentiable one_ne_zero)
    (convexOn_hogGen hτ hlam) (fun _ hz ↦ hogLoss_apply_le τ hz)

/-- For $\tau > 0$ and $\lambda > 0$, the generated HOG regularizer `hogReg τ lam` is nonconvex
on $\mathbb{R}$. -/
theorem not_convexOn_hogReg {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    ¬ ConvexOn ℝ Set.univ (hogReg τ lam) := by
  refine not_convexOn_legendreRegReal_of_bounded hlam (fun x ↦ ?_)
    (hogLoss_apply_le τ (by simp [abs_of_pos hlam])) (hogLoss_le_bound hτ hlam)
  by_cases hx : |x| ≤ lam
  · rw [hogLoss_apply_le τ hx]
  · rw [hogLoss_apply_gt τ (lt_of_not_ge hx), ← sub_nonneg]
    have hpos : x ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
    rw [(by field_simp [hτ.ne', hpos]; ring : x ^ 2 / 2 -
      ((lam ^ 2 + 4 * τ ^ 2) ^ 2 * x ^ 2 / (8 * τ ^ 2 * (x ^ 2 + 4 * τ ^ 2)) -
        lam ^ 4 / (8 * τ ^ 2)) = (x ^ 2 - lam ^ 2) ^ 2 / (2 * (x ^ 2 + 4 * τ ^ 2)))]
    positivity

/-- Sharp parameter characterization for strict concavity of `hogLoss τ lam` on $(\lambda, \infty)$:
`hogLoss τ lam` is strictly concave on $(\lambda, \infty)$ if and only if
$\tau \le \frac{\sqrt{3}}{2}\lambda$. -/
theorem strictConcaveOn_hogLoss_iff {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    StrictConcaveOn ℝ (Set.Ioi lam) (hogLoss τ lam) ↔ τ ≤ Real.sqrt 3 * lam / 2 := by
  change StrictConcaveOn ℝ (Set.Ioi lam) (pieceLoss lam (hogTail τ lam)) ↔ _
  rw [strictConcaveOn_pieceLoss_iff_strictAntiOn (hasDerivAt_hogTail hτ lam)]
  have hdiff : ∀ x₁ x₂ : ℝ, hogTailDeriv τ lam x₁ - hogTailDeriv τ lam x₂ =
      (lam ^ 2 + 4 * τ ^ 2) ^ 2 * (x₂ - x₁) *
        (x₁ * x₂ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 8 * τ ^ 2) - 16 * τ ^ 4) /
        ((x₁ ^ 2 + 4 * τ ^ 2) ^ 2 * (x₂ ^ 2 + 4 * τ ^ 2) ^ 2) := fun x₁ x₂ ↦ by
    have h1 : x₁ ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
    have h2 : x₂ ^ 2 + 4 * τ ^ 2 ≠ 0 := by positivity
    dsimp only [hogTailDeriv]
    field_simp [h1, h2]
    ring
  constructor
  · intro hanti
    by_contra! hgt
    let b : ℝ := 2 * τ / Real.sqrt 3
    have hlb : lam < b := (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by linarith)
    have hb2 : 3 * b ^ 2 = 4 * τ ^ 2 := by rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    let x₁ : ℝ := (2 * lam + b) / 3
    let x₂ : ℝ := (lam + 2 * b) / 3
    have hx₁ : lam < x₁ := by dsimp [x₁]; linarith
    have hx₂ : lam < x₂ := by dsimp [x₂]; linarith
    have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
    have hlt := hanti hx₁ hx₂ hx₁₂
    have hx₁_pos : 0 < x₁ := hlam.trans hx₁
    have hx₁_b : x₁ < b := by dsimp [x₁]; linarith
    have hx₂_b : x₂ < b := by dsimp [x₂]; linarith
    have hprod1 : x₁ * x₂ < b ^ 2 := by nlinarith
    have hx₁2 : x₁ ^ 2 < b ^ 2 := pow_lt_pow_left₀ hx₁_b hx₁_pos.le (by norm_num)
    have hx₂2 : x₂ ^ 2 < b ^ 2 := pow_lt_pow_left₀ hx₂_b (hlam.trans hx₂).le (by norm_num)
    have hsum2 : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 8 * τ ^ 2 < 12 * τ ^ 2 := by linarith
    have hmul : x₁ * x₂ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 8 * τ ^ 2) < 16 * τ ^ 4 := by
      have h1 := mul_lt_mul' hprod1.le hsum2 (by positivity) (by positivity)
      have h2 : b ^ 2 * (12 * τ ^ 2) = 16 * τ ^ 4 := by nlinarith [hb2]
      linarith
    have hneg : hogTailDeriv τ lam x₁ - hogTailDeriv τ lam x₂ < 0 := by
      rw [hdiff x₁ x₂]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.2 hx₁₂)) (sub_neg.2 hmul))
        (mul_pos (pow_pos (by positivity) 2) (pow_pos (by positivity) 2))
    linarith
  · intro hle x₁ (hx₁ : lam < x₁) x₂ (hx₂ : lam < x₂) hx₁₂
    rw [← sub_pos, hdiff x₁ x₂]
    have h4τ2 : 4 * τ ^ 2 ≤ 3 * lam ^ 2 := by
      have h1 : (2 * τ) ^ 2 ≤ (Real.sqrt 3 * lam) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h1
      linarith
    have hprod1 : lam ^ 2 < x₁ * x₂ := by nlinarith
    have hx₁2 : lam ^ 2 < x₁ ^ 2 := pow_lt_pow_left₀ hx₁ hlam.le (by norm_num)
    have hx₂2 : lam ^ 2 < x₂ ^ 2 := pow_lt_pow_left₀ hx₂ hlam.le (by norm_num)
    have hsum2 : 3 * lam ^ 2 + 8 * τ ^ 2 < x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 8 * τ ^ 2 := by linarith
    have hmul1 : lam ^ 2 * (3 * lam ^ 2 + 8 * τ ^ 2) <
        x₁ * x₂ * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 8 * τ ^ 2) :=
      mul_lt_mul hprod1 hsum2.le (by positivity)
        (mul_nonneg (hlam.trans hx₁).le (hlam.trans hx₂).le)
    have hmul2 : 16 * τ ^ 4 ≤ lam ^ 2 * (3 * lam ^ 2 + 8 * τ ^ 2) := by
      have hfac : lam ^ 2 * (3 * lam ^ 2 + 8 * τ ^ 2) - 16 * τ ^ 4 =
          (3 * lam ^ 2 - 4 * τ ^ 2) * (lam ^ 2 + 4 * τ ^ 2) := by ring
      linarith [mul_nonneg (sub_nonneg.2 h4τ2) (by positivity : 0 ≤ lam ^ 2 + 4 * τ ^ 2)]
    exact div_pos (mul_pos (mul_pos (pow_pos (by positivity) 2) (sub_pos.2 hx₁₂))
      (sub_pos.2 (by linarith))) (mul_pos (pow_pos (by positivity) 2) (pow_pos (by positivity) 2))

/-- Strictly smaller shrinkage bias than $\ell_1$ soft-thresholding for HOG when
$\tau \le \frac{\sqrt{3}}{2}\lambda$: $|x - \mathrm{hogProx}(\tau, \lambda, x)| < \lambda$ for
all $|x| > \lambda$. -/
theorem hog_less_bias {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam)
    (hle : τ ≤ Real.sqrt 3 * lam / 2) :
    ∀ x : ℝ, lam < |x| → |x - hogProx τ lam x| < lam :=
  less_bias_of_loss hlam (hogLoss_eq_phiLoss τ lam) (contDiff_one_hogLoss hτ hlam)
    (monotoneOn_Ioi_hogLoss hτ hlam) ((strictConcaveOn_hogLoss_iff hτ hlam).2 hle)
    (deriv_hogGen hτ hlam)

/-- Boundary shrinkage witness at threshold $\lambda = 1$ with boundary shape parameters
$\sigma = \sqrt{2}$, $\gamma = 1$, and $\tau = \sqrt{3}/2$: HOW, HOC, and HOG all vanish at the
origin, generate nonconvex regularizers whose Moreau envelope objectives are globally convex, are
strictly concave on $(1, \infty)$, and achieve strictly smaller shrinkage bias
$|x - P(x)| < 1 = |x - \mathrm{Real.softThreshold}(1, x)|$ than $\ell_1$ soft-thresholding for
every $|x| > 1$. -/
theorem fig1_boundary_parameters_witness :
    let lam : ℝ := 1
    let σ : ℝ := Real.sqrt 2
    let γ : ℝ := 1
    let τ : ℝ := Real.sqrt 3 / 2
    (howReg σ lam 0 = 0 ∧ hocReg γ lam 0 = 0 ∧ hogReg τ lam 0 = 0) ∧
    (¬ ConvexOn ℝ Set.univ (howReg σ lam) ∧
      ¬ ConvexOn ℝ Set.univ (hocReg γ lam) ∧
      ¬ ConvexOn ℝ Set.univ (hogReg τ lam)) ∧
    StrictConcaveOn ℝ (Set.Ioi lam) (howLoss σ lam) ∧
    StrictConcaveOn ℝ (Set.Ioi lam) (hocLoss γ lam) ∧
    StrictConcaveOn ℝ (Set.Ioi lam) (hogLoss τ lam) ∧
    (∀ x : ℝ, lam < |x| → |x - Real.softThreshold lam x| = lam) ∧
    (∀ x : ℝ, lam < |x| →
      |x - howProx σ lam x| < lam ∧
      |x - hocProx γ lam x| < lam ∧
      |x - hogProx τ lam x| < lam) := by
  intro lam σ γ τ
  have hσ : 0 < σ := Real.sqrt_pos.2 (by norm_num)
  have hτ : 0 < τ := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hσ_le : σ ≤ Real.sqrt 2 * lam := by simp [σ, lam]
  have hτ_le : τ ≤ Real.sqrt 3 * lam / 2 := by simp [τ, lam]
  refine ⟨⟨howReg_zero hσ zero_lt_one, hocReg_zero zero_lt_one zero_lt_one,
      hogReg_zero hτ zero_lt_one⟩,
    ⟨not_convexOn_howReg hσ zero_lt_one, not_convexOn_hocReg zero_lt_one zero_lt_one,
      not_convexOn_hogReg hτ zero_lt_one⟩,
    (strictConcaveOn_howLoss_iff hσ zero_lt_one).2 hσ_le,
    (strictConcaveOn_hocLoss_iff zero_lt_one zero_lt_one).2 le_rfl,
    (strictConcaveOn_hogLoss_iff hτ zero_lt_one).2 hτ_le, ?_, fun x hx ↦ ?_⟩
  · intro x hx
    rcases lt_abs.1 hx with hpos | hneg
    · rw [Real.softThreshold_of_ge zero_le_one hpos.le]
      norm_num [lam]
    · rw [Real.softThreshold_of_le_neg zero_le_one (by linarith)]
      norm_num [lam]
  · exact ⟨how_less_bias hσ zero_lt_one hσ_le x hx,
      hoc_less_bias zero_lt_one zero_lt_one le_rfl x hx,
      hog_less_bias hτ zero_lt_one hτ_le x hx⟩

end Papers.arxiv_2310_04954
