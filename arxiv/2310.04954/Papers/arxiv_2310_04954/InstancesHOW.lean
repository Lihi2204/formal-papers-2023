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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.Framework
public import Papers.arxiv_2310_04954.MoreauProximity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2310_04954.PiecewiseTail

/-!
# Hybrid Ordinary–Welsch (HOW) Sparsity-Inducing Regularizer

This module formalizes the Hybrid Ordinary–Welsch (HOW) column of Table 1
(`\label{regularization-funs}`) and its Section 3.1 strict-concavity and bias-reduction
conditions in Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing
regularizers for enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`), under standard Lean
axioms.

## Main declarations

- **Definitions**: `howLoss`, `howGen`, `howReg`, `howProx`, with `_def`, `_apply`, symmetry,
  and origin-vanishing lemmas (`howReg_zero`, `howProx_zero_right`).
- **Framework instantiation & duality**: `howLoss_eq_phiLoss`, `contDiff_one_howLoss`,
  `convexOn_howGen`, `monotoneOn_Ioi_howLoss`, `bddAbove_how_conjugate`,
  `exists_max_how_conjugate`, `deriv_howGen`, `how_moreau_duality`.
- **Sparsity, nonconvexity, and strict bias reduction**: `howProx_isSparsityInducing`,
  `howReg_isSparsityInducingReg`, `not_convexOn_howReg`, `strictConcaveOn_howLoss_iff`,
  `how_less_bias`.

## Source correspondence

- **Table 1 (`\label{regularization-funs}`, HOW column)**: `howLoss`, `howReg`, `howProx`,
  `how_moreau_duality`.
- **Section 3.1 strict-concavity & bias threshold ($\sigma \le \sqrt{2}\lambda$)**:
  `strictConcaveOn_howLoss_iff`, `how_less_bias`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

/-- Hybrid Ordinary–Welsch (HOW) loss function:
$\frac{1}{2} x^2$ for $|x| \le \lambda$, and
$\frac{\sigma^2}{2}(1 - e^{(\lambda^2 - x^2)/\sigma^2}) + \frac{\lambda^2}{2}$ for $|x| > \lambda$.
-/
noncomputable def howLoss (σ lam x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 / 2
  else σ ^ 2 / 2 * (1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) + lam ^ 2 / 2

/-- Definitional unfolding of `howLoss`. -/
theorem howLoss_def (σ lam x : ℝ) :
    howLoss σ lam x =
      if |x| ≤ lam then x ^ 2 / 2
      else σ ^ 2 / 2 * (1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) + lam ^ 2 / 2 :=
  rfl

/-- Evaluation of `howLoss` on the quadratic core $|x| \le \lambda$. -/
@[simp, grind =]
theorem howLoss_apply_le (σ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    howLoss σ lam x = x ^ 2 / 2 :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Evaluation of `howLoss` on the outer tail $|x| > \lambda$. -/
@[simp, grind =]
theorem howLoss_apply_gt (σ : ℝ) {lam x : ℝ} (hx : lam < |x|) :
    howLoss σ lam x =
      σ ^ 2 / 2 * (1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) + lam ^ 2 / 2 :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)

/-- Evenness of `howLoss σ lam`. -/
theorem howLoss_even (σ lam x : ℝ) : howLoss σ lam (-x) = howLoss σ lam x := by
  simp only [howLoss_def, abs_neg, neg_sq]

/-- Half-quadratic residual of `howLoss σ lam`. -/
noncomputable def howGen (σ lam x : ℝ) : ℝ :=
  Optimization.halfQuadResidual (howLoss σ lam) x

/-- Definitional unfolding of `howGen`. -/
theorem howGen_def (σ lam x : ℝ) :
    howGen σ lam x = Optimization.halfQuadResidual (howLoss σ lam) x := rfl

/-- Evaluation formula for `howGen`. -/
@[simp, grind =]
theorem howGen_apply (σ lam x : ℝ) :
    howGen σ lam x = x ^ 2 / 2 - howLoss σ lam x := rfl

/-- Vanishing of `howGen` on the quadratic core $|x| \le \lambda$. -/
theorem howGen_apply_le (σ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    howGen σ lam x = 0 := by
  rw [howGen_apply, howLoss_apply_le σ hx, sub_self]

/-- Evenness of `howGen σ lam`. -/
theorem howGen_even (σ lam x : ℝ) : howGen σ lam (-x) = howGen σ lam x := by
  simp only [howGen_apply, howLoss_even, neg_sq]

/-- Generated Hybrid Ordinary–Welsch (HOW) regularizer via Legendre–Fenchel transform. -/
noncomputable def howReg (σ lam y : ℝ) : ℝ :=
  Optimization.legendreRegReal (howLoss σ lam) lam y

/-- Definitional unfolding of `howReg`. -/
theorem howReg_def (σ lam y : ℝ) :
    howReg σ lam y = Optimization.legendreRegReal (howLoss σ lam) lam y := rfl

/-- Closed-form proximity operator of the HOW regularizer:
$\max\{0, |x| - |x|\,e^{(\lambda^2 - x^2)/\sigma^2}\} \cdot \mathrm{sign}(x)$. -/
noncomputable def howProx (σ lam x : ℝ) : ℝ :=
  max 0 (|x| - |x| * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) * Real.sign x

/-- Definitional unfolding of `howProx`. -/
theorem howProx_def (σ lam x : ℝ) :
    howProx σ lam x =
      max 0 (|x| - |x| * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) * Real.sign x :=
  rfl

/-- Evaluation formula for `howProx`. -/
@[simp, grind =]
theorem howProx_apply (σ lam x : ℝ) :
    howProx σ lam x =
      max 0 (|x| - |x| * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) * Real.sign x :=
  rfl

/-- Vanishing of `howProx` at `x = 0`. -/
theorem howProx_zero_right (σ lam : ℝ) : howProx σ lam 0 = 0 := by
  rw [howProx_apply, Real.sign_zero, mul_zero]

/-- Identification of `howLoss` as an instance of the general framework loss `phiLoss`. -/
theorem howLoss_eq_phiLoss (σ lam : ℝ) :
    howLoss σ lam =
      phiLoss (fun t ↦ 1 - Real.exp ((lam ^ 2 - t ^ 2) / σ ^ 2))
        lam (σ ^ 2 / 2) (lam ^ 2 / 2) := by
  ext x
  simp only [howLoss_def, phiLoss_def, sq_abs]

private noncomputable def howTail (σ lam x : ℝ) : ℝ :=
  σ ^ 2 / 2 * (1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) + lam ^ 2 / 2

private noncomputable def howTailDeriv (σ lam x : ℝ) : ℝ :=
  x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)

private lemma hasDerivAt_howTail {σ : ℝ} (hσ : 0 < σ) (lam x : ℝ) :
    HasDerivAt (howTail σ lam) (howTailDeriv σ lam x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ (lam ^ 2 - t ^ 2) / σ ^ 2) (-2 * x / σ ^ 2) x := by
    convert ((hasDerivAt_const x (lam ^ 2)).sub (hasDerivAt_pow 2 x)).div_const (σ ^ 2) using 1
    ring
  refine (((hasDerivAt_const x (1 : ℝ)).sub harg.exp).const_mul (σ ^ 2 / 2) |>.add_const
    (lam ^ 2 / 2)).congr_deriv ?_
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [howTailDeriv]
  field_simp [hσ2]
  ring

private lemma howTail_even (σ lam x : ℝ) : howTail σ lam (-x) = howTail σ lam x := by
  simp only [howTail, neg_sq]

private lemma howLoss_le_bound {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : ℝ) :
    howLoss σ lam x ≤ σ ^ 2 / 2 + lam ^ 2 / 2 := by
  by_cases hx : |x| ≤ lam
  · rw [howLoss_apply_le σ hx]
    have hx2 : x ^ 2 ≤ lam ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hlam])
    have hσ2 : 0 < σ ^ 2 / 2 := by positivity
    linarith
  · rw [howLoss_apply_gt σ (lt_of_not_ge hx)]
    have hexp : 0 ≤ σ ^ 2 / 2 * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    linarith

/-- For $\sigma > 0$ and $\lambda > 0$, `howLoss σ lam` is continuously differentiable on
$\mathbb{R}$. -/
theorem contDiff_one_howLoss {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ContDiff ℝ 1 (howLoss σ lam) := by
  change ContDiff ℝ 1 (pieceLoss lam (howTail σ lam))
  refine contDiff_one_pieceLoss hlam (howTail_even σ lam) (by simp [howTail])
    (by simp [howTailDeriv]) (hasDerivAt_howTail hσ lam) ?_
  change Continuous (fun x : ℝ ↦ x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2))
  fun_prop

/-- For $\sigma > 0$ and $\lambda > 0$, the half-quadratic residual `howGen σ lam` is convex on
$\mathbb{R}$. -/
theorem convexOn_howGen {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (howGen σ lam) := by
  change ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (pieceLoss lam (howTail σ lam)))
  refine convexOn_halfQuadResidual_pieceLoss hlam (howTail_even σ lam) (by simp [howTail])
    (by simp [howTailDeriv]) (hasDerivAt_howTail hσ lam) ?_ ?_
  · intro t ht
    rw [howTailDeriv]
    have hexp : Real.exp ((lam ^ 2 - t ^ 2) / σ ^ 2) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ hlam.le ht 2)) (sq_nonneg σ))
    nlinarith [hlam.trans_le ht]
  · intro x hx y hy hxy
    dsimp only [howTailDeriv]
    have hxpos : 0 < x := hlam.trans_le hx
    have hexp_le : Real.exp ((lam ^ 2 - y ^ 2) / σ ^ 2) ≤ Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right
        (by nlinarith [pow_le_pow_left₀ hxpos.le hxy 2]) (sq_nonneg σ))
    have h1_nonneg : 0 ≤ 1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) := sub_nonneg.2
      (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ hlam.le hx 2)) (sq_nonneg σ)))
    rw [show x - x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) =
        x * (1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) by ring,
      show y - y * Real.exp ((lam ^ 2 - y ^ 2) / σ ^ 2) =
        y * (1 - Real.exp ((lam ^ 2 - y ^ 2) / σ ^ 2)) by ring]
    exact mul_le_mul hxy (sub_le_sub_left hexp_le 1) h1_nonneg (hxpos.le.trans hxy)

/-- Vanishing of `howReg σ lam` at the origin for $\sigma > 0$ and $\lambda > 0$. -/
theorem howReg_zero {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    howReg σ lam 0 = 0 := by
  have hdiff : Differentiable ℝ (howLoss σ lam) :=
    (contDiff_one_howLoss hσ hlam).differentiable one_ne_zero
  have hd0 : deriv (Optimization.halfQuadResidual (howLoss σ lam)) 0 = 0 :=
    Optimization.deriv_halfQuadResidual_zero (howLoss_even σ lam) hdiff
  have hval := Optimization.legendreRegReal_deriv_eq hlam (convexOn_howGen hσ hlam) hdiff 0
  rw [hd0, howLoss_apply_le σ (by simpa only [abs_zero] using hlam.le)] at hval
  simpa [howReg_def] using hval

/-- For $\sigma > 0$ and $\lambda > 0$, `howLoss σ lam` is nondecreasing on $(\lambda, \infty)$.
-/
theorem monotoneOn_Ioi_howLoss {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    MonotoneOn (howLoss σ lam) (Set.Ioi lam) := by
  intro x (hx : lam < x) y (hy : lam < y) hxy
  rw [howLoss_apply_gt σ (hx.trans_le (le_abs_self x)),
    howLoss_apply_gt σ (hy.trans_le (le_abs_self y))]
  have hexp : Real.exp ((lam ^ 2 - y ^ 2) / σ ^ 2) ≤ Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (by nlinarith [pow_le_pow_left₀ (hlam.trans hx).le hxy 2]) (sq_nonneg σ))
  gcongr

/-- Global upper bound on $x \mapsto \mathrm{howLoss}(\sigma, \lambda, x) - \frac{1}{2}(x - y)^2$
for all $y \in \mathbb{R}$. -/
theorem bddAbove_how_conjugate {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (y : ℝ) :
    BddAbove (Set.range fun x ↦ howLoss σ lam x - (x - y) ^ 2 / 2) :=
  ⟨σ ^ 2 / 2 + lam ^ 2 / 2, Set.forall_mem_range.2 fun x ↦
    (sub_le_self _ (by positivity)).trans (howLoss_le_bound hσ hlam x)⟩

/-- Exact derivative formula $\mathrm{howGen}'(\sigma, \lambda, x) = \mathrm{howProx}(\sigma,
\lambda, x)$ on $\mathbb{R}$. -/
theorem deriv_howGen {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x : ℝ) :
    deriv (howGen σ lam) x = howProx σ lam x := by
  change deriv (Optimization.halfQuadResidual (pieceLoss lam (howTail σ lam))) x = _
  rw [howProx_apply]
  have hd := deriv_halfQuadResidual_pieceLoss hlam (howTail_even σ lam) (by simp [howTail])
    (by simp [howTailDeriv]) (hasDerivAt_howTail hσ lam) ?_ ?_ x
  · simpa only [howTailDeriv, sq_abs] using hd
  · intro t ht0 htlam
    rw [howTailDeriv]
    have hexp : 1 ≤ Real.exp ((lam ^ 2 - t ^ 2) / σ ^ 2) := Real.one_le_exp_iff.2
      (div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ht0.le htlam 2)) (sq_nonneg σ))
    nlinarith
  · intro t ht
    rw [howTailDeriv]
    have hexp : Real.exp ((lam ^ 2 - t ^ 2) / σ ^ 2) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ hlam.le ht 2)) (sq_nonneg σ))
    nlinarith [hlam.trans_le ht]

/-- Attainment of the conjugate supremum defining `howReg σ lam y` for every $y \in \mathbb{R}$. -/
theorem exists_max_how_conjugate {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (y : ℝ) :
    ∃ x : ℝ,
      IsMaxOn (fun z ↦ howLoss σ lam z / lam - (z - y) ^ 2 / (2 * lam)) Set.univ x ∧
      howReg σ lam y = howLoss σ lam x / lam - (x - y) ^ 2 / (2 * lam) := by
  refine exists_max_conjugate_of_pieceLoss hlam (howTail_even σ lam) (by simp [howTail])
    (by simp [howTailDeriv]) (hasDerivAt_howTail hσ lam)
    (by change Continuous (fun x : ℝ ↦ x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)); fun_prop)
    (convexOn_howGen hσ hlam) (bddAbove_how_conjugate hσ hlam) (fun z _ ↦ ?_) y
  let M : ℝ := max lam (max (Real.sqrt (lam ^ 2 + σ ^ 2 * Real.log 2)) (2 * z))
  have hM_lam : lam ≤ M := le_max_left _ _
  refine ⟨M, hM_lam, ?_⟩
  have hM_sq : lam ^ 2 + σ ^ 2 * Real.log 2 ≤ M ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2)
  have hexp : Real.exp ((lam ^ 2 - M ^ 2) / σ ^ 2) ≤ 1 / 2 := by
    have harg : (lam ^ 2 - M ^ 2) / σ ^ 2 ≤ -Real.log 2 :=
      (div_le_iff₀ (sq_pos_of_pos hσ)).2 (by linarith)
    calc Real.exp ((lam ^ 2 - M ^ 2) / σ ^ 2)
        ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 harg
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  dsimp only [howTailDeriv]
  have h1 := mul_le_mul_of_nonneg_left hexp (hlam.le.trans hM_lam)
  have h2 : 2 * z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-- Moreau–Fenchel envelope representation of `howLoss` and unique characterization of the
proximity operator `howProx`. -/
theorem how_moreau_duality {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (x y : ℝ) :
    howLoss σ lam x = moreauEnvReal (howReg σ lam) lam x ∧
      (IsProxMinimizerReal (howReg σ lam) lam x y ↔ y = howProx σ lam x) :=
  moreau_duality_of_loss hlam ((contDiff_one_howLoss hσ hlam).differentiable one_ne_zero)
    (convexOn_howGen hσ hlam) (bddAbove_how_conjugate hσ hlam) (deriv_howGen hσ hlam) x y

/-- For $\sigma > 0$ and $\lambda > 0$, `howProx σ lam` is sparsity-inducing. -/
theorem howProx_isSparsityInducing {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    IsSparsityInducing (howProx σ lam) :=
  isSparsityInducing_of_loss hlam ((contDiff_one_howLoss hσ hlam).differentiable one_ne_zero)
    (fun _ hz ↦ howLoss_apply_le σ hz) (deriv_howGen hσ hlam)

/-- For $\sigma > 0$ and $\lambda > 0$, the extended-real HOW regularizer is sparsity-inducing at
scale $\lambda$. -/
theorem howReg_isSparsityInducingReg {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    IsSparsityInducingReg (Optimization.legendreReg (howLoss σ lam) lam) lam :=
  isSparsityInducingReg_of_loss hlam ((contDiff_one_howLoss hσ hlam).differentiable one_ne_zero)
    (convexOn_howGen hσ hlam) (fun _ hz ↦ howLoss_apply_le σ hz)

/-- For $\sigma > 0$ and $\lambda > 0$, the generated HOW regularizer `howReg σ lam` is nonconvex
on $\mathbb{R}$. -/
theorem not_convexOn_howReg {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    ¬ ConvexOn ℝ Set.univ (howReg σ lam) := by
  refine not_convexOn_legendreRegReal_of_bounded hlam (fun x ↦ ?_)
    (howLoss_apply_le σ (by simp [abs_of_pos hlam])) (howLoss_le_bound hσ hlam)
  by_cases hx : |x| ≤ lam
  · rw [howLoss_apply_le σ hx]
  · rw [howLoss_apply_gt σ (lt_of_not_ge hx)]
    have hexp := Real.add_one_le_exp ((lam ^ 2 - x ^ 2) / σ ^ 2)
    have hneg : (lam ^ 2 - x ^ 2) / σ ^ 2 = -((x ^ 2 - lam ^ 2) / σ ^ 2) := by ring
    have h1 : 1 - Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) ≤ (x ^ 2 - lam ^ 2) / σ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ σ ^ 2 / 2)
    have halg : σ ^ 2 / 2 * ((x ^ 2 - lam ^ 2) / σ ^ 2) = (x ^ 2 - lam ^ 2) / 2 := by
      field_simp [(sq_pos_of_pos hσ).ne']
    linarith

/-- Sharp parameter characterization for strict concavity of `howLoss σ lam` on $(\lambda, \infty)$:
`howLoss σ lam` is strictly concave on $(\lambda, \infty)$ if and only if
$\sigma \le \sqrt{2}\,\lambda$. -/
theorem strictConcaveOn_howLoss_iff {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    StrictConcaveOn ℝ (Set.Ioi lam) (howLoss σ lam) ↔ σ ≤ Real.sqrt 2 * lam := by
  change StrictConcaveOn ℝ (Set.Ioi lam) (pieceLoss lam (howTail σ lam)) ↔ _
  rw [strictConcaveOn_pieceLoss_iff_strictAntiOn (hasDerivAt_howTail hσ lam)]
  have hd2 : ∀ x : ℝ, HasDerivAt (howTailDeriv σ lam)
      ((1 - 2 * x ^ 2 / σ ^ 2) * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) x := by
    intro x
    have harg : HasDerivAt (fun t : ℝ ↦ (lam ^ 2 - t ^ 2) / σ ^ 2) (-2 * x / σ ^ 2) x := by
      convert ((hasDerivAt_const x (lam ^ 2)).sub (hasDerivAt_pow 2 x)).div_const (σ ^ 2) using 1
      ring
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hmul : HasDerivAt (fun t : ℝ ↦ t * Real.exp ((lam ^ 2 - t ^ 2) / σ ^ 2))
        ((1 - 2 * x ^ 2 / σ ^ 2) * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2)) x := by
      convert hid.mul harg.exp using 1
      field_simp [(sq_pos_of_pos hσ).ne']
      ring
    exact hmul
  have hcont : Continuous (howTailDeriv σ lam) :=
    continuous_iff_continuousAt.2 fun x ↦ (hd2 x).continuousAt
  constructor
  · intro hanti
    by_contra! hgt
    let b : ℝ := σ / Real.sqrt 2
    have hlb : lam < b := (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
      (by simpa [mul_comm] using hgt)
    have hb2 : b ^ 2 = σ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hmono : StrictMonoOn (howTailDeriv σ lam) (Set.Ioo lam b) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo lam b) hcont.continuousOn fun x hx ↦ ?_
      rw [interior_Ioo] at hx
      rw [(hd2 x).deriv]
      have hx2 : x ^ 2 < b ^ 2 := pow_lt_pow_left₀ hx.2 (hlam.trans hx.1).le (by norm_num)
      exact mul_pos (sub_pos.2 ((div_lt_one (sq_pos_of_pos hσ)).2 (by linarith)))
        (Real.exp_pos _)
    let x₁ : ℝ := (2 * lam + b) / 3
    let x₂ : ℝ := (lam + 2 * b) / 3
    have hx₁ : x₁ ∈ Set.Ioo lam b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
    have hx₂ : x₂ ∈ Set.Ioo lam b := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
    linarith [hmono hx₁ hx₂ (by dsimp [x₁, x₂]; linarith), hanti hx₁.1 hx₂.1
      (by dsimp [x₁, x₂]; linarith)]
  · intro hle
    refine strictAntiOn_of_deriv_neg (convex_Ioi lam) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hd2 x).deriv]
    have hσ2 : σ ^ 2 ≤ 2 * lam ^ 2 := by
      have h1 : σ ^ 2 ≤ (Real.sqrt 2 * lam) ^ 2 := pow_le_pow_left₀ hσ.le hle 2
      rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
    have hx2 : lam ^ 2 < x ^ 2 := pow_lt_pow_left₀ hx hlam.le (by norm_num)
    exact mul_neg_of_neg_of_pos (sub_neg.2 ((one_lt_div (sq_pos_of_pos hσ)).2 (by linarith)))
      (Real.exp_pos _)

/-- Strictly smaller shrinkage bias than $\ell_1$ soft-thresholding for HOW when
$\sigma \le \sqrt{2}\,\lambda$: $|x - \mathrm{howProx}(\sigma, \lambda, x)| < \lambda$ for all
$|x| > \lambda$. -/
theorem how_less_bias {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hle : σ ≤ Real.sqrt 2 * lam) :
    ∀ x : ℝ, lam < |x| → |x - howProx σ lam x| < lam :=
  less_bias_of_loss hlam (howLoss_eq_phiLoss σ lam) (contDiff_one_howLoss hσ hlam)
    (monotoneOn_Ioi_howLoss hσ hlam) ((strictConcaveOn_howLoss_iff hσ hlam).2 hle)
    (deriv_howGen hσ hlam)

end Papers.arxiv_2310_04954
