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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.Framework
public import Papers.arxiv_2310_04954.MoreauProximity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2310_04954.PiecewiseTail

/-!
# Hybrid Ordinary–Cauchy (HOC) Sparsity-Inducing Regularizer

This module formalizes the Hybrid Ordinary–Cauchy (HOC) column of Table 1
(`\label{regularization-funs}`) and its Section 3.1 strict-concavity and bias-reduction
conditions in Zhi-Yong Wang and Hing Cheung So, *"A framework to generate sparsity-inducing
regularizers for enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`), under standard Lean
axioms.

## Main declarations

- **Definitions**: `hocDelta`, `hocLoss`, `hocGen`, `hocReg`, `hocProx`, with `_def`, `_apply`,
  symmetry, and `hocReg_zero`.
- **Framework instantiation & duality**: `hocLoss_eq_phiLoss`, `contDiff_one_hocLoss`,
  `convexOn_hocGen`, `monotoneOn_Ioi_hocLoss`, `bddAbove_hoc_conjugate`,
  `exists_max_hoc_conjugate`, `deriv_hocGen`, `hoc_moreau_duality`.
- **Sparsity, nonconvexity, and strict bias reduction**: `hocProx_isSparsityInducing`,
  `hocReg_isSparsityInducingReg`, `not_convexOn_hocReg`, `strictConcaveOn_hocLoss_iff`,
  `hoc_less_bias`.

## Source correspondence

- **Table 1 (`\label{regularization-funs}`, HOC column)**: `hocDelta`, `hocLoss`, `hocReg`,
  `hocProx`, `hoc_moreau_duality`.
- **Section 3.1 strict-concavity & bias threshold ($\gamma \le \lambda$)**:
  `strictConcaveOn_hocLoss_iff`, `hoc_less_bias`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

/-- Continuity offset $\delta = \frac{\lambda^2}{2} - \frac{\gamma^2 + \lambda^2}{2}
\ln(1 + \lambda^2 / \gamma^2)$ for the Hybrid Ordinary–Cauchy (HOC) loss. -/
noncomputable def hocDelta (γ lam : ℝ) : ℝ :=
  lam ^ 2 / 2 - (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + lam ^ 2 / γ ^ 2)

/-- Definitional unfolding of `hocDelta`. -/
theorem hocDelta_def (γ lam : ℝ) :
    hocDelta γ lam =
      lam ^ 2 / 2 - (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + lam ^ 2 / γ ^ 2) :=
  rfl

/-- Evaluation formula for `hocDelta`. -/
@[simp, grind =]
theorem hocDelta_apply (γ lam : ℝ) :
    hocDelta γ lam =
      lam ^ 2 / 2 - (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + lam ^ 2 / γ ^ 2) :=
  rfl

/-- Hybrid Ordinary–Cauchy (HOC) loss function:
$\frac{1}{2} x^2$ for $|x| \le \lambda$, and
$\frac{\gamma^2 + \lambda^2}{2}\ln(1 + x^2 / \gamma^2) + \delta$ for $|x| > \lambda$. -/
noncomputable def hocLoss (γ lam x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 / 2
  else (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + x ^ 2 / γ ^ 2) + hocDelta γ lam

/-- Definitional unfolding of `hocLoss`. -/
theorem hocLoss_def (γ lam x : ℝ) :
    hocLoss γ lam x =
      if |x| ≤ lam then x ^ 2 / 2
      else (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + x ^ 2 / γ ^ 2) + hocDelta γ lam :=
  rfl

/-- Evaluation of `hocLoss` on the quadratic core $|x| \le \lambda$. -/
@[simp, grind =]
theorem hocLoss_apply_le (γ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    hocLoss γ lam x = x ^ 2 / 2 :=
  ite_eq_left_iff.2 fun h ↦ absurd hx h

/-- Evaluation of `hocLoss` on the outer tail $|x| > \lambda$. -/
@[simp, grind =]
theorem hocLoss_apply_gt (γ : ℝ) {lam x : ℝ} (hx : lam < |x|) :
    hocLoss γ lam x =
      (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + x ^ 2 / γ ^ 2) + hocDelta γ lam :=
  ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)

/-- Evenness of `hocLoss γ lam`. -/
theorem hocLoss_even (γ lam x : ℝ) : hocLoss γ lam (-x) = hocLoss γ lam x := by
  simp only [hocLoss_def, abs_neg, neg_sq]

/-- Half-quadratic residual of `hocLoss γ lam`. -/
noncomputable def hocGen (γ lam x : ℝ) : ℝ :=
  Optimization.halfQuadResidual (hocLoss γ lam) x

/-- Definitional unfolding of `hocGen`. -/
theorem hocGen_def (γ lam x : ℝ) :
    hocGen γ lam x = Optimization.halfQuadResidual (hocLoss γ lam) x := rfl

/-- Evaluation formula for `hocGen`. -/
@[simp, grind =]
theorem hocGen_apply (γ lam x : ℝ) :
    hocGen γ lam x = x ^ 2 / 2 - hocLoss γ lam x := rfl

/-- Vanishing of `hocGen` on the quadratic core $|x| \le \lambda$. -/
theorem hocGen_apply_le (γ : ℝ) {lam x : ℝ} (hx : |x| ≤ lam) :
    hocGen γ lam x = 0 := by
  rw [hocGen_apply, hocLoss_apply_le γ hx, sub_self]

/-- Evenness of `hocGen γ lam`. -/
theorem hocGen_even (γ lam x : ℝ) : hocGen γ lam (-x) = hocGen γ lam x := by
  simp only [hocGen_apply, hocLoss_even, neg_sq]

/-- Generated Hybrid Ordinary–Cauchy (HOC) regularizer via Legendre–Fenchel transform. -/
noncomputable def hocReg (γ lam y : ℝ) : ℝ :=
  Optimization.legendreRegReal (hocLoss γ lam) lam y

/-- Definitional unfolding of `hocReg`. -/
theorem hocReg_def (γ lam y : ℝ) :
    hocReg γ lam y = Optimization.legendreRegReal (hocLoss γ lam) lam y := rfl

/-- Closed-form proximity operator of the HOC regularizer:
$\max\bigl\{0, |x| - \frac{(\gamma^2 + \lambda^2)|x|}{\gamma^2 + x^2}\bigr\} \cdot
\mathrm{sign}(x)$. -/
noncomputable def hocProx (γ lam x : ℝ) : ℝ :=
  max 0 (|x| - (γ ^ 2 + lam ^ 2) * |x| / (γ ^ 2 + x ^ 2)) * Real.sign x

/-- Definitional unfolding of `hocProx`. -/
theorem hocProx_def (γ lam x : ℝ) :
    hocProx γ lam x =
      max 0 (|x| - (γ ^ 2 + lam ^ 2) * |x| / (γ ^ 2 + x ^ 2)) * Real.sign x :=
  rfl

/-- Evaluation formula for `hocProx`. -/
@[simp, grind =]
theorem hocProx_apply (γ lam x : ℝ) :
    hocProx γ lam x =
      max 0 (|x| - (γ ^ 2 + lam ^ 2) * |x| / (γ ^ 2 + x ^ 2)) * Real.sign x :=
  rfl

/-- Identification of `hocLoss` as an instance of the general framework loss `phiLoss`. -/
theorem hocLoss_eq_phiLoss (γ lam : ℝ) :
    hocLoss γ lam =
      phiLoss (fun t ↦ Real.log (1 + t ^ 2 / γ ^ 2))
        lam ((γ ^ 2 + lam ^ 2) / 2) (hocDelta γ lam) := by
  ext x
  simp only [hocLoss_def, phiLoss_def, sq_abs]

private noncomputable def hocTail (γ lam x : ℝ) : ℝ :=
  (γ ^ 2 + lam ^ 2) / 2 * Real.log (1 + x ^ 2 / γ ^ 2) + hocDelta γ lam

private noncomputable def hocTailDeriv (γ lam x : ℝ) : ℝ :=
  (γ ^ 2 + lam ^ 2) * x / (γ ^ 2 + x ^ 2)

private lemma hasDerivAt_hocTail {γ : ℝ} (hγ : 0 < γ) (lam x : ℝ) :
    HasDerivAt (hocTail γ lam) (hocTailDeriv γ lam x) x := by
  have harg : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 / γ ^ 2) (2 * x / γ ^ 2) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const (γ ^ 2)) using 1
    ring
  have hpos1 : 0 < 1 + x ^ 2 / γ ^ 2 := by positivity
  have hpos2 : 0 < γ ^ 2 + x ^ 2 := by positivity
  refine ((harg.log hpos1.ne').const_mul ((γ ^ 2 + lam ^ 2) / 2) |>.add_const
    (hocDelta γ lam)).congr_deriv ?_
  rw [hocTailDeriv]
  field_simp [hγ.ne', hpos1.ne', hpos2.ne']

private lemma hocTail_even (γ lam x : ℝ) : hocTail γ lam (-x) = hocTail γ lam x := by
  simp only [hocTail, neg_sq]

private lemma hocTail_lam (γ lam : ℝ) : hocTail γ lam lam = lam ^ 2 / 2 := by
  simp only [hocTail, hocDelta_apply]
  ring

private lemma hocTailDeriv_lam {γ : ℝ} (hγ : 0 < γ) (lam : ℝ) :
    hocTailDeriv γ lam lam = lam := by
  have hpos : 0 < γ ^ 2 + lam ^ 2 := by positivity
  rw [hocTailDeriv]
  field_simp [hpos.ne']

/-- For $\gamma > 0$ and $\lambda > 0$, `hocLoss γ lam` is continuously differentiable on
$\mathbb{R}$. -/
theorem contDiff_one_hocLoss {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ContDiff ℝ 1 (hocLoss γ lam) := by
  change ContDiff ℝ 1 (pieceLoss lam (hocTail γ lam))
  refine contDiff_one_pieceLoss hlam (hocTail_even γ lam) (hocTail_lam γ lam)
    (hocTailDeriv_lam hγ lam) (hasDerivAt_hocTail hγ lam) ?_
  change Continuous (fun x : ℝ ↦ (γ ^ 2 + lam ^ 2) * x / (γ ^ 2 + x ^ 2))
  fun_prop (disch := intro x; positivity)

/-- For $\gamma > 0$ and $\lambda > 0$, the half-quadratic residual `hocGen γ lam` is convex on
$\mathbb{R}$. -/
theorem convexOn_hocGen {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (hocGen γ lam) := by
  change ConvexOn ℝ Set.univ (Optimization.halfQuadResidual (pieceLoss lam (hocTail γ lam)))
  refine convexOn_halfQuadResidual_pieceLoss hlam (hocTail_even γ lam) (hocTail_lam γ lam)
    (hocTailDeriv_lam hγ lam) (hasDerivAt_hocTail hγ lam) ?_ ?_
  · intro t ht
    rw [hocTailDeriv, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hlam.le ht 2, hlam.trans_le ht]
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    dsimp only [hocTailDeriv]
    have h1 : γ ^ 2 + t₁ ^ 2 ≠ 0 := by positivity
    have h2 : γ ^ 2 + t₂ ^ 2 ≠ 0 := by positivity
    rw [← sub_nonneg, (by field_simp [h1, h2]; ring :
      (t₂ - (γ ^ 2 + lam ^ 2) * t₂ / (γ ^ 2 + t₂ ^ 2)) -
        (t₁ - (γ ^ 2 + lam ^ 2) * t₁ / (γ ^ 2 + t₁ ^ 2)) =
        (t₂ - t₁) * (γ ^ 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - lam ^ 2) +
          t₁ * t₂ * (t₁ * t₂ + lam ^ 2)) / ((γ ^ 2 + t₁ ^ 2) * (γ ^ 2 + t₂ ^ 2)))]
    have ht1_pos : 0 < t₁ := hlam.trans_le ht₁
    have ht2_pos : 0 < t₂ := hlam.trans_le ht₂
    have hsq1 : lam ^ 2 ≤ t₁ ^ 2 := pow_le_pow_left₀ hlam.le ht₁ 2
    have hprod : lam ^ 2 ≤ t₁ * t₂ := by nlinarith
    exact div_nonneg (mul_nonneg (sub_nonneg.2 ht₁₂)
      (add_nonneg (mul_nonneg (sq_nonneg γ) (by nlinarith [sq_nonneg t₂])) (by positivity)))
      (by positivity)

/-- Vanishing of `hocReg γ lam` at the origin for $\gamma > 0$ and $\lambda > 0$. -/
theorem hocReg_zero {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    hocReg γ lam 0 = 0 := by
  have hdiff : Differentiable ℝ (hocLoss γ lam) :=
    (contDiff_one_hocLoss hγ hlam).differentiable one_ne_zero
  have hd0 : deriv (Optimization.halfQuadResidual (hocLoss γ lam)) 0 = 0 :=
    Optimization.deriv_halfQuadResidual_zero (hocLoss_even γ lam) hdiff
  have hval := Optimization.legendreRegReal_deriv_eq hlam (convexOn_hocGen hγ hlam) hdiff 0
  rw [hd0, hocLoss_apply_le γ (by simpa only [abs_zero] using hlam.le)] at hval
  simpa [hocReg_def] using hval

/-- For $\gamma > 0$ and $\lambda > 0$, `hocLoss γ lam` is nondecreasing on $(\lambda, \infty)$.
-/
theorem monotoneOn_Ioi_hocLoss {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    MonotoneOn (hocLoss γ lam) (Set.Ioi lam) := by
  intro x (hx : lam < x) y (hy : lam < y) hxy
  rw [hocLoss_apply_gt γ (hx.trans_le (le_abs_self x)),
    hocLoss_apply_gt γ (hy.trans_le (le_abs_self y))]
  have hxpos : 0 < x := hlam.trans hx
  have hlog : Real.log (1 + x ^ 2 / γ ^ 2) ≤ Real.log (1 + y ^ 2 / γ ^ 2) :=
    Real.log_le_log (by positivity) (by gcongr)
  gcongr

/-- Global upper bound on $x \mapsto \mathrm{hocLoss}(\gamma, \lambda, x) - \frac{1}{2}(x - y)^2$
for all $y \in \mathbb{R}$. -/
theorem bddAbove_hoc_conjugate {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (y : ℝ) :
    BddAbove (Set.range fun x ↦ hocLoss γ lam x - (x - y) ^ 2 / 2) := by
  let K : ℝ := 2 * (γ ^ 2 + lam ^ 2) / γ ^ 2
  have hK : 0 < K := by positivity
  refine ⟨max (lam ^ 2 / 2)
    (γ ^ 2 / 4 + (γ ^ 2 + lam ^ 2) / 2 * (Real.log K - 1) + hocDelta γ lam + y ^ 2 / 2),
    Set.forall_mem_range.2 fun x ↦ ?_⟩
  by_cases hx : |x| ≤ lam
  · rw [hocLoss_apply_le γ hx]
    have hx2 : x ^ 2 ≤ lam ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hlam])
    exact le_max_of_le_left (by linarith [sq_nonneg (x - y)])
  · rw [hocLoss_apply_gt γ (lt_of_not_ge hx)]
    have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + x ^ 2 / γ ^ 2) / K)
    rw [Real.log_div (by positivity) hK.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (γ ^ 2 + lam ^ 2) / 2)
    have hgl : γ ^ 2 + lam ^ 2 ≠ 0 := by positivity
    have halg : (γ ^ 2 + lam ^ 2) / 2 * ((1 + x ^ 2 / γ ^ 2) / K - 1) =
        x ^ 2 / 4 + γ ^ 2 / 4 - (γ ^ 2 + lam ^ 2) / 2 := by
      dsimp only [K]
      field_simp [hγ.ne', hgl]
      ring
    rw [mul_sub, halg] at hmul
    exact le_max_of_le_right (by linarith [sq_nonneg (x - 2 * y)])

/-- Exact derivative formula $\mathrm{hocGen}'(\gamma, \lambda, x) = \mathrm{hocProx}(\gamma,
\lambda, x)$ on $\mathbb{R}$. -/
theorem deriv_hocGen {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (x : ℝ) :
    deriv (hocGen γ lam) x = hocProx γ lam x := by
  change deriv (Optimization.halfQuadResidual (pieceLoss lam (hocTail γ lam))) x = _
  rw [hocProx_apply]
  have hd := deriv_halfQuadResidual_pieceLoss hlam (hocTail_even γ lam) (hocTail_lam γ lam)
    (hocTailDeriv_lam hγ lam) (hasDerivAt_hocTail hγ lam) ?_ ?_ x
  · simpa only [hocTailDeriv, sq_abs] using hd
  · intro t ht0 htlam
    rw [hocTailDeriv, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ ht0.le htlam 2]
  · intro t ht
    rw [hocTailDeriv, sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hlam.le ht 2, hlam.trans_le ht]

/-- Attainment of the conjugate supremum defining `hocReg γ lam y` for every $y \in \mathbb{R}$. -/
theorem exists_max_hoc_conjugate {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (y : ℝ) :
    ∃ x : ℝ,
      IsMaxOn (fun z ↦ hocLoss γ lam z / lam - (z - y) ^ 2 / (2 * lam)) Set.univ x ∧
      hocReg γ lam y = hocLoss γ lam x / lam - (x - y) ^ 2 / (2 * lam) := by
  refine exists_max_conjugate_of_pieceLoss hlam (hocTail_even γ lam) (hocTail_lam γ lam)
    (hocTailDeriv_lam hγ lam) (hasDerivAt_hocTail hγ lam)
    (by change Continuous (fun x : ℝ ↦ (γ ^ 2 + lam ^ 2) * x / (γ ^ 2 + x ^ 2));
        fun_prop (disch := intro x; positivity))
    (convexOn_hocGen hγ hlam) (bddAbove_hoc_conjugate hγ hlam) (fun z _ ↦ ?_) y
  let M : ℝ := max lam (z + (γ ^ 2 + lam ^ 2) / lam)
  have hM_lam : lam ≤ M := le_max_left _ _
  have hMpos : 0 < M := hlam.trans_le hM_lam
  refine ⟨M, hM_lam, ?_⟩
  dsimp only [hocTailDeriv]
  have hfrac : (γ ^ 2 + lam ^ 2) * M / (γ ^ 2 + M ^ 2) ≤ (γ ^ 2 + lam ^ 2) / lam := by
    rw [div_le_div_iff₀ (by positivity) hlam]
    nlinarith [show lam * M ≤ M ^ 2 by nlinarith, show 0 ≤ γ ^ 2 + lam ^ 2 by positivity,
      sq_nonneg γ]
  linarith [le_max_right lam (z + (γ ^ 2 + lam ^ 2) / lam)]

/-- Moreau–Fenchel envelope representation of `hocLoss` and unique characterization of the
proximity operator `hocProx`. -/
theorem hoc_moreau_duality {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (x y : ℝ) :
    hocLoss γ lam x = moreauEnvReal (hocReg γ lam) lam x ∧
      (IsProxMinimizerReal (hocReg γ lam) lam x y ↔ y = hocProx γ lam x) :=
  moreau_duality_of_loss hlam ((contDiff_one_hocLoss hγ hlam).differentiable one_ne_zero)
    (convexOn_hocGen hγ hlam) (bddAbove_hoc_conjugate hγ hlam) (deriv_hocGen hγ hlam) x y

/-- For $\gamma > 0$ and $\lambda > 0$, `hocProx γ lam` is sparsity-inducing. -/
theorem hocProx_isSparsityInducing {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    IsSparsityInducing (hocProx γ lam) :=
  isSparsityInducing_of_loss hlam ((contDiff_one_hocLoss hγ hlam).differentiable one_ne_zero)
    (fun _ hz ↦ hocLoss_apply_le γ hz) (deriv_hocGen hγ hlam)

/-- For $\gamma > 0$ and $\lambda > 0$, the extended-real HOC regularizer is sparsity-inducing at
scale $\lambda$. -/
theorem hocReg_isSparsityInducingReg {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    IsSparsityInducingReg (Optimization.legendreReg (hocLoss γ lam) lam) lam :=
  isSparsityInducingReg_of_loss hlam ((contDiff_one_hocLoss hγ hlam).differentiable one_ne_zero)
    (convexOn_hocGen hγ hlam) (fun _ hz ↦ hocLoss_apply_le γ hz)

private lemma log_one_add_sq_le_two_abs (u : ℝ) :
    Real.log (1 + u ^ 2) ≤ 2 * |u| := by
  have h1 : 1 + u ^ 2 ≤ (1 + |u|) ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
  have h2 : Real.log (1 + u ^ 2) ≤ Real.log ((1 + |u|) ^ 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow, Nat.cast_ofNat] at h2
  have h3 : Real.log (1 + |u|) ≤ |u| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |u|)]
  linarith

/-- For $\gamma > 0$ and $\lambda > 0$, the generated HOC regularizer `hocReg γ lam` is nonconvex
on $\mathbb{R}$. -/
theorem not_convexOn_hocReg {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ¬ ConvexOn ℝ Set.univ (hocReg γ lam) := by
  intro hcv
  have hcoe : ∀ y : ℝ,
      ((hocReg γ lam y : ℝ) : EReal) = Optimization.legendreReg (hocLoss γ lam) lam y :=
    fun y ↦ Optimization.coe_legendreRegReal_eq hlam (bddAbove_hoc_conjugate hγ hlam y)
  have hL0 : ∀ x : ℝ, hocLoss γ lam x ≤ x ^ 2 / 2 := by
    intro x
    by_cases hx : |x| ≤ lam
    · rw [hocLoss_apply_le γ hx]
    · rw [hocLoss_apply_gt γ (lt_of_not_ge hx), hocDelta_apply]
      have hsub : Real.log (1 + x ^ 2 / γ ^ 2) - Real.log (1 + lam ^ 2 / γ ^ 2) =
          Real.log ((1 + x ^ 2 / γ ^ 2) / (1 + lam ^ 2 / γ ^ 2)) :=
        (Real.log_div (by positivity) (by positivity)).symm
      have hlog := Real.log_le_sub_one_of_pos
        (by positivity : 0 < (1 + x ^ 2 / γ ^ 2) / (1 + lam ^ 2 / γ ^ 2))
      have hgl : γ ^ 2 + lam ^ 2 ≠ 0 := by positivity
      have halg1 : (1 + x ^ 2 / γ ^ 2) / (1 + lam ^ 2 / γ ^ 2) - 1 =
          (x ^ 2 - lam ^ 2) / (γ ^ 2 + lam ^ 2) := by
        field_simp [hγ.ne', hgl]
        ring
      rw [halg1] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (γ ^ 2 + lam ^ 2) / 2)
      have halg2 : (γ ^ 2 + lam ^ 2) / 2 * ((x ^ 2 - lam ^ 2) / (γ ^ 2 + lam ^ 2)) =
          (x ^ 2 - lam ^ 2) / 2 := by
        field_simp [hgl]
      rw [← hsub] at hmul
      linarith
  have hR0 : hocReg γ lam 0 ≤ 0 := by
    rw [← EReal.coe_le_coe_iff, hcoe 0, Optimization.legendreReg_apply]
    refine iSup_le fun x ↦ EReal.coe_le_coe_iff.2 ?_
    exact (by field_simp [hlam.ne']; ring :
      hocLoss γ lam x / lam - (x - 0) ^ 2 / (2 * lam) =
        (hocLoss γ lam x - x ^ 2 / 2) / lam) ▸
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hL0 x)) hlam.le
  have hRlam : lam / 2 ≤ hocReg γ lam lam := by
    have hterm := le_iSup
      (fun z : ℝ ↦ ((hocLoss γ lam z / lam - (z - lam) ^ 2 / (2 * lam) : ℝ) : EReal)) lam
    rw [← Optimization.legendreReg_apply, ← hcoe lam, EReal.coe_le_coe_iff,
      hocLoss_apply_le γ (by simp [abs_of_pos hlam])] at hterm
    have halg : lam ^ 2 / 2 / lam - (lam - lam) ^ 2 / (2 * lam) = lam / 2 := by
      field_simp [hlam.ne']
      ring
    linarith
  let A : ℝ := (γ ^ 2 + lam ^ 2) / 2
  let K : ℝ := (γ ^ 2 + lam ^ 2) / γ
  let C₀ : ℝ := max (lam ^ 2 / 2) (2 * K ^ 2 + |hocDelta γ lam|)
  let C₁ : ℝ := 4 * A / lam
  have hA : 0 < A := by positivity
  have hC₀ : 0 < C₀ := lt_max_of_lt_left (by positivity)
  have hC₁ : 0 < C₁ := by positivity
  have hR_ub : ∀ y : ℝ, 0 ≤ y →
      hocReg γ lam y ≤ C₀ / lam + C₁ * Real.sqrt (2 * y / γ) := by
    intro y hy
    rw [← EReal.coe_le_coe_iff, hcoe y, Optimization.legendreReg_apply]
    refine iSup_le fun x ↦ EReal.coe_le_coe_iff.2 ?_
    have hpoint : hocLoss γ lam x - (x - y) ^ 2 / 2 ≤
        C₀ + 4 * A * Real.sqrt (2 * y / γ) := by
      by_cases hx : |x| ≤ lam
      · rw [hocLoss_apply_le γ hx]
        have hx2 : x ^ 2 ≤ lam ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos hlam])
        have h1 : x ^ 2 / 2 ≤ C₀ := (by linarith : x ^ 2 / 2 ≤ lam ^ 2 / 2).trans
          (le_max_left _ _)
        have h2 : 0 ≤ 4 * A * Real.sqrt (2 * y / γ) := by positivity
        linarith [sq_nonneg (x - y)]
      · rw [hocLoss_apply_gt γ (lt_of_not_ge hx)]
        change A * Real.log (1 + x ^ 2 / γ ^ 2) + hocDelta γ lam - (x - y) ^ 2 / 2 ≤ _
        rcases le_or_gt |x| (2 * y) with hxy_le | hxy_gt
        · have hlog1 : Real.log (1 + x ^ 2 / γ ^ 2) ≤ 2 * Real.log (1 + |x / γ|) := by
            have hsq : 1 + x ^ 2 / γ ^ 2 ≤ (1 + |x / γ|) ^ 2 := by
              rw [abs_div, abs_of_pos hγ]
              have hdiv_sq : (|x| / γ) ^ 2 = x ^ 2 / γ ^ 2 := by rw [div_pow, sq_abs]
              have hnonneg : 0 ≤ |x| / γ := by positivity
              nlinarith
            have h := Real.log_le_log (by positivity) hsq
            rwa [Real.log_pow, Nat.cast_ofNat] at h
          have hlog2 : Real.log (1 + |x / γ|) ≤ 2 * Real.sqrt (|x| / γ) := by
            have h1 : 1 + |x / γ| = 1 + (Real.sqrt (|x| / γ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity), abs_div, abs_of_pos hγ]
            rw [h1]
            have h := log_one_add_sq_le_two_abs (Real.sqrt (|x| / γ))
            rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at h
          have hlog4 : Real.log (1 + x ^ 2 / γ ^ 2) ≤ 4 * Real.sqrt (2 * y / γ) := by
            have hsqrt : Real.sqrt (|x| / γ) ≤ Real.sqrt (2 * y / γ) :=
              Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxy_le hγ.le)
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlog4 hA.le
          have hdel : hocDelta γ lam ≤ C₀ :=
            (le_abs_self _).trans ((le_add_of_nonneg_left (by positivity)).trans
              (le_max_right _ _))
          linarith [sq_nonneg (x - y)]
        · have hdiff_lb : |x| / 2 ≤ |x - y| := by
            have htri : |x| ≤ |x - y| + y := by
              have h := abs_add_le (x - y) y
              rwa [sub_add_cancel, abs_of_nonneg hy] at h
            linarith
          have hsq_lb : x ^ 2 / 4 ≤ (x - y) ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) hdiff_lb 2
            rwa [div_pow, sq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
          have hlog1 : Real.log (1 + x ^ 2 / γ ^ 2) ≤ 2 * (|x| / γ) := by
            have h := log_one_add_sq_le_two_abs (x / γ)
            rwa [div_pow, abs_div, abs_of_pos hγ] at h
          have hmul : A * Real.log (1 + x ^ 2 / γ ^ 2) ≤ K * |x| := by
            have h := mul_le_mul_of_nonneg_left hlog1 hA.le
            refine h.trans_eq ?_
            dsimp only [A, K]
            field_simp [hγ.ne']
          have hquad : K * |x| - x ^ 2 / 8 ≤ 2 * K ^ 2 := by
            have hsq : 0 ≤ (|x| - 4 * K) ^ 2 / 8 := by positivity
            have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
            linarith
          have hdel : hocDelta γ lam ≤ |hocDelta γ lam| := le_abs_self _
          have hcap : 2 * K ^ 2 + hocDelta γ lam ≤ C₀ :=
            (add_le_add_right hdel _).trans (le_max_right _ _)
          have hsqrt_nonneg : 0 ≤ 4 * A * Real.sqrt (2 * y / γ) := by positivity
          linarith
    have halg : hocLoss γ lam x / lam - (x - y) ^ 2 / (2 * lam) =
        (hocLoss γ lam x - (x - y) ^ 2 / 2) / lam := by
      field_simp [hlam.ne']
    have halg2 : C₀ / lam + C₁ * Real.sqrt (2 * y / γ) =
        (C₀ + 4 * A * Real.sqrt (2 * y / γ)) / lam := by
      dsimp only [C₁]
      field_simp [hlam.ne']
    rw [halg, halg2]
    exact div_le_div_of_nonneg_right hpoint hlam.le
  let t : ℝ := max 2 (max (8 * C₀ / lam ^ 2) (128 * C₁ ^ 2 / (γ * lam)))
  have ht2 : 2 ≤ t := le_max_left _ _
  have htpos : 0 < t := by linarith
  have ha0 : 0 ≤ 1 - 1 / t := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) htpos.le)
  have hb0 : 0 ≤ 1 / t := by positivity
  have hconv_pt := hcv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * lam)) ha0 hb0 (by ring)
  have hpt : (1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * lam) = lam := by
    simp only [smul_eq_mul]
    field_simp [htpos.ne']
    ring
  rw [hpt, smul_eq_mul, smul_eq_mul] at hconv_pt
  have hterm1 : (1 / t) * (C₀ / lam) ≤ lam / 8 := by
    have ht_c0 : 8 * C₀ / lam ^ 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
    have hmul : 8 * C₀ ≤ t * lam ^ 2 := (div_le_iff₀ (sq_pos_of_pos hlam)).1 ht_c0
    rw [show (1 / t) * (C₀ / lam) = C₀ / (t * lam) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hterm2 : (1 / t) * (C₁ * Real.sqrt (2 * (t * lam) / γ)) ≤ lam / 8 := by
    have hsqrt_le : Real.sqrt (2 * (t * lam) / γ) ≤ t * lam / (8 * C₁) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have ht_c1 : 128 * C₁ ^ 2 / (γ * lam) ≤ t := (le_max_right _ _).trans (le_max_right _ _)
      have hmul : 128 * C₁ ^ 2 ≤ t * (γ * lam) := (div_le_iff₀ (by positivity)).1 ht_c1
      have hsq : 128 * C₁ ^ 2 * (t * lam) ≤ γ * (t * lam) ^ 2 := by nlinarith
      rw [div_pow, div_le_div_iff₀ hγ (by positivity)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hC₁.le) hb0
    refine hmul.trans_eq ?_
    field_simp [htpos.ne', hC₁.ne']
  have hrub := hR_ub (t * lam) (by positivity)
  have hmul_ub := mul_le_mul_of_nonneg_left hrub hb0
  rw [mul_add] at hmul_ub
  linarith [mul_nonpos_of_nonneg_of_nonpos ha0 hR0]

/-- Sharp parameter characterization for strict concavity of `hocLoss γ lam` on $(\lambda, \infty)$:
`hocLoss γ lam` is strictly concave on $(\lambda, \infty)$ if and only if $\gamma \le \lambda$.
-/
theorem strictConcaveOn_hocLoss_iff {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    StrictConcaveOn ℝ (Set.Ioi lam) (hocLoss γ lam) ↔ γ ≤ lam := by
  change StrictConcaveOn ℝ (Set.Ioi lam) (pieceLoss lam (hocTail γ lam)) ↔ _
  rw [strictConcaveOn_pieceLoss_iff_strictAntiOn (hasDerivAt_hocTail hγ lam)]
  have hdiff : ∀ x₁ x₂ : ℝ, hocTailDeriv γ lam x₁ - hocTailDeriv γ lam x₂ =
      (γ ^ 2 + lam ^ 2) * (x₂ - x₁) * (x₁ * x₂ - γ ^ 2) /
        ((γ ^ 2 + x₁ ^ 2) * (γ ^ 2 + x₂ ^ 2)) := fun x₁ x₂ ↦ by
    have h1 : γ ^ 2 + x₁ ^ 2 ≠ 0 := by positivity
    have h2 : γ ^ 2 + x₂ ^ 2 ≠ 0 := by positivity
    dsimp only [hocTailDeriv]
    field_simp [h1, h2]
    ring
  constructor
  · intro hanti
    by_contra! hgt
    let x₁ : ℝ := (2 * lam + γ) / 3
    let x₂ : ℝ := (lam + 2 * γ) / 3
    have hx₁ : lam < x₁ := by dsimp [x₁]; linarith
    have hx₂ : lam < x₂ := by dsimp [x₂]; linarith
    have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
    have hlt := hanti hx₁ hx₂ hx₁₂
    have hx₁_pos : 0 < x₁ := hlam.trans hx₁
    have hx₁_γ : x₁ < γ := by dsimp [x₁]; linarith
    have hx₂_γ : x₂ < γ := by dsimp [x₂]; linarith
    have hprod : x₁ * x₂ < γ ^ 2 := by nlinarith
    have hneg : hocTailDeriv γ lam x₁ - hocTailDeriv γ lam x₂ < 0 := by
      rw [hdiff x₁ x₂]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (by positivity) (sub_pos.2 hx₁₂)) (sub_neg.2 hprod))
        (by positivity)
    linarith
  · intro hle x₁ (hx₁ : lam < x₁) x₂ (hx₂ : lam < x₂) hx₁₂
    rw [← sub_pos, hdiff x₁ x₂]
    have hγ2 : γ ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hγ.le hle 2
    have hprod : γ ^ 2 < x₁ * x₂ := by nlinarith
    exact div_pos (mul_pos (mul_pos (by positivity) (sub_pos.2 hx₁₂)) (sub_pos.2 hprod))
      (by positivity)

/-- Strictly smaller shrinkage bias than $\ell_1$ soft-thresholding for HOC when
$\gamma \le \lambda$: $|x - \mathrm{hocProx}(\gamma, \lambda, x)| < \lambda$ for all
$|x| > \lambda$. -/
theorem hoc_less_bias {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hle : γ ≤ lam) :
    ∀ x : ℝ, lam < |x| → |x - hocProx γ lam x| < lam :=
  less_bias_of_loss hlam (hocLoss_eq_phiLoss γ lam) (contDiff_one_hocLoss hγ hlam)
    (monotoneOn_Ioi_hocLoss hγ hlam) ((strictConcaveOn_hocLoss_iff hγ hlam).2 hle)
    (deriv_hocGen hγ hlam)

end Papers.arxiv_2310_04954
