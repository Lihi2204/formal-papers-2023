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
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2310_04954.MoreauProximity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Convex.Conjugate

/-!
# General Framework to Generate Sparsity-Inducing Regularizers

This module formalizes Section 3.1 (Theorem 1 and Proposition 1) of Zhi-Yong Wang and
Hing Cheung So, *"A framework to generate sparsity-inducing regularizers for enhanced low-rank
matrix completion"* (`arXiv:2310.04954v1`), under standard Lean axioms.

Given a threshold $\lambda > 0$, parameters $a, b \in \mathbb{R}$, and a radial profile
$h : \mathbb{R} \to \mathbb{R}$, the framework defines the piecewise quadratic-tail loss
\[
  \phi_{h,\lambda}(x) =
  \begin{cases}
    \frac{1}{2} x^2, & |x| \le \lambda, \\
    a\,h(|x|) + b, & |x| > \lambda,
  \end{cases}
\]
its half-quadratic residual $g(x) = \frac{1}{2} x^2 - \phi_{h,\lambda}(x)$, and the generated
regularizers `phiReg` / `phiRegReal` via
`PaperLib.Optimization.VariationalAnalysis.LegendreRegularizer`.

## Main declarations

- **Framework definitions**: `Papers.«arxiv-2310.04954».phiLoss`,
  `Papers.«arxiv-2310.04954».phiGen`, `Papers.«arxiv-2310.04954».phiReg`,
  `Papers.«arxiv-2310.04954».phiRegReal`, with `_def`, `_apply`, symmetry, and origin-vanishing
  lemmas (`phiReg_zero`, `phiRegReal_zero`).
- **Moreau–Fenchel duality and proximity operator (Theorem 1)**:
  `Papers.«arxiv-2310.04954».theorem1_moreau_duality`,
  `Papers.«arxiv-2310.04954».theorem1_moreau_duality_real`,
  `Papers.«arxiv-2310.04954».theorem1_threshold_zero`,
  `Papers.«arxiv-2310.04954».theorem1_isSparsityInducingReg`,
  `Papers.«arxiv-2310.04954».theorem1_prox_gt`,
  `Papers.«arxiv-2310.04954».theorem1_prox_formula_of_dom`.
- **Properties of the generated regularizer and proximity operator (Proposition 1)**:
  `Papers.«arxiv-2310.04954».proposition1_i_convex_moreau_epigraph`,
  `Papers.«arxiv-2310.04954».proposition1_i_convex_moreauReal`,
  `Papers.«arxiv-2310.04954».proposition1_ii_monotone_prox`,
  `Papers.«arxiv-2310.04954».proposition1_iii_bias_lt`,
  `Papers.«arxiv-2310.04954».proposition1_iii_less_bias`.

## Source correspondence

- **Eq. (6)** (`\label{Def_framework}`): `phiLoss`.
- **Eq. (7)** (`\label{covex_newphi}`): `phiReg`, `phiRegReal`, `theorem1_moreau_duality`,
  `theorem1_moreau_duality_real`, `theorem1_isSparsityInducingReg`.
- **Eq. (8)** (`\label{Pro_Ope}`): `theorem1_threshold_zero`, `theorem1_prox_gt`,
  `theorem1_prox_formula_of_dom`.
- **Proposition 1** (`\label{solution-proximal}` (i)–(iii)):
  `proposition1_i_convex_moreau_epigraph`, `proposition1_i_convex_moreauReal`,
  `proposition1_ii_monotone_prox`, `proposition1_iii_bias_lt`, `proposition1_iii_less_bias`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_04954/FrameworkSharpness.lean` for
compiling counterexamples to the unguarded global form of Eq. (8) (`\label{Pro_Ope}`) and the
one-sided strict concavity hypothesis in Proposition 1(iii).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2310_04954

/-! ### 1. Piecewise Loss, Half-Quadratic Residual, and Generated Regularizer -/

section Definitions

/-- Piecewise quadratic-tail loss associated with radial profile $h : \mathbb{R} \to \mathbb{R}$,
threshold $\lambda$, and tail parameters $a, b$: $\frac{1}{2} x^2$ for $|x| \le \lambda$ and
$a\,h(|x|) + b$ for $|x| > \lambda$. -/
noncomputable def phiLoss (h : ℝ → ℝ) (lam a b x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 / 2 else a * h |x| + b

/-- Definitional unfolding of `phiLoss`. -/
theorem phiLoss_def (h : ℝ → ℝ) (lam a b x : ℝ) :
    phiLoss h lam a b x = if |x| ≤ lam then x ^ 2 / 2 else a * h |x| + b := rfl

/-- Evaluation of `phiLoss` on the quadratic core $|x| \le \lambda$. -/
@[simp, grind =]
theorem phiLoss_apply_le (h : ℝ → ℝ) {lam a b x : ℝ} (hx : |x| ≤ lam) :
    phiLoss h lam a b x = x ^ 2 / 2 :=
  ite_eq_left_iff.2 fun hnot ↦ absurd hx hnot

/-- Evaluation of `phiLoss` on the outer tail $|x| > \lambda$. -/
@[simp, grind =]
theorem phiLoss_apply_gt (h : ℝ → ℝ) {lam a b x : ℝ} (hx : lam < |x|) :
    phiLoss h lam a b x = a * h |x| + b :=
  ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 hx)

/-- Evenness of `phiLoss` with respect to $x$. -/
theorem phiLoss_even (h : ℝ → ℝ) (lam a b x : ℝ) :
    phiLoss h lam a b (-x) = phiLoss h lam a b x := by
  simp only [phiLoss_def, abs_neg, neg_sq]

/-- Half-quadratic residual $g(x) = \frac{1}{2} x^2 - \phi_{h,\lambda}(x)$. -/
noncomputable def phiGen (h : ℝ → ℝ) (lam a b x : ℝ) : ℝ :=
  Optimization.halfQuadResidual (phiLoss h lam a b) x

/-- Definitional unfolding of `phiGen`. -/
theorem phiGen_def (h : ℝ → ℝ) (lam a b x : ℝ) :
    phiGen h lam a b x = Optimization.halfQuadResidual (phiLoss h lam a b) x := rfl

/-- Evaluation formula for `phiGen`. -/
@[simp, grind =]
theorem phiGen_apply (h : ℝ → ℝ) (lam a b x : ℝ) :
    phiGen h lam a b x = x ^ 2 / 2 - phiLoss h lam a b x := rfl

/-- Vanishing of `phiGen` on the quadratic core $|x| \le \lambda$. -/
theorem phiGen_apply_le (h : ℝ → ℝ) {lam a b x : ℝ} (hx : |x| ≤ lam) :
    phiGen h lam a b x = 0 := by
  rw [phiGen_apply, phiLoss_apply_le h hx, sub_self]

/-- Evenness of `phiGen` with respect to $x$. -/
theorem phiGen_even (h : ℝ → ℝ) (lam a b x : ℝ) :
    phiGen h lam a b (-x) = phiGen h lam a b x := by
  simp only [phiGen_apply, phiLoss_even, neg_sq]

/-- Extended-real sparsity-inducing regularizer generated via Legendre–Fenchel transform from
`phiLoss h lam a b` at threshold $\lambda$. -/
noncomputable def phiReg (h : ℝ → ℝ) (lam a b y : ℝ) : EReal :=
  Optimization.legendreReg (phiLoss h lam a b) lam y

/-- Definitional unfolding of `phiReg`. -/
theorem phiReg_def (h : ℝ → ℝ) (lam a b y : ℝ) :
    phiReg h lam a b y = Optimization.legendreReg (phiLoss h lam a b) lam y := rfl

/-- Variational supremum representation of `phiReg`. -/
theorem phiReg_eq_sup (h : ℝ → ℝ) (lam a b y : ℝ) :
    phiReg h lam a b y =
      ⨆ x : ℝ, ((phiLoss h lam a b x / lam - (x - y) ^ 2 / (2 * lam) : ℝ) : EReal) :=
  rfl

/-- Real-valued representative of `phiReg`. -/
noncomputable def phiRegReal (h : ℝ → ℝ) (lam a b y : ℝ) : ℝ :=
  Optimization.legendreRegReal (phiLoss h lam a b) lam y

/-- Definitional unfolding of `phiRegReal`. -/
theorem phiRegReal_def (h : ℝ → ℝ) (lam a b y : ℝ) :
    phiRegReal h lam a b y = Optimization.legendreRegReal (phiLoss h lam a b) lam y := rfl

end Definitions

/-! ### 2. Moreau–Fenchel Duality and Closed-Form Proximity Operator (Theorem 1) -/

section DualityAndProx

/-- Moreau–Fenchel envelope representation of `phiLoss` and unique characterization of the
proximal minimizer $y = g'(x)$ in extended reals. -/
theorem theorem1_moreau_duality {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b)) (x y : ℝ) :
    (phiLoss h lam a b x : EReal) =
        (⨅ y' : ℝ, (((x - y') ^ 2 / 2 : ℝ) : EReal) +
          (lam : EReal) * phiReg h lam a b y') ∧
      (IsMinOn
          (fun y' : ℝ ↦ (((x - y') ^ 2 / 2 : ℝ) : EReal) +
            (lam : EReal) * phiReg h lam a b y')
          Set.univ y ↔
        y = deriv (phiGen h lam a b) x) :=
  ⟨(Optimization.moreau_env_legendreReg_eq hlam hconv hdiff x).symm,
    Optimization.isMinOn_moreau_obj_legendreReg_iff hlam hconv hdiff x y⟩

/-- Real-valued Moreau–Fenchel envelope representation of `phiLoss` and unique characterization
of the proximal minimizer $y = g'(x)$ when the dual supremum is finite everywhere. -/
theorem theorem1_moreau_duality_real {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b))
    (hbdd : ∀ y, BddAbove (Set.range fun x ↦ phiLoss h lam a b x - (x - y) ^ 2 / 2))
    (x y : ℝ) :
    phiLoss h lam a b x =
        (⨅ y' : ℝ, (x - y') ^ 2 / 2 + lam * phiRegReal h lam a b y') ∧
      (IsMinOn (fun y' : ℝ ↦ (x - y') ^ 2 / 2 + lam * phiRegReal h lam a b y') Set.univ y ↔
        y = deriv (phiGen h lam a b) x) :=
  ⟨(Optimization.moreau_env_legendreRegReal_eq hlam hconv hdiff hbdd x).symm,
    Optimization.isMinOn_moreau_obj_legendreRegReal_iff hlam hconv hdiff hbdd x y⟩

/-- Sparsity-inducing threshold property: for $\lambda > 0$ and differentiable
$\phi_{h,\lambda}$, the proximity operator $g'(x)$ vanishes identically on $[-\lambda, \lambda]$.
-/
theorem theorem1_threshold_zero {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b)) :
    ∀ x : ℝ, |x| ≤ lam → deriv (phiGen h lam a b) x = 0 :=
  fun _ hx ↦ Optimization.deriv_halfQuadResidual_eq_zero_of_eq_half_sq
    hlam (fun _ hz ↦ phiLoss_apply_le h hz) hdiff hx

/-- Under differentiability of `phiLoss h lam a b`, global convexity of `phiGen h lam a b`, and
`0 < lam`, the Legendre–Fenchel generated regularizer `phiReg h lam a b` is a sparsity-inducing
regularizer (`IsSparsityInducingReg`) with threshold `lam`. -/
theorem theorem1_isSparsityInducingReg {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b)) :
    IsSparsityInducingReg (phiReg h lam a b) lam := by
  refine ⟨lam, hlam, fun x hx ↦ ?_⟩
  rw [isProxMinimizer_def]
  exact (theorem1_moreau_duality hlam hdiff hconv x 0).2.mpr
    (theorem1_threshold_zero hlam hdiff x hx).symm

/-- Vanishing at the origin for the extended-real generated regularizer: `phiReg h lam a b 0 = 0`.
-/
theorem phiReg_zero {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b)) :
    phiReg h lam a b 0 = 0 := by
  have hd0 : deriv (Optimization.halfQuadResidual (phiLoss h lam a b)) 0 = 0 :=
    Optimization.deriv_halfQuadResidual_zero (phiLoss_even h lam a b) hdiff
  have hval := Optimization.legendreReg_deriv_eq hlam hconv hdiff 0
  rw [hd0, phiLoss_apply_le h (by simpa only [abs_zero] using hlam.le)] at hval
  simpa [phiReg_def] using hval

/-- Vanishing at the origin for the real-valued generated regularizer:
`phiRegReal h lam a b 0 = 0`. -/
theorem phiRegReal_zero {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b)) :
    phiRegReal h lam a b 0 = 0 := by
  rw [phiRegReal_def, Optimization.legendreRegReal_def, ← phiReg_def,
    phiReg_zero hlam hdiff hconv, EReal.toReal_zero]

private lemma deriv_phiLoss_of_gt (h : ℝ → ℝ) {lam : ℝ} (a b : ℝ) {x : ℝ} (hlam : 0 < lam)
    (hx : lam < |x|) (hdh : DifferentiableAt ℝ h |x|) :
    deriv (phiLoss h lam a b) x = Real.sign x * (a * deriv h |x|) := by
  rcases lt_or_gt_of_ne (abs_pos.1 (hlam.trans hx)) with hx_neg | hx_pos
  · have hlt : x < -lam := by
      rw [abs_of_neg hx_neg] at hx
      linarith
    have hev : phiLoss h lam a b =ᶠ[𝓝 x] fun z ↦ a * h (-z) + b := by
      refine Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun z (hz : z < -lam) ↦ ?_
      have hz_abs : lam < |z| := by
        rw [abs_of_neg (by linarith)]
        linarith
      rw [phiLoss_apply_gt h hz_abs, abs_of_neg (by linarith)]
    have hdh' : DifferentiableAt ℝ h (-x) := by
      rwa [abs_of_neg hx_neg] at hdh
    have hd : HasDerivAt (fun z ↦ a * h (-z) + b) (-(a * deriv h |x|)) x := by
      have hcomp : HasDerivAt (fun z ↦ h (-z)) (deriv h (-x) * -1) x :=
        hdh'.hasDerivAt.comp x (hasDerivAt_neg x)
      refine ((hcomp.const_mul a).add_const b).congr_deriv ?_
      rw [abs_of_neg hx_neg]
      ring
    rw [(hd.congr_of_eventuallyEq hev).deriv, Real.sign_of_neg hx_neg]
    ring
  · have hgt : lam < x := by
      rwa [abs_of_pos hx_pos] at hx
    have hev : phiLoss h lam a b =ᶠ[𝓝 x] fun z ↦ a * h z + b := by
      refine Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z (hz : lam < z) ↦ ?_
      have hz_abs : lam < |z| := hz.trans_le (le_abs_self z)
      rw [phiLoss_apply_gt h hz_abs, abs_of_pos (hlam.trans hz)]
    have hdh' : DifferentiableAt ℝ h x := by
      rwa [abs_of_pos hx_pos] at hdh
    have hd : HasDerivAt (fun z ↦ a * h z + b) (a * deriv h |x|) x :=
      ((hdh'.hasDerivAt.const_mul a).add_const b).congr_deriv (by rw [abs_of_pos hx_pos])
    rw [(hd.congr_of_eventuallyEq hev).deriv, Real.sign_of_pos hx_pos, one_mul]

/-- Closed-form proximity operator on the outer tail $|x| > \lambda$:
$g'(x) = \max\{0, |x| - a\,h'(|x|)\} \cdot \mathrm{sign}(x)$. -/
theorem theorem1_prox_gt {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b))
    {x : ℝ} (hx : lam < |x|) (hdh : DifferentiableAt ℝ h |x|) :
    deriv (phiGen h lam a b) x = max 0 (|x| - a * deriv h |x|) * Real.sign x := by
  have hnonneg_abs : 0 ≤ deriv (phiGen h lam a b) |x| :=
    Optimization.deriv_halfQuadResidual_nonneg hconv (phiLoss_even h lam a b) hdiff (abs_nonneg x)
  have hd_loss := deriv_phiLoss_of_gt h a b hlam hx hdh
  have hd_gen : deriv (phiGen h lam a b) x = x - deriv (phiLoss h lam a b) x :=
    Optimization.deriv_halfQuadResidual_eq hdiff x
  rcases lt_or_gt_of_ne (abs_pos.1 (hlam.trans hx)) with hx_neg | hx_pos
  · have heven_deriv : deriv (phiGen h lam a b) (-x) = -deriv (phiGen h lam a b) x :=
      Optimization.deriv_halfQuadResidual_neg (phiLoss_even h lam a b) hdiff x
    rw [abs_of_neg hx_neg, Real.sign_of_neg hx_neg] at hd_loss
    have hnonneg : 0 ≤ |x| - a * deriv h |x| := by
      rw [abs_of_neg hx_neg] at hnonneg_abs ⊢
      linarith
    rw [max_eq_right hnonneg, Real.sign_of_neg hx_neg, abs_of_neg hx_neg]
    linarith
  · rw [abs_of_pos hx_pos, Real.sign_of_pos hx_pos] at hd_loss
    have hnonneg : 0 ≤ |x| - a * deriv h |x| := by
      rw [abs_of_pos hx_pos] at hnonneg_abs ⊢
      linarith
    rw [max_eq_right hnonneg, Real.sign_of_pos hx_pos, mul_one, abs_of_pos hx_pos]
    linarith

/-- Global closed-form proximity operator on $\mathbb{R}$ when $t \le a\,h'(t)$ holds on
$(0, \lambda]$ and $h$ is differentiable away from $0$. -/
theorem theorem1_prox_formula_of_dom {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b))
    (hdom : ∀ t ∈ Set.Ioc 0 lam, t ≤ a * deriv h t)
    (hdh : ∀ x ≠ 0, DifferentiableAt ℝ h |x|) (x : ℝ) :
    deriv (phiGen h lam a b) x = max 0 (|x| - a * deriv h |x|) * Real.sign x := by
  rcases le_or_gt |x| lam with hx_le | hx_gt
  · rw [theorem1_threshold_zero hlam hdiff x hx_le]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [Real.sign_zero]
    · have hle : |x| - a * deriv h |x| ≤ 0 :=
        sub_nonpos.2 (hdom |x| ⟨abs_pos.2 hx0, hx_le⟩)
      rw [max_eq_left hle, zero_mul]
  · exact theorem1_prox_gt hlam hdiff hconv hx_gt (hdh x (abs_pos.1 (hlam.trans hx_gt)))

end DualityAndProx

/-! ### 3. Convexity, Monotonicity, and Bias Properties (Proposition 1) -/

section Proposition1

/-- Convexity of the real epigraph of the Moreau–Fenchel objective
$y \mapsto \frac{1}{2}(x - y)^2 + \lambda \varphi_{h,\lambda}(y)$ for $\lambda > 0$, even when
$\varphi_{h,\lambda}$ itself is nonconvex. -/
theorem proposition1_i_convex_moreau_epigraph (h : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (a b x : ℝ) :
    Convex ℝ {p : ℝ × ℝ |
      (((x - p.1) ^ 2 / 2 : ℝ) : EReal) + (lam : EReal) * phiReg h lam a b p.1 ≤
        (p.2 : EReal)} := by
  let F : ℝ → EReal := TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun z ↦ ((phiGen h lam a b z : ℝ) : EReal))
  have hconvF : Convex ℝ {q : ℝ × ℝ | F q.1 ≤ (q.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate _ _
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 + x * p.1)
      map_add' := fun p q ↦ by ext <;> simp; ring
      map_smul' := fun c p ↦ by ext <;> simp; ring }
  let T : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 + x * p.1 - x ^ 2 / 2)
      linear := L
      map_vadd' := fun p v ↦ by ext <;> simp [L]; ring }
  have hpre : {p : ℝ × ℝ |
      (((x - p.1) ^ 2 / 2 : ℝ) : EReal) + (lam : EReal) * phiReg h lam a b p.1 ≤
        (p.2 : EReal)} =
      T ⁻¹' {q : ℝ × ℝ | F q.1 ≤ (q.2 : EReal)} := by
    ext ⟨y, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hT2 : (T (y, r)).2 = r + x * y - x ^ 2 / 2 := rfl
    rw [hT2]
    have heq : (((x - y) ^ 2 / 2 : ℝ) : EReal) + (lam : EReal) * phiReg h lam a b y =
        ((x ^ 2 / 2 - x * y : ℝ) : EReal) + F y := by
      have hring : (x - y) ^ 2 / 2 = (x ^ 2 / 2 - x * y) + y ^ 2 / 2 := by ring
      rw [hring, EReal.coe_add, add_assoc,
        add_comm (((y ^ 2 / 2 : ℝ) : EReal)) ((lam : EReal) * phiReg h lam a b y)]
      exact congrArg (((x ^ 2 / 2 - x * y : ℝ) : EReal) + ·)
        (Optimization.mul_legendreReg_add_eq_fenchelConjugate (phiLoss h lam a b) hlam y)
    rw [heq]
    induction hFy : F y with
    | bot =>
      rw [EReal.add_bot]
      simp
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp only [top_le_iff, EReal.coe_ne_top]
    | coe s =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      constructor <;> intro hle <;> linarith
  rw [hpre]
  exact hconvF.affine_preimage T

/-- Global convexity of the real-valued Moreau–Fenchel objective
$y \mapsto \frac{1}{2}(x - y)^2 + \lambda \varphi_{h,\lambda}(y)$ when `phiReg` is finite
everywhere. -/
theorem proposition1_i_convex_moreauReal {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hbdd : ∀ y, BddAbove (Set.range fun x ↦ phiLoss h lam a b x - (x - y) ^ 2 / 2))
    (x : ℝ) :
    ConvexOn ℝ Set.univ (fun y ↦ (x - y) ^ 2 / 2 + lam * phiRegReal h lam a b y) :=
  Optimization.convexOn_moreau_obj_legendreRegReal hlam hbdd x

/-- Monotonicity of the proximity operator $x \mapsto g'(x)$ on $\mathbb{R}$. -/
theorem proposition1_ii_monotone_prox {h : ℝ → ℝ} {lam a b : ℝ}
    (hdiff : Differentiable ℝ (phiLoss h lam a b))
    (hconv : ConvexOn ℝ Set.univ (phiGen h lam a b)) :
    Monotone (deriv (phiGen h lam a b)) :=
  Optimization.monotone_deriv_halfQuadResidual hconv hdiff

/-- Upper bias bound above the threshold: if $\lambda > 0$, $\phi_{h,\lambda} \in C^1(\mathbb{R})$,
and $\phi_{h,\lambda}$ is strictly concave on $(\lambda, \infty)$, then
$x - g'(x) < \lambda$ for all $x > \lambda$. -/
theorem proposition1_iii_bias_lt {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hC1 : ContDiff ℝ 1 (phiLoss h lam a b))
    (hconc : StrictConcaveOn ℝ (Set.Ioi lam) (phiLoss h lam a b)) :
    ∀ x : ℝ, lam < x → x - deriv (phiGen h lam a b) x < lam := by
  intro x hx
  have hsub := Optimization.sub_deriv_halfQuadResidual_lt_of_strictConcaveOn
    hlam hC1 (fun _ hz ↦ phiLoss_apply_le h hz) hconc hx
  exact hsub.1.trans_lt hsub.2

/-- Strict bias reduction relative to $\ell_1$ soft-thresholding: if $\lambda > 0$,
$\phi_{h,\lambda} \in C^1(\mathbb{R})$, and $\phi_{h,\lambda}$ is both nondecreasing and strictly
concave on $(\lambda, \infty)$, then $0 < x - g'(x) < \lambda$ for all $x > \lambda$ and
$|x - g'(x)| < \lambda$ for all $|x| > \lambda$. -/
theorem proposition1_iii_less_bias {h : ℝ → ℝ} {lam a b : ℝ} (hlam : 0 < lam)
    (hC1 : ContDiff ℝ 1 (phiLoss h lam a b))
    (hmono : MonotoneOn (phiLoss h lam a b) (Set.Ioi lam))
    (hconc : StrictConcaveOn ℝ (Set.Ioi lam) (phiLoss h lam a b)) :
    (∀ x : ℝ, lam < x →
      0 < x - deriv (phiGen h lam a b) x ∧ x - deriv (phiGen h lam a b) x < lam) ∧
    (∀ x : ℝ, lam < |x| → |x - deriv (phiGen h lam a b) x| < lam) := by
  have hdiff : Differentiable ℝ (phiLoss h lam a b) := hC1.differentiable one_ne_zero
  have hpos_side : ∀ x : ℝ, lam < x →
      0 < x - deriv (phiGen h lam a b) x ∧ x - deriv (phiGen h lam a b) x < lam := by
    intro x hx
    have hsub := Optimization.sub_deriv_halfQuadResidual_lt_of_strictConcaveOn
      hlam hC1 (fun _ hz ↦ phiLoss_apply_le h hz) hconc hx
    have hanti : StrictAntiOn (deriv (phiLoss h lam a b)) (Set.Ioi lam) := by
      have hmono' := hconc.neg.strictMonoOn_deriv fun z _ ↦ (hdiff z).neg
      intro u hu v hv huv
      have h' := hmono' hu hv huv
      simp only [deriv.neg] at h'
      linarith
    have hnonneg_next : 0 ≤ deriv (phiLoss h lam a b) (x + 1) := by
      have hslope : Tendsto (slope (phiLoss h lam a b) (x + 1)) (𝓝[>] (x + 1))
          (𝓝 (deriv (phiLoss h lam a b) (x + 1))) :=
        (hasDerivAt_iff_tendsto_slope.1 (hdiff (x + 1)).hasDerivAt).mono_left
          (nhdsWithin_mono (x + 1) fun z (hz : x + 1 < z) ↦ ne_of_gt hz)
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one (x + 1))] with t ht
      rw [slope_def_field]
      have hle : phiLoss h lam a b (x + 1) ≤ phiLoss h lam a b t :=
        hmono (by change lam < x + 1; linarith)
          (by change lam < t; linarith [ht.1]) ht.1.le
      exact div_nonneg (sub_nonneg.2 hle) (sub_pos.2 ht.1).le
    have hlt_next : deriv (phiLoss h lam a b) (x + 1) < deriv (phiLoss h lam a b) x :=
      hanti hx (by change lam < x + 1; linarith) (lt_add_one x)
    have hsub1 : x - deriv (phiGen h lam a b) x = deriv (phiLoss h lam a b) x := hsub.1
    exact ⟨by linarith, hsub1.trans_lt hsub.2⟩
  refine ⟨hpos_side, fun x hx ↦ ?_⟩
  rcases lt_or_gt_of_ne (abs_pos.1 (hlam.trans hx)) with hx_neg | hx_pos
  · have hx_gt : lam < -x := by rwa [abs_of_neg hx_neg] at hx
    have hpos := hpos_side (-x) hx_gt
    have heven : deriv (phiGen h lam a b) x = -deriv (phiGen h lam a b) (-x) := by
      have h' : deriv (phiGen h lam a b) (-x) = -deriv (phiGen h lam a b) x :=
        Optimization.deriv_halfQuadResidual_neg (phiLoss_even h lam a b) hdiff x
      linarith
    have habs_eq :
        |x - deriv (phiGen h lam a b) x| = |(-x) - deriv (phiGen h lam a b) (-x)| := by
      rw [heven, ← abs_neg]
      congr 1
      ring
    rw [habs_eq, abs_of_pos hpos.1]
    exact hpos.2
  · have hx_gt : lam < x := by rwa [abs_of_pos hx_pos] at hx
    have hpos := hpos_side x hx_gt
    rw [abs_of_pos hpos.1]
    exact hpos.2

end Proposition1

end Papers.arxiv_2310_04954
