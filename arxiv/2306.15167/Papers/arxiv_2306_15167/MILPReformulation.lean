module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng-Yang Yu, Mingjie Shao, Wei-Kun Chen,
   Ya-Feng Liu, Wing-Kin Ma, "An Efficient Global Algorithm for One-Bit Maximum-Likelihood MIMO
   Detection", arXiv:2306.15167 (v1), https://arxiv.org/abs/2306.15167v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_15167/README.md.
-/

public import Papers.arxiv_2306_15167.SignalModel

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# MILP Reformulation of One-Bit Maximum-Likelihood MIMO Detection

This module formalizes Section III-A of `arXiv:2306.15167v1`, including:
- The derivative, strict convexity, and supporting tangent line inequality of the scalar negative
  log-CDF function $z \mapsto -\log \Phi(z)$.
- The gradient $\nabla g_i(\bx)$ of the per-antenna loss $g_i(\bx)$, proved to be the actual
  Fréchet and directional derivative (`hasFDerivAt_antennaLoss`, `hasDerivAt_antennaLoss_line`),
  convexity of $g_i(\bx)$, and the affine supporting hyperplane inequality
  $g_i(\bx) \ge g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle$.
- The epigraph reformulation and the full mixed-integer linear programming (MILP) reformulation
  with $N \cdot 2^K$ linear supporting-hyperplane constraints, together with Fact 1 establishing
  their exact equivalence with the one-bit ML MIMO detection problem.

## Main declarations

- `Papers.arxiv_2306_15167.negLogStdNormalCDFDeriv`,
  `Papers.arxiv_2306_15167.hasDerivAt_negLogStdNormalCDF`,
  `Papers.arxiv_2306_15167.strictConvexOn_negLogStdNormalCDF`,
  `Papers.arxiv_2306_15167.negLogStdNormalCDF_ge_tangent`:
  calculus, strict convexity, and supporting tangent inequality for $-\log \Phi(z)$.
- `Papers.arxiv_2306_15167.antennaLossGrad`,
  `Papers.arxiv_2306_15167.hasFDerivAt_antennaLoss`,
  `Papers.arxiv_2306_15167.hasDerivAt_antennaLoss_line`,
  `Papers.arxiv_2306_15167.convexOn_antennaLoss`,
  `Papers.arxiv_2306_15167.antennaTangentCut`,
  `Papers.arxiv_2306_15167.antennaTangentCut_le_antennaLoss`,
  `Papers.arxiv_2306_15167.antennaTangentCut_eq_const_add_dotProduct`:
  per-antenna gradient, Fréchet differentiability, convexity, and affine supporting cuts.
- `Papers.arxiv_2306_15167.epigraphObj`, `Papers.arxiv_2306_15167.IsEpigraphFeasible`,
  `Papers.arxiv_2306_15167.IsEpigraphOptimal`, `Papers.arxiv_2306_15167.fullCutFinset`,
  `Papers.arxiv_2306_15167.card_fullCutFinset`, `Papers.arxiv_2306_15167.IsFullMILPFeasible`,
  `Papers.arxiv_2306_15167.IsFullMILPOptimal`,
  `Papers.arxiv_2306_15167.isFullMILPFeasible_iff_isEpigraphFeasible`,
  `Papers.arxiv_2306_15167.fact_eqv_ml_and_milp`:
  epigraph and full MILP formulations, constraint count $N \cdot 2^K$, and Fact 1 equivalence.

## Source correspondence

- `OneBitMIMO_SPAWC_revision.tex` (`arXiv:2306.15167v1`):
  - `\label{eq:ML2}` (lines 339–350): `epigraphObj`, `IsEpigraphFeasible`, `IsEpigraphOptimal`,
    `isEpigraphOptimal_iff_isMLOptimal`.
  - `\label{eq:convex}` (lines 351–359): `negLogStdNormalCDFDeriv`,
    `hasDerivAt_negLogStdNormalCDF`, `strictConvexOn_negLogStdNormalCDF`,
    `negLogStdNormalCDF_ge_tangent`, `antennaLossGrad`, `hasFDerivAt_antennaLoss`,
    `hasDerivAt_antennaLoss_line`, `convexOn_antennaLoss`, `antennaTangentCut`,
    `antennaTangentCut_le_antennaLoss`, `antennaTangentCut_self`,
    `antennaTangentCut_eq_const_add_dotProduct`.
  - `\label{eq:ML3}`, `\label{fact:eqv}` (lines 360–380): `fullCutFinset`,
    `card_fullCutFinset`, `IsFullMILPFeasible`, `IsFullMILPOptimal`,
    `isFullMILPFeasible_iff_isEpigraphFeasible`, `isFullMILPOptimal_iff_isEpigraphOptimal`,
    `fact_eqv_ml_and_milp`, `exists_isFullMILPOptimal`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted factor `1 / 2` in the source's Gaussian
density formula on line 359 (repaired via `ProbabilityTheory.stdNormalPDF` and
`ProbabilityTheory.stdNormalCDF`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal Matrix

namespace Papers.arxiv_2306_15167

/-! ### 1. Convexity, gradient, and supporting linear inequality for $-\log \Phi$ and $g_i(\bx)$ -/

/-- First derivative $\psi'(z) = -\phi(z) / \Phi(z)$ of the scalar negative log-CDF function
$\psi(z) = -\log \Phi(z)$. -/
def negLogStdNormalCDFDeriv (z : ℝ) : ℝ :=
  -stdNormalPDF z / stdNormalCDF z

/-- Defining formula for `negLogStdNormalCDFDeriv`. -/
theorem negLogStdNormalCDFDeriv_def (z : ℝ) :
    negLogStdNormalCDFDeriv z = -stdNormalPDF z / stdNormalCDF z := by
  rfl

/-- Bridge identity $\psi'(z) = (\log Q)'(-z)$ relating `negLogStdNormalCDFDeriv` to
`ProbabilityTheory.logGaussianQDeriv`. -/
theorem negLogStdNormalCDFDeriv_eq_logGaussianQDeriv_neg (z : ℝ) :
    negLogStdNormalCDFDeriv z = logGaussianQDeriv (-z) := by
  rw [negLogStdNormalCDFDeriv_def, logGaussianQDeriv_def,
    stdNormalCDF_eq_gaussianQ_neg, ← stdNormalPDF_def, stdNormalPDF_neg]

/-- The first derivative $\psi'(z) = -\phi(z) / \Phi(z)$ is strictly negative at every
$z \in \mathbb{R}$. -/
theorem negLogStdNormalCDFDeriv_neg (z : ℝ) : negLogStdNormalCDFDeriv z < 0 := by
  rw [negLogStdNormalCDFDeriv_eq_logGaussianQDeriv_neg]
  exact logGaussianQDeriv_neg (-z)

/-- The scalar negative log-CDF function $\psi(z) = -\log \Phi(z)$ has derivative
$\psi'(z) = -\phi(z) / \Phi(z)$ at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_negLogStdNormalCDF (z : ℝ) :
    HasDerivAt negLogStdNormalCDF (negLogStdNormalCDFDeriv z) z := by
  rw [funext negLogStdNormalCDF_def, negLogStdNormalCDFDeriv_def, neg_div]
  exact ((hasDerivAt_stdNormalCDF z).log (stdNormalCDF_ne_zero z)).neg

/-- `negLogStdNormalCDF` is differentiable on $\mathbb{R}$. -/
theorem differentiable_negLogStdNormalCDF : Differentiable ℝ negLogStdNormalCDF :=
  fun z ↦ (hasDerivAt_negLogStdNormalCDF z).differentiableAt

/-- `negLogStdNormalCDF` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_negLogStdNormalCDF : Continuous negLogStdNormalCDF :=
  differentiable_negLogStdNormalCDF.continuous

/-- `negLogStdNormalCDFDeriv` has derivative $-(\log Q)''(-z) > 0$ at every $z \in \mathbb{R}$. -/
theorem hasDerivAt_negLogStdNormalCDFDeriv (z : ℝ) :
    HasDerivAt negLogStdNormalCDFDeriv (-logGaussianQSecondDeriv (-z)) z := by
  rw [funext negLogStdNormalCDFDeriv_eq_logGaussianQDeriv_neg]
  have hcomp := (hasDerivAt_logGaussianQDeriv (-z)).comp z (hasDerivAt_id' z).neg
  exact hcomp.congr_deriv (by ring)

/-- The first derivative $\psi'(z) = -\phi(z) / \Phi(z)$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_negLogStdNormalCDFDeriv : StrictMono negLogStdNormalCDFDeriv := by
  refine strictMono_of_hasDerivAt_pos (fun z ↦ hasDerivAt_negLogStdNormalCDFDeriv z) fun z ↦ ?_
  exact neg_pos.mpr (logGaussianQSecondDeriv_neg (-z))

/-- Strict supporting tangent inequality for $\psi(z) = -\log \Phi(z)$: for any $z \neq \hat{z}$,
$\psi(\hat{z}) + \psi'(\hat{z})(z - \hat{z}) < \psi(z)$. -/
theorem negLogStdNormalCDF_gt_tangent_of_ne {z zHat : ℝ} (hne : z ≠ zHat) :
    negLogStdNormalCDF zHat + negLogStdNormalCDFDeriv zHat * (z - zHat) <
      negLogStdNormalCDF z := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope negLogStdNormalCDF
      negLogStdNormalCDFDeriv hlt continuous_negLogStdNormalCDF.continuousOn
      fun t _ ↦ hasDerivAt_negLogStdNormalCDF t
    have hderiv_lt : negLogStdNormalCDFDeriv c < negLogStdNormalCDFDeriv zHat :=
      strictMono_negLogStdNormalCDFDeriv hc.2
    have hpos : 0 < zHat - z := sub_pos.mpr hlt
    have hdiff : negLogStdNormalCDF zHat - negLogStdNormalCDF z =
        negLogStdNormalCDFDeriv c * (zHat - z) :=
      (eq_div_iff hpos.ne').mp hslope |>.symm
    have hmul : negLogStdNormalCDFDeriv c * (zHat - z) <
        negLogStdNormalCDFDeriv zHat * (zHat - z) :=
      mul_lt_mul_of_pos_right hderiv_lt hpos
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope negLogStdNormalCDF
      negLogStdNormalCDFDeriv hgt continuous_negLogStdNormalCDF.continuousOn
      fun t _ ↦ hasDerivAt_negLogStdNormalCDF t
    have hderiv_lt : negLogStdNormalCDFDeriv zHat < negLogStdNormalCDFDeriv c :=
      strictMono_negLogStdNormalCDFDeriv hc.1
    have hpos : 0 < z - zHat := sub_pos.mpr hgt
    have hdiff : negLogStdNormalCDF z - negLogStdNormalCDF zHat =
        negLogStdNormalCDFDeriv c * (z - zHat) :=
      (eq_div_iff hpos.ne').mp hslope |>.symm
    have hmul : negLogStdNormalCDFDeriv zHat * (z - zHat) <
        negLogStdNormalCDFDeriv c * (z - zHat) :=
      mul_lt_mul_of_pos_right hderiv_lt hpos
    linarith

/-- First-order supporting tangent inequality for $\psi(z) = -\log \Phi(z)$: for all
$z, \hat{z} \in \mathbb{R}$, $\psi(\hat{z}) + \psi'(\hat{z})(z - \hat{z}) \le \psi(z)$. -/
theorem negLogStdNormalCDF_ge_tangent (z zHat : ℝ) :
    negLogStdNormalCDF zHat + negLogStdNormalCDFDeriv zHat * (z - zHat) ≤
      negLogStdNormalCDF z := by
  by_cases h : z = zHat
  · subst h; simp
  · exact (negLogStdNormalCDF_gt_tangent_of_ne h).le

/-- The scalar supporting tangent inequality for $\psi(z) = -\log \Phi(z)$ holds with equality if
and only if $z = \hat{z}$. -/
theorem negLogStdNormalCDF_eq_tangent_iff (z zHat : ℝ) :
    negLogStdNormalCDF zHat + negLogStdNormalCDFDeriv zHat * (z - zHat) =
      negLogStdNormalCDF z ↔ z = zHat := by
  constructor
  · intro heq
    by_contra hne
    exact (negLogStdNormalCDF_gt_tangent_of_ne hne).ne heq
  · rintro rfl
    simp

/-- The scalar negative log-CDF function $\psi(z) = -\log \Phi(z)$ is strictly convex on
$\mathbb{R}$. -/
theorem strictConvexOn_negLogStdNormalCDF : StrictConvexOn ℝ Set.univ negLogStdNormalCDF := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set w := a * x + b * y with hw_def
  have hwx : w ≠ x := by
    intro h
    have hmul : b * (y - x) = 0 := by linear_combination hw_def.symm + h - hab * x
    rcases mul_eq_zero.mp hmul with hb0 | hyx
    · linarith
    · exact hxy (sub_eq_zero.mp hyx).symm
  have hwy : w ≠ y := by
    intro h
    have hmul : a * (x - y) = 0 := by linear_combination hw_def.symm + h - hab * y
    rcases mul_eq_zero.mp hmul with ha0 | hxy'
    · linarith
    · exact hxy (sub_eq_zero.mp hxy')
  have htx := negLogStdNormalCDF_gt_tangent_of_ne hwx.symm
  have hty := negLogStdNormalCDF_gt_tangent_of_ne hwy.symm
  have hax := mul_lt_mul_of_pos_left htx ha
  have hby := mul_lt_mul_of_pos_left hty hb
  have hcomb : a * (negLogStdNormalCDF w + negLogStdNormalCDFDeriv w * (x - w)) +
      b * (negLogStdNormalCDF w + negLogStdNormalCDFDeriv w * (y - w)) =
      negLogStdNormalCDF w := by
    linear_combination (negLogStdNormalCDF w - w * negLogStdNormalCDFDeriv w) * hab -
      negLogStdNormalCDFDeriv w * hw_def
  simp only [smul_eq_mul]
  linarith

/-- The scalar negative log-CDF function $\psi(z) = -\log \Phi(z)$ is convex on $\mathbb{R}$. -/
theorem convexOn_negLogStdNormalCDF : ConvexOn ℝ Set.univ negLogStdNormalCDF :=
  strictConvexOn_negLogStdNormalCDF.convexOn

/-- Gradient vector
$\nabla g_i(\bx) = -\frac{\phi(r_i \bh_i^\top \bx / \sigma)}{\Phi(r_i \bh_i^\top \bx / \sigma)}
\frac{r_i \bh_i}{\sigma}$
of the per-antenna negative log-likelihood $g_i$ at $\bx \in \mathbb{R}^K$. -/
def antennaLossGrad {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) : Fin K → ℝ :=
  fun j ↦ negLogStdNormalCDFDeriv (r i * (H i ⬝ᵥ x) / σ) * (r i * H i j / σ)

/-- Defining formula for `antennaLossGrad`. -/
theorem antennaLossGrad_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    antennaLossGrad H r σ i x =
      fun j ↦ negLogStdNormalCDFDeriv (r i * (H i ⬝ᵥ x) / σ) * (r i * H i j / σ) := by
  rfl

@[simp, grind =]
theorem antennaLossGrad_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) (j : Fin K) :
    antennaLossGrad H r σ i x j =
      negLogStdNormalCDFDeriv (r i * (H i ⬝ᵥ x) / σ) * (r i * H i j / σ) := by
  rfl

/-- Explicit ratio formula
$[\nabla g_i(\bx)]_j = -\frac{\phi(r_i \bh_i^\top \bx / \sigma)}{\Phi(r_i \bh_i^\top \bx / \sigma)}
\frac{r_i H_{i,j}}{\sigma}$
matching the paper's gradient expression. -/
theorem antennaLossGrad_eq_neg_div_mul {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ)
    (σ : ℝ) (i : Fin N) (x : Fin K → ℝ) (j : Fin K) :
    antennaLossGrad H r σ i x j =
      -(stdNormalPDF (r i * (H i ⬝ᵥ x) / σ) /
        stdNormalCDF (r i * (H i ⬝ᵥ x) / σ)) * (r i * H i j / σ) := by
  rw [antennaLossGrad_apply, negLogStdNormalCDFDeriv_def, neg_div]

private lemma dotProduct_grad_sub_general {K : ℕ} (h : Fin K → ℝ) (ri σ : ℝ)
    (xHat x : Fin K → ℝ) :
    (fun j ↦ negLogStdNormalCDFDeriv (ri * (h ⬝ᵥ xHat) / σ) * (ri * h j / σ)) ⬝ᵥ (x - xHat) =
      negLogStdNormalCDFDeriv (ri * (h ⬝ᵥ xHat) / σ) *
        (ri * (h ⬝ᵥ x) / σ - ri * (h ⬝ᵥ xHat) / σ) := by
  have hdiff : ri * (h ⬝ᵥ x) / σ - ri * (h ⬝ᵥ xHat) / σ =
      (ri / σ) * (h ⬝ᵥ (x - xHat)) := by
    rw [dotProduct_sub]
    ring
  rw [hdiff]
  change (∑ j : Fin K,
      negLogStdNormalCDFDeriv (ri * (h ⬝ᵥ xHat) / σ) * (ri * h j / σ) * (x - xHat) j) =
    negLogStdNormalCDFDeriv (ri * (h ⬝ᵥ xHat) / σ) *
      ((ri / σ) * ∑ j : Fin K, h j * (x - xHat) j)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Inner product identity
$\langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle =
\psi'(z_i(\hat{\bx}))\,(z_i(\bx) - z_i(\hat{\bx}))$
for the directional increment of $g_i$. -/
theorem dotProduct_antennaLossGrad_sub {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ)
    (σ : ℝ) (i : Fin N) (xHat x : Fin K → ℝ) :
    antennaLossGrad H r σ i xHat ⬝ᵥ (x - xHat) =
      negLogStdNormalCDFDeriv (r i * (H i ⬝ᵥ xHat) / σ) *
        (r i * (H i ⬝ᵥ x) / σ - r i * (H i ⬝ᵥ xHat) / σ) :=
  dotProduct_grad_sub_general (H i) (r i) σ xHat x

/-- Continuous linear functional $\bd \mapsto \langle \nabla g_i(\bx), \bd \rangle$ representing the
Fréchet derivative of $g_i$ at $\bx$. -/
def antennaLossFDeriv {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin K, (antennaLossGrad H r σ i x j) • ContinuousLinearMap.proj (R := ℝ) j

/-- Evaluating `antennaLossFDeriv` on a direction $\bd$ computes the inner product
$\langle \nabla g_i(\bx), \bd \rangle$. -/
@[simp, grind =]
theorem antennaLossFDeriv_apply {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x d : Fin K → ℝ) :
    antennaLossFDeriv H r σ i x d = antennaLossGrad H r σ i x ⬝ᵥ d := by
  change (∑ j : Fin K, (antennaLossGrad H r σ i x j) • ContinuousLinearMap.proj (R := ℝ) j) d =
    antennaLossGrad H r σ i x ⬝ᵥ d
  simp [dotProduct]

/-- **Gradient theorem for $g_i$**: `antennaLossGrad H r σ i x` is the actual Fréchet gradient of
`antennaLoss H r σ i` at every $\bx \in \mathbb{R}^K$. -/
theorem hasFDerivAt_antennaLoss {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    HasFDerivAt (antennaLoss H r σ i) (antennaLossFDeriv H r σ i x) x := by
  let L : (Fin K → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin K, (r i * H i j / σ) • ContinuousLinearMap.proj (R := ℝ) j
  have hL_apply : ∀ y : Fin K → ℝ, L y = r i * (H i ⬝ᵥ y) / σ := fun y ↦ by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomp : HasFDerivAt (fun y ↦ negLogStdNormalCDF (L y))
      ((negLogStdNormalCDFDeriv (L x)) • L) x :=
    (hasDerivAt_negLogStdNormalCDF (L x)).comp_hasFDerivAt x L.hasFDerivAt
  have hfun : (fun y ↦ negLogStdNormalCDF (L y)) = antennaLoss H r σ i := by
    ext y
    rw [hL_apply, antennaLoss_def]
  have hder : (negLogStdNormalCDFDeriv (L x)) • L = antennaLossFDeriv H r σ i x := by
    ext d
    rw [smul_apply, smul_eq_mul, antennaLossFDeriv_apply, hL_apply x, hL_apply d]
    simp only [antennaLossGrad_apply, dotProduct, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [hfun, hder] at hcomp

/-- Directional derivative of $g_i$ at $\bx$ along any direction $\bd \in \mathbb{R}^K$ equals
$\langle \nabla g_i(\bx), \bd \rangle$. -/
theorem hasDerivAt_antennaLoss_line {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ)
    (σ : ℝ) (i : Fin N) (x d : Fin K → ℝ) :
    HasDerivAt (fun t : ℝ ↦ antennaLoss H r σ i (x + t • d))
      (antennaLossGrad H r σ i x ⬝ᵥ d) 0 := by
  have hlin : (fun t : ℝ ↦ r i * (H i ⬝ᵥ (x + t • d)) / σ) =
      fun t : ℝ ↦ r i * (H i ⬝ᵥ x) / σ + (r i * (H i ⬝ᵥ d) / σ) * t := by
    ext t
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hinner : HasDerivAt (fun t : ℝ ↦ r i * (H i ⬝ᵥ (x + t • d)) / σ)
      (r i * (H i ⬝ᵥ d) / σ) (0 : ℝ) := by
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (r i * (H i ⬝ᵥ d) / σ)).const_add
      (r i * (H i ⬝ᵥ x) / σ)
  have hfun : (fun t : ℝ ↦ antennaLoss H r σ i (x + t • d)) =
      fun t : ℝ ↦ negLogStdNormalCDF (r i * (H i ⬝ᵥ (x + t • d)) / σ) := by
    ext t
    exact antennaLoss_def H r σ i (x + t • d)
  rw [hfun]
  have hcomp := (hasDerivAt_negLogStdNormalCDF
    (r i * (H i ⬝ᵥ (x + (0 : ℝ) • d)) / σ)).comp (0 : ℝ) hinner
  refine hcomp.congr_deriv ?_
  simp only [zero_smul, add_zero, antennaLossGrad_def, dotProduct, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Supporting linear approximation
$g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle$ of the per-antenna
negative log-likelihood $g_i$ at expansion point $\hat{\bx}$. -/
def antennaTangentCut {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (xHat x : Fin K → ℝ) : ℝ :=
  antennaLoss H r σ i xHat + antennaLossGrad H r σ i xHat ⬝ᵥ (x - xHat)

/-- Defining formula for `antennaTangentCut`. -/
theorem antennaTangentCut_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (xHat x : Fin K → ℝ) :
    antennaTangentCut H r σ i xHat x =
      antennaLoss H r σ i xHat + antennaLossGrad H r σ i xHat ⬝ᵥ (x - xHat) := by
  rfl

/-- Each supporting cut $x \mapsto g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx}
\rangle$ is affine-linear in $\bx$. -/
theorem antennaTangentCut_eq_const_add_dotProduct {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (xHat x : Fin K → ℝ) :
    antennaTangentCut H r σ i xHat x =
      (antennaLoss H r σ i xHat - antennaLossGrad H r σ i xHat ⬝ᵥ xHat) +
        antennaLossGrad H r σ i xHat ⬝ᵥ x := by
  rw [antennaTangentCut_def, dotProduct_sub]
  ring

/-- Every supporting tangent cut is continuous as a function of $\bx \in \mathbb{R}^K$. -/
@[fun_prop]
theorem continuous_antennaTangentCut {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (xHat : Fin K → ℝ) :
    Continuous (antennaTangentCut H r σ i xHat) := by
  have heq : antennaTangentCut H r σ i xHat = fun x ↦
      (antennaLoss H r σ i xHat - antennaLossGrad H r σ i xHat ⬝ᵥ xHat) +
        ∑ j : Fin K, antennaLossGrad H r σ i xHat j * x j := by
    ext x
    rw [antennaTangentCut_eq_const_add_dotProduct]
    rfl
  rw [heq]
  fun_prop

/-- At $\bx = \hat{\bx}$, the supporting linear approximation `antennaTangentCut` is tight and
evaluates to $g_i(\bx)$. -/
@[simp, grind =]
theorem antennaTangentCut_self {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) (x : Fin K → ℝ) :
    antennaTangentCut H r σ i x x = antennaLoss H r σ i x := by
  simp [antennaTangentCut_def]

/-- Supporting linear inequality
$g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle \le g_i(\bx)$
valid for all $\bx, \hat{\bx} \in \mathbb{R}^K$. -/
theorem antennaTangentCut_le_antennaLoss {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ)
    (σ : ℝ) (i : Fin N) (xHat x : Fin K → ℝ) :
    antennaTangentCut H r σ i xHat x ≤ antennaLoss H r σ i x := by
  rw [antennaTangentCut_def, dotProduct_antennaLossGrad_sub, antennaLoss_def, antennaLoss_def]
  exact negLogStdNormalCDF_ge_tangent (r i * (H i ⬝ᵥ x) / σ) (r i * (H i ⬝ᵥ xHat) / σ)

/-- The per-antenna negative log-likelihood function $g_i(\bx)$ is convex on $\mathbb{R}^K$. -/
theorem convexOn_antennaLoss {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (i : Fin N) :
    ConvexOn ℝ Set.univ (antennaLoss H r σ i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set w := a • x + b • y
  have htx := antennaTangentCut_le_antennaLoss H r σ i w x
  have hty := antennaTangentCut_le_antennaLoss H r σ i w y
  have hax := mul_le_mul_of_nonneg_left htx ha
  have hby := mul_le_mul_of_nonneg_left hty hb
  have hlin : a * (antennaLossGrad H r σ i w ⬝ᵥ (x - w)) +
      b * (antennaLossGrad H r σ i w ⬝ᵥ (y - w)) = 0 := by
    rw [dotProduct_sub, dotProduct_sub]
    have hw : antennaLossGrad H r σ i w ⬝ᵥ w =
        a * (antennaLossGrad H r σ i w ⬝ᵥ x) +
          b * (antennaLossGrad H r σ i w ⬝ᵥ y) := by
      simp only [w, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linear_combination -hw - (antennaLossGrad H r σ i w ⬝ᵥ w) * hab
  rw [antennaTangentCut_def] at hax hby
  have hsum : a * antennaLoss H r σ i w + b * antennaLoss H r σ i w =
      antennaLoss H r σ i w := by
    linear_combination antennaLoss H r σ i w * hab
  simp only [smul_eq_mul]
  linarith

/-! ### 2. Epigraph formulation, full MILP reformulation, and Fact 1 equivalence -/

/-- The linear epigraph objective function $\sum_{i=1}^N w_i$. -/
def epigraphObj {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, w i

/-- Defining formula for `epigraphObj`. -/
theorem epigraphObj_def {N : ℕ} (w : Fin N → ℝ) : epigraphObj w = ∑ i : Fin N, w i := by
  rfl

@[simp, grind =]
theorem epigraphObj_apply {N : ℕ} (w : Fin N → ℝ) : epigraphObj w = ∑ i : Fin N, w i := by
  rfl

/-- Evaluating `epigraphObj` on the vector of per-antenna losses $i \mapsto g_i(\bx)$ recovers
`mlObjective`. -/
theorem epigraphObj_antennaLoss {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) :
    epigraphObj (fun i ↦ antennaLoss H r σ i x) = mlObjective H r σ x := by
  rw [epigraphObj_def, mlObjective_def]

/-- Feasibility predicate for the nonlinear epigraph reformulation:
$\bx \in \{-1, 1\}^K$ and $w_i \ge g_i(\bx)$ for all $i \in \{1,\ldots,N\}$. -/
def IsEpigraphFeasible {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) (w : Fin N → ℝ) : Prop :=
  IsSignVec x ∧ ∀ i : Fin N, antennaLoss H r σ i x ≤ w i

/-- Defining formula for `IsEpigraphFeasible`. -/
theorem isEpigraphFeasible_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsEpigraphFeasible H r σ x w = (IsSignVec x ∧ ∀ i : Fin N, antennaLoss H r σ i x ≤ w i) := by
  rfl

@[simp, grind =]
theorem isEpigraphFeasible_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {x : Fin K → ℝ} {w : Fin N → ℝ} :
    IsEpigraphFeasible H r σ x w ↔ IsSignVec x ∧ ∀ i : Fin N, antennaLoss H r σ i x ≤ w i := by
  rfl

/-- For every feasible pair $(\bx, \bw)$ of the epigraph formulation,
$f(\bx) \le \sum_{i=1}^N w_i$. -/
theorem IsEpigraphFeasible.mlObjective_le_epigraphObj {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ} {x : Fin K → ℝ} {w : Fin N → ℝ}
    (h : IsEpigraphFeasible H r σ x w) :
    mlObjective H r σ x ≤ epigraphObj w := by
  rw [mlObjective_def, epigraphObj_def]
  exact Finset.sum_le_sum fun i _ ↦ (isEpigraphFeasible_iff.mp h).2 i

/-- For any $\bx \in \{-1, 1\}^K$, setting $w_i = g_i(\bx)$ yields an epigraph-feasible pair. -/
theorem IsSignVec.isEpigraphFeasible_self {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (r : Fin N → ℝ) (σ : ℝ) {x : Fin K → ℝ} (hx : IsSignVec x) :
    IsEpigraphFeasible H r σ x (fun i ↦ antennaLoss H r σ i x) :=
  isEpigraphFeasible_iff.mpr ⟨hx, fun _ ↦ le_rfl⟩

/-- Global optimality predicate for the epigraph problem. -/
def IsEpigraphOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) : Prop :=
  IsEpigraphFeasible H r σ xStar wStar ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsEpigraphFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w

/-- Defining formula for `IsEpigraphOptimal`. -/
theorem isEpigraphOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsEpigraphOptimal H r σ xStar wStar =
      (IsEpigraphFeasible H r σ xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsEpigraphFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w) := by
  rfl

@[simp, grind =]
theorem isEpigraphOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {xStar : Fin K → ℝ} {wStar : Fin N → ℝ} :
    IsEpigraphOptimal H r σ xStar wStar ↔
      IsEpigraphFeasible H r σ xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsEpigraphFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w := by
  rfl

/-- Equivalence between the epigraph problem and the ML problem: $(\bx^\star, \bw^\star)$ is
optimal for the epigraph problem if and only if $\bx^\star$ is optimal for the ML problem and
$w_i^\star = g_i(\bx^\star)$ for all $i$. -/
theorem isEpigraphOptimal_iff_isMLOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ)
    (r : Fin N → ℝ) (σ : ℝ) (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsEpigraphOptimal H r σ xStar wStar ↔
      IsMLOptimal H r σ xStar ∧ ∀ i : Fin N, wStar i = antennaLoss H r σ i xStar := by
  constructor
  · intro hOpt
    rcases isEpigraphOptimal_iff.mp hOpt with ⟨hFeas, hmin⟩
    rcases isEpigraphFeasible_iff.mp hFeas with ⟨hxStar, hwStar⟩
    have hsum_le : epigraphObj wStar ≤ mlObjective H r σ xStar := by
      rw [← epigraphObj_antennaLoss]
      exact hmin xStar (fun i ↦ antennaLoss H r σ i xStar)
        (hxStar.isEpigraphFeasible_self H r σ)
    have hsum_le' : (∑ i : Fin N, wStar i) ≤ ∑ i : Fin N, antennaLoss H r σ i xStar := by
      rwa [epigraphObj_def, mlObjective_def] at hsum_le
    have hEq : ∀ i : Fin N, wStar i = antennaLoss H r σ i xStar := by
      intro i
      have h1 := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hwStar j)).mp
        (le_antisymm (Finset.sum_le_sum fun j _ ↦ hwStar j) hsum_le') i (Finset.mem_univ i)
      exact h1.symm
    refine ⟨isMLOptimal_iff.mpr ⟨hxStar, fun x hx ↦ ?_⟩, hEq⟩
    have hle : epigraphObj wStar ≤ mlObjective H r σ x := by
      rw [← epigraphObj_antennaLoss]
      exact hmin x (fun i ↦ antennaLoss H r σ i x) (hx.isEpigraphFeasible_self H r σ)
    have hwEq : epigraphObj wStar = mlObjective H r σ xStar := by
      simp [mlObjective_def, hEq]
    rwa [hwEq] at hle
  · rintro ⟨hML, hwEq⟩
    rcases isMLOptimal_iff.mp hML with ⟨hxStar, hMLmin⟩
    refine isEpigraphOptimal_iff.mpr
      ⟨isEpigraphFeasible_iff.mpr ⟨hxStar, fun i ↦ (hwEq i).symm.le⟩, fun x w hFeas ↦ ?_⟩
    rcases isEpigraphFeasible_iff.mp hFeas with ⟨hx, hw⟩
    have hwStarEq : epigraphObj wStar = mlObjective H r σ xStar := by
      simp [mlObjective_def, hwEq]
    rw [hwStarEq]
    refine (hMLmin x hx).trans ?_
    rw [mlObjective_def, epigraphObj_def]
    exact Finset.sum_le_sum fun i _ ↦ hw i

/-- The full constraint index set $\setC = \{(i, \hat{\bx}) \mid i \in \{1,\ldots,N\},\
\hat{\bx} \in \{-1, 1\}^K\}$. -/
def fullCutFinset (N K : ℕ) : Finset (Fin N × (Fin K → ℝ)) :=
  Finset.univ ×ˢ signVecFinset K

/-- Defining formula for `fullCutFinset`. -/
theorem fullCutFinset_def (N K : ℕ) :
    fullCutFinset N K = Finset.univ ×ˢ signVecFinset K := by
  rfl

@[simp, grind =]
theorem mem_fullCutFinset_iff {N K : ℕ} {c : Fin N × (Fin K → ℝ)} :
    c ∈ fullCutFinset N K ↔ IsSignVec c.2 := by
  simp [fullCutFinset_def]

/-- The full constraint index set $\setC$ has cardinality $N \cdot 2^K$. -/
@[simp, grind =]
theorem card_fullCutFinset (N K : ℕ) : (fullCutFinset N K).card = N * 2 ^ K := by
  simp [fullCutFinset_def]

/-- Feasibility predicate for the full MILP reformulation:
$\bx \in \{-1, 1\}^K$ and
$w_i \ge g_i(\hat{\bx}) + \langle \nabla g_i(\hat{\bx}), \bx - \hat{\bx} \rangle$
for all $(i, \hat{\bx}) \in \setC$. -/
def IsFullMILPFeasible {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) (w : Fin N → ℝ) : Prop :=
  IsSignVec x ∧ ∀ c ∈ fullCutFinset N K, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1

/-- Defining formula for `IsFullMILPFeasible`. -/
theorem isFullMILPFeasible_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsFullMILPFeasible H r σ x w =
      (IsSignVec x ∧ ∀ c ∈ fullCutFinset N K, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1) := by
  rfl

@[simp, grind =]
theorem isFullMILPFeasible_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {x : Fin K → ℝ} {w : Fin N → ℝ} :
    IsFullMILPFeasible H r σ x w ↔
      IsSignVec x ∧ ∀ c ∈ fullCutFinset N K, antennaTangentCut H r σ c.1 c.2 x ≤ w c.1 := by
  rfl

/-- Exact feasibility equivalence between the full MILP reformulation and the epigraph
reformulation: because the supporting tangent inequality is valid for all $\hat{\bx}$ and tight at
$\hat{\bx} = \bx \in \{-1, 1\}^K$, $(\bx, \bw)$ is MILP-feasible if and only if $(\bx, \bw)$ is
epigraph-feasible. -/
theorem isFullMILPFeasible_iff_isEpigraphFeasible {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) (x : Fin K → ℝ) (w : Fin N → ℝ) :
    IsFullMILPFeasible H r σ x w ↔ IsEpigraphFeasible H r σ x w := by
  constructor
  · intro h
    rcases isFullMILPFeasible_iff.mp h with ⟨hx, hcuts⟩
    refine isEpigraphFeasible_iff.mpr ⟨hx, fun i ↦ ?_⟩
    have hmem : (i, x) ∈ fullCutFinset N K := mem_fullCutFinset_iff.mpr hx
    simpa using hcuts (i, x) hmem
  · intro h
    rcases isEpigraphFeasible_iff.mp h with ⟨hx, hw⟩
    refine isFullMILPFeasible_iff.mpr ⟨hx, fun c _ ↦ ?_⟩
    exact (antennaTangentCut_le_antennaLoss H r σ c.1 c.2 x).trans (hw c.1)

/-- Global optimality predicate for the full MILP reformulation. -/
def IsFullMILPOptimal {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) : Prop :=
  IsFullMILPFeasible H r σ xStar wStar ∧
    ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
      IsFullMILPFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w

/-- Defining formula for `IsFullMILPOptimal`. -/
theorem isFullMILPOptimal_def {N K : ℕ} (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsFullMILPOptimal H r σ xStar wStar =
      (IsFullMILPFeasible H r σ xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsFullMILPFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w) := by
  rfl

@[simp, grind =]
theorem isFullMILPOptimal_iff {N K : ℕ} {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {xStar : Fin K → ℝ} {wStar : Fin N → ℝ} :
    IsFullMILPOptimal H r σ xStar wStar ↔
      IsFullMILPFeasible H r σ xStar wStar ∧
        ∀ x : Fin K → ℝ, ∀ w : Fin N → ℝ,
          IsFullMILPFeasible H r σ x w → epigraphObj wStar ≤ epigraphObj w := by
  rfl

/-- Equivalence of optimal solutions for the full MILP reformulation and the epigraph
reformulation. -/
theorem isFullMILPOptimal_iff_isEpigraphOptimal {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsFullMILPOptimal H r σ xStar wStar ↔ IsEpigraphOptimal H r σ xStar wStar := by
  simp only [isFullMILPOptimal_iff, isEpigraphOptimal_iff,
    isFullMILPFeasible_iff_isEpigraphFeasible]

/-- Equivalence of the one-bit ML MIMO detection problem and the MILP reformulation:
$(\bx^\star, \bw^\star)$ is an optimal solution of the MILP problem if and only if $\bx^\star$ is
an optimal solution of the ML problem and $w_i^\star = g_i(\bx^\star)$ for all $i$. -/
theorem isFullMILPOptimal_iff_isMLOptimal {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ)
    (xStar : Fin K → ℝ) (wStar : Fin N → ℝ) :
    IsFullMILPOptimal H r σ xStar wStar ↔
      IsMLOptimal H r σ xStar ∧ ∀ i : Fin N, wStar i = antennaLoss H r σ i xStar := by
  rw [isFullMILPOptimal_iff_isEpigraphOptimal, isEpigraphOptimal_iff_isMLOptimal]

/-- **Fact 1**: The ML detection problem and its MILP reformulation have the
exact same set of optimal signal vectors $\bx^\star \in \{-1, 1\}^K$. -/
theorem fact_eqv_ml_and_milp {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) (xStar : Fin K → ℝ) :
    (∃ wStar : Fin N → ℝ, IsFullMILPOptimal H r σ xStar wStar) ↔ IsMLOptimal H r σ xStar := by
  constructor
  · rintro ⟨wStar, hOpt⟩
    exact ((isFullMILPOptimal_iff_isMLOptimal H r σ xStar wStar).mp hOpt).1
  · intro hML
    refine ⟨fun i ↦ antennaLoss H r σ i xStar, ?_⟩
    exact (isFullMILPOptimal_iff_isMLOptimal H r σ xStar _).mpr ⟨hML, fun _ ↦ rfl⟩

/-- At any optimal solution $(\bx^\star, \bw^\star)$ of the MILP reformulation, the linear
objective $\sum_{i=1}^N w_i^\star$ equals the optimal negative log-likelihood $f(\bx^\star)$. -/
theorem IsFullMILPOptimal.epigraphObj_eq_mlObjective {N K : ℕ}
    {H : Matrix (Fin N) (Fin K) ℝ} {r : Fin N → ℝ} {σ : ℝ}
    {xStar : Fin K → ℝ} {wStar : Fin N → ℝ}
    (hOpt : IsFullMILPOptimal H r σ xStar wStar) :
    epigraphObj wStar = mlObjective H r σ xStar := by
  have hw := ((isFullMILPOptimal_iff_isMLOptimal H r σ xStar wStar).mp hOpt).2
  simp [mlObjective_def, hw]

/-- Existence of a global optimal solution $(\bx^\star, \bw^\star)$ to the full MILP
reformulation. -/
theorem exists_isFullMILPOptimal {N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℝ) (r : Fin N → ℝ) (σ : ℝ) :
    ∃ xStar : Fin K → ℝ, ∃ wStar : Fin N → ℝ, IsFullMILPOptimal H r σ xStar wStar := by
  obtain ⟨xStar, hML⟩ := exists_isMLOptimal H r σ
  exact ⟨xStar, (fact_eqv_ml_and_milp H r σ xStar).mpr hML⟩

end Papers.arxiv_2306_15167

end
