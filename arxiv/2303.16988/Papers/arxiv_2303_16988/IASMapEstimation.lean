module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16988.HierarchicalModel
public import TauCeti.Probability.Distributions.StudentT.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Topology.Instances.Matrix

/-!
# MAP Estimation, Closed-Form Variance Updates, and IAS Convergence

This module formalizes under standard Lean axioms the maximum a posteriori (MAP) Gibbs-energy
equivalence, coordinatewise variance minimization, closed-form gamma and inverse-gamma updates,
Student-$t$ limit, general-$r$ implicit-differentiation initial-value problem, and iterative
alternating sequential (IAS) global convergence and zero-$\eta$ $\ell^1$ limit from Section 3.1
of Calvetti and Somersalo (`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.gibbsEnergy`,
  `Papers.arxiv_2303_16988.isMaxOn_scaledPosteriorUnnormPDF_iff_isMinOn_gibbsEnergy`: Gibbs
  energy functional and exact equivalence between MAP maximizers and Gibbs-energy minimizers.
* `Papers.arxiv_2303_16988.coordLambdaEnergy`, `Papers.arxiv_2303_16988.iasLambdaGamma`,
  `Papers.arxiv_2303_16988.iasLambdaInvGamma`, `Papers.arxiv_2303_16988.iasPhiInit`,
  `Papers.arxiv_2303_16988.iasPhi_eq_zero_iff_ivp`: coordinate $\lambda$-energy, closed-form
  updates for $r = \pm 1$, Student-$t$ ($\nu = 2$) limit, and general-$r$ IVP.
* `Papers.arxiv_2303_16988.strictConvexOn_gibbsEnergy_gamma`,
  `Papers.arxiv_2303_16988.existsUnique_isMinOn_gibbsEnergy_gamma`,
  `Papers.arxiv_2303_16988.reducedGibbsEnergyGamma`, `Papers.arxiv_2303_16988.iasGammaOptXi`,
  `Papers.arxiv_2303_16988.iasGammaOptLambda`, `Papers.arxiv_2303_16988.iasXiStep`,
  `Papers.arxiv_2303_16988.iasXiSeq`, `Papers.arxiv_2303_16988.iasLambdaSeq`,
  `Papers.arxiv_2303_16988.tendsto_iasSeq`: strict convexity, unique minimizer, and IAS
  global convergence.
* `Papers.arxiv_2303_16988.iasLimitL1Energy`,
  `Papers.arxiv_2303_16988.tendsto_reducedGibbsEnergyGamma_nhdsGT_zero`,
  `Papers.arxiv_2303_16988.tendsto_inf_reducedGibbsEnergyGamma_nhdsGT_zero`,
  `Papers.arxiv_2303_16988.isMinOn_iasLimitL1Energy_of_mapClusterPt`,
  `Papers.arxiv_2303_16988.tendsto_iasGammaOptXi_nhdsGT_zero_of_unique`: zero-$\eta$ $\ell^1$
  pointwise, infimum, cluster-point, and unique-minimizer limits.

## Source correspondence

* Section 3.1, `\label{gibbs}` (lines 199–206): `gibbsEnergy`,
  `scaledPosteriorUnnormPDF_eq_exp_neg_gibbsEnergy`,
  `isMaxOn_scaledPosteriorUnnormPDF_iff_isMinOn_gibbsEnergy`,
  `isMaxOn_univ_scaledPosteriorUnnormPDF_iff`.
* Section 3.1, `\label{varphi}` (lines 207–241,
  261–270): `coordLambdaEnergy`, `deriv_coordLambdaEnergy_eq_zero_iff`, `displayedOptimalityExpr`,
  `displayedOptimalityExpr_deriv_ne_zero_counterexample`, `iasLambdaGamma`, `iasLambdaInvGamma`,
  `gibbsEnergy_invGamma_reduced_eq`, `tendsto_invGamma_normalized_factor_studentTPDFReal`,
  `iasPhiInit`, `iasPhi_eq_zero_iff_ivp`.
* Section 3.1, Theorem `\label{th:eta}` (lines 245–260): `strictConvexOn_gibbsEnergy_gamma`,
  `existsUnique_isMinOn_gibbsEnergy_gamma`, `reducedGibbsEnergyGamma`, `iasGammaOptXi`,
  `iasGammaOptLambda`, `iasXiStep`, `iasXiSeq`, `iasLambdaSeq`, `tendsto_iasSeq`,
  `iasLimitL1Energy`, `tendsto_reducedGibbsEnergyGamma_nhdsGT_zero`,
  `tendsto_inf_reducedGibbsEnergyGamma_nhdsGT_zero`, `isMinOn_iasLimitL1Energy_of_mapClusterPt`,
  `tendsto_iasGammaOptXi_nhdsGT_zero_of_unique`,
  `exists_nonunique_isMinOn_iasLimitL1Energy_counterexample`.

## Formalization Notes

* **Missing `1/2` factor in `\label{optimality}`** (line 221): writes `(\xi_j^t)^2 / \lambda_j`
  instead of `(\xi_j^t)^2 / (2 \lambda_j)` from `\label{gibbs}`
  (`displayedOptimalityExpr_deriv_ne_zero_counterexample` at `r = 1`, `\beta = 5/2`,
  `\xi_j^t = \sqrt{2}`, `\lambda_j^t = (1 + \sqrt{5})/2`).
* **Uniqueness required for zero-`\eta` minimizer convergence** (line 258): for `m < n`,
  `iasLimitL1Energy` may have multiple minimizers
  (`exists_nonunique_isMinOn_iasLimitL1Energy_counterexample` at `A = [1, 1]`, `b = 3`); cluster
  points minimize `iasLimitL1Energy` (`isMinOn_iasLimitL1Energy_of_mapClusterPt`), with full
  convergence under uniqueness (`tendsto_iasGammaOptXi_nhdsGT_zero_of_unique`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2303_16988

variable {m n : ℕ}

/-! ### Section 3.1: Gibbs energy and MAP equivalence -/

/-- Gibbs energy functional
$\mathscr{E}(\xi, \lambda) = \frac{1}{2}\|b - f(D_\vartheta^{1/2}\xi)\|^2 +
\frac{1}{2}\sum_{j=1}^n \frac{\xi_j^2}{\lambda_j} + \sum_{j=1}^n \lambda_j^r -
(r\beta - \frac{3}{2})\sum_{j=1}^n \log \lambda_j$. -/
def gibbsEnergy (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ) : ℝ :=
  (1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 + (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j +
    ∑ j, (lam j) ^ r - (r * β - 3 / 2) * ∑ j, Real.log (lam j)

theorem gibbsEnergy_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    gibbsEnergy f ϑ β r b = fun ξ lam ↦
      (1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 + (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j +
        ∑ j, (lam j) ^ r - (r * β - 3 / 2) * ∑ j, Real.log (lam j) := by rfl

@[simp, grind =]
theorem gibbsEnergy_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ) :
    gibbsEnergy f ϑ β r b ξ lam =
      (1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 + (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j +
        ∑ j, (lam j) ^ r - (r * β - 3 / 2) * ∑ j, Real.log (lam j) := by rfl

/-- Continuity of `gibbsEnergy` on the positive orthant $\lambda_j > 0$ when $f$ is continuous. -/
theorem continuousOn_gibbsEnergy {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      gibbsEnergy f ϑ β r b p.1 p.2) {p | ∀ j, 0 < p.2 j} := fun p hp ↦
  ((((by fun_prop : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      (1 / 2 : ℝ) * ‖b - f (scaleDiagSqrt ϑ q.1)‖ ^ 2) p).add
    (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
        continuous_fst).continuousAt.pow 2).div
        ((continuous_apply j).comp continuous_snd).continuousAt (hp j).ne'))).add
    (tendsto_finsetSum Finset.univ fun j _ ↦ ContinuousAt.rpow_const
      ((continuous_apply j).comp continuous_snd).continuousAt (Or.inl (hp j).ne'))).sub
    (continuousAt_const.mul (tendsto_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp continuous_snd).continuousAt).log (hp j).ne'))).continuousWithinAt

theorem scaledPosteriorUnnormPDF_eq_exp_neg_gibbsEnergy
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ϑ : Fin n → ℝ) (β r : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) :
    scaledPosteriorUnnormPDF f ϑ β r b ξ lam = Real.exp (-gibbsEnergy f ϑ β r b ξ lam) := by
  rw [scaledPosteriorUnnormPDF_of_pos f ϑ β r b ξ hlam, gibbsEnergy_apply]; congr 1; ring

/-- Equivalence between maximizing `scaledPosteriorUnnormPDF` and minimizing `gibbsEnergy` on the
positive variance orthant $\{\lambda_j > 0\}$. -/
theorem isMaxOn_scaledPosteriorUnnormPDF_iff_isMinOn_gibbsEnergy
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ϑ : Fin n → ℝ) (β r : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {pStar : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)}
    (hpStar : ∀ j, 0 < pStar.2 j) :
    IsMaxOn (fun p ↦ scaledPosteriorUnnormPDF f ϑ β r b p.1 p.2) {p | ∀ j, 0 < p.2 j} pStar ↔
      IsMinOn (fun p ↦ gibbsEnergy f ϑ β r b p.1 p.2) {p | ∀ j, 0 < p.2 j} pStar :=
  forall₂_congr fun p hp ↦ by
    change scaledPosteriorUnnormPDF f ϑ β r b p.1 p.2 ≤
        scaledPosteriorUnnormPDF f ϑ β r b pStar.1 pStar.2 ↔
      gibbsEnergy f ϑ β r b pStar.1 pStar.2 ≤ gibbsEnergy f ϑ β r b p.1 p.2
    rw [scaledPosteriorUnnormPDF_eq_exp_neg_gibbsEnergy f ϑ β r b p.1 hp,
      scaledPosteriorUnnormPDF_eq_exp_neg_gibbsEnergy f ϑ β r b pStar.1 hpStar,
      Real.exp_le_exp, neg_le_neg_iff]

theorem isMaxOn_univ_scaledPosteriorUnnormPDF_iff
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ϑ : Fin n → ℝ) (β r : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (pStar : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    IsMaxOn (fun p ↦ scaledPosteriorUnnormPDF f ϑ β r b p.1 p.2) Set.univ pStar ↔
      (∀ j, 0 < pStar.2 j) ∧
        IsMinOn (fun p ↦ gibbsEnergy f ϑ β r b p.1 p.2) {p | ∀ j, 0 < p.2 j} pStar := by
  constructor
  · intro hmax
    have hpos : ∀ j, 0 < pStar.2 j := by
      by_contra hnot
      have h1 : scaledPosteriorUnnormPDF f ϑ β r b 0 (fun _ ↦ 1) ≤
          scaledPosteriorUnnormPDF f ϑ β r b pStar.1 pStar.2 := hmax (Set.mem_univ (0, fun _ ↦ 1))
      rw [scaledPosteriorUnnormPDF_of_pos f ϑ β r b 0 fun _ ↦ zero_lt_one,
        scaledPosteriorUnnormPDF_def, ite_eq_right hnot] at h1
      exact absurd h1 (not_le_of_gt (Real.exp_pos _))
    exact ⟨hpos, (isMaxOn_scaledPosteriorUnnormPDF_iff_isMinOn_gibbsEnergy
      f ϑ β r b hpos).mp fun p _ ↦ hmax (Set.mem_univ p)⟩
  · rintro ⟨hpStar, hmin⟩ p _
    by_cases hp : ∀ j, 0 < p.2 j
    · exact (isMaxOn_scaledPosteriorUnnormPDF_iff_isMinOn_gibbsEnergy
        f ϑ β r b hpStar).mpr hmin hp
    · change scaledPosteriorUnnormPDF f ϑ β r b p.1 p.2 ≤
        scaledPosteriorUnnormPDF f ϑ β r b pStar.1 pStar.2
      rw [scaledPosteriorUnnormPDF_def, ite_eq_right hp,
        scaledPosteriorUnnormPDF_of_pos f ϑ β r b pStar.1 hpStar]
      exact (Real.exp_pos _).le

/-! ### Section 3.1: Coordinate variance optimization, closed forms, and Student-t limit -/

/-- Single-coordinate $\lambda$-energy $\frac{u^2}{2l} + l^r - (r\beta - \frac{3}{2}) \log l$. -/
def coordLambdaEnergy (β r u l : ℝ) : ℝ := u ^ 2 / (2 * l) + l ^ r - (r * β - 3 / 2) * Real.log l

theorem coordLambdaEnergy_def (β r u : ℝ) : coordLambdaEnergy β r u =
    fun l ↦ u ^ 2 / (2 * l) + l ^ r - (r * β - 3 / 2) * Real.log l := by rfl

@[simp, grind =]
theorem coordLambdaEnergy_apply (β r u l : ℝ) :
    coordLambdaEnergy β r u l = u ^ 2 / (2 * l) + l ^ r - (r * β - 3 / 2) * Real.log l := by rfl

theorem gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ϑ : Fin n → ℝ) (β r : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ) :
    gibbsEnergy f ϑ β r b ξ lam =
      (1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 + ∑ j, coordLambdaEnergy β r (ξ j) (lam j) := by
  simp only [gibbsEnergy_apply, coordLambdaEnergy_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show (1 / 2 : ℝ) * ∑ j : Fin n, (ξ j) ^ 2 / lam j = ∑ j : Fin n, (ξ j) ^ 2 / (2 * lam j) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

theorem hasDerivAt_coordLambdaEnergy (β r u : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (coordLambdaEnergy β r u)
      ((r * l ^ (r + 1) - (r * β - 3 / 2) * l - u ^ 2 / 2) / l ^ 2) l := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ u ^ 2 / (2 * x)) (-(u ^ 2 / 2) / l ^ 2) l :=
    ((hasDerivAt_inv hl.ne').const_mul (u ^ 2 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring) |>.congr_deriv (by ring)
  refine ((hd1.add (Real.hasDerivAt_rpow_const (p := r) (Or.inl hl.ne'))).sub
    ((Real.hasDerivAt_log hl.ne').const_mul (r * β - 3 / 2))).congr_deriv ?_
  rw [show l ^ (r + 1) = l ^ (r - 1) * l ^ (2 : ℝ) by rw [← Real.rpow_add hl]; congr 1; ring,
    Real.rpow_two]; field_simp [hl.ne']; ring

theorem deriv_coordLambdaEnergy (β r u : ℝ) {l : ℝ} (hl : 0 < l) :
    deriv (coordLambdaEnergy β r u) l =
      (r * l ^ (r + 1) - (r * β - 3 / 2) * l - u ^ 2 / 2) / l ^ 2 :=
  (hasDerivAt_coordLambdaEnergy β r u hl).deriv

theorem deriv_coordLambdaEnergy_eq_zero_iff (β r u : ℝ) {l : ℝ} (hl : 0 < l) :
    deriv (coordLambdaEnergy β r u) l = 0 ↔
      r * l ^ (r + 1) - (r * β - 3 / 2) * l - u ^ 2 / 2 = 0 := by
  rw [deriv_coordLambdaEnergy β r u hl, div_eq_zero_iff, or_iff_left (sq_pos_of_pos hl).ne']

/-- Displayed coordinate optimality expression omitting `1 / 2` on $u^2 / l$. -/
def displayedOptimalityExpr (β r u l : ℝ) : ℝ := u ^ 2 / l + l ^ r - (r * β - 3 / 2) * Real.log l

theorem displayedOptimalityExpr_def (β r u : ℝ) : displayedOptimalityExpr β r u =
    fun l ↦ u ^ 2 / l + l ^ r - (r * β - 3 / 2) * Real.log l := by rfl

@[simp, grind =]
theorem displayedOptimalityExpr_apply (β r u l : ℝ) :
    displayedOptimalityExpr β r u l = u ^ 2 / l + l ^ r - (r * β - 3 / 2) * Real.log l := by rfl

theorem hasDerivAt_displayedOptimalityExpr (β r u : ℝ) {l : ℝ} (hl : 0 < l) :
    HasDerivAt (displayedOptimalityExpr β r u)
      ((r * l ^ (r + 1) - (r * β - 3 / 2) * l - u ^ 2) / l ^ 2) l := by
  rw [show displayedOptimalityExpr β r u = coordLambdaEnergy β r (√2 * u) by
    ext x; rw [displayedOptimalityExpr_apply, coordLambdaEnergy_apply, mul_pow,
      Real.sq_sqrt zero_le_two]; ring]
  refine (hasDerivAt_coordLambdaEnergy β r (√2 * u) hl).congr_deriv ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two]; ring

/-- Counterexample showing that `displayedOptimalityExpr` has nonzero derivative at the gamma
minimizer whereas `coordLambdaEnergy` has zero derivative. -/
theorem displayedOptimalityExpr_deriv_ne_zero_counterexample :
    let β : ℝ := 5 / 2; let r : ℝ := 1; let u : ℝ := √2; let l : ℝ := (1 + √5) / 2
    0 < l ∧ deriv (coordLambdaEnergy β r u) l = 0 ∧
      deriv (displayedOptimalityExpr β r u) l ≠ 0 := by
  dsimp only; have hl : 0 < (1 + √5) / 2 := by positivity
  have hl_sq : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hu_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hl, ?_, ?_⟩
  · rw [deriv_coordLambdaEnergy_eq_zero_iff (5 / 2) 1 √2 hl]; norm_num [Real.rpow_two, hl_sq, hu_sq]
  · rw [(hasDerivAt_displayedOptimalityExpr (5 / 2) 1 √2 hl).deriv,
      show 1 * ((1 + √5) / 2) ^ ((1 : ℝ) + 1) - (1 * (5 / 2) - 3 / 2) * ((1 + √5) / 2) -
        (√2) ^ 2 = -1 by norm_num [Real.rpow_two, hl_sq, hu_sq]]
    exact div_ne_zero (by norm_num) (sq_pos_of_pos hl).ne'

/-- Closed-form variance update for the gamma hyperprior ($r = 1$, $\eta = \beta - 3 / 2 > 0$). -/
def iasLambdaGamma (η u : ℝ) : ℝ := (η + √(η ^ 2 + 2 * u ^ 2)) / 2

theorem iasLambdaGamma_def (η : ℝ) : iasLambdaGamma η =
    fun u ↦ (η + √(η ^ 2 + 2 * u ^ 2)) / 2 := by rfl

@[simp, grind =]
theorem iasLambdaGamma_apply (η u : ℝ) :
    iasLambdaGamma η u = (η + √(η ^ 2 + 2 * u ^ 2)) / 2 := by rfl

@[fun_prop]
theorem continuous_iasLambdaGamma_uncurry : Continuous (fun p : ℝ × ℝ ↦ iasLambdaGamma p.1 p.2) :=
  by simp only [iasLambdaGamma_apply]; fun_prop

@[fun_prop]
theorem continuous_iasLambdaGamma (η : ℝ) : Continuous (iasLambdaGamma η) := by
  rw [iasLambdaGamma_def]; fun_prop

theorem iasLambdaGamma_pos {η : ℝ} (hη : 0 < η) (u : ℝ) : 0 < iasLambdaGamma η u := by
  rw [iasLambdaGamma_apply]; positivity

theorem le_iasLambdaGamma {η : ℝ} (hη : 0 ≤ η) (u : ℝ) : η ≤ iasLambdaGamma η u := by
  rw [iasLambdaGamma_apply]
  have hsq : η ≤ √(η ^ 2 + 2 * u ^ 2) :=
    (Real.sqrt_sq hη).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg u]))
  linarith

theorem abs_div_sqrt_two_le_iasLambdaGamma {η : ℝ} (hη : 0 ≤ η) (u : ℝ) :
    |u| / √2 ≤ iasLambdaGamma η u := by
  rw [iasLambdaGamma_apply]
  have h3 : |u| / √2 = √(2 * u ^ 2) / 2 := by
    rw [← show √2 * |u| = √(2 * u ^ 2) by
      rw [← Real.sqrt_sq (abs_nonneg u), ← Real.sqrt_mul zero_le_two, sq_abs],
      div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero]
    calc |u| * 2 = |u| * (√2 * √2) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 * |u| * √2 := by ring
  linarith [Real.sqrt_le_sqrt (by linarith [sq_nonneg η] : 2 * u ^ 2 ≤ η ^ 2 + 2 * u ^ 2)]

theorem iasLambdaGamma_sq_sub (η u : ℝ) :
    (iasLambdaGamma η u) ^ 2 - η * iasLambdaGamma η u - u ^ 2 / 2 = 0 := by
  rw [iasLambdaGamma_apply]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ η ^ 2 + 2 * u ^ 2)]

private lemma coordLambdaEnergy_gamma_eq (η u : ℝ) (hη : 0 < η) :
    coordLambdaEnergy (η + 3 / 2) 1 u (iasLambdaGamma η u) =
      √(η ^ 2 + 2 * u ^ 2) - η * Real.log (iasLambdaGamma η u) := by
  have hl : 0 < iasLambdaGamma η u := iasLambdaGamma_pos hη u
  have hsq : u ^ 2 / (2 * iasLambdaGamma η u) = iasLambdaGamma η u - η := by
    have h0 := iasLambdaGamma_sq_sub η u; field_simp [hl.ne']; linarith
  rw [coordLambdaEnergy_apply, Real.rpow_one, hsq,
    show (1 : ℝ) * (η + 3 / 2) - 3 / 2 = η by ring]
  have h2l : 2 * iasLambdaGamma η u - η = √(η ^ 2 + 2 * u ^ 2) := by
    rw [iasLambdaGamma_apply]; ring
  linarith

theorem deriv_coordLambdaEnergy_iasLambdaGamma_eq_zero {η : ℝ} (hη : 0 < η) (u : ℝ) :
    deriv (coordLambdaEnergy (η + 3 / 2) 1 u) (iasLambdaGamma η u) = 0 := by
  rw [deriv_coordLambdaEnergy_eq_zero_iff _ _ _ (iasLambdaGamma_pos hη u), one_mul,
    show (iasLambdaGamma η u) ^ ((1 : ℝ) + 1) = (iasLambdaGamma η u) ^ 2 by
      norm_num [Real.rpow_two], show (1 : ℝ) * (η + 3 / 2) - 3 / 2 = η by ring]
  exact iasLambdaGamma_sq_sub η u

theorem coordLambdaEnergy_iasLambdaGamma_lt {η : ℝ} (hη : 0 < η) (u : ℝ) {l : ℝ} (hl : 0 < l)
    (hne : l ≠ iasLambdaGamma η u) :
    coordLambdaEnergy (η + 3 / 2) 1 u (iasLambdaGamma η u) <
      coordLambdaEnergy (η + 3 / 2) 1 u l := by
  set lStar := iasLambdaGamma η u; have hlStar : 0 < lStar := iasLambdaGamma_pos hη u
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hl hlStar) (fun h ↦ hne (eq_of_div_eq_one h))
  have hquad : u ^ 2 = 2 * lStar ^ 2 - 2 * η * lStar := by linarith [iasLambdaGamma_sq_sub η u]
  have hdiff : coordLambdaEnergy (η + 3 / 2) 1 u l - coordLambdaEnergy (η + 3 / 2) 1 u lStar =
      (l - lStar) ^ 2 * (lStar - η) / (l * lStar) + η * (l / lStar - 1 - Real.log (l / lStar)) := by
    simp only [coordLambdaEnergy_apply, Real.rpow_one, Real.log_div hl.ne' hlStar.ne',
      show (1 : ℝ) * (η + 3 / 2) - 3 / 2 = η by ring, hquad]
    field_simp [hl.ne', hlStar.ne']; ring
  have hnn : 0 ≤ (l - lStar) ^ 2 * (lStar - η) / (l * lStar) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_iasLambdaGamma hη.le u)))
      (mul_pos hl hlStar).le
  linarith [mul_pos hη (sub_pos.mpr hlog)]

theorem coordLambdaEnergy_iasLambdaGamma_le {η : ℝ} (hη : 0 < η) (u : ℝ) {l : ℝ} (hl : 0 < l) :
    coordLambdaEnergy (η + 3 / 2) 1 u (iasLambdaGamma η u) ≤ coordLambdaEnergy (η + 3 / 2) 1 u l :=
  (eq_or_ne l (iasLambdaGamma η u)).elim (fun h ↦ h ▸ le_rfl)
    fun hne ↦ (coordLambdaEnergy_iasLambdaGamma_lt hη u hl hne).le

theorem isMinOn_coordLambdaEnergy_gamma_iff {η : ℝ} (hη : 0 < η) (u : ℝ) {l : ℝ} (hl : 0 < l) :
    IsMinOn (coordLambdaEnergy (η + 3 / 2) 1 u) (Set.Ioi 0) l ↔ l = iasLambdaGamma η u :=
  ⟨fun hmin ↦ by_contra fun hne ↦ not_lt_of_ge (hmin (iasLambdaGamma_pos hη u))
    (coordLambdaEnergy_iasLambdaGamma_lt hη u hl hne),
    fun h ↦ h ▸ fun _ hy ↦ coordLambdaEnergy_iasLambdaGamma_le hη u hy⟩

/-- Closed-form variance update for the inverse-gamma hyperprior ($r = -1$, $\beta + 3/2 > 0$). -/
def iasLambdaInvGamma (β u : ℝ) : ℝ := (u ^ 2 / 2 + 1) / (β + 3 / 2)

theorem iasLambdaInvGamma_def (β : ℝ) : iasLambdaInvGamma β =
    fun u ↦ (u ^ 2 / 2 + 1) / (β + 3 / 2) := by rfl

@[simp, grind =]
theorem iasLambdaInvGamma_apply (β u : ℝ) :
    iasLambdaInvGamma β u = (u ^ 2 / 2 + 1) / (β + 3 / 2) := by rfl

theorem iasLambdaInvGamma_pos {β : ℝ} (hκ : 0 < β + 3 / 2) (u : ℝ) :
    0 < iasLambdaInvGamma β u := by rw [iasLambdaInvGamma_apply]; positivity

theorem coordLambdaEnergy_iasLambdaInvGamma_lt {β : ℝ} (hκ : 0 < β + 3 / 2) (u : ℝ)
    {l : ℝ} (hl : 0 < l) (hne : l ≠ iasLambdaInvGamma β u) :
    coordLambdaEnergy β (-1) u (iasLambdaInvGamma β u) < coordLambdaEnergy β (-1) u l := by
  set lStar := iasLambdaInvGamma β u; have hlStar : 0 < lStar := iasLambdaInvGamma_pos hκ u
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hlStar hl)
    (fun h ↦ hne (eq_of_div_eq_one h).symm)
  have hc : u ^ 2 = 2 * (β + 3 / 2) * lStar - 2 := by
    have h0 : u ^ 2 / 2 + 1 = (β + 3 / 2) * lStar := by
      dsimp [lStar]; rw [iasLambdaInvGamma_apply, mul_div_cancel₀ _ hκ.ne']
    linarith
  have hdiff : coordLambdaEnergy β (-1) u l - coordLambdaEnergy β (-1) u lStar =
      (β + 3 / 2) * (lStar / l - 1 - Real.log (lStar / l)) := by
    simp only [coordLambdaEnergy_apply, Real.rpow_neg_one, Real.log_div hlStar.ne' hl.ne', hc]
    field_simp [hl.ne', hlStar.ne']; ring
  linarith [mul_pos hκ (sub_pos.mpr hlog)]

theorem coordLambdaEnergy_iasLambdaInvGamma_le {β : ℝ} (hκ : 0 < β + 3 / 2) (u : ℝ)
    {l : ℝ} (hl : 0 < l) :
    coordLambdaEnergy β (-1) u (iasLambdaInvGamma β u) ≤ coordLambdaEnergy β (-1) u l :=
  (eq_or_ne l (iasLambdaInvGamma β u)).elim (fun h ↦ h ▸ le_rfl)
    fun hne ↦ (coordLambdaEnergy_iasLambdaInvGamma_lt hκ u hl hne).le

theorem isMinOn_coordLambdaEnergy_invGamma_iff {β : ℝ} (hκ : 0 < β + 3 / 2) (u : ℝ)
    {l : ℝ} (hl : 0 < l) :
    IsMinOn (coordLambdaEnergy β (-1) u) (Set.Ioi 0) l ↔ l = iasLambdaInvGamma β u :=
  ⟨fun hmin ↦ by_contra fun hne ↦ not_lt_of_ge (hmin (iasLambdaInvGamma_pos hκ u))
    (coordLambdaEnergy_iasLambdaInvGamma_lt hκ u hl hne),
    fun h ↦ h ▸ fun _ hy ↦ coordLambdaEnergy_iasLambdaInvGamma_le hκ u hy⟩

/-- Reduced Gibbs energy identity for the inverse-gamma hyperprior $r = -1$. -/
theorem gibbsEnergy_invGamma_reduced_eq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ϑ : Fin n → ℝ)
    {β : ℝ} (hκ : 0 < β + 3 / 2) (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    gibbsEnergy f ϑ β (-1) b ξ (fun j ↦ iasLambdaInvGamma β (ξ j)) =
      (1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 +
        ∑ j, Real.log ((1 + (ξ j) ^ 2 / 2) ^ (β + 3 / 2)) +
        (n : ℝ) * (β + 3 / 2) * (1 - Real.log (β + 3 / 2)) := by
  rw [gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
  have hterm : ∀ j : Fin n, coordLambdaEnergy β (-1) (ξ j) (iasLambdaInvGamma β (ξ j)) =
      Real.log ((1 + (ξ j) ^ 2 / 2) ^ (β + 3 / 2)) + (β + 3 / 2) * (1 - Real.log (β + 3 / 2)) :=
    fun j ↦ by
      have ha : 0 < 1 + (ξ j) ^ 2 / 2 := by positivity
      rw [coordLambdaEnergy_apply, iasLambdaInvGamma_apply, Real.rpow_neg_one, Real.log_rpow ha,
        show (ξ j) ^ 2 / (2 * (((ξ j) ^ 2 / 2 + 1) / (β + 3 / 2))) +
          (((ξ j) ^ 2 / 2 + 1) / (β + 3 / 2))⁻¹ = β + 3 / 2 by field_simp [ha.ne', hκ.ne'],
        show (ξ j) ^ 2 / 2 + 1 = 1 + (ξ j) ^ 2 / 2 by ring, Real.log_div ha.ne' hκ.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

theorem exp_neg_sum_log_invGamma_eq_prod (β : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-∑ j, Real.log ((1 + (ξ j) ^ 2 / 2) ^ (β + 3 / 2))) =
      ∏ j, 1 / (1 + (ξ j) ^ 2 / 2) ^ (β + 3 / 2) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Real.exp_neg, Real.exp_log (Real.rpow_pos_of_pos (by positivity) _), one_div]

theorem invGamma_normalized_factor_eq_studentTPDFReal {β : ℝ} (hβ : -1 < β) (u : ℝ) :
    (Real.Gamma (β + 3 / 2) / (√(2 * Real.pi) * Real.Gamma (β + 1))) *
        (1 + u ^ 2 / 2) ^ (-(β + 3 / 2)) =
      √(β + 1) * TauCeti.Probability.studentTPDFReal (2 * (β + 1)) (√(β + 1) * u) := by
  have hbp : 0 < β + 1 := by linarith
  rw [TauCeti.Probability.studentTPDFReal_of_pos (by linarith),
    show (2 * (β + 1) + 1) / 2 = β + 3 / 2 by ring, show 2 * (β + 1) / 2 = β + 1 by ring,
    show (√(β + 1) * u) ^ 2 / (2 * (β + 1)) = u ^ 2 / 2 by
      rw [mul_pow, Real.sq_sqrt hbp.le]; field_simp [hbp.ne'],
    show √(2 * (β + 1) * Real.pi) = √(β + 1) * √(2 * Real.pi) by
      rw [show 2 * (β + 1) * Real.pi = (β + 1) * (2 * Real.pi) by ring, Real.sqrt_mul hbp.le]]
  field_simp [Real.sqrt_ne_zero'.mpr hbp]

theorem integral_invGamma_normalized_factor_eq_one {β : ℝ} (hβ : -1 < β) :
    ∫ u : ℝ, (Real.Gamma (β + 3 / 2) / (√(2 * Real.pi) * Real.Gamma (β + 1))) *
        (1 + u ^ 2 / 2) ^ (-(β + 3 / 2)) = 1 := by
  simp_rw [invGamma_normalized_factor_eq_studentTPDFReal hβ]; have hbp : 0 < β + 1 := by linarith
  rw [MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (TauCeti.Probability.studentTPDFReal (2 * (β + 1))) (√(β + 1)),
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hbp)), smul_eq_mul,
    TauCeti.Probability.integral_studentTPDFReal (by linarith), mul_one,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hbp)]

/-- Convergence of the normalized 1D inverse-gamma reduced prior density to the Student-$t$ density
with $\nu = 2$ degrees of freedom as $\beta \to 0^+$. -/
theorem tendsto_invGamma_normalized_factor_studentTPDFReal (u : ℝ) :
    Tendsto (fun β : ℝ ↦ (Real.Gamma (β + 3 / 2) / (√(2 * Real.pi) * Real.Gamma (β + 1))) *
        (1 + u ^ 2 / 2) ^ (-(β + 3 / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (TauCeti.Probability.studentTPDFReal 2 u)) := by
  rw [show TauCeti.Probability.studentTPDFReal 2 u =
      (Real.Gamma ((0 : ℝ) + 3 / 2) / (√(2 * Real.pi) * Real.Gamma ((0 : ℝ) + 1))) *
        (1 + u ^ 2 / 2) ^ (-((0 : ℝ) + 3 / 2)) by
    rw [TauCeti.Probability.studentTPDFReal_of_pos zero_lt_two]; norm_num [Real.Gamma_one]]
  have hG : ∀ c : ℝ, 0 < c → ContinuousAt (fun β : ℝ ↦ Real.Gamma (β + c)) 0 := fun c hc ↦
    (Real.differentiableAt_Gamma fun m h ↦ by
      linarith [show (0 : ℝ) ≤ m by exact_mod_cast m.zero_le]).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
  have hden : √(2 * Real.pi) * Real.Gamma ((0 : ℝ) + 1) ≠ 0 := by
    rw [zero_add, Real.Gamma_one, mul_one]; exact Real.sqrt_ne_zero'.mpr (by positivity)
  exact (((hG _ (by norm_num)).div (continuousAt_const.mul (hG _ zero_lt_one)) hden).mul
    (ContinuousAt.rpow continuousAt_const (continuousAt_id.add continuousAt_const).neg
      (Or.inl (by positivity)))).tendsto.mono_left nhdsWithin_le_nhds

/-- Initial condition $\varphi(0) = (\beta - \frac{3}{2r})^{1/r}$ of the general-$r$ ODE. -/
def iasPhiInit (β r : ℝ) : ℝ := (β - 3 / (2 * r)) ^ (1 / r)

theorem iasPhiInit_def (β r : ℝ) : iasPhiInit β r = (β - 3 / (2 * r)) ^ (1 / r) := by rfl

theorem iasPhiInit_pos {β r : ℝ} (h : 0 < β - 3 / (2 * r)) : 0 < iasPhiInit β r :=
  Real.rpow_pos_of_pos h _

/-- Equivalence between solving the general-$r$ first-order optimality equation along
$t \mapsto \varphi(t) > 0$ on $[0, \infty)$ and solving the implicit-differentiation IVP. -/
theorem iasPhi_eq_zero_iff_ivp {β r : ℝ} (hr : r ≠ 0) (h_init : 0 < β - 3 / (2 * r))
    {φ φ' : ℝ → ℝ} (hφ_pos : ∀ t ≥ 0, 0 < φ t)
    (hφ_deriv : ∀ t ≥ 0, HasDerivWithinAt φ (φ' t) (Set.Ici 0) t) :
    (∀ t ≥ 0, r * (φ t) ^ (r + 1) - (r * β - 3 / 2) * φ t - t ^ 2 / 2 = 0) ↔
      φ 0 = iasPhiInit β r ∧
        ∀ t ≥ 0, φ' t = 2 * t * φ t / (2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2) := by
  let G : ℝ → ℝ := fun t ↦ r * (φ t) ^ r - (r * β - 3 / 2) - t ^ 2 / (2 * φ t)
  have hFG : ∀ t ≥ 0,
      r * (φ t) ^ (r + 1) - (r * β - 3 / 2) * φ t - t ^ 2 / 2 = φ t * G t := fun t ht ↦ by
    dsimp [G]; rw [Real.rpow_add_one (hφ_pos t ht).ne']; field_simp [(hφ_pos t ht).ne']
  have hG0 : G 0 = 0 ↔ φ 0 = iasPhiInit β r := by
    dsimp [G, iasPhiInit]; have h0 : 0 < φ 0 := hφ_pos 0 le_rfl
    rw [show r * (φ 0) ^ r - (r * β - 3 / 2) - 0 ^ 2 / (2 * φ 0) =
        r * ((φ 0) ^ r - (β - 3 / (2 * r))) by field_simp [hr]; ring,
      mul_eq_zero, or_iff_right hr, sub_eq_zero]
    exact ⟨fun h ↦ by rw [← h, ← Real.rpow_mul h0.le, mul_one_div_cancel hr, Real.rpow_one],
      fun h ↦ by rw [h, ← Real.rpow_mul h_init.le, one_div_mul_cancel hr, Real.rpow_one]⟩
  have hGd : ∀ t ≥ 0, HasDerivWithinAt G
      (((2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2) * φ' t - 2 * t * φ t) / (2 * (φ t) ^ 2))
      (Set.Ici 0) t := fun t ht ↦ by
    have hφt := hφ_pos t ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hφt.ne')).comp_hasDerivWithinAt t
      (hφ_deriv t ht)).const_mul r
    have h2 := ((hasDerivAt_pow 2 t).hasDerivWithinAt).div ((hφ_deriv t ht).const_mul 2)
      (mul_ne_zero two_ne_zero hφt.ne')
    refine ((h1.sub_const _).sub h2).congr_deriv ?_
    rw [show (φ t) ^ (r + 1) = (φ t) ^ (r - 1) * (φ t) ^ 2 by
      rw [← Real.rpow_two (φ t), ← Real.rpow_add hφt]; congr 1; ring]
    field_simp [hφt.ne']; ring
  have hden_pos : ∀ t ≥ 0, 0 < 2 * r ^ 2 * (φ t) ^ (r + 1) + t ^ 2 := fun t ht ↦
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos zero_lt_two (sq_pos_of_ne_zero hr))
      (Real.rpow_pos_of_pos (hφ_pos t ht) _)) (sq_nonneg t)
  constructor
  · intro hF
    have hG_zero : ∀ t ≥ 0, G t = 0 := fun t ht ↦
      (mul_eq_zero.mp (hFG t ht ▸ hF t ht)).resolve_left (hφ_pos t ht).ne'
    refine ⟨hG0.mp (hG_zero 0 le_rfl), fun t ht ↦ ?_⟩
    have hzero := (hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)).congr
      (fun y hy ↦ hG_zero y hy) (hG_zero t ht)
    have heq := (uniqueDiffOn_Ici 0 t ht).eq_deriv (Set.Ici 0) (hGd t ht) hzero
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (sq_pos_of_pos (hφ_pos t ht)).ne'),
      sub_eq_zero] at heq
    exact eq_div_of_mul_eq (hden_pos t ht).ne' (by linarith)
  · rintro ⟨hφ0, hode⟩ t ht
    have hG_deriv0 : ∀ s ≥ 0, HasDerivWithinAt G 0 (Set.Ici 0) s := fun s hs ↦
      (hGd s hs).congr_deriv (by
        rw [hode s hs, mul_div_cancel₀ _ (hden_pos s hs).ne', sub_self, zero_div])
    rw [hFG t ht, (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hG_deriv0 x hx).differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hG_deriv0 x hx).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 x hx)]; simp)
      ht le_rfl, hG0.mpr hφ0, mul_zero]

/-! ### Section 3.1: Joint strict convexity, coercivity, and unique global minimizer -/

private lemma perspective_sq_div_identity {t u₁ u₂ l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hden : t * l₁ + (1 - t) * l₂ ≠ 0) :
    t * (u₁ ^ 2 / l₁) + (1 - t) * (u₂ ^ 2 / l₂) -
        (t * u₁ + (1 - t) * u₂) ^ 2 / (t * l₁ + (1 - t) * l₂) =
      t * (1 - t) * (l₂ * u₁ - l₁ * u₂) ^ 2 / (l₁ * l₂ * (t * l₁ + (1 - t) * l₂)) := by
  field_simp [hl₁, hl₂, hden]; ring

private lemma norm_sub_sq_convex_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (t : ℝ) :
    t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - ‖t • x + (1 - t) • y‖ ^ 2 = t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_comm x y]; ring

private lemma strictConvexOn_coordLambdaEnergy_gamma {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ {q : ℝ × ℝ | 0 < q.2}
      (fun q ↦ coordLambdaEnergy (η + 3 / 2) 1 q.1 q.2) := by
  refine ⟨fun x hx y hy a c ha hc hac ↦ ?_, fun x hx y hy hxy a c ha hc hac ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hac; subst hac; simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hc hy.le)
  have hca : c = 1 - a := by linarith
  subst hca; have hc' : 0 < 1 - a := hc
  have hxy_pos : 0 < a * x.2 + (1 - a) * y.2 := add_pos (mul_pos ha hx) (mul_pos hc' hy)
  have hid := perspective_sq_div_identity (u₁ := x.1) (u₂ := y.1) (t := a)
    hx.ne' hy.ne' hxy_pos.ne'
  have hpersp_nn : 0 ≤ a * (1 - a) * (y.2 * x.1 - x.2 * y.1) ^ 2 /
      (x.2 * y.2 * (a * x.2 + (1 - a) * y.2)) :=
    div_nonneg (mul_nonneg (mul_nonneg ha.le hc'.le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg hx.le hy.le) hxy_pos.le)
  have hlog := strictConcaveOn_log_Ioi.neg.convexOn.2 hx hy ha.le hc'.le (add_sub_cancel a 1)
  simp only [Pi.neg_apply, smul_eq_mul] at hlog
  dsimp only; simp only [coordLambdaEnergy_apply, Real.rpow_one, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, show (1 : ℝ) * (η + 3 / 2) - 3 / 2 = η by ring]
  have hdiv : ∀ u l : ℝ, u ^ 2 / (2 * l) = (1 / 2) * (u ^ 2 / l) := fun u l ↦ by ring
  rw [hdiv, hdiv, hdiv]
  by_cases h2 : x.2 = y.2
  · have h1 : x.1 ≠ y.1 := fun h ↦ hxy (Prod.ext h h2)
    have hpos : 0 < a * (1 - a) * (y.2 * x.1 - x.2 * y.1) ^ 2 /
        (x.2 * y.2 * (a * x.2 + (1 - a) * y.2)) :=
      div_pos (mul_pos (mul_pos ha hc') (sq_pos_of_ne_zero
        (by rw [h2, ← mul_sub]; exact mul_ne_zero hy.ne' (sub_ne_zero.mpr h1))))
        (mul_pos (mul_pos hx hy) hxy_pos)
    linarith [mul_le_mul_of_nonneg_left hlog hη.le]
  · have hstrict_log := strictConcaveOn_log_Ioi.neg.2 hx hy h2 ha hc' (add_sub_cancel a 1)
    simp only [Pi.neg_apply, smul_eq_mul] at hstrict_log
    linarith [mul_lt_mul_of_pos_left hstrict_log hη]

/-- Joint strict convexity of the gamma-hyperprior Gibbs energy on $\{\lambda_j > 0\}$ for
$\eta > 0$. -/
theorem strictConvexOn_gibbsEnergy_gamma (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) :
    StrictConvexOn ℝ {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) | ∀ j, 0 < p.2 j}
      (fun p ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2) := by
  refine ⟨fun p hp q hq a c ha hc hac j ↦ ?_, fun p hp q hq hpq a c ha hc hac ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hac; subst hac; simp [hq j]
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp j)) (mul_nonneg hc (hq j).le)
  have hca : c = 1 - a := by linarith
  subst hca; have hc' : 0 < 1 - a := hc
  dsimp only; simp only [smul_eq_mul, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
  have hlin : b - A.toEuclideanLin (scaleDiagSqrt ϑ (a • p + (1 - a) • q).1) =
      a • (b - A.toEuclideanLin (scaleDiagSqrt ϑ p.1)) +
        (1 - a) • (b - A.toEuclideanLin (scaleDiagSqrt ϑ q.1)) := by
    have hfst : (a • p + (1 - a) • q).1 = a • p.1 + (1 - a) • q.1 := rfl
    rw [hfst, scaleDiagSqrt_eq_diagonal_toEuclideanLin, scaleDiagSqrt_eq_diagonal_toEuclideanLin,
      scaleDiagSqrt_eq_diagonal_toEuclideanLin, map_add, map_smul, map_smul, map_add, map_smul,
      map_smul, smul_sub, smul_sub]
    nth_rewrite 1 [← one_smul ℝ b, ← add_sub_cancel a 1, add_smul]; abel
  have hmisfit : ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ (a • p + (1 - a) • q).1)‖ ^ 2 ≤
      a * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ p.1)‖ ^ 2 +
        (1 - a) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ q.1)‖ ^ 2 := by
    rw [hlin]
    linarith [norm_sub_sq_convex_identity (b - A.toEuclideanLin (scaleDiagSqrt ϑ p.1))
      (b - A.toEuclideanLin (scaleDiagSqrt ϑ q.1)) a,
      show 0 ≤ a * (1 - a) * ‖(b - A.toEuclideanLin (scaleDiagSqrt ϑ p.1)) -
        (b - A.toEuclideanLin (scaleDiagSqrt ϑ q.1))‖ ^ 2 by positivity]
  have hsc := strictConvexOn_coordLambdaEnergy_gamma hη
  have hcoord_le : ∀ j : Fin n,
      coordLambdaEnergy (η + 3 / 2) 1 ((a • p + (1 - a) • q).1 j) ((a • p + (1 - a) • q).2 j) ≤
        a * coordLambdaEnergy (η + 3 / 2) 1 (p.1 j) (p.2 j) +
          (1 - a) * coordLambdaEnergy (η + 3 / 2) 1 (q.1 j) (q.2 j) := fun j ↦
    hsc.convexOn.2 (x := (p.1 j, p.2 j)) (hp j) (y := (q.1 j, q.2 j)) (hq j)
      ha.le hc'.le (add_sub_cancel a 1)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, (p.1 j₀, p.2 j₀) ≠ (q.1 j₀, q.2 j₀) := by
    by_contra hall; push Not at hall
    exact hpq (Prod.ext ((WithLp.equiv 2 (Fin n → ℝ)).injective (funext fun j ↦
      congrArg Prod.fst (hall j))) (funext fun j ↦ congrArg Prod.snd (hall j)))
  have hstrict := Finset.sum_lt_sum (fun j _ ↦ hcoord_le j) ⟨j₀, Finset.mem_univ _,
    hsc.2 (x := (p.1 j₀, p.2 j₀)) (hp j₀) (y := (q.1 j₀, q.2 j₀)) (hq j₀) hj₀
      ha hc' (add_sub_cancel a 1)⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hstrict; linarith [hmisfit]

private lemma linear_sub_mul_log_ge {η l : ℝ} (hη : 0 < η) (hl : 0 < l) :
    η * (1 - Real.log η) ≤ l - η * Real.log l := by
  have h := Real.log_le_sub_one_of_pos (div_pos hl hη); rw [Real.log_div hl.ne' hη.ne'] at h
  have hmul := mul_le_mul_of_nonneg_left h hη.le
  rw [show η * (l / η - 1) = l - η by field_simp [hη.ne']] at hmul; linarith

private lemma linear_sub_mul_log_ge_half {η l : ℝ} (hη : 0 < η) (hl : 0 < l) :
    (1 / 2) * l + η * (1 - Real.log (2 * η)) ≤ l - η * Real.log l := by
  have h := Real.log_le_sub_one_of_pos (div_pos hl (by positivity : 0 < 2 * η))
  rw [Real.log_div hl.ne' (by positivity : 2 * η ≠ 0)] at h
  have hmul := mul_le_mul_of_nonneg_left h hη.le
  rw [show η * (l / (2 * η) - 1) = (1 / 2) * l - η by field_simp [hη.ne']] at hmul; linarith

private lemma gibbsEnergy_gamma_sublevel_compact_box (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) (M : ℝ) :
    ∃ (R lamMin lamMax : ℝ), 0 < lamMin ∧ lamMin ≤ lamMax ∧
      (∀ p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ),
        (∀ j, 0 < p.2 j) → gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2 ≤ M →
          p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
            Set.pi Set.univ fun _ ↦ Set.Icc lamMin lamMax) ∧
      IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        Set.pi Set.univ fun _ : Fin n ↦ Set.Icc lamMin lamMax) := by
  set C₀ : ℝ := min (η * (1 - Real.log η)) 0; set C₁ : ℝ := η * (1 - Real.log (2 * η))
  have hC₀_np : C₀ ≤ 0 := min_le_right _ _
  set M₁ : ℝ := max M 0 - (n : ℝ) * C₀ + 1
  have hM₁ : 0 < M₁ := by
    dsimp only [M₁]; linarith [le_max_right M 0,
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) hC₀_np]
  set lamMax : ℝ := max 1 (2 * (M₁ - C₁)); set lamMin : ℝ := min 1 (Real.exp (-M₁ / η))
  have hlamMin_pos : 0 < lamMin := lt_min zero_lt_one (Real.exp_pos _)
  set M₂ : ℝ := M₁ - C₀; set xiMax : ℝ := √(2 * M₂ * lamMax); set R : ℝ := √(n : ℝ) * xiMax
  refine ⟨R, lamMin, lamMax, hlamMin_pos, (min_le_left _ _).trans (le_max_left _ _),
    fun ⟨ξ, lam⟩ hlam hE ↦ ?_,
    (isCompact_closedBall _ _).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)⟩
  dsimp only at hlam hE
  have hterm : ∀ j : Fin n,
      (ξ j) ^ 2 / (2 * lam j) + (lam j - η * Real.log (lam j)) ≤ M₁ := fun j₀ ↦ by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (ξ j) ^ 2 / (2 * lam j) + (lam j - η * Real.log (lam j)) - C₀ := fun j _ ↦ by
      linarith [min_le_left (η * (1 - Real.log η)) 0, linear_sub_mul_log_ge hη (hlam j),
        div_nonneg (sq_nonneg (ξ j)) (by linarith [hlam j] : 0 ≤ 2 * lam j)]
    have hsingle := Finset.single_le_sum hnn (Finset.mem_univ j₀)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsingle
    rw [gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy, show ∑ j,
        coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (lam j) =
        ∑ j, ((ξ j) ^ 2 / (2 * lam j) + (lam j - η * Real.log (lam j))) from
      Finset.sum_congr rfl fun j _ ↦ by rw [coordLambdaEnergy_apply, Real.rpow_one]; ring] at hE
    dsimp only [M₁]; linarith [le_max_left M 0, hC₀_np,
      show 0 ≤ (1 / 2 : ℝ) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 by positivity]
  have hlam_bound : ∀ j : Fin n, lam j ∈ Set.Icc lamMin lamMax := fun j ↦ by
    have ht := hterm j
    have hsq_nn : 0 ≤ (ξ j) ^ 2 / (2 * lam j) := div_nonneg (sq_nonneg _) (by linarith [hlam j])
    have hub : lam j ≤ lamMax :=
      le_trans (by linarith [linear_sub_mul_log_ge_half hη (hlam j)]) (le_max_right _ _)
    have hlog : -M₁ / η ≤ Real.log (lam j) := by rw [div_le_iff₀ hη]; linarith [hlam j]
    exact ⟨le_trans (min_le_right _ _)
      ((Real.exp_le_exp.mpr hlog).trans (Real.exp_log (hlam j)).le), hub⟩
  have hxi_bound : ∀ j : Fin n, (ξ j) ^ 2 ≤ xiMax ^ 2 := fun j ↦ by
    have ht := hterm j
    have hsq_div : (ξ j) ^ 2 / (2 * lam j) ≤ M₂ := by
      dsimp only [M₂]
      linarith [min_le_left (η * (1 - Real.log η)) 0, linear_sub_mul_log_ge hη (hlam j)]
    rw [div_le_iff₀ (by linarith [hlam j] : 0 < 2 * lam j)] at hsq_div
    have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; linarith
    exact (hsq_div.trans (by nlinarith [(hlam_bound j).2])).trans
      (Real.sq_sqrt (by positivity : 0 ≤ 2 * M₂ * lamMax)).symm.le
  refine ⟨?_, fun j _ ↦ hlam_bound j⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖ξ‖ ^ 2 ≤ R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin n, ‖ξ j‖ ^ 2 = ∑ j : Fin n, (ξ j) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _ : Fin n, xiMax ^ 2 := Finset.sum_le_sum fun j _ ↦ hxi_bound j
      _ = (√(n : ℝ) * xiMax) ^ 2 := by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [norm_nonneg ξ, show 0 ≤ R from mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

/-- Existence and uniqueness of a global minimizer of the gamma-hyperprior Gibbs energy on
$\{\lambda_j > 0\}$ for $\eta > 0$. -/
theorem existsUnique_isMinOn_gibbsEnergy_gamma (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) :
    ∃! pStar : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ),
      (∀ j, 0 < pStar.2 j) ∧
        IsMinOn (fun p ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2)
          {p | ∀ j, 0 < p.2 j} pStar := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := A.toEuclideanLin
  have hf : Continuous f := A.toEuclideanLin.continuous_of_finiteDimensional
  let E : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ :=
    fun p ↦ gibbsEnergy f ϑ (η + 3 / 2) 1 b p.1 p.2
  let p₀ : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) := (0, fun _ ↦ 1)
  have hp₀ : ∀ j : Fin n, 0 < p₀.2 j := fun _ ↦ zero_lt_one
  obtain ⟨R, lamMin, lamMax, hlamMin_pos, _, hbox, hK⟩ :=
    gibbsEnergy_gamma_sublevel_compact_box A ϑ hη b (E p₀)
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
    Set.pi Set.univ fun _ : Fin n ↦ Set.Icc lamMin lamMax
  have hK_sub : K ⊆ {p | ∀ j, 0 < p.2 j} := fun p hp j ↦
    lt_of_lt_of_le hlamMin_pos (hp.2 j (Set.mem_univ j)).1
  have hp₀_mem : p₀ ∈ K := hbox p₀ hp₀ le_rfl
  obtain ⟨pStar, hpStarK, hpStar_min⟩ := hK.exists_isMinOn ⟨p₀, hp₀_mem⟩
    ((continuousOn_gibbsEnergy hf ϑ (η + 3 / 2) 1 b).mono hK_sub)
  have hpStar_glob : ∀ p, (∀ j, 0 < p.2 j) → E pStar ≤ E p := fun p hp ↦ by
    by_cases hpK : p ∈ K
    · exact hpStar_min hpK
    · exact (hpStar_min hp₀_mem).trans (lt_of_not_ge fun hle ↦ hpK (hbox p hp hle)).le
  refine ⟨pStar, ⟨hK_sub hpStarK, hpStar_glob⟩, fun q ⟨hq, hqmin⟩ ↦ ?_⟩
  by_contra hne
  have hm := (strictConvexOn_gibbsEnergy_gamma A ϑ hη b).2 hq (hK_sub hpStarK) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : ∀ j, 0 < ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar).2 j := fun j ↦
    add_pos (mul_pos (by norm_num) (hq j)) (mul_pos (by norm_num) (hK_sub hpStarK j))
  have hqle : E q ≤ E pStar := hqmin (hK_sub hpStarK)
  have hple := hpStar_glob _ hmid
  simp only [smul_eq_mul] at hm; linarith

/-- Reduced gamma-hyperprior Gibbs energy substituting $\lambda_j = \mathrm{iasLambdaGamma}(\eta,
\xi_j)$. -/
def reducedGibbsEnergyGamma (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b ξ (fun j ↦ iasLambdaGamma η (ξ j))

theorem reducedGibbsEnergyGamma_def (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : reducedGibbsEnergyGamma A ϑ η b =
      fun ξ ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b ξ (fun j ↦ iasLambdaGamma η (ξ j)) :=
  by rfl

@[simp, grind =]
theorem reducedGibbsEnergyGamma_apply (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    reducedGibbsEnergyGamma A ϑ η b ξ =
      gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b ξ (fun j ↦ iasLambdaGamma η (ξ j)) := by rfl

@[fun_prop]
theorem continuous_reducedGibbsEnergyGamma (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (reducedGibbsEnergyGamma A ϑ η b) := by
  have hterm : ∀ j : Fin n, Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      √(η ^ 2 + 2 * (ξ j) ^ 2) - η * Real.log (iasLambdaGamma η (ξ j))) := fun j ↦
    Continuous.sub (by fun_prop) (continuous_const.mul (Continuous.log (by fun_prop)
      fun ξ ↦ (iasLambdaGamma_pos hη (ξ j)).ne'))
  rw [show reducedGibbsEnergyGamma A ϑ η b = fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 +
        ∑ j, (√(η ^ 2 + 2 * (ξ j) ^ 2) - η * Real.log (iasLambdaGamma η (ξ j))) by
    ext ξ; rw [reducedGibbsEnergyGamma_apply, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ coordLambdaEnergy_gamma_eq η (ξ j) hη)]
  exact Continuous.add (by fun_prop) (continuous_iff_continuousAt.mpr fun ξ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦ (hterm j).continuousAt)

theorem reducedGibbsEnergyGamma_le_gibbsEnergy (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) :
    reducedGibbsEnergyGamma A ϑ η b ξ ≤ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b ξ lam := by
  rw [reducedGibbsEnergyGamma_apply, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy,
    gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
  gcongr with j; exact coordLambdaEnergy_iasLambdaGamma_le hη (ξ j) (hlam j)

theorem reducedGibbsEnergyGamma_lt_gibbsEnergy (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) (hne : lam ≠ fun j ↦ iasLambdaGamma η (ξ j)) :
    reducedGibbsEnergyGamma A ϑ η b ξ < gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b ξ lam := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, lam j₀ ≠ iasLambdaGamma η (ξ j₀) := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rw [reducedGibbsEnergyGamma_apply, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy,
    gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
  exact add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum
    (fun j _ ↦ coordLambdaEnergy_iasLambdaGamma_le hη (ξ j) (hlam j))
    ⟨j₀, Finset.mem_univ _, coordLambdaEnergy_iasLambdaGamma_lt hη (ξ j₀) (hlam j₀) hj₀⟩)

private def iasGammaOptPair (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  if hη : 0 < η then Classical.choose (existsUnique_isMinOn_gibbsEnergy_gamma A ϑ hη b).exists
  else (0, fun _ ↦ 1)

/-- Unique global $\xi$-minimizer of the gamma-hyperprior Gibbs energy for $\eta > 0$. -/
def iasGammaOptXi (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) := (iasGammaOptPair A ϑ η b).1

/-- Unique global $\lambda$-minimizer of the gamma-hyperprior Gibbs energy for $\eta > 0$. -/
def iasGammaOptLambda (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Fin n → ℝ := (iasGammaOptPair A ϑ η b).2

theorem iasGammaOptLambda_pos (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin n) : 0 < iasGammaOptLambda A ϑ η b j := by
  by_cases hη : 0 < η <;> simp only [iasGammaOptLambda, iasGammaOptPair, hη, ↓reduceDIte]
  · exact (Classical.choose_spec (existsUnique_isMinOn_gibbsEnergy_gamma A ϑ hη b).exists).1 j
  · exact zero_lt_one

theorem isMinOn_gibbsEnergy_gamma_iasGammaOptPair (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun p ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2)
      {p | ∀ j, 0 < p.2 j} (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b) := by
  rw [show (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b) =
      Classical.choose (existsUnique_isMinOn_gibbsEnergy_gamma A ϑ hη b).exists by
    change iasGammaOptPair A ϑ η b = _; simp only [iasGammaOptPair, hη, ↓reduceDIte]]
  exact (Classical.choose_spec (existsUnique_isMinOn_gibbsEnergy_gamma A ϑ hη b).exists).2

theorem isMinOn_gibbsEnergy_gamma_iff_eq_iasGammaOptPair (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m))
    {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)} (hp : ∀ j, 0 < p.2 j) :
    IsMinOn (fun q ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b q.1 q.2)
        {q | ∀ j, 0 < q.2 j} p ↔ p = (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b) :=
  ⟨fun hmin ↦ (existsUnique_isMinOn_gibbsEnergy_gamma A ϑ hη b).unique ⟨hp, hmin⟩
    ⟨iasGammaOptLambda_pos A ϑ η b, isMinOn_gibbsEnergy_gamma_iasGammaOptPair A ϑ hη b⟩,
    fun h ↦ h ▸ isMinOn_gibbsEnergy_gamma_iasGammaOptPair A ϑ hη b⟩

theorem iasGammaOptLambda_eq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (b : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    iasGammaOptLambda A ϑ η b j = iasLambdaGamma η (iasGammaOptXi A ϑ η b j) := by
  have hle := isMinOn_gibbsEnergy_gamma_iasGammaOptPair A ϑ hη b
    (show (iasGammaOptXi A ϑ η b, fun k ↦ iasLambdaGamma η (iasGammaOptXi A ϑ η b k)) ∈
      {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) | ∀ k, 0 < p.2 k}
      from fun k ↦ iasLambdaGamma_pos hη _)
  by_contra hne
  have hlt := reducedGibbsEnergyGamma_lt_gibbsEnergy A ϑ hη b (iasGammaOptXi A ϑ η b)
    (iasGammaOptLambda_pos A ϑ η b) (fun heq ↦ hne (congrFun heq j))
  rw [reducedGibbsEnergyGamma_apply] at hlt
  change gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b _ _ ≤ _ at hle; linarith

theorem isMinOn_reducedGibbsEnergyGamma_iasGammaOptXi (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (reducedGibbsEnergyGamma A ϑ η b) Set.univ (iasGammaOptXi A ϑ η b) := fun ξ _ ↦ by
  have hle := isMinOn_gibbsEnergy_gamma_iasGammaOptPair A ϑ hη b
    (show (ξ, fun j ↦ iasLambdaGamma η (ξ j)) ∈
      {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) | ∀ j, 0 < p.2 j}
      from fun j ↦ iasLambdaGamma_pos hη (ξ j))
  change reducedGibbsEnergyGamma A ϑ η b (iasGammaOptXi A ϑ η b) ≤ reducedGibbsEnergyGamma A ϑ η b ξ
  rwa [reducedGibbsEnergyGamma_apply, reducedGibbsEnergyGamma_apply,
    ← funext (iasGammaOptLambda_eq A ϑ hη b)]

theorem isMinOn_reducedGibbsEnergyGamma_iff_eq_iasGammaOptXi (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (reducedGibbsEnergyGamma A ϑ η b) Set.univ ξ ↔ ξ = iasGammaOptXi A ϑ η b := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ isMinOn_reducedGibbsEnergyGamma_iasGammaOptXi A ϑ hη b⟩
  refine congrArg Prod.fst ((isMinOn_gibbsEnergy_gamma_iff_eq_iasGammaOptPair A ϑ hη b
    (p := (ξ, fun j ↦ iasLambdaGamma η (ξ j))) (fun j ↦ iasLambdaGamma_pos hη (ξ j))).mp ?_)
  exact fun q hq ↦ (hmin (Set.mem_univ q.1)).trans
    (reducedGibbsEnergyGamma_le_gibbsEnergy A ϑ hη b q.1 hq)

/-! ### Section 3.1: IAS alternating minimization step and global convergence -/

/-- Normal-equation Hessian matrix
$(A D_\vartheta^{1/2})^{\mathsf{T}}(A D_\vartheta^{1/2}) + \mathrm{diag}(\lambda^{-1})$. -/
def iasHessian (A : Matrix (Fin m) (Fin n) ℝ) (ϑ lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let B := A * Matrix.diagonal (fun j ↦ √(ϑ j))
  Bᵀ * B + Matrix.diagonal (fun j ↦ (lam j)⁻¹)

theorem iasHessian_def (A : Matrix (Fin m) (Fin n) ℝ) (ϑ lam : Fin n → ℝ) :
    iasHessian A ϑ lam =
      (A * Matrix.diagonal (fun j ↦ √(ϑ j)))ᵀ * (A * Matrix.diagonal (fun j ↦ √(ϑ j))) +
        Matrix.diagonal (fun j ↦ (lam j)⁻¹) := by rfl

theorem posDef_iasHessian (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) : (iasHessian A ϑ lam).PosDef := by
  let B := A * Matrix.diagonal (fun j ↦ √(ϑ j))
  have hH : (iasHessian A ϑ lam).IsHermitian := by
    rw [iasHessian_def, Matrix.IsHermitian, Matrix.conjTranspose_add,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (iasHessian A ϑ lam) *ᵥ x =
      ∑ i, ((B *ᵥ x) i) ^ 2 + ∑ j, (x j) ^ 2 / lam j := by
    rw [star_trivial, iasHessian_def, Matrix.add_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct, dotProduct]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rw [hquad]; linarith [show 0 ≤ ∑ i : Fin m, ((B *ᵥ x) i) ^ 2 from
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_pos'
    (fun j _ ↦ div_nonneg (sq_nonneg (x j)) (hlam j).le)
    ⟨j₀, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hj₀) (hlam j₀)⟩]

/-- Closed-form least-squares $\xi$-update solving
$H(\lambda)\xi = (A D_\vartheta^{1/2})^{\mathsf{T}} b$. -/
def iasXiStep (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((iasHessian A ϑ lam)⁻¹ * (A * Matrix.diagonal (fun j ↦ √(ϑ j)))ᵀ).toEuclideanLin b

theorem iasXiStep_def (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam : Fin n → ℝ) :
    iasXiStep A ϑ b lam =
      ((iasHessian A ϑ lam)⁻¹ * (A * Matrix.diagonal (fun j ↦ √(ϑ j)))ᵀ).toEuclideanLin b := by
  rfl

theorem iasHessian_toEuclideanLin_iasXiStep (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) :
    (iasHessian A ϑ lam).toEuclideanLin (iasXiStep A ϑ b lam) =
      (A * Matrix.diagonal (fun j ↦ √(ϑ j)))ᵀ.toEuclideanLin b := by
  have hdet : (iasHessian A ϑ lam).det ≠ 0 := (posDef_iasHessian A ϑ hlam).det_pos.ne'
  rw [iasXiStep_def]
  change ((iasHessian A ϑ lam).toEuclideanLin.comp
    (((iasHessian A ϑ lam)⁻¹ * (A * Matrix.diagonal (fun j ↦ √(ϑ j)))ᵀ).toEuclideanLin)) b = _
  rw [← Matrix.toLpLin_mul_same, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

private lemma inner_toEuclideanLin_transpose (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪B.toEuclideanLin x, y⟫ = ⟪x, Bᵀ.toEuclideanLin y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma iasHessian_toEuclideanLin_add (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ lam : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    let B := A * Matrix.diagonal (fun j ↦ √(ϑ j))
    (Bᵀ * B).toEuclideanLin ξ + (Matrix.diagonal fun j ↦ (lam j)⁻¹).toEuclideanLin ξ =
      (iasHessian A ϑ lam).toEuclideanLin ξ := by
  intro B; rw [iasHessian_def]; ext j; simp [B, Matrix.toLpLin_apply]

/-- Exact quadratic energy gap identity around `iasXiStep A ϑ b lam`. -/
theorem gibbsEnergy_sub_iasXiStep_eq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (β r : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) :
    gibbsEnergy A.toEuclideanLin ϑ β r b ξ lam -
        gibbsEnergy A.toEuclideanLin ϑ β r b (iasXiStep A ϑ b lam) lam =
      (1 / 2) * ‖A.toEuclideanLin (scaleDiagSqrt ϑ (ξ - iasXiStep A ϑ b lam))‖ ^ 2 +
        (1 / 2) * ∑ j, ((ξ - iasXiStep A ϑ b lam) j) ^ 2 / lam j := by
  let B := A * Matrix.diagonal (fun j ↦ √(ϑ j))
  set ξStar := iasXiStep A ϑ b lam; set δ := ξ - ξStar
  have hdiff_norm : ‖b - B.toEuclideanLin ξ‖ ^ 2 - ‖b - B.toEuclideanLin ξStar‖ ^ 2 =
      -2 * ⟪b - B.toEuclideanLin ξStar, B.toEuclideanLin δ⟫ + ‖B.toEuclideanLin δ‖ ^ 2 := by
    rw [show b - B.toEuclideanLin ξ = (b - B.toEuclideanLin ξStar) - B.toEuclideanLin δ by
        rw [show ξ = ξStar + δ by simp [δ], map_add]; abel, norm_sub_sq_real]; ring
  have hdiff_sum : ∑ j : Fin n, (ξ j) ^ 2 / lam j - ∑ j : Fin n, (ξStar j) ^ 2 / lam j =
      2 * ∑ j : Fin n, (ξStar j / lam j) * δ j + ∑ j : Fin n, (δ j) ^ 2 / lam j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show ξ j = ξStar j + δ j by dsimp [δ]; ring]; field_simp [(hlam j).ne']; ring
  have hdiag_inner : ∑ j : Fin n, (ξStar j / lam j) * δ j =
      ⟪(Matrix.diagonal fun j ↦ (lam j)⁻¹).toEuclideanLin ξStar, δ⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring
  have hnorm_eq : -⟪b - B.toEuclideanLin ξStar, B.toEuclideanLin δ⟫ +
      ∑ j : Fin n, (ξStar j / lam j) * δ j = 0 := by
    have hBtB : Bᵀ.toEuclideanLin (B.toEuclideanLin ξStar) = (Bᵀ * B).toEuclideanLin ξStar := by
      change (Bᵀ.toEuclideanLin.comp B.toEuclideanLin) ξStar = _; rw [← Matrix.toLpLin_mul_same]
    have h1 : ⟪b - B.toEuclideanLin ξStar, B.toEuclideanLin δ⟫ =
        ⟪Bᵀ.toEuclideanLin b - (Bᵀ * B).toEuclideanLin ξStar, δ⟫ := by
      rw [real_inner_comm, inner_toEuclideanLin_transpose, map_sub, hBtB, real_inner_comm]
    rw [hdiag_inner, h1, ← inner_neg_left, ← inner_add_left]
    have hne := iasHessian_toEuclideanLin_iasXiStep A ϑ b hlam
    rw [← iasHessian_toEuclideanLin_add A ϑ lam ξStar] at hne
    rw [show -(Bᵀ.toEuclideanLin b - (Bᵀ * B).toEuclideanLin ξStar) +
        (Matrix.diagonal fun j ↦ (lam j)⁻¹).toEuclideanLin ξStar = 0 by
      calc _ = ((Bᵀ * B).toEuclideanLin ξStar +
          (Matrix.diagonal fun j ↦ (lam j)⁻¹).toEuclideanLin ξStar) - Bᵀ.toEuclideanLin b := by abel
        _ = 0 := by rw [hne, sub_self], inner_zero_left]
  rw [gibbsEnergy_apply, gibbsEnergy_apply, toEuclideanLin_scaleDiagSqrt A ϑ ξ,
    toEuclideanLin_scaleDiagSqrt A ϑ ξStar, toEuclideanLin_scaleDiagSqrt A ϑ δ]
  linarith [hdiff_norm, hdiff_sum, hnorm_eq]

/-- Unique characterization of `iasXiStep A ϑ b lam` as the global minimizer of
$\xi \mapsto \mathscr{E}(\xi, \lambda)$ for fixed $\lambda$ with $\lambda_j > 0$. -/
theorem isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (ξ : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ gibbsEnergy A.toEuclideanLin ϑ β r b x lam) Set.univ ξ ↔
      ξ = iasXiStep A ϑ b lam := by
  constructor
  · intro hmin
    have hle : gibbsEnergy A.toEuclideanLin ϑ β r b ξ lam ≤
        gibbsEnergy A.toEuclideanLin ϑ β r b (iasXiStep A ϑ b lam) lam := hmin (Set.mem_univ _)
    have hgap := gibbsEnergy_sub_iasXiStep_eq A ϑ β r b ξ hlam
    have hsum_le : ∑ j : Fin n, ((ξ - iasXiStep A ϑ b lam) j) ^ 2 / lam j ≤ 0 := by
      linarith [show 0 ≤ (1 / 2 : ℝ) *
        ‖A.toEuclideanLin (scaleDiagSqrt ϑ (ξ - iasXiStep A ϑ b lam))‖ ^ 2 by positivity]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ((ξ - iasXiStep A ϑ b lam) j) ^ 2 / lam j := fun j _ ↦
      div_nonneg (sq_nonneg _) (hlam j).le
    ext j
    have hz : ((ξ - iasXiStep A ϑ b lam) j) ^ 2 / lam j = 0 :=
      le_antisymm ((Finset.single_le_sum hterm_nn (Finset.mem_univ j)).trans hsum_le)
        (hterm_nn j (Finset.mem_univ j))
    rw [div_eq_zero_iff] at hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz.resolve_right (hlam j).ne'))
  · rintro rfl x _
    change gibbsEnergy A.toEuclideanLin ϑ β r b (iasXiStep A ϑ b lam) lam ≤
      gibbsEnergy A.toEuclideanLin ϑ β r b x lam
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin n, ((x - iasXiStep A ϑ b lam) j) ^ 2 / lam j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hlam j).le)
    linarith [gibbsEnergy_sub_iasXiStep_eq A ϑ β r b x hlam, hnn2, show 0 ≤ (1 / 2 : ℝ) *
      ‖A.toEuclideanLin (scaleDiagSqrt ϑ (x - iasXiStep A ϑ b lam))‖ ^ 2 by positivity]

/-- Continuity of `iasXiStep A ϑ b` on the positive orthant $\{\lambda_j > 0\}$. -/
theorem continuousOn_iasXiStep (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (iasXiStep A ϑ b) {lam : Fin n → ℝ | ∀ j, 0 < lam j} := fun lam hlam ↦ by
  let B := A * Matrix.diagonal (fun j ↦ √(ϑ j))
  have hH_cont : ContinuousAt (iasHessian A ϑ) lam := by
    change ContinuousAt (fun q i j ↦ iasHessian A ϑ q i j) lam
    rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
    rw [show (fun q : Fin n → ℝ ↦ iasHessian A ϑ q i j) =
        fun q ↦ (Bᵀ * B) i j + if i = j then (q i)⁻¹ else 0 by
      ext q; simp [iasHessian_def, B, Matrix.diagonal]]
    refine continuousAt_const.add ?_
    split_ifs with h
    · exact ((continuous_apply i).continuousAt).inv₀ (hlam i).ne'
    · exact continuousAt_const
  have hinv_cont := hH_cont.matrix_inv (posDef_iasHessian A ϑ hlam).det_pos.ne'
  have hcoord : ∀ i : Fin n, ContinuousAt (fun q : Fin n → ℝ ↦ (iasXiStep A ϑ b q) i) lam :=
    fun i ↦ by
      rw [show (fun q : Fin n → ℝ ↦ (iasXiStep A ϑ b q) i) =
          fun q ↦ ∑ j : Fin m, (∑ k : Fin n, (iasHessian A ϑ q)⁻¹ i k * Bᵀ k j) * b j by
        ext q; simp only [iasXiStep_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, B]]
      exact tendsto_finsetSum Finset.univ fun j _ ↦ (tendsto_finsetSum Finset.univ fun k _ ↦
        ((continuousAt_pi.mp ((continuousAt_pi.mp hinv_cont) i)) k).mul continuousAt_const).mul
        continuousAt_const
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.comp
    (continuousAt_pi.mpr hcoord)).continuousWithinAt

/-- Fixed points of alternating minimization in the positive orthant are global minimizers of
`gibbsEnergy` when $\eta > 0$. -/
theorem isMinOn_gibbsEnergy_gamma_of_fixed_point (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) {ξ : EuclideanSpace ℝ (Fin n)}
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) (hξ : ξ = iasXiStep A ϑ b lam)
    (hl : lam = fun j ↦ iasLambdaGamma η (ξ j)) :
    IsMinOn (fun p ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2)
      {p | ∀ j, 0 < p.2 j} (ξ, lam) := fun ⟨ξ', lam'⟩ hlam' ↦ by
  let E : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ :=
    fun p ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b p.1 p.2
  let v := ξ' - ξ; let w := lam' - lam
  let cross : ℝ → ℝ := fun t ↦ t * ∑ j : Fin n,
    -(2 * ξ j * v j + t * (v j) ^ 2) * w j / (2 * lam j * (lam j + t * w j))
  have hcross_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, cross t ≤ E (ξ', lam') - E (ξ, lam) := fun t ht ↦ by
    have hpt : (1 - t) • (ξ, lam) + t • (ξ', lam') = (ξ + t • v, lam + t • w) := by
      ext j <;> simp [v, w] <;> ring
    have hc := (strictConvexOn_gibbsEnergy_gamma A ϑ hη b).convexOn.2
      (x := (ξ, lam)) hlam (y := (ξ', lam')) hlam'
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    change E ((1 - t) • (ξ, lam) + t • (ξ', lam')) ≤ (1 - t) * E (ξ, lam) + t * E (ξ', lam') at hc
    rw [hpt] at hc
    have hxi_le : E (ξ, lam) ≤ E (ξ + t • v, lam) :=
      (isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep A ϑ (η + 3 / 2) 1 b hlam ξ).mpr hξ (Set.mem_univ _)
    have hlt_pos : ∀ j, 0 < lam j + t * w j := fun j ↦ by
      rw [show lam j + t * w j = (1 - t) * lam j + t * lam' j by dsimp [w]; ring]
      exact add_pos (mul_pos (sub_pos.mpr ht.2) (hlam j)) (mul_pos ht.1 (hlam' j))
    have hcoord : ∀ j : Fin n,
        t ^ 2 * (-(2 * ξ j * v j + t * (v j) ^ 2) * w j / (2 * lam j * (lam j + t * w j))) ≤
          coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) ((lam + t • w) j) -
            coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) (lam j) := fun j ↦ by
      have hlam_min : coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (lam j) ≤
          coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (lam j + t * w j) := by
        nth_rewrite 1 [congrFun hl j]
        exact coordLambdaEnergy_iasLambdaGamma_le hη (ξ j) (hlt_pos j)
      have hid : (coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) ((lam + t • w) j) -
            coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) (lam j)) -
          (coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (lam j + t * w j) -
            coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (lam j)) =
          t ^ 2 * (-(2 * ξ j * v j + t * (v j) ^ 2) * w j / (2 * lam j * (lam j + t * w j))) := by
        simp only [coordLambdaEnergy_apply, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [(hlam j).ne', (hlt_pos j).ne']; ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcoord j
    rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    have hdiff : E (ξ + t • v, lam + t • w) - E (ξ + t • v, lam) =
        ∑ j, coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) ((lam + t • w) j) -
          ∑ j, coordLambdaEnergy (η + 3 / 2) 1 ((ξ + t • v) j) (lam j) := by
      dsimp [E]; rw [gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy,
        gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy, add_sub_add_left_eq_sub]; rfl
    refine le_of_mul_le_mul_left (a := t) ?_ ht.1
    dsimp [cross]; rw [← mul_assoc, ← sq]; linarith
  have hcont0 : ContinuousAt cross 0 := continuousAt_id.fun_mul
    (tendsto_finsetSum Finset.univ fun j _ ↦
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ -(2 * ξ j * v j + t * (v j) ^ 2) * w j) 0).div
        (by fun_prop) (by simp [(hlam j).ne']))
  have h0_le : 0 ≤ E (ξ', lam') - E (ξ, lam) := le_of_tendsto
    (by simpa [cross] using hcont0.tendsto.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hcross_le)
  change E (ξ, lam) ≤ E (ξ', lam'); linarith

/-- Variance sequence $\lambda^t$ of the IAS alternating minimization algorithm. -/
def iasLambdaSeq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => lam₀
  | t + 1 => fun j ↦ iasLambdaGamma η (iasXiStep A ϑ b (iasLambdaSeq A ϑ η b lam₀ t) j)

/-- Signal sequence $\xi^t$ of the IAS alternating minimization algorithm. -/
def iasXiSeq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : Fin n → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => 0
  | t + 1 => iasXiStep A ϑ b (iasLambdaSeq A ϑ η b lam₀ t)

@[simp]
theorem iasLambdaSeq_zero (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : Fin n → ℝ) :
    iasLambdaSeq A ϑ η b lam₀ 0 = lam₀ := by simp [iasLambdaSeq]

@[simp]
theorem iasXiSeq_succ (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : Fin n → ℝ) (t : ℕ) :
    iasXiSeq A ϑ η b lam₀ (t + 1) = iasXiStep A ϑ b (iasLambdaSeq A ϑ η b lam₀ t) := by
  simp [iasXiSeq]

@[simp]
theorem iasLambdaSeq_succ (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (η : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (lam₀ : Fin n → ℝ) (t : ℕ) :
    iasLambdaSeq A ϑ η b lam₀ (t + 1) =
      fun j ↦ iasLambdaGamma η (iasXiSeq A ϑ η b lam₀ (t + 1) j) := by simp [iasLambdaSeq, iasXiSeq]

theorem iasLambdaSeq_pos (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (b : EuclideanSpace ℝ (Fin m)) {lam₀ : Fin n → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j) :
    ∀ t j, 0 < iasLambdaSeq A ϑ η b lam₀ t j
  | 0, j => by simpa using hlam₀ j
  | t + 1, j => by simpa using iasLambdaGamma_pos hη _

theorem antitone_gibbsEnergy_iasSeq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) {η : ℝ}
    (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) {lam₀ : Fin n → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j) :
    Antitone (fun t : ℕ ↦ gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b
      (iasXiSeq A ϑ η b lam₀ (t + 1)) (iasLambdaSeq A ϑ η b lam₀ (t + 1))) := by
  refine antitone_nat_of_succ_le fun t ↦ le_trans (b := gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2)
    1 b (iasXiSeq A ϑ η b lam₀ (t + 2)) (iasLambdaSeq A ϑ η b lam₀ (t + 1))) ?_ ?_
  · rw [iasLambdaSeq_succ]
    exact reducedGibbsEnergyGamma_le_gibbsEnergy A ϑ hη b (iasXiSeq A ϑ η b lam₀ (t + 2))
      (iasLambdaSeq_pos A ϑ hη b hlam₀ (t + 1))
  · rw [iasXiSeq_succ]
    exact (isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep A ϑ (η + 3 / 2) 1 b
      (iasLambdaSeq_pos A ϑ hη b hlam₀ (t + 1)) _).mpr rfl (Set.mem_univ _)

private lemma iasSeq_clusterPt_eq_opt (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) {η : ℝ}
    (hη : 0 < η) (b : EuclideanSpace ℝ (Fin m)) {lam₀ : Fin n → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j)
    {ξBar : EuclideanSpace ℝ (Fin n)} {lamBar : Fin n → ℝ} (hlamBar_pos : ∀ j, 0 < lamBar j)
    (hcluster : MapClusterPt (ξBar, lamBar) atTop
      (fun t : ℕ ↦ (iasXiSeq A ϑ η b lam₀ (t + 1), iasLambdaSeq A ϑ η b lam₀ (t + 1)))) :
    (ξBar, lamBar) = (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b) := by
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) := A.toEuclideanLin
  have hf : Continuous f := A.toEuclideanLin.continuous_of_finiteDimensional
  let E : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ :=
    fun p ↦ gibbsEnergy f ϑ (η + 3 / 2) 1 b p.1 p.2
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
    fun t ↦ (iasXiSeq A ϑ η b lam₀ (t + 1), iasLambdaSeq A ϑ η b lam₀ (t + 1))
  have hbdd : BddBelow (Set.range (fun t ↦ E (seq t))) :=
    ⟨E (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b), fun _ ⟨t, ht⟩ ↦
      ht ▸ isMinOn_gibbsEnergy_gamma_iasGammaOptPair A ϑ hη b
        (iasLambdaSeq_pos A ϑ hη b hlam₀ (t + 1))⟩
  have hE_lim := tendsto_atTop_ciInf (antitone_gibbsEnergy_iasSeq A ϑ hη b hlam₀) hbdd
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hcluster.tendsto_subseq
  have hlamBar_eq : lamBar = fun j ↦ iasLambdaGamma η (ξBar j) := funext fun j ↦ by
    have h1 := ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hψ_lim
    rw [show ((fun p : Fin n → ℝ ↦ p j) ∘ Prod.snd) ∘ (seq ∘ ψ) =
        fun k ↦ iasLambdaGamma η ((seq (ψ k)).1 j) by ext k; simp [seq]] at h1
    exact tendsto_nhds_unique h1 (((continuous_iasLambdaGamma η).comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp
        continuous_fst)).continuousAt.tendsto.comp hψ_lim)
  have hopen_pos : IsOpen {lam : Fin n → ℝ | ∀ j, 0 < lam j} := by
    rw [show {lam : Fin n → ℝ | ∀ j, 0 < lam j} = Set.pi Set.univ fun _ ↦ Set.Ioi 0 by ext; simp]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  set ξNext := iasXiStep A ϑ b lamBar; set lamNext := fun j ↦ iasLambdaGamma η (ξNext j)
  have hxi_lim : Tendsto (fun k ↦ (seq (ψ k + 1)).1) atTop (nhds ξNext) := by
    rw [show (fun k ↦ (seq (ψ k + 1)).1) = fun k ↦ iasXiStep A ϑ b (seq (ψ k)).2 by
      ext k; simp [seq]]
    exact ((continuousOn_iasXiStep A ϑ b).continuousAt
      (hopen_pos.mem_nhds hlamBar_pos)).tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hψ_lim)
  have hnext_lim : Tendsto (fun k ↦ seq (ψ k + 1)) atTop (nhds (ξNext, lamNext)) :=
    hxi_lim.prodMk_nhds (tendsto_pi_nhds.mpr fun j ↦ by
      rw [show (fun k ↦ (seq (ψ k + 1)).2 j) =
          fun k ↦ iasLambdaGamma η ((seq (ψ k + 1)).1 j) by ext k; simp [seq]]
      exact ((continuous_iasLambdaGamma η).comp
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j)).continuousAt.tendsto.comp hxi_lim)
  have hopen_prod : IsOpen {p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) | ∀ j, 0 < p.2 j} :=
    hopen_pos.preimage continuous_snd
  have hE_cont := continuousOn_gibbsEnergy hf ϑ (η + 3 / 2) 1 b
  have hE_pBar : E (ξBar, lamBar) = ⨅ t, E (seq t) :=
    tendsto_nhds_unique ((hE_cont.continuousAt
      (hopen_prod.mem_nhds (x := (ξBar, lamBar)) hlamBar_pos)).tendsto.comp hψ_lim)
      (hE_lim.comp hψ_mono.tendsto_atTop)
  have hE_next : E (ξNext, lamNext) = ⨅ t, E (seq t) :=
    tendsto_nhds_unique ((hE_cont.continuousAt (hopen_prod.mem_nhds (x := (ξNext, lamNext))
      fun j ↦ iasLambdaGamma_pos hη _)).tendsto.comp hnext_lim)
      (hE_lim.comp (tendsto_add_atTop_nat 1 |>.comp hψ_mono.tendsto_atTop))
  have hnext_le : E (ξNext, lamNext) ≤ E (ξNext, lamBar) :=
    reducedGibbsEnergyGamma_le_gibbsEnergy A ϑ hη b ξNext hlamBar_pos
  have hξBar_eq : ξBar = ξNext :=
    (isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep A ϑ (η + 3 / 2) 1 b hlamBar_pos ξBar).mp fun x hx ↦ by
      have hx_ge := (isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep A ϑ (η + 3 / 2) 1 b hlamBar_pos
        ξNext).mpr rfl hx
      have hbar_ge := (isMinOn_gibbsEnergy_xi_iff_eq_iasXiStep A ϑ (η + 3 / 2) 1 b hlamBar_pos
        ξNext).mpr rfl (Set.mem_univ ξBar)
      change E (ξBar, lamBar) ≤ E (x, lamBar)
      change E (ξNext, lamBar) ≤ E (x, lamBar) at hx_ge
      change E (ξNext, lamBar) ≤ E (ξBar, lamBar) at hbar_ge; linarith
  exact (isMinOn_gibbsEnergy_gamma_iff_eq_iasGammaOptPair A ϑ hη b hlamBar_pos).mp
    (isMinOn_gibbsEnergy_gamma_of_fixed_point A ϑ hη b hlamBar_pos hξBar_eq hlamBar_eq)

/-- **Global convergence of the IAS algorithm**: for any linear forward map $A$, $\eta > 0$,
and strictly positive initialization $\lambda^0$, the IAS sequence $(\xi^{t+1}, \lambda^{t+1})$
converges to `(iasGammaOptXi, iasGammaOptLambda)`. -/
theorem tendsto_iasSeq (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (b : EuclideanSpace ℝ (Fin m)) {lam₀ : Fin n → ℝ} (hlam₀ : ∀ j, 0 < lam₀ j) :
    Tendsto (fun t : ℕ ↦ (iasXiSeq A ϑ η b lam₀ (t + 1), iasLambdaSeq A ϑ η b lam₀ (t + 1)))
      atTop (nhds (iasGammaOptXi A ϑ η b, iasGammaOptLambda A ϑ η b)) := by
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
    fun t ↦ (iasXiSeq A ϑ η b lam₀ (t + 1), iasLambdaSeq A ϑ η b lam₀ (t + 1))
  have hanti := antitone_gibbsEnergy_iasSeq A ϑ hη b hlam₀
  obtain ⟨R, lamMin, lamMax, hlamMin_pos, _, hbox, hK⟩ := gibbsEnergy_gamma_sublevel_compact_box
    A ϑ hη b (gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b (seq 0).1 (seq 0).2)
  exact hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t ↦ hbox (seq t) (iasLambdaSeq_pos A ϑ hη b hlam₀ (t + 1))
      (hanti (Nat.zero_le t)))
    fun ⟨_, _⟩ hpBarK hcluster ↦ iasSeq_clusterPt_eq_opt A ϑ hη b hlam₀
      (fun j ↦ lt_of_lt_of_le hlamMin_pos (hpBarK.2 j (Set.mem_univ j)).1) hcluster

/-! ### Section 3.1: Zero-eta L1 limit and minimizer convergence -/

/-- Limiting $\ell^1$-penalized least-squares functional
$\frac{1}{2}\|b - A D_\vartheta^{1/2}\xi\|^2 + \sqrt{2}\sum_{j=1}^n |\xi_j|$. -/
def iasLimitL1Energy (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 + √2 * ∑ j, |ξ j|

theorem iasLimitL1Energy_def (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : iasLimitL1Energy A ϑ b = fun ξ ↦
      (1 / 2) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 + √2 * ∑ j, |ξ j| := by rfl

@[simp, grind =]
theorem iasLimitL1Energy_apply (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : iasLimitL1Energy A ϑ b ξ =
      (1 / 2) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 + √2 * ∑ j, |ξ j| := by rfl

@[fun_prop]
theorem continuous_iasLimitL1Energy (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Continuous (iasLimitL1Energy A ϑ b) := by
  rw [iasLimitL1Energy_def]; fun_prop

theorem iasLimitL1Energy_eq_half_lassoObjective (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : iasLimitL1Energy A ϑ b ξ =
      (1 / 2) * lassoObjective (fun x ↦ A.toEuclideanLin (scaleDiagSqrt ϑ x)) b (2 * √2) ξ := by
  rw [iasLimitL1Energy_apply, lassoObjective_apply]; ring

theorem exists_isMinOn_iasLimitL1Energy (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ∃ ξ₀, IsMinOn (iasLimitL1Energy A ϑ b) Set.univ ξ₀ := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_isMinOn_lassoObjective (by fun_prop : Continuous fun x :
    EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin (scaleDiagSqrt ϑ x)) b
    (by positivity : (0 : ℝ) < 2 * √2)
  refine ⟨ξ₀, fun ξ _ ↦ ?_⟩; change iasLimitL1Energy A ϑ b ξ₀ ≤ iasLimitL1Energy A ϑ b ξ
  rw [iasLimitL1Energy_eq_half_lassoObjective, iasLimitL1Energy_eq_half_lassoObjective]
  exact mul_le_mul_of_nonneg_left (hξ₀ (Set.mem_univ ξ)) (by positivity)

/-- Pointwise $\eta \to 0^+$ limit of `reducedGibbsEnergyGamma` to `iasLimitL1Energy`. -/
theorem tendsto_reducedGibbsEnergyGamma_nhdsGT_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun η ↦ reducedGibbsEnergyGamma A ϑ η b ξ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (iasLimitL1Energy A ϑ b ξ)) := by
  have hcoord : ∀ u : ℝ, Tendsto (fun η ↦ coordLambdaEnergy (η + 3 / 2) 1 u (iasLambdaGamma η u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (√2 * |u|)) := fun u ↦ by
    refine Tendsto.congr' (f₁ := fun η ↦ √(η ^ 2 + 2 * u ^ 2) - η * Real.log (iasLambdaGamma η u))
      (by filter_upwards [self_mem_nhdsWithin] with η hη
          exact (coordLambdaEnergy_gamma_eq η u hη).symm) ?_
    have hsqrt : Tendsto (fun η : ℝ ↦ √(η ^ 2 + 2 * u ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (√2 * |u|)) := by
      rw [← show √((0 : ℝ) ^ 2 + 2 * u ^ 2) = √2 * |u| by
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]]
      exact (by fun_prop : Continuous fun η : ℝ ↦ √(η ^ 2 + 2 * u ^ 2)).continuousWithinAt
    have hlog : Tendsto (fun η : ℝ ↦ η * Real.log (iasLambdaGamma η u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rcases eq_or_ne u 0 with rfl | hu
      · have h0 : Tendsto (fun η : ℝ ↦ η * Real.log η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        simp [iasLambdaGamma_apply, Real.sqrt_sq hη.le]
      · have hpos0 : iasLambdaGamma 0 u ≠ 0 := by
          linarith [abs_div_sqrt_two_le_iasLambdaGamma le_rfl u,
            div_pos (abs_pos.mpr hu) (Real.sqrt_pos.mpr zero_lt_two)]
        have hc : ContinuousAt (fun η : ℝ ↦ η * Real.log (iasLambdaGamma η u)) 0 :=
          continuousAt_id.fun_mul ((continuous_iasLambdaGamma_uncurry.comp
            (continuous_id.prodMk continuous_const)).continuousAt.log hpos0)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using hsqrt.sub hlog
  rw [show (fun η ↦ reducedGibbsEnergyGamma A ϑ η b ξ) =
      fun η ↦ (1 / 2) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 +
        ∑ j : Fin n, coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (iasLambdaGamma η (ξ j)) by
    ext η; rw [reducedGibbsEnergyGamma_apply, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy],
    iasLimitL1Energy_apply, Finset.mul_sum]
  exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ ↦ hcoord (ξ j))

/-- Uniform $\ell^1$ coercivity lower bound $\sum_{j=1}^n |\xi_j| \le
\widehat{\mathscr{E}}_\eta(\xi)$ for $\eta \in (0, 1 / 2]$. -/
theorem sum_abs_le_reducedGibbsEnergyGamma (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : η ∈ Set.Ioc 0 (1 / 2)) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) : ∑ j, |ξ j| ≤ reducedGibbsEnergyGamma A ϑ η b ξ := by
  rw [reducedGibbsEnergyGamma_apply, gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]
  have hcoord : ∀ j : Fin n, |ξ j| ≤
      coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (iasLambdaGamma η (ξ j)) := fun j ↦ by
    set l := iasLambdaGamma η (ξ j)
    have heq : coordLambdaEnergy (η + 3 / 2) 1 (ξ j) l = 2 * l - η - η * Real.log l := by
      have hce := coordLambdaEnergy_gamma_eq η (ξ j) hη.1
      have h2l : 2 * l - η = √(η ^ 2 + 2 * (ξ j) ^ 2) := by
        dsimp [l]; rw [iasLambdaGamma_apply]; ring
      linarith
    have hlin : (2 - η) * l ≤ coordLambdaEnergy (η + 3 / 2) 1 (ξ j) l := by
      linarith [mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (iasLambdaGamma_pos hη.1 (ξ j))) hη.1.le]
    have hsqrt2 : √2 ≤ 2 - η := by
      linarith [hη.2, (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)).le]
    have hmul := mul_le_mul hsqrt2 (abs_div_sqrt_two_le_iasLambdaGamma hη.1.le (ξ j))
      (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (by linarith [hη.2])
    rw [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)] at hmul; exact hmul.trans hlin
  linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcoord j,
    show 0 ≤ (1 / 2 : ℝ) * ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 by positivity]

private lemma iasGammaOptXi_mem_closedBall (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    {η : ℝ} (hη : η ∈ Set.Ioc 0 (1 / 2)) (b : EuclideanSpace ℝ (Fin m)) :
    iasGammaOptXi A ϑ η b ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((1 / 2) * ‖b‖ ^ 2 + (n : ℝ)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖iasGammaOptXi A ϑ η b‖ ≤ ∑ j, |iasGammaOptXi A ϑ η b j| := by
    simpa [lassoObjective_apply] using mul_norm_le_lassoObjective (f := fun _ ↦ (0 : EuclideanSpace
      ℝ (Fin 0))) 0 zero_le_one (iasGammaOptXi A ϑ η b)
  have hmin : reducedGibbsEnergyGamma A ϑ η b (iasGammaOptXi A ϑ η b) ≤
      reducedGibbsEnergyGamma A ϑ η b 0 :=
    isMinOn_reducedGibbsEnergyGamma_iasGammaOptXi A ϑ hη.1 b (Set.mem_univ 0)
  have h0 := reducedGibbsEnergyGamma_le_gibbsEnergy A ϑ hη.1 b 0 (lam := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one)
  have h1 : gibbsEnergy A.toEuclideanLin ϑ (η + 3 / 2) 1 b 0 (fun _ ↦ 1) =
      (1 / 2) * ‖b‖ ^ 2 + (n : ℝ) := by
    rw [gibbsEnergy_apply, show scaleDiagSqrt ϑ (0 : EuclideanSpace ℝ (Fin n)) = 0 by ext j; simp]
    simp
  linarith [sum_abs_le_reducedGibbsEnergyGamma A ϑ hη b (iasGammaOptXi A ϑ η b)]

private lemma uniform_lower_bound_reducedGibbsEnergyGamma (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) (R : ℝ) :
    ∃ C : ℝ, ∀ {η : ℝ}, η ∈ Set.Ioc 0 (1 / 2) → ∀ {ξ : EuclideanSpace ℝ (Fin n)},
      ξ ∈ Metric.closedBall 0 R →
        iasLimitL1Energy A ϑ b ξ - C * η ≤ reducedGibbsEnergyGamma A ϑ η b ξ := by
  let Lmax : ℝ := max 1 ((1 / 2 + √((1 / 2) ^ 2 + 2 * R ^ 2)) / 2)
  refine ⟨(n : ℝ) * Real.log Lmax, fun {η} hη {ξ} hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hξ
  have hcoord : ∀ j : Fin n, √2 * |ξ j| - Real.log Lmax * η ≤
      coordLambdaEnergy (η + 3 / 2) 1 (ξ j) (iasLambdaGamma η (ξ j)) := fun j ↦ by
    rw [coordLambdaEnergy_gamma_eq η (ξ j) hη.1]
    have hsqrt_ge : √2 * |ξ j| ≤ √(η ^ 2 + 2 * (ξ j) ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg (ξ j)), ← Real.sqrt_mul zero_le_two, sq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have hsq_le : (ξ j) ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs (ξ j)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((PiLp.norm_apply_le ξ j).trans hξ) 2
    have hlam_le : iasLambdaGamma η (ξ j) ≤ Lmax := by
      refine (?_ : iasLambdaGamma η (ξ j) ≤ _).trans (le_max_right _ _)
      rw [iasLambdaGamma_apply]
      have hsq_η : η ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hη.1.le hη.2 2
      linarith [hη.2, Real.sqrt_le_sqrt
        (by linarith : η ^ 2 + 2 * (ξ j) ^ 2 ≤ (1 / 2) ^ 2 + 2 * R ^ 2)]
    nlinarith [hη.1, Real.log_le_log (iasLambdaGamma_pos hη.1 (ξ j)) hlam_le]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcoord j
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  rw [iasLimitL1Energy_apply, reducedGibbsEnergyGamma_apply,
    gibbsEnergy_eq_misfit_add_sum_coordLambdaEnergy]; linarith

/-- Unconditional convergence of the optimal reduced Gibbs energy value to the $\ell^1$ infimum as
$\eta \to 0^+$. -/
theorem tendsto_inf_reducedGibbsEnergyGamma_nhdsGT_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun η ↦ reducedGibbsEnergyGamma A ϑ η b (iasGammaOptXi A ϑ η b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (⨅ ξ, iasLimitL1Energy A ϑ b ξ)) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_isMinOn_iasLimitL1Energy A ϑ b
  have hbdd : BddBelow (Set.range (iasLimitL1Energy A ϑ b)) :=
    ⟨iasLimitL1Energy A ϑ b ξ₀, fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hξ₀ (Set.mem_univ ξ)⟩
  obtain ⟨C, hC⟩ := uniform_lower_bound_reducedGibbsEnergyGamma A ϑ b ((1 / 2) * ‖b‖ ^ 2 + (n : ℝ))
  have hupper : Tendsto (fun η ↦ reducedGibbsEnergyGamma A ϑ η b ξ₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (⨅ ξ, iasLimitL1Energy A ϑ b ξ)) := by
    rw [le_antisymm (ciInf_le hbdd ξ₀) (le_ciInf fun ξ ↦ hξ₀ (Set.mem_univ ξ))]
    exact tendsto_reducedGibbsEnergyGamma_nhdsGT_zero A ϑ b ξ₀
  have hlower : Tendsto (fun η : ℝ ↦ (⨅ ξ, iasLimitL1Energy A ϑ b ξ) - C * η)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (⨅ ξ, iasLimitL1Energy A ϑ b ξ)) := by
    nth_rewrite 2 [← show (⨅ ξ, iasLimitL1Energy A ϑ b ξ) - C * 0 =
      ⨅ ξ, iasLimitL1Energy A ϑ b ξ by ring]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    linarith [hC hη (iasGammaOptXi_mem_closedBall A ϑ hη b), ciInf_le hbdd (iasGammaOptXi A ϑ η b)]
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact isMinOn_reducedGibbsEnergyGamma_iasGammaOptXi A ϑ hη b (Set.mem_univ ξ₀)

/-- Every cluster point of `iasGammaOptXi A ϑ η b` as $\eta \to 0^+$ is a global minimizer of
`iasLimitL1Energy A ϑ b` (valid for arbitrary matrices $A$). -/
theorem isMinOn_iasLimitL1Energy_of_mapClusterPt (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) {ξ₀ : EuclideanSpace ℝ (Fin n)}
    (hcluster : MapClusterPt ξ₀ (nhdsWithin 0 (Set.Ioi 0)) (fun η ↦ iasGammaOptXi A ϑ η b)) :
    IsMinOn (iasLimitL1Energy A ϑ b) Set.univ ξ₀ := by
  obtain ⟨ξMin, hξMin⟩ := exists_isMinOn_iasLimitL1Energy A ϑ b
  have hbdd : BddBelow (Set.range (iasLimitL1Energy A ϑ b)) :=
    ⟨iasLimitL1Energy A ϑ b ξMin, fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hξMin (Set.mem_univ ξ)⟩
  obtain ⟨C, hC⟩ := uniform_lower_bound_reducedGibbsEnergyGamma A ϑ b ((1 / 2) * ‖b‖ ^ 2 + (n : ℝ))
  obtain ⟨ψ, hψ_lim, hψ_nhds⟩ := hcluster.exists_seq_tendsto
  have hlim_L1 := (continuous_iasLimitL1Energy A ϑ b).continuousAt.tendsto.comp hψ_lim
  have hlim_E : Tendsto (fun k ↦ reducedGibbsEnergyGamma A ϑ (ψ k) b (iasGammaOptXi A ϑ (ψ k) b) +
      C * ψ k) atTop (nhds (⨅ ξ, iasLimitL1Energy A ϑ b ξ)) := by
    have h2 : Tendsto (fun k ↦ C * ψ k) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hψ_nhds)
    simpa only [Function.comp_apply, add_zero] using
      ((tendsto_inf_reducedGibbsEnergyGamma_nhdsGT_zero A ϑ b).comp hψ_nhds).add h2
  have hev : ∀ᶠ k in atTop,
      (iasLimitL1Energy A ϑ b ∘ fun k ↦ iasGammaOptXi A ϑ (ψ k) b) k ≤
        reducedGibbsEnergyGamma A ϑ (ψ k) b (iasGammaOptXi A ϑ (ψ k) b) + C * ψ k := by
    filter_upwards [hψ_nhds.eventually (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    dsimp only [Function.comp_apply]; linarith [hC hk (iasGammaOptXi_mem_closedBall A ϑ hk b)]
  exact fun ξ _ ↦ (le_of_tendsto_of_tendsto hlim_L1 hlim_E hev).trans (ciInf_le hbdd ξ)

/-- **Zero-$\eta$ minimizer convergence under uniqueness**: whenever `iasLimitL1Energy A ϑ b` has a
unique global minimizer $\xi_0$, `iasGammaOptXi A ϑ η b` converges to $\xi_0$ as $\eta \to 0^+$. -/
theorem tendsto_iasGammaOptXi_nhdsGT_zero_of_unique (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (b : EuclideanSpace ℝ (Fin m)) {ξ₀ : EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ ξ, IsMinOn (iasLimitL1Energy A ϑ b) Set.univ ξ → ξ = ξ₀) :
    Tendsto (fun η ↦ iasGammaOptXi A ϑ η b) (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ₀) := by
  refine (isCompact_closedBall 0 ((1 / 2) * ‖b‖ ^ 2 + (n : ℝ))).tendsto_nhds_of_unique_mapClusterPt
    ?_ fun ξ _ hcluster ↦ huniq ξ (isMinOn_iasLimitL1Energy_of_mapClusterPt A ϑ b hcluster)
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    using iasGammaOptXi_mem_closedBall A ϑ hη b

/-- **Counterexample for underdetermined $\ell^1$ non-uniqueness**: at $m = 1$, $n = 2$,
$A = [1, 1]$, $\vartheta = (1, 1)$, and $b = 3$, both $(3 - \sqrt{2}, 0)$ and $(0, 3 - \sqrt{2})$
are distinct global minimizers of `iasLimitL1Energy`. -/
theorem exists_nonunique_isMinOn_iasLimitL1Energy_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let ϑ : Fin 2 → ℝ := ![1, 1]
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 3
    let ξ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 - √2, 0]
    let ξ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3 - √2]
    ξ₁ ≠ ξ₂ ∧ IsMinOn (iasLimitL1Energy A ϑ b) Set.univ ξ₁ ∧
      IsMinOn (iasLimitL1Energy A ϑ b) Set.univ ξ₂ := by
  intro A ϑ b ξ₁ ξ₂
  have hpos : 0 < 3 - √2 := sub_pos.mpr ((Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)))
  have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : ξ₁ ≠ ξ₂ := fun h ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [ξ₁, ξ₂] at hc; linarith
  have heval : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      iasLimitL1Energy A ϑ b ξ = (1 / 2) * (3 - (ξ 0 + ξ 1)) ^ 2 + √2 * (|ξ 0| + |ξ 1|) :=
    fun ξ ↦ by
      rw [iasLimitL1Energy_apply, show ‖b - A.toEuclideanLin (scaleDiagSqrt ϑ ξ)‖ ^ 2 =
          (3 - (ξ 0 + ξ 1)) ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [b, A, ϑ, Matrix.toLpLin_apply, dotProduct, Real.norm_eq_abs, sq_abs],
        Fin.sum_univ_two]
  have hlb : ∀ ξ : EuclideanSpace ℝ (Fin 2), 3 * √2 - 1 ≤ iasLimitL1Energy A ϑ b ξ := fun ξ ↦ by
    rw [heval ξ]; set s := ξ 0 + ξ 1
    have h1 : (1 / 2 : ℝ) * (3 - s) ^ 2 + √2 * s ≤
        (1 / 2 : ℝ) * (3 - s) ^ 2 + √2 * (|ξ 0| + |ξ 1|) := by
      gcongr; exact (le_abs_self s).trans (abs_add_le _ _)
    nlinarith [hsq2, show 0 ≤ (1 / 2 : ℝ) * (s - (3 - √2)) ^ 2 by positivity]
  have hξ₁ : iasLimitL1Energy A ϑ b ξ₁ = 3 * √2 - 1 := by
    rw [heval ξ₁]; simp [ξ₁, abs_of_pos hpos]; nlinarith [hsq2]
  have hξ₂ : iasLimitL1Energy A ϑ b ξ₂ = 3 * √2 - 1 := by
    rw [heval ξ₂]; simp [ξ₂, abs_of_pos hpos]; nlinarith [hsq2]
  exact ⟨hne, fun ξ _ ↦ hξ₁ ▸ hlb ξ, fun ξ _ ↦ hξ₂ ▸ hlb ξ⟩

end Papers.arxiv_2303_16988
