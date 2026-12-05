module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, Alessandro Borghi,
   "Match-based solution of general parametric eigenvalue problems", arXiv:2308.05335,
   https://arxiv.org/abs/2308.05335, DOI: https://doi.org/10.1016/j.jcp.2024.113384. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2308_05335.Bifurcations
public import Papers.arxiv_2308_05335.ContourSolver

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.NhdsWithin

/-!
# Parametric Eigenvalue Benchmark Models and Spectral Properties

Formalization of the four mathematical eigenvalue models and their analytical properties from
Section 6 of Davide Pradovera and Alessandro Borghi, *"Match-based solution of
general parametric eigenvalue problems"* (`arXiv:2308.05335`,
`ex_article.tex`).

All definitions and theorems are established in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Cubic bivariate polynomial and companion pencil**:
  `Papers.arxiv_2308_05335.cubicBivariatePoly`, `Papers.arxiv_2308_05335.cubicCompanionPencil`,
  `Papers.arxiv_2308_05335.cubicCompanionPencil_det`,
  `Papers.arxiv_2308_05335.isParametricEigenvalue_cubicCompanionPencil_iff`,
  `Papers.arxiv_2308_05335.isParametricHolomorphicOn_cubicCompanionPencil`,
  `Papers.arxiv_2308_05335.globalImplicitPoly_exact_cubicBivariatePoly`.
- **Waveguide Robin quadratic eigenvalue problem**:
  `Papers.arxiv_2308_05335.waveguideDomain`, `Papers.arxiv_2308_05335.waveguideOutlet`,
  `Papers.arxiv_2308_05335.waveguideNeumannBoundary`,
  `Papers.arxiv_2308_05335.waveguideDomain_subset_rect`,
  `Papers.arxiv_2308_05335.notMem_waveguideDomain_center`,
  `Papers.arxiv_2308_05335.notMem_waveguideDomain_of_le`,
  `Papers.arxiv_2308_05335.isOpen_waveguideDomain`,
  `Papers.arxiv_2308_05335.isBounded_waveguideDomain`,
  `Papers.arxiv_2308_05335.volume_waveguideDomain_pos`,
  `Papers.arxiv_2308_05335.IsWaveguideScatterMode`,
  `Papers.arxiv_2308_05335.waveguideWeakResidual`,
  `Papers.arxiv_2308_05335.IsWaveguideWeakMode`,
  `Papers.arxiv_2308_05335.waveguideWeakMode_im_nonpos`,
  `Papers.arxiv_2308_05335.waveguideWeakMode_im_neg_of_outlet_nontrivial`,
  `Papers.arxiv_2308_05335.quadraticRobinPencil`,
  `Papers.arxiv_2308_05335.waveguide_eigenvalue_im_nonpos`,
  `Papers.arxiv_2308_05335.waveguide_eigenvalue_im_neg_of_outlet_pos`,
  `Papers.arxiv_2308_05335.waveguideStiffnessMatrix`,
  `Papers.arxiv_2308_05335.waveguideOutletMatrix`,
  `Papers.arxiv_2308_05335.waveguideMassMatrix`,
  `Papers.arxiv_2308_05335.waveguideMassMatrix_posDef`,
  `Papers.arxiv_2308_05335.waveguide_monomialBasis_linIndep`,
  `Papers.arxiv_2308_05335.quadraticRobinPencil_mulVec_eq_zero_iff_weakResidual`,
  `Papers.arxiv_2308_05335.waveguideGalerkin_eigenvalue_im_nonpos`,
  `Papers.arxiv_2308_05335.waveguideGalerkin_eigenvalue_im_neg_of_outlet_nontrivial`.
- **Delayed control of a heat equation**:
  `Papers.arxiv_2308_05335.IsDelayedHeatSolution`,
  `Papers.arxiv_2308_05335.heatDelayDispersion`,
  `Papers.arxiv_2308_05335.delayedHeat_sine_ansatz_iff`,
  `Papers.arxiv_2308_05335.tridiagLaplacian`, `Papers.arxiv_2308_05335.delayedHeatPencil`,
  `Papers.arxiv_2308_05335.isParametricHolomorphicOn_delayedHeatPencil`,
  `Papers.arxiv_2308_05335.discreteSineMode`, `Papers.arxiv_2308_05335.discreteHeatDispersion`,
  `Papers.arxiv_2308_05335.discreteSineMode_ne_zero`,
  `Papers.arxiv_2308_05335.tridiagLaplacian_mulVec_discreteSineMode`,
  `Papers.arxiv_2308_05335.delayedHeatPencil_mulVec_discreteSineMode`,
  `Papers.arxiv_2308_05335.isParametricEigenvalue_delayedHeatPencil_of_dispersion_eq_zero`,
  `Papers.arxiv_2308_05335.tendsto_discreteHeatDispersion`.
- **Parametric radio-frequency gun cavity**:
  `Papers.arxiv_2308_05335.rfGunPencil`, `Papers.arxiv_2308_05335.rfGunSlitDomain`,
  `Papers.arxiv_2308_05335.isParametricHolomorphicOn_rfGunPencil`,
  `Papers.arxiv_2308_05335.rfGunAlpha`,
  `Papers.arxiv_2308_05335.rfGun_closedBall_subset_slitDomain`,
  `Papers.arxiv_2308_05335.rfGun_closedBall_re_sub_alpha_sq_pos`,
  `Papers.arxiv_2308_05335.isParametricHolomorphicOn_rfGunPencil_nhd_closedBall`.

## Source correspondence

Corresponds to `ex_article.tex` (`\label{sec:5}`, lines 424–631):
- `\label{sec:5:1}`, `\label{eq:5:1:evp}`: `cubicBivariatePoly`, `cubicCompanionPencil`,
  `cubicCompanionPencil_det`, `isParametricEigenvalue_cubicCompanionPencil_iff`,
  `isParametricHolomorphicOn_cubicCompanionPencil`, `globalImplicitPoly_exact_cubicBivariatePoly`.
- `\label{sec:5:3}`, `\label{eq:scatter}`: `waveguideDomain`, `waveguideOutlet`,
  `waveguideNeumannBoundary`, `waveguideDomain_subset_rect`, `notMem_waveguideDomain_center`,
  `notMem_waveguideDomain_of_le`, `waveguideOutlet_disjoint_waveguideDomain`,
  `isOpen_waveguideDomain`, `waveguideDomain_subset_closedRect`, `isBounded_waveguideDomain`,
  `mem_waveguideDomain_center_right`, `ball_subset_waveguideDomain`, `volume_waveguideDomain_pos`,
  `IsWaveguideScatterMode`, `isWaveguideScatterMode_zero_const`, `waveguideWeakResidual`,
  `IsWaveguideWeakMode`, `isWaveguideWeakMode_zero_const`, `waveguideWeakMode_im_nonpos`,
  `waveguideWeakMode_im_neg_of_outlet_nontrivial`, `quadraticRobinPencil`,
  `isHolomorphicMatrixOn_quadraticRobinPencil`, `waveguide_eigenvalue_im_nonpos`,
  `waveguide_eigenvalue_im_neg_of_outlet_pos`, `waveguideStiffnessMatrix`,
  `waveguideOutletMatrix`, `waveguideMassMatrix`, `waveguideStiffnessMatrix_isHermitian`,
  `waveguideOutletMatrix_isHermitian`, `waveguideMassMatrix_isHermitian`,
  `waveguideStiffnessMatrix_psd`, `waveguideOutletMatrix_psd`, `waveguideMassMatrix_posDef`,
  `waveguide_monomialBasis_linIndep`, `quadraticRobinPencil_galerkin_mulVec_apply`,
  `quadraticRobinPencil_mulVec_eq_zero_iff_weakResidual`, `waveguideGalerkin_eigenvalue_im_nonpos`,
  `waveguideGalerkin_eigenvalue_im_neg_of_outlet_nontrivial`.
- `\label{sec:5:2}`, `\label{eq:heat}`: `IsDelayedHeatSolution`, `heatDelayDispersion`,
  `differentiable_heatDelayDispersion`, `delayedHeat_sine_ansatz_iff`, `tridiagLaplacian`,
  `tridiagLaplacian_isHermitian`, `delayedHeatPencil`,
  `isParametricHolomorphicOn_delayedHeatPencil`, `discreteSineMode`, `discreteHeatDispersion`,
  `discreteSineMode_ne_zero`, `tridiagLaplacian_mulVec_discreteSineMode`,
  `delayedHeatPencil_mulVec_discreteSineMode`,
  `isParametricEigenvalue_delayedHeatPencil_of_dispersion_eq_zero`,
  `tendsto_discreteHeatDispersion`.
- `\label{sec:5:4}`, `\label{eq:gun}`: `rfGunPencil`, `rfGunSlitDomain`,
  `isOpen_rfGunSlitDomain`, `isParametricHolomorphicOn_rfGunPencil`, `rfGunAlpha`,
  `rfGunAlpha_sq_lt_15000`, `rfGun_closedBall_re_sub_alpha_sq_pos`,
  `rfGun_closedBall_subset_slitDomain`, `isParametricHolomorphicOn_rfGunPencil_nhd_closedBall`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05335

open scoped Matrix Topology

/-! ### Example 1: Cubic bivariate polynomial and companion pencil -/

/-- The cubic bivariate polynomial `pi(lam, p) = lam^3 + (p - 2) * lam + (2 * p - 1)` viewed as
a monic cubic polynomial in `lam` parameterized by `p : ℝ`. -/
def cubicBivariatePoly (p : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ 3 + Polynomial.C ((p - 2 : ℝ) : ℂ) * Polynomial.X +
    Polynomial.C ((2 * p - 1 : ℝ) : ℂ)

lemma cubicBivariatePoly_def (p : ℝ) : cubicBivariatePoly p = Polynomial.X ^ 3 +
    Polynomial.C ((p - 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((2 * p - 1 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma cubicBivariatePoly_apply (p : ℝ) : cubicBivariatePoly p = Polynomial.X ^ 3 +
    Polynomial.C ((p - 2 : ℝ) : ℂ) * Polynomial.X + Polynomial.C ((2 * p - 1 : ℝ) : ℂ) := rfl

/-- Evaluation of `cubicBivariatePoly p` at `lam : ℂ`. -/
theorem cubicBivariatePoly_eval (lam : ℂ) (p : ℝ) :
    (cubicBivariatePoly p).eval lam =
      lam ^ 3 + ((p - 2 : ℝ) : ℂ) * lam + ((2 * p - 1 : ℝ) : ℂ) := by
  simp [cubicBivariatePoly_apply]

private lemma cubicBivariatePoly_tail_natDegree_le (p : ℝ) : (Polynomial.C ((p - 2 : ℝ) : ℂ) *
    Polynomial.X + Polynomial.C ((2 * p - 1 : ℝ) : ℂ)).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
    (by simp)) ((Polynomial.natDegree_C _).trans_le (Nat.zero_le 1)))

/-- `cubicBivariatePoly p` is monic for every `p : ℝ`. -/
theorem cubicBivariatePoly_monic (p : ℝ) : (cubicBivariatePoly p).Monic := by
  rw [cubicBivariatePoly_apply, add_assoc]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  calc (Polynomial.C ((p - 2 : ℝ) : ℂ) * Polynomial.X +
        Polynomial.C ((2 * p - 1 : ℝ) : ℂ)).degree
      ≤ ((Polynomial.C ((p - 2 : ℝ) : ℂ) * Polynomial.X +
          Polynomial.C ((2 * p - 1 : ℝ) : ℂ)).natDegree : WithBot ℕ) :=
        Polynomial.degree_le_natDegree
    _ ≤ (1 : ℕ) := WithBot.coe_le_coe.mpr (cubicBivariatePoly_tail_natDegree_le p)
    _ < (Polynomial.X ^ 3 : Polynomial ℂ).degree := by simp

/-- `cubicBivariatePoly p` has degree `3` for every `p : ℝ`. -/
theorem cubicBivariatePoly_natDegree (p : ℝ) : (cubicBivariatePoly p).natDegree = 3 := by
  rw [cubicBivariatePoly_apply, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · exact (cubicBivariatePoly_tail_natDegree_le p).trans_lt (by simp)

/-- The `3 × 3` companion pencil `[[0, 0, 1 - 2p], [1, 0, 2 - p], [0, 1, 0]] - lam • I_3`
linearizing `cubicBivariatePoly p`. -/
def cubicCompanionPencil (lam : ℂ) (p : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![-lam, 0, ((1 - 2 * p : ℝ) : ℂ)], ![(1 : ℂ), -lam, ((2 - p : ℝ) : ℂ)], ![0, 1, -lam]]

lemma cubicCompanionPencil_def (lam : ℂ) (p : ℝ) : cubicCompanionPencil lam p = Matrix.of ![
    ![-lam, 0, ((1 - 2 * p : ℝ) : ℂ)], ![1, -lam, ((2 - p : ℝ) : ℂ)], ![0, 1, -lam]] := rfl

@[simp, grind =]
lemma cubicCompanionPencil_apply (lam : ℂ) (p : ℝ) (i j : Fin 3) :
    cubicCompanionPencil lam p i j =
      ![![-lam, 0, ((1 - 2 * p : ℝ) : ℂ)], ![1, -lam, ((2 - p : ℝ) : ℂ)], ![0, 1, -lam]] i j :=
  rfl

/-- The determinant of `cubicCompanionPencil lam p` equals `-(cubicBivariatePoly p).eval lam`. -/
theorem cubicCompanionPencil_det (lam : ℂ) (p : ℝ) :
    (cubicCompanionPencil lam p).det = -((cubicBivariatePoly p).eval lam) := by
  rw [Matrix.det_fin_three]; simp [cubicCompanionPencil_apply]; ring

/-- `lam : ℂ` is a parametric eigenvalue of `cubicCompanionPencil` at `p : ℝ` if and only if
`(cubicBivariatePoly p).eval lam = 0`. -/
theorem isParametricEigenvalue_cubicCompanionPencil_iff (p : ℝ) (lam : ℂ) :
    IsParametricEigenvalue cubicCompanionPencil p lam ↔ (cubicBivariatePoly p).eval lam = 0 := by
  rw [isParametricEigenvalue_iff_det_eq_zero, cubicCompanionPencil_det, neg_eq_zero]

/-- `cubicCompanionPencil` is entire in `lam` across all `p : ℝ`. -/
theorem isParametricHolomorphicOn_cubicCompanionPencil :
    IsParametricHolomorphicOn cubicCompanionPencil Set.univ Set.univ := by
  rw [isParametricHolomorphicOn_iff]; intro p _ i j
  fin_cases i <;> fin_cases j <;> simp only [cubicCompanionPencil_apply] <;>
    first | exact differentiableOn_id.neg | exact differentiableOn_const _

/-- Exactness of the order-3 implicit polynomial representation (`ex_article.tex:468`): for any
strictly monotone 3-point grid `grid : Fin 3 → ℝ` and exact root tuples `lam : Fin 3 → Fin 3 → ℂ`
matching `cubicBivariatePoly (grid j)` at each node, `globalImplicitPoly grid lam p` recovers
`cubicBivariatePoly p` identically for all `p : ℝ`. -/
theorem globalImplicitPoly_exact_cubicBivariatePoly {grid : Fin 3 → ℝ} (hgrid : StrictMono grid)
    (lam : Fin 3 → Fin 3 → ℂ)
    (hlam : ∀ j : Fin 3, rootMonicPoly (lam j) = cubicBivariatePoly (grid j)) (p : ℝ) :
    globalImplicitPoly grid lam p = cubicBivariatePoly p := by
  refine Polynomial.funext fun z ↦ ?_
  let Q₁ : Polynomial ℂ := ∑ j : Fin 3, Polynomial.C ((rootMonicPoly (lam j)).eval z) *
    (Lagrange.basis Finset.univ grid j).map (algebraMap ℝ ℂ)
  let Q₂ : Polynomial ℂ := Polynomial.C (z ^ 3) + (Polynomial.X - Polynomial.C 2) * Polynomial.C z +
    (Polynomial.C 2 * Polynomial.X - Polynomial.C 1)
  have hQ₁_eval (t : ℝ) : Q₁.eval (t : ℂ) = (globalImplicitPoly grid lam t).eval z := by
    simp only [Q₁, globalImplicitPoly_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : Polynomial.eval (algebraMap ℝ ℂ t) ((Lagrange.basis Finset.univ grid j).map
        (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ ((Lagrange.basis Finset.univ grid j).eval t) := by
      rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) t
    rw [Complex.coe_algebraMap] at hev; rw [hev, mul_comm]
  have hQ₂_eval (t : ℝ) : Q₂.eval (t : ℂ) = (cubicBivariatePoly t).eval z := by
    simp only [Q₂, cubicBivariatePoly_eval, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    push_cast; ring
  let nodes : Finset ℂ := Finset.univ.image (fun k : Fin 3 ↦ (grid k : ℂ))
  have hnodes_card : nodes.card = 3 := by
    dsimp only [nodes]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hgrid.injective (Complex.ofReal_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hdeg₁ : Q₁.degree < (nodes.card : WithBot ℕ) := by
    rw [hnodes_card]
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe 3)).mpr
      fun j _ ↦ (Polynomial.degree_mul_le _ _).trans_lt ?_)
    have h2 : ((Lagrange.basis Finset.univ grid j).map (algebraMap ℝ ℂ)).degree ≤ 2 := by
      refine Polynomial.degree_map_le.trans ?_
      rw [Lagrange.degree_basis hgrid.injective.injOn (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      decide
    exact (add_le_add Polynomial.degree_C_le h2).trans_lt (by decide)
  have hdeg₂ : Q₂.degree < (nodes.card : WithBot ℕ) := by
    rw [hnodes_card]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_add_le _ _).trans_lt
        (max_lt (Polynomial.degree_C_le.trans_lt (by decide)) ?_)
      have h1 : (Polynomial.X - Polynomial.C (2 : ℂ)).degree ≤ 1 :=
        (Polynomial.degree_sub_le _ _).trans
          (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))
      exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add h1 Polynomial.degree_C_le).trans_lt (by decide))
    · exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt ((Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add Polynomial.degree_C_le Polynomial.degree_X_le).trans_lt (by decide)))
        (Polynomial.degree_C_le.trans_lt (by decide)))
  have heval_nodes : ∀ w ∈ nodes, Q₁.eval w = Q₂.eval w := by
    rintro w hw; rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [hQ₁_eval (grid k), hQ₂_eval (grid k), globalImplicitPoly_at_node hgrid lam k, hlam k]
  rw [← hQ₁_eval p, ← hQ₂_eval p,
    Polynomial.eq_of_degrees_lt_of_eval_finset_eq nodes hdeg₁ hdeg₂ heval_nodes]

/-! ### Example 2: Waveguide Robin quadratic eigenvalue problem -/

/-- The parametric 2D waveguide domain `Omega(p) = ((0, 3) × (0, 1)) \ B_p(1, 0)`
(`ex_article.tex:486-489`). Note that `ex_article.tex:488` writes the
cutout condition literally as `(x - 1)^2 + y^2 > p`, whereas `ex_article-figure11.pdf` depicts
circular cutouts of radius `p`, corresponding to `(x - 1)^2 + y^2 > p^2`. -/
def waveguideDomain (p : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 3 ∧ 0 < q.2 ∧ q.2 < 1 ∧ p < (q.1 - 1) ^ 2 + q.2 ^ 2}

lemma waveguideDomain_def (p : ℝ) : waveguideDomain p =
    {q | 0 < q.1 ∧ q.1 < 3 ∧ 0 < q.2 ∧ q.2 < 1 ∧ p < (q.1 - 1) ^ 2 + q.2 ^ 2} := rfl

@[simp, grind =]
lemma mem_waveguideDomain_iff (p : ℝ) (q : ℝ × ℝ) : q ∈ waveguideDomain p ↔
    0 < q.1 ∧ q.1 < 3 ∧ 0 < q.2 ∧ q.2 < 1 ∧ p < (q.1 - 1) ^ 2 + q.2 ^ 2 := Iff.rfl

/-- The waveguide outlet boundary `Gamma_out = {3} × (0, 1)`. -/
def waveguideOutlet : Set (ℝ × ℝ) := {q | q.1 = 3 ∧ 0 < q.2 ∧ q.2 < 1}

lemma waveguideOutlet_def : waveguideOutlet = {q | q.1 = 3 ∧ 0 < q.2 ∧ q.2 < 1} := rfl

@[simp, grind =]
lemma mem_waveguideOutlet_iff (q : ℝ × ℝ) :
    q ∈ waveguideOutlet ↔ q.1 = 3 ∧ 0 < q.2 ∧ q.2 < 1 := Iff.rfl

/-- The Neumann boundary portion `Gamma_0(p) = partial Omega(p) \ Gamma_out`
(`ex_article.tex:490`). -/
def waveguideNeumannBoundary (p : ℝ) : Set (ℝ × ℝ) := frontier (waveguideDomain p) \ waveguideOutlet

lemma waveguideNeumannBoundary_def (p : ℝ) :
    waveguideNeumannBoundary p = frontier (waveguideDomain p) \ waveguideOutlet := rfl

@[simp, grind =]
lemma mem_waveguideNeumannBoundary_iff (p : ℝ) (q : ℝ × ℝ) :
    q ∈ waveguideNeumannBoundary p ↔
      q ∈ frontier (waveguideDomain p) ∧ q ∉ waveguideOutlet := Iff.rfl

/-- For every `p : ℝ`, `waveguideDomain p` is contained in `(0, 3) × (0, 1)`. -/
theorem waveguideDomain_subset_rect (p : ℝ) : waveguideDomain p ⊆ Set.Ioo 0 3 ×ˢ Set.Ioo 0 1 := by
  intro q hq; simp only [mem_waveguideDomain_iff] at hq
  exact ⟨⟨hq.1, hq.2.1⟩, ⟨hq.2.2.1, hq.2.2.2.1⟩⟩

/-- For every `p : ℝ`, the obstacle center `(1, 0)` lies outside `waveguideDomain p`. -/
theorem notMem_waveguideDomain_center (p : ℝ) : ((1 : ℝ), (0 : ℝ)) ∉ waveguideDomain p := by
  simp only [mem_waveguideDomain_iff]; rintro ⟨_, _, h0, _, _⟩; exact absurd h0 (lt_irrefl 0)

/-- Any point `q` satisfying `(q.1 - 1)^2 + q.2^2 ≤ p` lies outside `waveguideDomain p`. -/
theorem notMem_waveguideDomain_of_le {p : ℝ} {q : ℝ × ℝ} (hq : (q.1 - 1) ^ 2 + q.2 ^ 2 ≤ p) :
    q ∉ waveguideDomain p := by
  simp only [mem_waveguideDomain_iff]; intro ⟨_, _, _, _, hgt⟩; linarith

/-- The outlet boundary `waveguideOutlet` is disjoint from `waveguideDomain p`. -/
theorem waveguideOutlet_disjoint_waveguideDomain (p : ℝ) :
    Disjoint waveguideOutlet (waveguideDomain p) := by
  rw [Set.disjoint_left]; intro q hq1 hq2
  simp only [mem_waveguideOutlet_iff] at hq1; simp only [mem_waveguideDomain_iff] at hq2; linarith

/-- For every `p : ℝ`, `waveguideDomain p` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_waveguideDomain (p : ℝ) : IsOpen (waveguideDomain p) := by
  have heq : waveguideDomain p = ({q : ℝ × ℝ | 0 < q.1} ∩ {q : ℝ × ℝ | q.1 < 3}) ∩
      (({q : ℝ × ℝ | 0 < q.2} ∩ {q : ℝ × ℝ | q.2 < 1}) ∩
        {q : ℝ × ℝ | p < (q.1 - 1) ^ 2 + q.2 ^ 2}) := by
    ext q; rw [mem_waveguideDomain_iff]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
      fun h ↦ ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩
  rw [heq]
  exact ((isOpen_Ioi.preimage continuous_fst).inter (isOpen_Iio.preimage continuous_fst)).inter
    (((isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd)).inter
      (isOpen_Ioi.preimage (((continuous_fst.sub continuous_const).pow 2).add
        (continuous_snd.pow 2))))

/-- `waveguideDomain p` is contained in the closed compact rectangle `[0, 3] × [0, 1]`. -/
theorem waveguideDomain_subset_closedRect (p : ℝ) :
    waveguideDomain p ⊆ Set.Icc (0 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 :=
  (waveguideDomain_subset_rect p).trans
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

/-- `waveguideDomain p` is bounded in `ℝ × ℝ`. -/
theorem isBounded_waveguideDomain (p : ℝ) : Bornology.IsBounded (waveguideDomain p) :=
  ((Metric.isBounded_Icc (0 : ℝ) 3).prod (Metric.isBounded_Icc (0 : ℝ) 1)).subset
    (waveguideDomain_subset_closedRect p)

/-- For `p < 1`, the interior reference point `(2, 1/2)` belongs to `waveguideDomain p`. -/
theorem mem_waveguideDomain_center_right {p : ℝ} (hp : p < 1) :
    ((2 : ℝ), (1 / 2 : ℝ)) ∈ waveguideDomain p := by
  simp only [mem_waveguideDomain_iff]; norm_num; linarith

/-- For `p < 1`, the open ball of radius `1/16` around `(2, 1/2)` lies inside
`waveguideDomain p`. -/
theorem ball_subset_waveguideDomain {p : ℝ} (hp : p < 1) :
    Metric.ball ((2 : ℝ), (1 / 2 : ℝ)) (1 / 16) ⊆ waveguideDomain p := by
  intro q hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hq.1; obtain ⟨hy1, hy2⟩ := abs_lt.mp hq.2
  simp only [mem_waveguideDomain_iff]
  have hxsq : (15 / 16 : ℝ) ^ 2 < (q.1 - 1) ^ 2 := by nlinarith
  have hysq : (7 / 16 : ℝ) ^ 2 < q.2 ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For `p < 1`, `waveguideDomain p` has strictly positive Lebesgue measure. -/
theorem volume_waveguideDomain_pos {p : ℝ} (hp : p < 1) :
    0 < MeasureTheory.volume (waveguideDomain p) :=
  (isOpen_waveguideDomain p).measure_pos MeasureTheory.volume
    ⟨(2, 1 / 2), mem_waveguideDomain_center_right hp⟩

private lemma integrableOn_waveguide_of_cont {E : Type*} [NormedAddCommGroup E] (p : ℝ)
    {f : ℝ × ℝ → E} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f (waveguideDomain p) MeasureTheory.volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (waveguideDomain_subset_closedRect p)

private lemma integrableOn_outlet_of_cont {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    MeasureTheory.IntegrableOn f (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma setIntegral_norm_sq_pos {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [μ.IsOpenPosMeasure] {s : Set X} (hs_open : IsOpen s)
    {f : X → ℂ} (hf : Continuous f)
    (h_int : MeasureTheory.IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s μ)
    (hne : ∃ x ∈ s, f x ≠ 0) : 0 < ∫ x in s, ‖f x‖ ^ 2 ∂μ := by
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) h_int]
  obtain ⟨x₀, hx₀s, hx₀ne⟩ := hne
  exact lt_of_lt_of_le
    (((isOpen_Ioi.preimage (hf.norm.pow 2)).inter hs_open).measure_pos μ
      ⟨x₀, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hx₀ne), hx₀s⟩)
    (MeasureTheory.measure_mono fun _ hx ↦ ⟨ne_of_gt hx.1, hx.2⟩)

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * (starRingEnd ℂ) z = _; rw [Complex.mul_conj']; norm_cast

private lemma complex_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change (starRingEnd ℂ) z * z = _; rw [Complex.conj_mul']; norm_cast

/-- Strong PDE formulation of the waveguide Robin quadratic eigenvalue problem `\label{eq:scatter}`:
`u` is nonzero on `waveguideDomain p`, satisfies `-Delta u = lam^2 u` pointwise on
`waveguideDomain p`, satisfies the Robin-Sommerfeld outgoing condition `partial_x u = i * lam * u`
on `waveguideOutlet`, and satisfies homogeneous Neumann boundary conditions `partial_nu u = 0` along
the outward normals on `waveguideNeumannBoundary p`. -/
def IsWaveguideScatterMode (p : ℝ) (lam : ℂ) (u : ℝ × ℝ → ℂ) : Prop :=
  (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧
  (∀ q ∈ waveguideDomain p, DifferentiableAt ℝ (fun t : ℝ ↦ u (t, q.2)) q.1 ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 ∧
    DifferentiableAt ℝ (fun s : ℝ ↦ u (q.1, s)) q.2 ∧
    DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2 ∧
    -(deriv (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 +
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2) = lam ^ 2 * u q) ∧
  (∀ q ∈ waveguideOutlet,
    HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) (Complex.I * lam * u q) (Set.Iic 3) 3) ∧
  (∀ q ∈ waveguideNeumannBoundary p,
    (q.1 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) 0 (Set.Ici 0) 0) ∧
    (q.2 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Ici 0) 0) ∧
    (q.2 = 1 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Iic 1) 1) ∧
    ((q.1 - 1) ^ 2 + q.2 ^ 2 = p → HasDerivWithinAt
      (fun t : ℝ ↦ u (q.1 + t * (1 - q.1), q.2 - t * q.2)) 0 (Set.Iic 0) 0))

lemma isWaveguideScatterMode_def (p : ℝ) (lam : ℂ) (u : ℝ × ℝ → ℂ) :
    IsWaveguideScatterMode p lam u ↔ (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧
      (∀ q ∈ waveguideDomain p, DifferentiableAt ℝ (fun t : ℝ ↦ u (t, q.2)) q.1 ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 ∧
        DifferentiableAt ℝ (fun s : ℝ ↦ u (q.1, s)) q.2 ∧
        DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2 ∧
        -(deriv (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 +
          deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2) = lam ^ 2 * u q) ∧
      (∀ q ∈ waveguideOutlet,
        HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) (Complex.I * lam * u q) (Set.Iic 3) 3) ∧
      (∀ q ∈ waveguideNeumannBoundary p,
        (q.1 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) 0 (Set.Ici 0) 0) ∧
        (q.2 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Ici 0) 0) ∧
        (q.2 = 1 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Iic 1) 1) ∧
        ((q.1 - 1) ^ 2 + q.2 ^ 2 = p → HasDerivWithinAt
          (fun t : ℝ ↦ u (q.1 + t * (1 - q.1), q.2 - t * q.2)) 0 (Set.Iic 0) 0)) := Iff.rfl

@[simp, grind =]
lemma isWaveguideScatterMode_iff (p : ℝ) (lam : ℂ) (u : ℝ × ℝ → ℂ) :
    IsWaveguideScatterMode p lam u ↔ (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧
      (∀ q ∈ waveguideDomain p, DifferentiableAt ℝ (fun t : ℝ ↦ u (t, q.2)) q.1 ∧
        DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 ∧
        DifferentiableAt ℝ (fun s : ℝ ↦ u (q.1, s)) q.2 ∧
        DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2 ∧
        -(deriv (fun t : ℝ ↦ deriv (fun r : ℝ ↦ u (r, q.2)) t) q.1 +
          deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ u (q.1, r)) s) q.2) = lam ^ 2 * u q) ∧
      (∀ q ∈ waveguideOutlet,
        HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) (Complex.I * lam * u q) (Set.Iic 3) 3) ∧
      (∀ q ∈ waveguideNeumannBoundary p,
        (q.1 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (t, q.2)) 0 (Set.Ici 0) 0) ∧
        (q.2 = 0 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Ici 0) 0) ∧
        (q.2 = 1 → HasDerivWithinAt (fun t : ℝ ↦ u (q.1, t)) 0 (Set.Iic 1) 1) ∧
        ((q.1 - 1) ^ 2 + q.2 ^ 2 = p → HasDerivWithinAt
          (fun t : ℝ ↦ u (q.1 + t * (1 - q.1), q.2 - t * q.2)) 0 (Set.Iic 0) 0)) := Iff.rfl

/-- Non-vacuity of `IsWaveguideScatterMode`: for `p < 1`, the constant function `1` is a strong
solution at the trivial eigenvalue `lam = 0` (`ex_article.tex:507`). -/
theorem isWaveguideScatterMode_zero_const {p : ℝ} (hp : p < 1) :
    IsWaveguideScatterMode p 0 (fun _ ↦ 1) := by
  refine ⟨⟨(2, 1 / 2), mem_waveguideDomain_center_right hp, one_ne_zero⟩, ?_, ?_, ?_⟩
  · exact fun q _ ↦ ⟨differentiableAt_const _, by simp,
      differentiableAt_const _, by simp, by simp⟩
  · exact fun q _ ↦ by simpa using hasDerivWithinAt_const (3 : ℝ) (Set.Iic (3 : ℝ)) (1 : ℂ)
  · exact fun q _ ↦ ⟨fun _ ↦ hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) (1 : ℂ),
      fun _ ↦ hasDerivWithinAt_const 0 (Set.Ici (0 : ℝ)) (1 : ℂ),
      fun _ ↦ hasDerivWithinAt_const 1 (Set.Iic (1 : ℝ)) (1 : ℂ),
      fun _ ↦ hasDerivWithinAt_const 0 (Set.Iic (0 : ℝ)) (1 : ℂ)⟩

/-- Weak variational residual of `\label{eq:scatter}` on `waveguideDomain p`, pairing trial
`(u, duₓ, duᵧ)` against conjugate test `(v, dvₓ, dvᵧ)` with the Robin-Sommerfeld outlet term
along `{3} × (0, 1)`. -/
def waveguideWeakResidual (p : ℝ) (lam : ℂ) (u duₓ duᵧ v dvₓ dvᵧ : ℝ × ℝ → ℂ) : ℂ :=
  (∫ q in waveguideDomain p, (duₓ q * star (dvₓ q) + duᵧ q * star (dvᵧ q))) -
    (Complex.I * lam) * (∫ y in Set.Ioo (0 : ℝ) 1, u (3, y) * star (v (3, y))) -
    (lam ^ 2) * (∫ q in waveguideDomain p, u q * star (v q))

lemma waveguideWeakResidual_def (p : ℝ) (lam : ℂ) (u duₓ duᵧ v dvₓ dvᵧ : ℝ × ℝ → ℂ) :
    waveguideWeakResidual p lam u duₓ duᵧ v dvₓ dvᵧ =
      (∫ q in waveguideDomain p, (duₓ q * star (dvₓ q) + duᵧ q * star (dvᵧ q))) -
        (Complex.I * lam) * (∫ y in Set.Ioo (0 : ℝ) 1, u (3, y) * star (v (3, y))) -
        (lam ^ 2) * (∫ q in waveguideDomain p, u q * star (v q)) := rfl

@[simp, grind =]
lemma waveguideWeakResidual_apply (p : ℝ) (lam : ℂ) (u duₓ duᵧ v dvₓ dvᵧ : ℝ × ℝ → ℂ) :
    waveguideWeakResidual p lam u duₓ duᵧ v dvₓ dvᵧ =
      (∫ q in waveguideDomain p, (duₓ q * star (dvₓ q) + duᵧ q * star (dvᵧ q))) -
        (Complex.I * lam) * (∫ y in Set.Ioo (0 : ℝ) 1, u (3, y) * star (v (3, y))) -
        (lam ^ 2) * (∫ q in waveguideDomain p, u q * star (v q)) := rfl

/-- Weak eigenmode predicate for `\label{eq:scatter}`: `(u, duₓ, duᵧ)` is a continuous
nontrivial gradient triple on `waveguideDomain p` whose `waveguideWeakResidual` vanishes against
every continuous gradient triple `(v, dvₓ, dvᵧ)`. -/
def IsWaveguideWeakMode (p : ℝ) (lam : ℂ) (u duₓ duᵧ : ℝ × ℝ → ℂ) : Prop :=
  (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧ Continuous u ∧ Continuous duₓ ∧ Continuous duᵧ ∧
  (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ u (t, q.2)) (duₓ q) q.1 ∧
    HasDerivAt (fun s : ℝ ↦ u (q.1, s)) (duᵧ q) q.2) ∧
  (∀ v dvₓ dvᵧ : ℝ × ℝ → ℂ, Continuous v → Continuous dvₓ → Continuous dvᵧ →
    (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ v (t, q.2)) (dvₓ q) q.1 ∧
      HasDerivAt (fun s : ℝ ↦ v (q.1, s)) (dvᵧ q) q.2) →
    waveguideWeakResidual p lam u duₓ duᵧ v dvₓ dvᵧ = 0)

lemma isWaveguideWeakMode_def (p : ℝ) (lam : ℂ) (u duₓ duᵧ : ℝ × ℝ → ℂ) :
    IsWaveguideWeakMode p lam u duₓ duᵧ ↔
      (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧ Continuous u ∧ Continuous duₓ ∧ Continuous duᵧ ∧
      (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ u (t, q.2)) (duₓ q) q.1 ∧
        HasDerivAt (fun s : ℝ ↦ u (q.1, s)) (duᵧ q) q.2) ∧
      (∀ v dvₓ dvᵧ : ℝ × ℝ → ℂ, Continuous v → Continuous dvₓ → Continuous dvᵧ →
        (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ v (t, q.2)) (dvₓ q) q.1 ∧
          HasDerivAt (fun s : ℝ ↦ v (q.1, s)) (dvᵧ q) q.2) →
        waveguideWeakResidual p lam u duₓ duᵧ v dvₓ dvᵧ = 0) := Iff.rfl

@[simp, grind =]
lemma isWaveguideWeakMode_iff (p : ℝ) (lam : ℂ) (u duₓ duᵧ : ℝ × ℝ → ℂ) :
    IsWaveguideWeakMode p lam u duₓ duᵧ ↔
      (∃ q ∈ waveguideDomain p, u q ≠ 0) ∧ Continuous u ∧ Continuous duₓ ∧ Continuous duᵧ ∧
      (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ u (t, q.2)) (duₓ q) q.1 ∧
        HasDerivAt (fun s : ℝ ↦ u (q.1, s)) (duᵧ q) q.2) ∧
      (∀ v dvₓ dvᵧ : ℝ × ℝ → ℂ, Continuous v → Continuous dvₓ → Continuous dvᵧ →
        (∀ q ∈ waveguideDomain p, HasDerivAt (fun t : ℝ ↦ v (t, q.2)) (dvₓ q) q.1 ∧
          HasDerivAt (fun s : ℝ ↦ v (q.1, s)) (dvᵧ q) q.2) →
        waveguideWeakResidual p lam u duₓ duᵧ v dvₓ dvᵧ = 0) := Iff.rfl

/-- Non-vacuity of `IsWaveguideWeakMode`: for `p < 1`, the constant function `1` is a weak
eigenmode at `lam = 0`. -/
theorem isWaveguideWeakMode_zero_const {p : ℝ} (hp : p < 1) :
    IsWaveguideWeakMode p 0 (fun _ ↦ 1) 0 0 := by
  refine ⟨⟨(2, 1 / 2), mem_waveguideDomain_center_right hp, one_ne_zero⟩,
    continuous_const, continuous_const, continuous_const, ?_, ?_⟩
  · exact fun q _ ↦ ⟨hasDerivAt_const q.1 (1 : ℂ), hasDerivAt_const q.2 (1 : ℂ)⟩
  · intro _ _ _ _ _ _ _; rw [waveguideWeakResidual_apply]; simp

private lemma complex_dispersion_balance {a b c : ℝ} {lam : ℂ}
    (h : (a : ℂ) - (Complex.I * lam) * (b : ℂ) - (lam ^ 2) * (c : ℂ) = 0) :
    a + lam.im * b + (lam.im ^ 2 - lam.re ^ 2) * c = 0 ∧ lam.re * (b + 2 * lam.im * c) = 0 := by
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    sq] at hre him
  have him' := congrArg Neg.neg him; rw [neg_zero] at him'
  exact ⟨by rw [← hre]; ring, by rw [← him']; ring⟩

private lemma dispersion_im_nonpos {a b c : ℝ} {lam : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : (a : ℂ) - (Complex.I * lam) * (b : ℂ) - (lam ^ 2) * (c : ℂ) = 0) : lam.im ≤ 0 := by
  obtain ⟨hre, him⟩ := complex_dispersion_balance h
  rcases eq_or_ne lam.re 0 with hre0 | hre_ne
  · rw [hre0] at hre; by_contra hpos; push Not at hpos
    have h1 := mul_nonneg hpos.le hb
    have h2 := mul_pos (by nlinarith : 0 < lam.im ^ 2 - 0 ^ 2) hc; linarith
  · have hbal := (mul_eq_zero.mp him).resolve_left hre_ne; by_contra hpos; push Not at hpos
    have h2 : 0 < 2 * lam.im * c := mul_pos (by linarith) hc; linarith

private lemma dispersion_im_neg {a b c : ℝ} {lam : ℂ}
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hlam : lam ≠ 0)
    (h : (a : ℂ) - (Complex.I * lam) * (b : ℂ) - (lam ^ 2) * (c : ℂ) = 0) : lam.im < 0 := by
  obtain ⟨hre, him⟩ := complex_dispersion_balance h
  rcases eq_or_ne lam.re 0 with hre0 | hre_ne
  · have him_ne : lam.im ≠ 0 := fun him0 ↦ hlam (Complex.ext hre0 him0)
    rw [hre0] at hre; by_contra hnonneg; push Not at hnonneg
    have hpos : 0 < lam.im := lt_of_le_of_ne hnonneg (Ne.symm him_ne)
    have h1 := mul_pos hpos hb
    have h2 := mul_pos (by nlinarith : 0 < lam.im ^ 2 - 0 ^ 2) hc; linarith
  · have hbal := (mul_eq_zero.mp him).resolve_left hre_ne; by_contra hnonneg; push Not at hnonneg
    have h2 : 0 ≤ 2 * lam.im * c := mul_nonneg (by linarith) hc.le; linarith

private lemma waveguideWeakResidual_self_eq {p : ℝ} {lam : ℂ} (u duₓ duᵧ : ℝ × ℝ → ℂ) :
    waveguideWeakResidual p lam u duₓ duᵧ u duₓ duᵧ =
      ((∫ q in waveguideDomain p, (‖duₓ q‖ ^ 2 + ‖duᵧ q‖ ^ 2) : ℝ) : ℂ) -
        (Complex.I * lam) * ((∫ y in Set.Ioo (0 : ℝ) 1, ‖u (3, y)‖ ^ 2 : ℝ) : ℂ) -
        (lam ^ 2) * ((∫ q in waveguideDomain p, ‖u q‖ ^ 2 : ℝ) : ℂ) := by
  have he1 : (fun q ↦ duₓ q * star (duₓ q) + duᵧ q * star (duᵧ q)) =
      fun q ↦ ((‖duₓ q‖ ^ 2 + ‖duᵧ q‖ ^ 2 : ℝ) : ℂ) :=
    funext fun q ↦ by simp only [complex_mul_star, Complex.ofReal_add]
  rw [waveguideWeakResidual_apply, he1,
    show (fun y : ℝ ↦ u (3, y) * star (u (3, y))) = fun y ↦ ((‖u (3, y)‖ ^ 2 : ℝ) : ℂ) from
      funext fun _ ↦ complex_mul_star _,
    show (fun q ↦ u q * star (u q)) = fun q ↦ ((‖u q‖ ^ 2 : ℝ) : ℂ) from
      funext fun _ ↦ complex_mul_star _,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]

/-- Any continuous weak eigenmode `(u, duₓ, duᵧ)` of `\label{eq:scatter}` has eigenvalue in the
lower closed half-plane `lam.im ≤ 0` (`ex_article.tex:507`). -/
theorem waveguideWeakMode_im_nonpos {p : ℝ} {lam : ℂ} {u duₓ duᵧ : ℝ × ℝ → ℂ}
    (hmode : IsWaveguideWeakMode p lam u duₓ duᵧ) : lam.im ≤ 0 := by
  obtain ⟨hne, hu, hduₓ, hduᵧ, hderiv, htest⟩ := hmode
  have hself := htest u duₓ duᵧ hu hduₓ hduᵧ hderiv
  rw [waveguideWeakResidual_self_eq] at hself
  exact dispersion_im_nonpos
    (MeasureTheory.integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (setIntegral_norm_sq_pos (isOpen_waveguideDomain p) hu
      (integrableOn_waveguide_of_cont p (hu.norm.pow 2)) hne) hself

/-- Any continuous weak eigenmode `(u, duₓ, duᵧ)` of `\label{eq:scatter}` with `lam ≠ 0` and
nontrivial trace on the outlet `Gamma_out` satisfies `lam.im < 0` (`ex_article.tex:507`). -/
theorem waveguideWeakMode_im_neg_of_outlet_nontrivial {p : ℝ} {lam : ℂ}
    {u duₓ duᵧ : ℝ × ℝ → ℂ} (hmode : IsWaveguideWeakMode p lam u duₓ duᵧ)
    (hlam : lam ≠ 0) (hout : ∃ y ∈ Set.Ioo (0 : ℝ) 1, u (3, y) ≠ 0) : lam.im < 0 := by
  obtain ⟨hne, hu, hduₓ, hduᵧ, hderiv, htest⟩ := hmode
  have hself := htest u duₓ duᵧ hu hduₓ hduᵧ hderiv
  rw [waveguideWeakResidual_self_eq] at hself
  have hu_out : Continuous (fun y : ℝ ↦ u (3, y)) :=
    hu.comp (continuous_const.prodMk continuous_id)
  exact dispersion_im_neg
    (MeasureTheory.integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (setIntegral_norm_sq_pos isOpen_Ioo hu_out
      (integrableOn_outlet_of_cont (hu_out.norm.pow 2)) hout)
    (setIntegral_norm_sq_pos (isOpen_waveguideDomain p) hu
      (integrableOn_waveguide_of_cont p (hu.norm.pow 2)) hne) hlam hself

/-- The quadratic Robin-Sommerfeld matrix pencil `K - (i * lam) • C_out - lam^2 • M` arising from
the discretization of `\label{eq:scatter}`. -/
def quadraticRobinPencil {n : ℕ} (K C_out M : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    Matrix (Fin n) (Fin n) ℂ := K - (Complex.I * lam) • C_out - (lam ^ 2) • M

lemma quadraticRobinPencil_def {n : ℕ} (K C_out M : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    quadraticRobinPencil K C_out M lam = K - (Complex.I * lam) • C_out - (lam ^ 2) • M := rfl

@[simp, grind =]
lemma quadraticRobinPencil_apply {n : ℕ} (K C_out M : Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (i j : Fin n) :
    quadraticRobinPencil K C_out M lam i j =
      K i j - (Complex.I * lam) * C_out i j - (lam ^ 2) * M i j := rfl

/-- `quadraticRobinPencil K C_out M` is entire in `lam`. -/
theorem isHolomorphicMatrixOn_quadraticRobinPencil {n : ℕ}
    (K C_out M : Matrix (Fin n) (Fin n) ℂ) :
    IsHolomorphicMatrixOn (quadraticRobinPencil K C_out M) Set.univ := by
  rw [isHolomorphicMatrixOn_iff]; intro i j; simp only [quadraticRobinPencil_apply]
  exact (((differentiableOn_const _).sub
    (((differentiableOn_const _).mul differentiableOn_id).mul (differentiableOn_const _))).sub
    ((differentiableOn_id.pow 2).mul (differentiableOn_const _)))

private lemma hermitian_quadForm_eq_re {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ = A) (x : Fin n → ℂ) :
    star x ⬝ᵥ (A *ᵥ x) = (((star x ⬝ᵥ (A *ᵥ x)).re : ℝ) : ℂ) := by
  refine Complex.ext (by simp) ?_
  rw [Complex.ofReal_im, ← Complex.conj_eq_iff_im]
  change star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x)
  calc star (star x ⬝ᵥ (A *ᵥ x))
      = star (A *ᵥ x) ⬝ᵥ x := (Matrix.star_dotProduct (A *ᵥ x) x).symm
    _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
    _ = star x ⬝ᵥ (A *ᵥ x) := by rw [hA, Matrix.dotProduct_mulVec]

private lemma quadraticRobin_quadForm_eq_zero {n : ℕ} {K C_out M : Matrix (Fin n) (Fin n) ℂ}
    (hK : Kᴴ = K) (hC : C_outᴴ = C_out) (hM : Mᴴ = M)
    {lam : ℂ} {x : Fin n → ℂ} (heig : quadraticRobinPencil K C_out M lam *ᵥ x = 0) :
    (((star x ⬝ᵥ (K *ᵥ x)).re : ℝ) : ℂ) -
        (Complex.I * lam) * (((star x ⬝ᵥ (C_out *ᵥ x)).re : ℝ) : ℂ) -
        (lam ^ 2) * (((star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) = 0 := by
  have hdot : star x ⬝ᵥ (quadraticRobinPencil K C_out M lam *ᵥ x) = 0 := by
    rw [heig, dotProduct_zero]
  simp only [quadraticRobinPencil_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
  rwa [← hermitian_quadForm_eq_re hK x, ← hermitian_quadForm_eq_re hC x,
    ← hermitian_quadForm_eq_re hM x]

/-- Any eigenvalue `lam` of the passive waveguide pencil `quadraticRobinPencil K C_out M`
satisfies `lam.im ≤ 0` (`ex_article.tex:507`). -/
theorem waveguide_eigenvalue_im_nonpos {n : ℕ} {K C_out M : Matrix (Fin n) (Fin n) ℂ}
    (hK : Kᴴ = K) (hC : C_outᴴ = C_out) (hM : Mᴴ = M)
    {lam : ℂ} {x : Fin n → ℂ} (hx : x ≠ 0)
    (hK_psd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (K *ᵥ v)).re)
    (hC_psd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (C_out *ᵥ v)).re)
    (hM_pos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re)
    (heig : quadraticRobinPencil K C_out M lam *ᵥ x = 0) : lam.im ≤ 0 :=
  dispersion_im_nonpos (hK_psd x) (hC_psd x) (hM_pos x hx)
    (quadraticRobin_quadForm_eq_zero hK hC hM heig)

/-- Any nonzero eigenvalue `lam ≠ 0` of `quadraticRobinPencil K C_out M` whose eigenvector has
strictly positive outlet energy `(star x ⬝ᵥ (C_out *ᵥ x)).re > 0` lies strictly in the lower
half-plane `lam.im < 0` (`ex_article.tex:507`). -/
theorem waveguide_eigenvalue_im_neg_of_outlet_pos {n : ℕ} {K C_out M : Matrix (Fin n) (Fin n) ℂ}
    (hK : Kᴴ = K) (hC : C_outᴴ = C_out) (hM : Mᴴ = M)
    {lam : ℂ} {x : Fin n → ℂ} (hx : x ≠ 0)
    (hK_psd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (K *ᵥ v)).re)
    (hC_pos : 0 < (star x ⬝ᵥ (C_out *ᵥ x)).re)
    (hM_pos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re)
    (hlam : lam ≠ 0) (heig : quadraticRobinPencil K C_out M lam *ᵥ x = 0) : lam.im < 0 :=
  dispersion_im_neg (hK_psd x) hC_pos (hM_pos x hx) hlam
    (quadraticRobin_quadForm_eq_zero hK hC hM heig)

/-- Galerkin stiffness matrix `K` for `\label{eq:scatter}` assembled from gradient basis functions
`(dφₓ, dφᵧ)` over `waveguideDomain p`. -/
def waveguideStiffnessMatrix {n : ℕ} (p : ℝ) (dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ∫ q in waveguideDomain p, (star (dφₓ i q) * dφₓ j q + star (dφᵧ i q) * dφᵧ j q)

lemma waveguideStiffnessMatrix_def {n : ℕ} (p : ℝ) (dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ) :
    waveguideStiffnessMatrix p dφₓ dφᵧ = Matrix.of fun i j ↦
      ∫ q in waveguideDomain p, (star (dφₓ i q) * dφₓ j q + star (dφᵧ i q) * dφᵧ j q) := rfl

@[simp, grind =]
lemma waveguideStiffnessMatrix_apply {n : ℕ} (p : ℝ) (dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ)
    (i j : Fin n) : waveguideStiffnessMatrix p dφₓ dφᵧ i j =
      ∫ q in waveguideDomain p, (star (dφₓ i q) * dφₓ j q + star (dφᵧ i q) * dφᵧ j q) := rfl

/-- Galerkin outlet boundary matrix `C_out` for `\label{eq:scatter}` assembled from traces of the
basis functions `φ` along `{3} × (0, 1)`. -/
def waveguideOutletMatrix {n : ℕ} (φ : Fin n → ℝ × ℝ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ y in Set.Ioo (0 : ℝ) 1, star (φ i (3, y)) * φ j (3, y)

lemma waveguideOutletMatrix_def {n : ℕ} (φ : Fin n → ℝ × ℝ → ℂ) : waveguideOutletMatrix φ =
    Matrix.of fun i j ↦ ∫ y in Set.Ioo (0 : ℝ) 1, star (φ i (3, y)) * φ j (3, y) := rfl

@[simp, grind =]
lemma waveguideOutletMatrix_apply {n : ℕ} (φ : Fin n → ℝ × ℝ → ℂ) (i j : Fin n) :
    waveguideOutletMatrix φ i j =
      ∫ y in Set.Ioo (0 : ℝ) 1, star (φ i (3, y)) * φ j (3, y) := rfl

/-- Galerkin mass matrix `M` for `\label{eq:scatter}` assembled from basis functions `φ` over
`waveguideDomain p`. -/
def waveguideMassMatrix {n : ℕ} (p : ℝ) (φ : Fin n → ℝ × ℝ → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ ∫ q in waveguideDomain p, star (φ i q) * φ j q

lemma waveguideMassMatrix_def {n : ℕ} (p : ℝ) (φ : Fin n → ℝ × ℝ → ℂ) : waveguideMassMatrix p φ =
    Matrix.of fun i j ↦ ∫ q in waveguideDomain p, star (φ i q) * φ j q := rfl

@[simp, grind =]
lemma waveguideMassMatrix_apply {n : ℕ} (p : ℝ) (φ : Fin n → ℝ × ℝ → ℂ) (i j : Fin n) :
    waveguideMassMatrix p φ i j = ∫ q in waveguideDomain p, star (φ i q) * φ j q := rfl

private lemma gramMatrix_isHermitian {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {n : ℕ} (f : Fin n → X → ℂ) :
    (Matrix.of fun i j : Fin n ↦ ∫ x, star (f i x) * f j x ∂μ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  change (starRingEnd ℂ) (∫ x, (starRingEnd ℂ) (f j x) * f i x ∂μ) =
    ∫ x, (starRingEnd ℂ) (f i x) * f j x ∂μ
  rw [← integral_conj]; congr 1; ext x; simp [mul_comm]

/-- `waveguideStiffnessMatrix p dφₓ dφᵧ` is Hermitian. -/
theorem waveguideStiffnessMatrix_isHermitian {n : ℕ} (p : ℝ) (dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ) :
    (waveguideStiffnessMatrix p dφₓ dφᵧ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, waveguideStiffnessMatrix_apply]
  change (starRingEnd ℂ) (∫ q in waveguideDomain p, (starRingEnd ℂ) (dφₓ j q) * dφₓ i q +
      (starRingEnd ℂ) (dφᵧ j q) * dφᵧ i q) = ∫ q in waveguideDomain p,
      (starRingEnd ℂ) (dφₓ i q) * dφₓ j q + (starRingEnd ℂ) (dφᵧ i q) * dφᵧ j q
  rw [← integral_conj]; congr 1; ext q; simp [mul_comm]

/-- `waveguideOutletMatrix φ` is Hermitian. -/
theorem waveguideOutletMatrix_isHermitian {n : ℕ} (φ : Fin n → ℝ × ℝ → ℂ) :
    (waveguideOutletMatrix φ).IsHermitian := gramMatrix_isHermitian (fun i (y : ℝ) ↦ φ i (3, y))

/-- `waveguideMassMatrix p φ` is Hermitian. -/
theorem waveguideMassMatrix_isHermitian {n : ℕ} (p : ℝ) (φ : Fin n → ℝ × ℝ → ℂ) :
    (waveguideMassMatrix p φ).IsHermitian := gramMatrix_isHermitian φ

private lemma gramMatrix_quadForm {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {n : ℕ} {f : Fin n → X → ℂ}
    (hint : ∀ i j : Fin n, MeasureTheory.Integrable (fun x ↦ star (f i x) * f j x) μ)
    (v : Fin n → ℂ) :
    star v ⬝ᵥ ((Matrix.of fun i j : Fin n ↦ ∫ x, star (f i x) * f j x ∂μ) *ᵥ v) =
      ((∫ x, ‖∑ j : Fin n, v j * f j x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
  have hmul (i j : Fin n) : star (v i) * ((∫ x, star (f i x) * f j x ∂μ) * v j) =
      ∫ x, star (v i) * ((star (f i x) * f j x) * v j) ∂μ := by
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
  simp_rw [Finset.mul_sum, hmul]
  have hint_in (i j : Fin n) := ((hint i j).mul_const (v j)).const_mul (star (v i))
  simp_rw [fun i : Fin n ↦
    (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_in i j).symm]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_in i j]
  have hpt : (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, star (v i) * ((star (f i x) * f j x) * v j)) =
      fun x ↦ ((‖∑ j : Fin n, v j * f j x‖ ^ 2 : ℝ) : ℂ) := by
    ext x
    have hfac : (∑ i : Fin n, ∑ j : Fin n, star (v i) * ((star (f i x) * f j x) * v j)) =
        star (∑ i : Fin n, v i * f i x) * (∑ j : Fin n, v j * f j x) := by
      rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul]; ring
    rw [hfac, complex_star_mul]
  rw [hpt, integral_complex_ofReal]

/-- Quadratic form representation of `waveguideStiffnessMatrix p dφₓ dφᵧ`. -/
theorem waveguideStiffnessMatrix_quadForm {n : ℕ} (p : ℝ) {dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ}
    (hdφₓ : ∀ i, Continuous (dφₓ i)) (hdφᵧ : ∀ i, Continuous (dφᵧ i)) (v : Fin n → ℂ) :
    star v ⬝ᵥ (waveguideStiffnessMatrix p dφₓ dφᵧ *ᵥ v) =
      ((∫ q in waveguideDomain p,
        (‖∑ j : Fin n, v j * dφₓ j q‖ ^ 2 + ‖∑ j : Fin n, v j * dφᵧ j q‖ ^ 2) : ℝ) : ℂ) := by
  have hx (i j : Fin n) := integrableOn_waveguide_of_cont p ((hdφₓ i).star.mul (hdφₓ j))
  have hy (i j : Fin n) := integrableOn_waveguide_of_cont p ((hdφᵧ i).star.mul (hdφᵧ j))
  have hsplit : waveguideStiffnessMatrix p dφₓ dφᵧ =
      (Matrix.of fun i j ↦ ∫ q in waveguideDomain p, star (dφₓ i q) * dφₓ j q) +
        (Matrix.of fun i j ↦ ∫ q in waveguideDomain p, star (dφᵧ i q) * dφᵧ j q) := by
    ext i j; simp only [waveguideStiffnessMatrix_apply, Matrix.add_apply, Matrix.of_apply]
    exact MeasureTheory.integral_add (hx i j) (hy i j)
  rw [hsplit, Matrix.add_mulVec, dotProduct_add, gramMatrix_quadForm hx v, gramMatrix_quadForm hy v]
  have hcx : Continuous (fun q ↦ ∑ j : Fin n, v j * dφₓ j q) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hdφₓ j)
  have hcy : Continuous (fun q ↦ ∑ j : Fin n, v j * dφᵧ j q) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hdφᵧ j)
  rw [← Complex.ofReal_add]; congr 1
  exact (MeasureTheory.integral_add
    (integrableOn_waveguide_of_cont p (hcx.norm.pow 2))
    (integrableOn_waveguide_of_cont p (hcy.norm.pow 2))).symm

/-- Quadratic form representation of `waveguideOutletMatrix φ`. -/
theorem waveguideOutletMatrix_quadForm {n : ℕ} {φ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (v : Fin n → ℂ) :
    star v ⬝ᵥ (waveguideOutletMatrix φ *ᵥ v) =
      ((∫ y in Set.Ioo (0 : ℝ) 1, ‖∑ j : Fin n, v j * φ j (3, y)‖ ^ 2 : ℝ) : ℂ) :=
  gramMatrix_quadForm (fun i j ↦ integrableOn_outlet_of_cont
    (((hφ i).comp (continuous_const.prodMk continuous_id)).star.mul
      ((hφ j).comp (continuous_const.prodMk continuous_id)))) v

/-- Quadratic form representation of `waveguideMassMatrix p φ`. -/
theorem waveguideMassMatrix_quadForm {n : ℕ} (p : ℝ) {φ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (v : Fin n → ℂ) :
    star v ⬝ᵥ (waveguideMassMatrix p φ *ᵥ v) =
      ((∫ q in waveguideDomain p, ‖∑ j : Fin n, v j * φ j q‖ ^ 2 : ℝ) : ℂ) :=
  gramMatrix_quadForm (fun i j ↦ integrableOn_waveguide_of_cont p ((hφ i).star.mul (hφ j))) v

/-- `waveguideStiffnessMatrix p dφₓ dφᵧ` is globally positive semidefinite for continuous basis
gradients `dφₓ, dφᵧ`. -/
theorem waveguideStiffnessMatrix_psd {n : ℕ} (p : ℝ) {dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ}
    (hdφₓ : ∀ i, Continuous (dφₓ i)) (hdφᵧ : ∀ i, Continuous (dφᵧ i)) :
    ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (waveguideStiffnessMatrix p dφₓ dφᵧ *ᵥ v)).re := by
  intro v; rw [waveguideStiffnessMatrix_quadForm p hdφₓ hdφᵧ v, Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `waveguideOutletMatrix φ` is globally positive semidefinite for continuous basis functions
`φ`. -/
theorem waveguideOutletMatrix_psd {n : ℕ} {φ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) :
    ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ (waveguideOutletMatrix φ *ᵥ v)).re := by
  intro v; rw [waveguideOutletMatrix_quadForm hφ v, Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- `waveguideMassMatrix p φ` is globally positive definite whenever `φ` is continuous and
linearly independent on `waveguideDomain p`. -/
theorem waveguideMassMatrix_posDef {n : ℕ} (p : ℝ) {φ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i))
    (hli : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ q ∈ waveguideDomain p, (∑ j, v j * φ j q) ≠ 0) :
    ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (waveguideMassMatrix p φ *ᵥ v)).re := by
  intro v hv; rw [waveguideMassMatrix_quadForm p hφ v, Complex.ofReal_re]
  have hcont : Continuous (fun q ↦ ∑ j : Fin n, v j * φ j q) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hφ j)
  exact setIntegral_norm_sq_pos (isOpen_waveguideDomain p) hcont
    (integrableOn_waveguide_of_cont p (hcont.norm.pow 2)) (hli v hv)

/-- Non-vacuity of the Galerkin linear independence hypothesis for `p < 1`: for any `n : ℕ`, the
monomial basis `q ↦ q.1 ^ j` is continuous and linearly independent on `waveguideDomain p`. -/
theorem waveguide_monomialBasis_linIndep {p : ℝ} (hp : p < 1) (n : ℕ) :
    ∀ v : Fin n → ℂ, v ≠ 0 →
      ∃ q ∈ waveguideDomain p, (∑ j : Fin n, v j * (q.1 : ℂ) ^ j.1) ≠ 0 := by
  intro v hv; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  let P : Polynomial ℂ := ∑ j : Fin n, Polynomial.C (v j) * Polynomial.X ^ j.1
  have hP_ne : P ≠ 0 := by
    intro h0; have hcoeff : P.coeff j₀.1 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single j₀] at hcoeff
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff; exact hj₀ hcoeff
    · intro j _ hjj₀; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.val_ne_of_ne hjj₀.symm)
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hR_fin : (((↑) : ℝ → ℂ) ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
    P.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
  obtain ⟨x, hxS, hxR⟩ :=
    ((Set.Ioo_infinite (by norm_num : (31 : ℝ) / 16 < 33 / 16)).sdiff hR_fin).nonempty
  refine ⟨(x, 1 / 2), ball_subset_waveguideDomain hp ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith [hxS.1], by linarith [hxS.2]⟩, by norm_num⟩
  · have hev : P.eval (x : ℂ) ≠ 0 := fun h ↦
      hxR (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h)))
    simpa only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using hev

private lemma integral_matrix_mulVec_row {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {n : ℕ} (K : Fin n → X → ℂ)
    (hint : ∀ j : Fin n, MeasureTheory.Integrable (K j) μ) (x : Fin n → ℂ) :
    (∑ j : Fin n, (∫ q, K j q ∂μ) * x j) = ∫ q, ∑ j : Fin n, x j * K j q ∂μ := by
  have hmul (j : Fin n) : (∫ q, K j q ∂μ) * x j = ∫ q, x j * K j q ∂μ := by
    rw [mul_comm, ← MeasureTheory.integral_const_mul]
  simp_rw [hmul]
  exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ (hint j).const_mul (x j)).symm

private lemma gramRow_mulVec_apply {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {n : ℕ} (g : X → ℂ) (f : Fin n → X → ℂ)
    (hint : ∀ j : Fin n, MeasureTheory.Integrable (fun q ↦ star (g q) * f j q) μ)
    (x : Fin n → ℂ) :
    (∑ j : Fin n, (∫ q, star (g q) * f j q ∂μ) * x j) =
      ∫ q, (∑ j : Fin n, x j • f j) q * star (g q) ∂μ := by
  rw [integral_matrix_mulVec_row _ hint x]; congr 1; ext q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise Galerkin assembly identity: multiplying `quadraticRobinPencil` of the assembled
Gram matrices by a coefficient vector `x` gives the weak residual of `u = ∑ j, x j • φ j` tested
against each basis function `φ i`. -/
theorem quadraticRobinPencil_galerkin_mulVec_apply {n : ℕ} (p : ℝ)
    {φ dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ} (hφ : ∀ i, Continuous (φ i))
    (hdφₓ : ∀ i, Continuous (dφₓ i)) (hdφᵧ : ∀ i, Continuous (dφᵧ i)) (lam : ℂ) (x : Fin n → ℂ)
    (i : Fin n) :
    (quadraticRobinPencil (waveguideStiffnessMatrix p dφₓ dφᵧ)
      (waveguideOutletMatrix φ) (waveguideMassMatrix p φ) lam *ᵥ x) i =
      waveguideWeakResidual p lam (∑ j, x j • φ j) (∑ j, x j • dφₓ j) (∑ j, x j • dφᵧ j)
        (φ i) (dφₓ i) (dφᵧ i) := by
  have hint_K (j : Fin n) := integrableOn_waveguide_of_cont p
    (((hdφₓ i).star.mul (hdφₓ j)).add ((hdφᵧ i).star.mul (hdφᵧ j)))
  have hK_row : (waveguideStiffnessMatrix p dφₓ dφᵧ *ᵥ x) i = ∫ q in waveguideDomain p,
      ((∑ j, x j • dφₓ j) q * star (dφₓ i q) + (∑ j, x j • dφᵧ j) q * star (dφᵧ i q)) := by
    simp only [Matrix.mulVec, dotProduct, waveguideStiffnessMatrix_apply]
    rw [integral_matrix_mulVec_row
      (fun j q ↦ star (dφₓ i q) * dφₓ j q + star (dφᵧ i q) * dφᵧ j q) hint_K x]
    congr 1; ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hC_row : (waveguideOutletMatrix φ *ᵥ x) i =
      ∫ y in Set.Ioo (0 : ℝ) 1, (∑ j, x j • φ j) (3, y) * star (φ i (3, y)) := by
    simp only [Matrix.mulVec, dotProduct, waveguideOutletMatrix_apply]
    rw [gramRow_mulVec_apply (fun y : ℝ ↦ φ i (3, y)) (fun j y ↦ φ j (3, y))
      (fun j ↦ integrableOn_outlet_of_cont (((hφ i).comp (continuous_const.prodMk
        continuous_id)).star.mul ((hφ j).comp (continuous_const.prodMk continuous_id)))) x]
    congr 1; ext y; simp only [Finset.sum_apply, Pi.smul_apply]
  have hM_row : (waveguideMassMatrix p φ *ᵥ x) i =
      ∫ q in waveguideDomain p, (∑ j, x j • φ j) q * star (φ i q) := by
    simp only [Matrix.mulVec, dotProduct, waveguideMassMatrix_apply]
    exact gramRow_mulVec_apply (φ i) φ
      (fun j ↦ integrableOn_waveguide_of_cont p ((hφ i).star.mul (hφ j))) x
  simp only [quadraticRobinPencil_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hK_row, hC_row, hM_row, waveguideWeakResidual_apply]

/-- A vector `x` solves `quadraticRobinPencil K C_out M lam *ᵥ x = 0` for the assembled FEM
matrices if and only if the Galerkin expansion `u = ∑ j, x j • φ j` has zero weak residual
against every basis function `φ i`. -/
theorem quadraticRobinPencil_mulVec_eq_zero_iff_weakResidual {n : ℕ} (p : ℝ)
    {φ dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (hdφₓ : ∀ i, Continuous (dφₓ i))
    (hdφᵧ : ∀ i, Continuous (dφᵧ i)) (lam : ℂ) (x : Fin n → ℂ) :
    quadraticRobinPencil (waveguideStiffnessMatrix p dφₓ dφᵧ)
        (waveguideOutletMatrix φ) (waveguideMassMatrix p φ) lam *ᵥ x = 0 ↔
      ∀ i : Fin n, waveguideWeakResidual p lam
        (∑ j, x j • φ j) (∑ j, x j • dφₓ j) (∑ j, x j • dφᵧ j) (φ i) (dφₓ i) (dφᵧ i) = 0 :=
  funext_iff.trans (forall_congr' fun i ↦ by
    rw [Pi.zero_apply, quadraticRobinPencil_galerkin_mulVec_apply p hφ hdφₓ hdφᵧ lam x i])

/-- Chained spectral half-plane theorem for the assembled Galerkin waveguide discretization: any
eigenvalue `lam` satisfies `lam.im ≤ 0` (`ex_article.tex:507`). -/
theorem waveguideGalerkin_eigenvalue_im_nonpos {n : ℕ} (p : ℝ)
    {φ dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (hdφₓ : ∀ i, Continuous (dφₓ i))
    (hdφᵧ : ∀ i, Continuous (dφᵧ i))
    (hli : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ q ∈ waveguideDomain p, (∑ j, v j * φ j q) ≠ 0)
    {lam : ℂ} {x : Fin n → ℂ} (hx : x ≠ 0)
    (heig : quadraticRobinPencil (waveguideStiffnessMatrix p dφₓ dφᵧ)
      (waveguideOutletMatrix φ) (waveguideMassMatrix p φ) lam *ᵥ x = 0) : lam.im ≤ 0 :=
  waveguide_eigenvalue_im_nonpos (waveguideStiffnessMatrix_isHermitian p dφₓ dφᵧ).eq
    (waveguideOutletMatrix_isHermitian φ).eq (waveguideMassMatrix_isHermitian p φ).eq hx
    (waveguideStiffnessMatrix_psd p hdφₓ hdφᵧ) (waveguideOutletMatrix_psd hφ)
    (waveguideMassMatrix_posDef p hφ hli) heig

/-- Chained strict lower-half-plane theorem for the assembled Galerkin waveguide discretization:
any nonzero eigenvalue `lam ≠ 0` whose eigenfunction `∑ j, x j • φ j` is nonzero somewhere on the
outlet `{3} × (0, 1)` satisfies `lam.im < 0` (`ex_article.tex:507`). -/
theorem waveguideGalerkin_eigenvalue_im_neg_of_outlet_nontrivial {n : ℕ} (p : ℝ)
    {φ dφₓ dφᵧ : Fin n → ℝ × ℝ → ℂ}
    (hφ : ∀ i, Continuous (φ i)) (hdφₓ : ∀ i, Continuous (dφₓ i))
    (hdφᵧ : ∀ i, Continuous (dφᵧ i))
    (hli : ∀ v : Fin n → ℂ, v ≠ 0 → ∃ q ∈ waveguideDomain p, (∑ j, v j * φ j q) ≠ 0)
    {lam : ℂ} {x : Fin n → ℂ} (hx : x ≠ 0) (hlam : lam ≠ 0)
    (hout : ∃ y ∈ Set.Ioo (0 : ℝ) 1, (∑ j, x j • φ j) (3, y) ≠ 0)
    (heig : quadraticRobinPencil (waveguideStiffnessMatrix p dφₓ dφᵧ)
      (waveguideOutletMatrix φ) (waveguideMassMatrix p φ) lam *ᵥ x = 0) : lam.im < 0 := by
  have hC_pos : 0 < (star x ⬝ᵥ (waveguideOutletMatrix φ *ᵥ x)).re := by
    rw [waveguideOutletMatrix_quadForm hφ x, Complex.ofReal_re]
    have hcont : Continuous (fun y : ℝ ↦ ∑ j : Fin n, x j * φ j (3, y)) :=
      continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((hφ j).comp (continuous_const.prodMk continuous_id))
    obtain ⟨y, hy, hne⟩ := hout
    exact setIntegral_norm_sq_pos isOpen_Ioo hcont
      (integrableOn_outlet_of_cont (hcont.norm.pow 2))
      ⟨y, hy, by simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hne⟩
  exact waveguide_eigenvalue_im_neg_of_outlet_pos
    (waveguideStiffnessMatrix_isHermitian p dφₓ dφᵧ).eq
    (waveguideOutletMatrix_isHermitian φ).eq (waveguideMassMatrix_isHermitian p φ).eq hx
    (waveguideStiffnessMatrix_psd p hdφₓ hdφᵧ) hC_pos
    (waveguideMassMatrix_posDef p hφ hli) hlam heig

/-! ### Example 3: Delayed control of a heat equation -/

/-- Space-time strong solution predicate for the delayed heat equation on
`(0, pi) × (0, ∞)` with homogeneous Dirichlet boundary conditions at `x = 0` and `x = pi`. -/
def IsDelayedHeatSolution (κ p : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ t ∈ Set.Ioi (0 : ℝ), u 0 t = 0 ∧ u Real.pi t = 0) ∧
  ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioi (0 : ℝ),
    DifferentiableAt ℝ (fun s ↦ u q.1 s) q.2 ∧ DifferentiableAt ℝ (fun y ↦ u y q.2) q.1 ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 ∧
    deriv (fun s ↦ u q.1 s) q.2 =
      (κ : ℂ) * deriv (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 -
        ((1 / 10 : ℂ) * u q.1 q.2 + (1 / 20 : ℂ) * u q.1 (q.2 - 1) + (p : ℂ) * u q.1 (q.2 - 2))

lemma isDelayedHeatSolution_def (κ p : ℝ) (u : ℝ → ℝ → ℂ) : IsDelayedHeatSolution κ p u ↔
    (∀ t ∈ Set.Ioi (0 : ℝ), u 0 t = 0 ∧ u Real.pi t = 0) ∧
    ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ u q.1 s) q.2 ∧ DifferentiableAt ℝ (fun y ↦ u y q.2) q.1 ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 ∧
      deriv (fun s ↦ u q.1 s) q.2 =
        (κ : ℂ) * deriv (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 -
          ((1 / 10 : ℂ) * u q.1 q.2 + (1 / 20 : ℂ) * u q.1 (q.2 - 1) +
            (p : ℂ) * u q.1 (q.2 - 2)) := Iff.rfl

@[simp, grind =]
lemma isDelayedHeatSolution_iff (κ p : ℝ) (u : ℝ → ℝ → ℂ) : IsDelayedHeatSolution κ p u ↔
    (∀ t ∈ Set.Ioi (0 : ℝ), u 0 t = 0 ∧ u Real.pi t = 0) ∧
    ∀ q ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioi (0 : ℝ),
      DifferentiableAt ℝ (fun s ↦ u q.1 s) q.2 ∧ DifferentiableAt ℝ (fun y ↦ u y q.2) q.1 ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 ∧
      deriv (fun s ↦ u q.1 s) q.2 =
        (κ : ℂ) * deriv (fun y ↦ deriv (fun r ↦ u r q.2) y) q.1 -
          ((1 / 10 : ℂ) * u q.1 q.2 + (1 / 20 : ℂ) * u q.1 (q.2 - 1) +
            (p : ℂ) * u q.1 (q.2 - 2)) := Iff.rfl

/-- The continuous frequency-domain dispersion function for the `k`-th Fourier sine mode of the
delayed heat equation. -/
def heatDelayDispersion (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) : ℂ :=
  lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
    (p : ℂ) * Complex.exp (-2 * lam) + ((κ * (k : ℝ) ^ 2 : ℝ) : ℂ)

lemma heatDelayDispersion_def (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) : heatDelayDispersion κ k lam p =
    lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
      (p : ℂ) * Complex.exp (-2 * lam) + ((κ * (k : ℝ) ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma heatDelayDispersion_apply (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) :
    heatDelayDispersion κ k lam p = lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
      (p : ℂ) * Complex.exp (-2 * lam) + ((κ * (k : ℝ) ^ 2 : ℝ) : ℂ) := rfl

/-- `heatDelayDispersion κ k · p` is entire in `lam`. -/
theorem differentiable_heatDelayDispersion (κ : ℝ) (k : ℕ) (p : ℝ) :
    Differentiable ℂ (fun lam ↦ heatDelayDispersion κ k lam p) := by
  simp only [heatDelayDispersion_apply]
  exact (((differentiable_id.add (differentiable_const _)).add
    ((differentiable_const _).mul (Complex.differentiable_exp.comp differentiable_id.neg))).add
      ((differentiable_const _).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id)))).add
    (differentiable_const _)

/-- Equivalence between solving the delayed heat PDE `\label{eq:heat}` with the Fourier sine
ansatz `sin(k * x) * exp(lam * t)` (`1 ≤ k`) and vanishing of `heatDelayDispersion κ k lam p`. -/
theorem delayedHeat_sine_ansatz_iff {κ p : ℝ} {k : ℕ} (hk : 1 ≤ k) (lam : ℂ) :
    IsDelayedHeatSolution κ p
        (fun x t ↦ (Real.sin ((k : ℝ) * x) : ℂ) * Complex.exp (lam * (t : ℂ))) ↔
      heatDelayDispersion κ k lam p = 0 := by
  let u : ℝ → ℝ → ℂ := fun x t ↦ (Real.sin ((k : ℝ) * x) : ℂ) * Complex.exp (lam * (t : ℂ))
  have ht (x t : ℝ) : HasDerivAt (fun s : ℝ ↦ u x s) (lam * u x t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul lam
    convert (hlin.cexp.const_mul (Real.sin ((k : ℝ) * x) : ℂ)) using 1; simp only [u]; ring
  have hlin_x (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  have hx1 (x t : ℝ) : HasDerivAt (fun y : ℝ ↦ u y t)
      (((k : ℂ) * (Real.cos ((k : ℝ) * x) : ℂ)) * Complex.exp (lam * (t : ℂ))) x := by
    convert ((hlin_x x).sin.ofReal_comp.mul_const (Complex.exp (lam * (t : ℂ)))) using 1
    push_cast; ring
  have hx2 (x t : ℝ) :
      HasDerivAt (fun y : ℝ ↦ deriv (fun r : ℝ ↦ u r t) y) (-(k : ℂ) ^ 2 * u x t) x := by
    have h2 : HasDerivAt
        (fun y : ℝ ↦ ((k : ℂ) * (Real.cos ((k : ℝ) * y) : ℂ)) * Complex.exp (lam * (t : ℂ)))
        (-(k : ℂ) ^ 2 * u x t) x := by
      convert (((hlin_x x).cos.ofReal_comp.const_mul (k : ℂ)).mul_const
        (Complex.exp (lam * (t : ℂ)))) using 1
      simp only [u]; push_cast; ring
    rwa [show (fun y : ℝ ↦ deriv (fun r : ℝ ↦ u r t) y) = _ from funext fun y ↦ (hx1 y t).deriv]
  have halg (x t : ℝ) : deriv (fun s : ℝ ↦ u x s) t -
      ((κ : ℂ) * deriv (fun y : ℝ ↦ deriv (fun r : ℝ ↦ u r t) y) x -
        ((1 / 10 : ℂ) * u x t + (1 / 20 : ℂ) * u x (t - 1) + (p : ℂ) * u x (t - 2))) =
      heatDelayDispersion κ k lam p * u x t := by
    have hs1 : u x (t - 1) = Complex.exp (-lam) * u x t := by
      simp only [u, show lam * ((t - 1 : ℝ) : ℂ) = -lam + lam * (t : ℂ) by push_cast; ring,
        Complex.exp_add]; ring
    have hs2 : u x (t - 2) = Complex.exp (-2 * lam) * u x t := by
      simp only [u, show lam * ((t - 2 : ℝ) : ℂ) = -2 * lam + lam * (t : ℂ) by push_cast; ring,
        Complex.exp_add]; ring
    rw [(ht x t).deriv, (hx2 x t).deriv, hs1, hs2, heatDelayDispersion_apply]; push_cast; ring
  constructor
  · intro hsol
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    let x₀ : ℝ := Real.pi / (2 * (k : ℝ))
    have hx₀_mem : (x₀, (1 : ℝ)) ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioi (0 : ℝ) :=
      ⟨⟨div_pos Real.pi_pos (by linarith), div_lt_self Real.pi_pos (by linarith)⟩, zero_lt_one⟩
    have hmul0 : heatDelayDispersion κ k lam p * u x₀ 1 = 0 := by
      rw [← halg x₀ 1, (hsol.2 (x₀, 1) hx₀_mem).2.2.2, sub_self]
    have hk_arg : (k : ℝ) * x₀ = Real.pi / 2 := by
      dsimp [x₀]; rw [← mul_div_assoc, mul_comm (2 : ℝ) _, mul_div_mul_left _ _ hk_pos.ne']
    have hu_ne : u x₀ 1 ≠ 0 := by
      simpa only [u, hk_arg, Real.sin_pi_div_two, Complex.ofReal_one, one_mul] using
        Complex.exp_ne_zero _
    exact (mul_eq_zero.mp hmul0).resolve_right hu_ne
  · intro hdisp
    refine ⟨fun t _ ↦ by simp [Real.sin_nat_mul_pi], fun q _ ↦ ?_⟩
    exact ⟨(ht q.1 q.2).differentiableAt, (hx1 q.1 q.2).differentiableAt,
      (hx2 q.1 q.2).differentiableAt, sub_eq_zero.mp (by rw [halg q.1 q.2, hdisp, zero_mul])⟩

/-- Centered finite-difference 1D Dirichlet Laplacian stiffness matrix of size `m × m` with `2`
on the main diagonal and `-1` on the first sub- and super-diagonals. -/
def tridiagLaplacian (m : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦
  if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

lemma tridiagLaplacian_def (m : ℕ) : tridiagLaplacian m = Matrix.of fun i j ↦
    if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

@[simp, grind =]
lemma tridiagLaplacian_apply (m : ℕ) (i j : Fin m) : tridiagLaplacian m i j =
    if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := rfl

/-- `tridiagLaplacian m` is Hermitian. -/
theorem tridiagLaplacian_isHermitian (m : ℕ) : (tridiagLaplacian m).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, tridiagLaplacian_apply]; split_ifs <;> simp_all

/-- The parametric nonlinear matrix pencil of size `(M - 1) × (M - 1)` for the spatially
discretized delayed heat equation. -/
def delayedHeatPencil (M : ℕ) (κ : ℝ) (lam : ℂ) (p : ℝ) :
    Matrix (Fin (M - 1)) (Fin (M - 1)) ℂ :=
  ((κ * ((M : ℝ) / Real.pi) ^ 2 : ℝ) : ℂ) • tridiagLaplacian (M - 1) +
    (lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
      (p : ℂ) * Complex.exp (-2 * lam)) • 1

lemma delayedHeatPencil_def (M : ℕ) (κ : ℝ) (lam : ℂ) (p : ℝ) : delayedHeatPencil M κ lam p =
    ((κ * ((M : ℝ) / Real.pi) ^ 2 : ℝ) : ℂ) • tridiagLaplacian (M - 1) +
      (lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
        (p : ℂ) * Complex.exp (-2 * lam)) • 1 := rfl

@[simp, grind =]
lemma delayedHeatPencil_apply (M : ℕ) (κ : ℝ) (lam : ℂ) (p : ℝ) (i j : Fin (M - 1)) :
    delayedHeatPencil M κ lam p i j =
      ((κ * ((M : ℝ) / Real.pi) ^ 2 : ℝ) : ℂ) * tridiagLaplacian (M - 1) i j +
        (lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) +
          (p : ℂ) * Complex.exp (-2 * lam)) * (1 : Matrix (Fin (M - 1)) (Fin (M - 1)) ℂ) i j :=
  rfl

/-- `delayedHeatPencil M κ` is entire in `lam` across all `p : ℝ`. -/
theorem isParametricHolomorphicOn_delayedHeatPencil (M : ℕ) (κ : ℝ) :
    IsParametricHolomorphicOn (delayedHeatPencil M κ) Set.univ Set.univ := by
  rw [isParametricHolomorphicOn_iff]; intro p _ i j; simp only [delayedHeatPencil_apply]
  refine ((differentiableOn_const _).mul (differentiableOn_const _)).add ?_
  exact ((((differentiableOn_id.add (differentiableOn_const _)).add ((differentiableOn_const _).mul
    (Complex.differentiable_exp.differentiableOn.comp differentiableOn_id.neg
      (Set.mapsTo_univ _ _)))).add ((differentiableOn_const _).mul
    (Complex.differentiable_exp.differentiableOn.comp ((differentiableOn_const _).mul
      differentiableOn_id) (Set.mapsTo_univ _ _)))).mul (differentiableOn_const _))

/-- The `k`-th discrete Dirichlet sine mode `j ↦ sin((j + 1) * k * pi / M)` on `Fin (M - 1)`. -/
def discreteSineMode (M k : ℕ) (j : Fin (M - 1)) : ℂ :=
  (Real.sin (((j.1 + 1 : ℝ) * (k : ℝ) * Real.pi) / (M : ℝ)) : ℂ)

lemma discreteSineMode_def (M k : ℕ) (j : Fin (M - 1)) : discreteSineMode M k j =
    (Real.sin (((j.1 + 1 : ℝ) * (k : ℝ) * Real.pi) / (M : ℝ)) : ℂ) := rfl

@[simp, grind =]
lemma discreteSineMode_apply (M k : ℕ) (j : Fin (M - 1)) : discreteSineMode M k j =
    (Real.sin (((j.1 + 1 : ℝ) * (k : ℝ) * Real.pi) / (M : ℝ)) : ℂ) := rfl

/-- The discrete dispersion relation associated with the `k`-th discrete sine mode of
`delayedHeatPencil M κ`. -/
def discreteHeatDispersion (M : ℕ) (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) : ℂ :=
  lam + (1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.exp (-lam) + (p : ℂ) * Complex.exp (-2 * lam) +
    ((κ * ((M : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos ((k : ℝ) * Real.pi / (M : ℝ))) : ℝ) : ℂ)

lemma discreteHeatDispersion_def (M : ℕ) (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) :
    discreteHeatDispersion M κ k lam p = lam + (1 / 10 : ℂ) +
      (1 / 20 : ℂ) * Complex.exp (-lam) + (p : ℂ) * Complex.exp (-2 * lam) +
      ((κ * ((M : ℝ) / Real.pi) ^ 2 *
        (2 - 2 * Real.cos ((k : ℝ) * Real.pi / (M : ℝ))) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma discreteHeatDispersion_apply (M : ℕ) (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) :
    discreteHeatDispersion M κ k lam p = lam + (1 / 10 : ℂ) +
      (1 / 20 : ℂ) * Complex.exp (-lam) + (p : ℂ) * Complex.exp (-2 * lam) +
      ((κ * ((M : ℝ) / Real.pi) ^ 2 *
        (2 - 2 * Real.cos ((k : ℝ) * Real.pi / (M : ℝ))) : ℝ) : ℂ) := rfl

/-- For `1 ≤ k` and `k < M`, the `k`-th discrete sine mode `discreteSineMode M k` is nonzero. -/
theorem discreteSineMode_ne_zero {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k < M) :
    discreteSineMode M k ≠ 0 := by
  intro hzero; have hM2 : 2 ≤ M := by omega
  let j₀ : Fin (M - 1) := ⟨0, by omega⟩
  have h0 := congrFun hzero j₀
  simp only [discreteSineMode_apply, j₀, Nat.cast_zero, zero_add, one_mul, Pi.zero_apply,
    Complex.ofReal_eq_zero] at h0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hklt : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hkM
  have harg_lt : (k : ℝ) * Real.pi / (M : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hMpos]; nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hkpos Real.pi_pos) hMpos) harg_lt).ne' h0

private lemma tridiagLaplacian_mulVec_apply {m : ℕ} (v : Fin m → ℂ) (i : Fin m) :
    (tridiagLaplacian m *ᵥ v) i = 2 * v i - (if h0 : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) -
      (if h1 : i.1 + 1 < m then v ⟨i.1 + 1, h1⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, tridiagLaplacian_apply]
  have hterm (j : Fin m) :
      (if i.1 = j.1 then (2 : ℂ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) * v j =
        (if j = i then 2 * v i else 0) +
          (if 0 < i.1 then (if j.1 = i.1 - 1 then -v j else 0) else 0) +
          (if j.1 = i.1 + 1 then -v j else 0) := by
    rcases eq_or_ne j i with rfl | hji
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun (h : j.1 = j.1 + 1) ↦ absurd h (by omega)]
      split_ifs with h0 hsub <;> [exact absurd hsub (by omega); ring; ring]
    · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h.symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      by_cases hleft : j.1 + 1 = i.1
      · have h0 : 0 < i.1 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hleft) h,
          ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j.1 = i.1 - 1) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        ring
      · by_cases hright : i.1 + 1 = j.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hright) h,
            ite_eq_left_iff.mpr fun h ↦ absurd hright.symm h]
          split_ifs with h0 hsub <;> [omega; ring; ring]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto), zero_mul,
            ite_eq_right_iff.mpr fun (h : j.1 = i.1 + 1) ↦ absurd h.symm hright]
          split_ifs with h0 hsub <;> [omega; ring; ring]
  have hs_idx (k : ℕ) : (∑ j : Fin m, if j.1 = k then -v j else 0) =
      if hk : k < m then -v ⟨k, hk⟩ else 0 := by
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.2) hk
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs0 : (∑ j : Fin m, if j = i then 2 * v i else 0) = 2 * v i := by simp
  have hs1 : (∑ j : Fin m, if 0 < i.1 then if j.1 = i.1 - 1 then -v j else 0 else 0) =
      if h0 : 0 < i.1 then -v ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases h0 : 0 < i.1
    · rw [dite_eq_left h0, Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
        hs_idx (i.1 - 1), dite_eq_left (by omega)]
    · rw [dite_eq_right h0]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h h0
  rw [hs0, hs1, hs_idx (i.1 + 1)]; split_ifs <;> ring

private lemma real_sin_second_diff (n : ℕ) (θ : ℝ) :
    2 * Real.sin (((n + 1 : ℕ) : ℝ) * θ) - Real.sin ((n : ℝ) * θ) -
        Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
      (2 - 2 * Real.cos θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  have h1 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  have h2 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]; ring

/-- `discreteSineMode M k` is an exact eigenvector of `tridiagLaplacian (M - 1)` with
eigenvalue `2 - 2 * cos(k * pi / M)`. -/
theorem tridiagLaplacian_mulVec_discreteSineMode (M k : ℕ) :
    tridiagLaplacian (M - 1) *ᵥ discreteSineMode M k =
      (((2 - 2 * Real.cos ((k : ℝ) * Real.pi / (M : ℝ)) : ℝ) : ℂ)) • discreteSineMode M k := by
  ext i; rw [tridiagLaplacian_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  let θ : ℝ := (k : ℝ) * Real.pi / (M : ℝ)
  have hleft : (if h0 : 0 < i.1 then discreteSineMode M k ⟨i.1 - 1, by omega⟩ else 0) =
      (Real.sin ((i.1 : ℝ) * θ) : ℂ) := by
    split_ifs with h0
    · simp only [discreteSineMode_apply, θ, Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
      ring_nf
    · simp [show i.1 = 0 by omega]
  have hright : (if h1 : i.1 + 1 < M - 1 then discreteSineMode M k ⟨i.1 + 1, h1⟩ else 0) =
      (Real.sin (((i.1 + 2 : ℕ) : ℝ) * θ) : ℂ) := by
    split_ifs with h1
    · simp only [discreteSineMode_apply, θ]; push_cast; ring_nf
    · have hiM : i.1 + 2 = M := by omega
      have harg : (((i.1 + 2 : ℕ) : ℝ) * θ) = (k : ℝ) * Real.pi := by
        rw [hiM]; dsimp [θ]; field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (by omega : M ≠ 0)]
      rw [harg, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have hmid : discreteSineMode M k i = (Real.sin (((i.1 + 1 : ℕ) : ℝ) * θ) : ℂ) := by
    simp only [discreteSineMode_apply, θ]; push_cast; ring_nf
  rw [hleft, hright, hmid]; exact_mod_cast real_sin_second_diff i.1 θ

/-- Action of `delayedHeatPencil M κ lam p` on `discreteSineMode M k`. -/
theorem delayedHeatPencil_mulVec_discreteSineMode (M k : ℕ) (κ : ℝ) (lam : ℂ) (p : ℝ) :
    delayedHeatPencil M κ lam p *ᵥ discreteSineMode M k =
      discreteHeatDispersion M κ k lam p • discreteSineMode M k := by
  rw [delayedHeatPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, tridiagLaplacian_mulVec_discreteSineMode, smul_smul, ← add_smul]
  congr 1; simp only [discreteHeatDispersion_apply]; push_cast; ring

/-- Any root `lam` of `discreteHeatDispersion M κ k lam p = 0` with `1 ≤ k` and `k < M` is a
parametric eigenvalue of `delayedHeatPencil M κ` at parameter `p`. -/
theorem isParametricEigenvalue_delayedHeatPencil_of_dispersion_eq_zero {M k : ℕ}
    (hk1 : 1 ≤ k) (hkM : k < M) (κ : ℝ) (lam : ℂ) (p : ℝ)
    (hdisp : discreteHeatDispersion M κ k lam p = 0) :
    IsParametricEigenvalue (delayedHeatPencil M κ) p lam := by
  refine ⟨discreteSineMode M k, discreteSineMode_ne_zero hk1 hkM, ?_⟩
  rw [delayedHeatPencil_mulVec_discreteSineMode, hdisp, zero_smul]

/-- Finite-difference dispersion convergence: as the spatial mesh size `M → ∞`, the discrete
dispersion `discreteHeatDispersion M κ k lam p` converges to `heatDelayDispersion κ k lam p`
(`ex_article.tex:543-551`). -/
theorem tendsto_discreteHeatDispersion (κ : ℝ) (k : ℕ) (lam : ℂ) (p : ℝ) :
    Filter.Tendsto (fun M : ℕ ↦ discreteHeatDispersion M κ k lam p)
      Filter.atTop (nhds (heatDelayDispersion κ k lam p)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show (fun M : ℕ ↦ discreteHeatDispersion M κ 0 lam p) =
        fun _ ↦ heatDelayDispersion κ 0 lam p from funext fun _ ↦ by simp]
    exact tendsto_const_nhds
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    let θ : ℕ → ℝ := fun M ↦ (k : ℝ) * Real.pi / (2 * (M : ℝ))
    have hθ_lim : Filter.Tendsto θ Filter.atTop (nhds 0) := by
      have hdiv := tendsto_const_div_atTop_nhds_zero_nat ((k : ℝ) * Real.pi / 2)
      rwa [show (fun M : ℕ ↦ ((k : ℝ) * Real.pi / 2) / (M : ℝ)) = θ from
        funext fun M ↦ by dsimp [θ]; rw [div_div]] at hdiv
    have hθ_ne : ∀ᶠ M in Filter.atTop, θ M ∈ ({0}ᶜ : Set ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, θ, div_eq_zero_iff, mul_eq_zero, not_or]
      exact ⟨⟨hk_ne, Real.pi_ne_zero⟩, ⟨two_ne_zero, hM_ne⟩⟩
    have hsinc : Filter.Tendsto (fun M : ℕ ↦ Real.sin (θ M) / θ M) Filter.atTop (nhds 1) :=
      Real.tendsto_sin_div_nhdsNE_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within θ hθ_lim hθ_ne)
    have hlim_real : Filter.Tendsto
        (fun M : ℕ ↦ κ * ((k : ℝ) ^ 2 * (Real.sin (θ M) / θ M) ^ 2)) Filter.atTop
        (nhds (κ * (k : ℝ) ^ 2)) := by
      simpa using ((hsinc.pow 2).const_mul ((k : ℝ) ^ 2)).const_mul κ
    have heq : ∀ᶠ M in Filter.atTop, κ * ((k : ℝ) ^ 2 * (Real.sin (θ M) / θ M) ^ 2) =
        κ * ((M : ℝ) / Real.pi) ^ 2 * (2 - 2 * Real.cos ((k : ℝ) * Real.pi / (M : ℝ))) := by
      refine Filter.Eventually.of_forall fun M ↦ ?_
      have h2θ : (k : ℝ) * Real.pi / (M : ℝ) = 2 * θ M := by
        dsimp [θ]
        calc (k : ℝ) * Real.pi / (M : ℝ)
            = (2 * (2 : ℝ)⁻¹) * ((k : ℝ) * Real.pi * (M : ℝ)⁻¹) := by
                rw [mul_inv_cancel₀ two_ne_zero, one_mul, ← div_eq_mul_inv]
          _ = 2 * ((k : ℝ) * Real.pi / (2 * (M : ℝ))) := by rw [div_eq_mul_inv, mul_inv_rev]; ring
      have hcos : 2 - 2 * Real.cos (2 * θ M) = 4 * Real.sin (θ M) ^ 2 := by
        have h := Real.sin_sq_eq_half_sub (θ M); linarith
      have hθ_inv : (θ M)⁻¹ = 2 * (M : ℝ) * (Real.pi⁻¹ * (k : ℝ)⁻¹) := by
        dsimp [θ]; rw [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_rev]
      rw [h2θ, hcos, div_eq_mul_inv, hθ_inv]
      calc κ * ((k : ℝ) ^ 2 * (Real.sin (θ M) * (2 * (M : ℝ) * (Real.pi⁻¹ * (k : ℝ)⁻¹))) ^ 2)
          = κ * (((k : ℝ) * (k : ℝ)⁻¹) ^ 2 * ((M : ℝ) * Real.pi⁻¹) ^ 2 *
              (4 * Real.sin (θ M) ^ 2)) := by ring
        _ = κ * ((M : ℝ) / Real.pi) ^ 2 * (4 * Real.sin (θ M) ^ 2) := by
              rw [mul_inv_cancel₀ hk_ne, one_pow, one_mul, ← div_eq_mul_inv]; ring
    simp only [discreteHeatDispersion_apply, heatDelayDispersion_apply]
    exact tendsto_const_nhds.add (hlim_real.congr' heq).ofReal

/-! ### Example 4: Parametric radio-frequency gun cavity -/

/-- The parametric nonlinear matrix pencil
`A₀ + p^2 * lam • A₁ + (i * p) • (sqrt(lam) • A₂ + sqrt(lam - alpha^2) • A₃)`
modelling the 3D radio-frequency gun cavity. -/
def rfGunPencil {n : ℕ} (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (lam : ℂ) (p : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A₀ + ((p ^ 2 : ℝ) : ℂ) • (lam • A₁) + (Complex.I * (p : ℂ)) •
    (Complex.sqrt lam • A₂ + Complex.sqrt (lam - ((α ^ 2 : ℝ) : ℂ)) • A₃)

lemma rfGunPencil_def {n : ℕ} (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (lam : ℂ) (p : ℝ) : rfGunPencil A₀ A₁ A₂ A₃ α lam p = A₀ + ((p ^ 2 : ℝ) : ℂ) • (lam • A₁) +
      (Complex.I * (p : ℂ)) •
        (Complex.sqrt lam • A₂ + Complex.sqrt (lam - ((α ^ 2 : ℝ) : ℂ)) • A₃) := rfl

@[simp, grind =]
lemma rfGunPencil_apply {n : ℕ} (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (lam : ℂ) (p : ℝ) (i j : Fin n) : rfGunPencil A₀ A₁ A₂ A₃ α lam p i j =
      A₀ i j + ((p ^ 2 : ℝ) : ℂ) * (lam * A₁ i j) + (Complex.I * (p : ℂ)) *
        (Complex.sqrt lam * A₂ i j + Complex.sqrt (lam - ((α ^ 2 : ℝ) : ℂ)) * A₃ i j) := rfl

/-- The slit-plane holomorphy domain `{z : ℂ | z ∈ slitPlane ∧ z - alpha^2 ∈ slitPlane}` for
`rfGunPencil`. -/
def rfGunSlitDomain (α : ℝ) : Set ℂ :=
  {z : ℂ | z ∈ Complex.slitPlane ∧ z - ((α ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane}

lemma rfGunSlitDomain_def (α : ℝ) : rfGunSlitDomain α =
    {z : ℂ | z ∈ Complex.slitPlane ∧ z - ((α ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane} := rfl

@[simp, grind =]
lemma mem_rfGunSlitDomain_iff (α : ℝ) (z : ℂ) : z ∈ rfGunSlitDomain α ↔
    z ∈ Complex.slitPlane ∧ z - ((α ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Iff.rfl

/-- `rfGunSlitDomain α` is an open subset of `ℂ`. -/
theorem isOpen_rfGunSlitDomain (α : ℝ) : IsOpen (rfGunSlitDomain α) :=
  Complex.isOpen_slitPlane.inter
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))

/-- For any `α : ℝ`, `rfGunPencil A₀ A₁ A₂ A₃ α` is holomorphic in `lam` on
`rfGunSlitDomain α` across all `p : ℝ`. -/
theorem isParametricHolomorphicOn_rfGunPencil {n : ℕ}
    (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ) (α : ℝ) :
    IsParametricHolomorphicOn (rfGunPencil A₀ A₁ A₂ A₃ α) (rfGunSlitDomain α) Set.univ := by
  rw [isParametricHolomorphicOn_iff]; intro p _ i j z hz
  simp only [mem_rfGunSlitDomain_iff] at hz
  have hsqrt1 : DifferentiableAt ℂ Complex.sqrt z := Complex.differentiableAt_sqrt hz.1
  have hsqrt2 : DifferentiableAt ℂ (fun w ↦ Complex.sqrt (w - ((α ^ 2 : ℝ) : ℂ))) z :=
    (Complex.differentiableAt_sqrt hz.2).comp z (differentiableAt_id.sub (differentiableAt_const _))
  exact (((differentiableAt_const _).add
    ((differentiableAt_const _).mul (differentiableAt_id.mul (differentiableAt_const _)))).add
    ((differentiableAt_const _).mul ((hsqrt1.mul (differentiableAt_const _)).add
      (hsqrt2.mul (differentiableAt_const _))))).differentiableWithinAt

/-- The RF gun cutoff constant `α = 108.8774` (`ex_article.tex:599`). -/
def rfGunAlpha : ℝ := 1088774 / 10000

lemma rfGunAlpha_def : rfGunAlpha = 1088774 / 10000 := rfl

@[simp, grind =]
lemma rfGunAlpha_apply : rfGunAlpha = 1088774 / 10000 := rfl

/-- `rfGunAlpha ^ 2 < 15000`, so the branch point `rfGunAlpha ^ 2` lies strictly to the left of
the closed contour disk `Metric.closedBall (30000 : ℂ) 15000` (`ex_article.tex:601`). -/
theorem rfGunAlpha_sq_lt_15000 : rfGunAlpha ^ 2 < 15000 := by rw [rfGunAlpha_apply]; norm_num

/-- Every `z` in the closed contour disk `Metric.closedBall (30000 : ℂ) 15000` satisfies
`0 < z.re - rfGunAlpha ^ 2`. -/
theorem rfGun_closedBall_re_sub_alpha_sq_pos {z : ℂ}
    (hz : z ∈ Metric.closedBall (30000 : ℂ) 15000) : 0 < z.re - rfGunAlpha ^ 2 := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have hlow : -15000 ≤ z.re - 30000 := by
    simpa using (abs_le.mp ((Complex.abs_re_le_norm (z - 30000)).trans hz)).1
  linarith [rfGunAlpha_sq_lt_15000]

/-- The closed contour disk `Metric.closedBall (30000 : ℂ) 15000` is contained in
`rfGunSlitDomain rfGunAlpha`. -/
theorem rfGun_closedBall_subset_slitDomain :
    Metric.closedBall (30000 : ℂ) 15000 ⊆ rfGunSlitDomain rfGunAlpha := by
  intro z hz
  have hpos : 0 < z.re - rfGunAlpha ^ 2 := rfGun_closedBall_re_sub_alpha_sq_pos hz
  have hα : 0 ≤ rfGunAlpha ^ 2 := sq_nonneg rfGunAlpha
  simp only [mem_rfGunSlitDomain_iff, Complex.mem_slitPlane_iff, Complex.sub_re, Complex.ofReal_re]
  exact ⟨Or.inl (by linarith), Or.inl hpos⟩

/-- For `α = 108.8774`, `rfGunPencil` is parametrically holomorphic on an open neighborhood of
the closed contour disk `Metric.closedBall (30000 : ℂ) 15000` (`ex_article.tex:601`). -/
theorem isParametricHolomorphicOn_rfGunPencil_nhd_closedBall {n : ℕ}
    (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall (30000 : ℂ) 15000 ⊆ U ∧
      IsParametricHolomorphicOn (rfGunPencil A₀ A₁ A₂ A₃ rfGunAlpha) U Set.univ :=
  ⟨rfGunSlitDomain rfGunAlpha, isOpen_rfGunSlitDomain rfGunAlpha,
    rfGun_closedBall_subset_slitDomain,
    isParametricHolomorphicOn_rfGunPencil A₀ A₁ A₂ A₃ rfGunAlpha⟩

end Papers.arxiv_2308_05335
