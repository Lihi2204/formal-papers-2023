module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Probability.Decision.OnlineRegret.OnlineToBatch
public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.EssSup
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Local Norms in Exp-Concave Statistical Learning

This module introduces the mathematical definitions and foundational API lemmas for Puchkin and
Zhivotovskiy (2023), *Exploring Local Norms in Exp-concave Statistical Learning*
(`arXiv:2302.10726v2`, COLT 2023):

* Positive-semidefinite matrix-induced quadratic forms and seminorms `psdSeminormSq` and
  `psdSeminorm` ($\|w\|_{\mathsf{H}} = \sqrt{w^\top \mathsf{H} w}$), together with Loewner-order
  monotonicity and Euclidean spectral-norm upper bounds.
* Population and empirical risk functionals (`populationRisk`, `empiricalRisk`) and their
  minimizer predicates (`IsPopMinimizer`, `IsERM`).
* Strong convexity with respect to a matrix-induced seminorm (`StrongConvexWithSeminorm`),
  $\alpha$-exponential concavity (`ExpConcaveOn`), and local seminorm shells `localBall`
  ($\mathcal{W}[a, b] = \{w \in \mathcal{W} : a \le \|w - w^*\|_{\mathsf{H}} \le b\}$).
* Empirical Rademacher multiplier averages and localized / shifted suprema
  (`rademacherMultiplierAvg`, `localRademacherSup`, `offsetRademacherSup`, `localEssSupBound`).
* The main geometric local-norm condition (`HasLocalNormCondition`, Assumption `as:sc`) and the
  classical Euclidean strongly convex Lipschitz condition (`StrongConvexLipCondition`).

## Main declarations

* `Papers.arxiv_2302_10726.psdSeminormSq`, `Papers.arxiv_2302_10726.psdSeminorm`:
  squared and unsquared seminorms induced by a real square matrix `H`.
* `Papers.arxiv_2302_10726.empiricalRisk`, `Papers.arxiv_2302_10726.IsPopMinimizer`,
  `Papers.arxiv_2302_10726.IsERM`: empirical risk $P_n f(w, Z)$ and population / empirical
  risk minimizer predicates.
* `Papers.arxiv_2302_10726.StrongConvexWithSeminorm`, `Papers.arxiv_2302_10726.ExpConcaveOn`,
  `Papers.arxiv_2302_10726.localBall`: seminorm strong convexity, exp-concavity, and local
  seminorm balls $\mathcal{W}[a, b]$.
* `Papers.arxiv_2302_10726.rademacherMultiplierAvg`,
  `Papers.arxiv_2302_10726.localRademacherSup`,
  `Papers.arxiv_2302_10726.offsetRademacherSup`,
  `Papers.arxiv_2302_10726.localEssSupBound`: empirical multiplier process and shifted / local
  suprema.
* `Papers.arxiv_2302_10726.HasLocalNormCondition`: Assumption `as:sc` on a loss function
  $f : \mathbb{R}^d \to \mathcal{Z} \to \mathbb{R}$ over a reference set $\mathcal{W}$.
* `Papers.arxiv_2302_10726.StrongConvexLipCondition`: Euclidean $\sigma$-strong convexity and
  $L$-Lipschitz continuity condition used in Corollary `co:strongly_convex`.

## Source correspondence

* `main.tex`:
  - : `IsPopMinimizer`.
  - , : `empiricalRisk`, `IsERM`.
  - Section 1 Notation (`\|w\|_\A = \sqrt{w^\top \A w}`): `psdSeminormSq`, `psdSeminorm`.
  - , : `StrongConvexWithSeminorm`, `HasLocalNormCondition`.
  - : `ExpConcaveOn`.
  - : `StrongConvexLipCondition`.
  - Section 3 (`\W[a, b]`, , ,
    ): `localBall`, `rademacherMultiplierAvg`, `localRademacherSup`,
    `offsetRademacherSup`, `localEssSupBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Matrix-Induced Quadratic Forms and Seminorms -/

section Seminorms

variable {d : ℕ}

/-- The quadratic form `wᵀ H w` on `EuclideanSpace ℝ (Fin d)` induced by a real `d × d` matrix
`H`, written in coordinates as `∑ i, ∑ j, w i * H i j * w j`. -/
noncomputable def psdSeminormSq (H : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, w i * H i j * w j

/-- Definitional expansion of `psdSeminormSq`. -/
theorem psdSeminormSq_def (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H w = ∑ i : Fin d, ∑ j : Fin d, w i * H i j * w j := rfl

/-- Evaluation of `psdSeminormSq`. -/
theorem psdSeminormSq_apply (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H w = ∑ i : Fin d, ∑ j : Fin d, w i * H i j * w j := rfl

/-- Expression of `psdSeminormSq H w` via `Matrix.mulVec` and `dotProduct`. -/
theorem psdSeminormSq_eq_dotProduct_mulVec (H : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H w = star w.ofLp ⬝ᵥ H.mulVec w.ofLp := by
  simp only [psdSeminormSq_apply, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Expression of `psdSeminormSq H w` as the Hilbert inner product `⟪w, H.toEuclideanLin w⟫`. -/
theorem psdSeminormSq_eq_inner_toEuclideanLin (H : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H w = @inner ℝ (EuclideanSpace ℝ (Fin d)) _ w (Matrix.toEuclideanLin H w) := by
  rw [psdSeminormSq_eq_dotProduct_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial]
  exact dotProduct_comm _ _

/-- For a positive-semidefinite matrix `H`, `psdSeminormSq H w` equals
`‖(CFC.sqrt H).toEuclideanLin w‖ ^ 2`. -/
theorem psdSeminormSq_eq_norm_cfc_sqrt_sq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H w = ‖Matrix.toEuclideanLin (CFC.sqrt H) w‖ ^ 2 := by
  have hsqrt_nn : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ CFC.sqrt H := CFC.sqrt_nonneg H
  have hsqrt_psd : (CFC.sqrt H).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hsqrt_nn
  have hsq : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hsym : (CFC.sqrt H).transpose = CFC.sqrt H := by simpa using hsqrt_psd.isHermitian.eq
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    psdSeminormSq_eq_dotProduct_mulVec]
  conv_lhs => rw [← hsq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, star_trivial, ← Matrix.mulVec_mulVec]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  congr 1
  rw [← Matrix.mulVec_transpose, hsym]

/-- For a positive-semidefinite matrix `H`, `0 ≤ psdSeminormSq H w` for every `w`. -/
theorem psdSeminormSq_nonneg {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ psdSeminormSq H w := by
  rw [psdSeminormSq_eq_norm_cfc_sqrt_sq hH]; exact sq_nonneg _

/-- At `w = 0`, `psdSeminormSq H 0 = 0`. -/
@[simp]
theorem psdSeminormSq_zero (H : Matrix (Fin d) (Fin d) ℝ) : psdSeminormSq H 0 = 0 := by
  simp [psdSeminormSq_apply]

/-- For `H = 1`, `psdSeminormSq 1 w = ‖w‖ ^ 2`. -/
@[simp]
theorem psdSeminormSq_one (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq (1 : Matrix (Fin d) (Fin d) ℝ) w = ‖w‖ ^ 2 := by
  have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) w = w := by
    ext i; simp [Matrix.toEuclideanLin]
  rw [psdSeminormSq_eq_inner_toEuclideanLin, h1, real_inner_self_eq_norm_sq]

/-- Negating `w` leaves `psdSeminormSq H w` invariant. -/
@[simp]
theorem psdSeminormSq_neg (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H (-w) = psdSeminormSq H w := by
  simp only [psdSeminormSq_apply, PiLp.neg_apply, neg_mul, mul_neg, neg_neg]

/-- Scaling `w` by `c` scales `psdSeminormSq H w` by `c ^ 2`. -/
theorem psdSeminormSq_smul (H : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq H (c • w) = c ^ 2 * psdSeminormSq H w := by
  simp only [psdSeminormSq_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `psdSeminormSq` is additive in the matrix argument `H`. -/
theorem psdSeminormSq_add_matrix (H₁ H₂ : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq (H₁ + H₂) w = psdSeminormSq H₁ w + psdSeminormSq H₂ w := by
  simp only [psdSeminormSq_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- `psdSeminormSq` is homogeneous in the matrix argument `H`. -/
theorem psdSeminormSq_smul_matrix (c : ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminormSq (c • H) w = c * psdSeminormSq H w := by
  simp only [psdSeminormSq_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The matrix-induced seminorm `‖w‖_H = √(wᵀ H w)`. -/
noncomputable def psdSeminorm (H : Matrix (Fin d) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (psdSeminormSq H w)

/-- Definitional expansion of `psdSeminorm`. -/
theorem psdSeminorm_def (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H w = Real.sqrt (psdSeminormSq H w) := rfl

/-- Evaluation of `psdSeminorm`. -/
theorem psdSeminorm_apply (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H w = Real.sqrt (psdSeminormSq H w) := rfl

/-- Nonnegativity of `psdSeminorm`. -/
theorem psdSeminorm_nonneg (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ psdSeminorm H w := Real.sqrt_nonneg _

/-- Squaring `psdSeminorm H w` recovers `psdSeminormSq H w` when `H` is positive semidefinite. -/
theorem psdSeminorm_sq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H w ^ 2 = psdSeminormSq H w :=
  Real.sq_sqrt (psdSeminormSq_nonneg hH w)

/-- For positive-semidefinite `H`, `psdSeminorm H w = ‖(CFC.sqrt H).toEuclideanLin w‖`. -/
theorem psdSeminorm_eq_norm_cfc_sqrt {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H w = ‖Matrix.toEuclideanLin (CFC.sqrt H) w‖ := by
  rw [psdSeminorm_apply, psdSeminormSq_eq_norm_cfc_sqrt_sq hH, Real.sqrt_sq (norm_nonneg _)]

/-- At `w = 0`, `psdSeminorm H 0 = 0`. -/
@[simp]
theorem psdSeminorm_zero (H : Matrix (Fin d) (Fin d) ℝ) : psdSeminorm H 0 = 0 := by
  rw [psdSeminorm_apply, psdSeminormSq_zero, Real.sqrt_zero]

/-- For `H = 1`, `psdSeminorm 1 w = ‖w‖`. -/
@[simp]
theorem psdSeminorm_one (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm (1 : Matrix (Fin d) (Fin d) ℝ) w = ‖w‖ := by
  rw [psdSeminorm_apply, psdSeminormSq_one, Real.sqrt_sq (norm_nonneg _)]

/-- Symmetry `psdSeminorm H (-w) = psdSeminorm H w`. -/
@[simp]
theorem psdSeminorm_neg (H : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H (-w) = psdSeminorm H w := by
  rw [psdSeminorm_apply, psdSeminorm_apply, psdSeminormSq_neg]

/-- Triangle inequality for `psdSeminorm H` when `H` is positive semidefinite. -/
theorem psdSeminorm_sub_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H (u - w) ≤ psdSeminorm H (u - v) + psdSeminorm H (v - w) := by
  rw [psdSeminorm_eq_norm_cfc_sqrt hH, psdSeminorm_eq_norm_cfc_sqrt hH,
    psdSeminorm_eq_norm_cfc_sqrt hH, map_sub, map_sub, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Reverse triangle inequality `|psdSeminorm H u - psdSeminorm H v| ≤ psdSeminorm H (u - v)`. -/
theorem abs_psdSeminorm_sub_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |psdSeminorm H u - psdSeminorm H v| ≤ psdSeminorm H (u - v) := by
  rw [psdSeminorm_eq_norm_cfc_sqrt hH, psdSeminorm_eq_norm_cfc_sqrt hH,
    psdSeminorm_eq_norm_cfc_sqrt hH, map_sub]
  exact abs_norm_sub_norm_le _ _

/-- Continuity of `w ↦ psdSeminorm H w` on `EuclideanSpace ℝ (Fin d)` for PSD `H`. -/
theorem continuous_psdSeminorm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    Continuous (psdSeminorm H) := by
  have heq : psdSeminorm H = fun w ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H) w‖ :=
    funext fun w ↦ psdSeminorm_eq_norm_cfc_sqrt hH w
  rw [heq]; fun_prop

/-- Continuity of `w ↦ psdSeminormSq H w` on `EuclideanSpace ℝ (Fin d)` for PSD `H`. -/
theorem continuous_psdSeminormSq {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef) :
    Continuous (psdSeminormSq H) := by
  have heq : psdSeminormSq H = fun w ↦ psdSeminorm H w ^ 2 :=
    funext fun w ↦ (psdSeminorm_sq hH w).symm
  rw [heq]; exact (continuous_psdSeminorm hH).pow 2

/-- Euclidean upper bound `psdSeminorm H w ≤ ‖toEuclideanCLM (CFC.sqrt H)‖ * ‖w‖` for PSD `H`. -/
theorem psdSeminorm_le_opNorm_cfc_sqrt_mul {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) :
    psdSeminorm H w ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)‖ * ‖w‖ := by
  rw [psdSeminorm_eq_norm_cfc_sqrt hH]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt H)).le_opNorm w

end Seminorms

/-! ### 2. Population Risk, Empirical Risk, Strong Convexity, Exp-Concavity, and Assumptions -/

section LearningSetup

variable {d : ℕ} {𝒵 : Type*}

/-- Empirical risk $\widehat{F}(w) = P_n f(w, Z) = \frac{1}{n} \sum_{i=1}^n f(w, Z_i)$ over an
$n$-element sample $S : \mathrm{Fin}\,n \to \mathcal{Z}$. -/
noncomputable def empiricalRisk {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (S : Fin n → 𝒵) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (fun z ↦ f w z)

/-- Definitional expansion of `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (S : Fin n → 𝒵) :
    empiricalRisk f S = fun w ↦ ProbabilityTheory.empiricalExpectation S (fun z ↦ f w z) := rfl

/-- Evaluation of `empiricalRisk` as a normalized sample average. -/
@[simp]
theorem empiricalRisk_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (S : Fin n → 𝒵) (w : EuclideanSpace ℝ (Fin d)) :
    empiricalRisk f S w = (n : ℝ)⁻¹ * ∑ i : Fin n, f w (S i) := by
  simp [empiricalRisk, ProbabilityTheory.empiricalExpectation_def]

/-- Empirical risk minimizer predicate
$\widehat{w} \in \mathrm{argmin}_{w \in \mathcal{W}} \widehat{F}(w)$. -/
def IsERM {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (S : Fin n → 𝒵)
    (wHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  wHat ∈ W ∧ ∀ w ∈ W, empiricalRisk f S wHat ≤ empiricalRisk f S w

/-- Unfolding characterization of `IsERM`. -/
@[simp]
theorem isERM_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {S : Fin n → 𝒵}
    {wHat : EuclideanSpace ℝ (Fin d)} :
    IsERM f W S wHat ↔ wHat ∈ W ∧ ∀ w ∈ W, empiricalRisk f S wHat ≤ empiricalRisk f S w :=
  Iff.rfl

/-- Population risk minimizer predicate $w^* \in \mathrm{argmin}_{w \in \mathcal{W}} F(w)$. -/
def IsPopMinimizer [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  wStar ∈ W ∧ ∀ w ∈ W, ProbabilityTheory.populationRisk P f wStar ≤
    ProbabilityTheory.populationRisk P f w

/-- Unfolding characterization of `IsPopMinimizer`. -/
@[simp]
theorem isPopMinimizer_iff [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} {wStar : EuclideanSpace ℝ (Fin d)} :
    IsPopMinimizer P f W wStar ↔
      wStar ∈ W ∧ ∀ w ∈ W, ProbabilityTheory.populationRisk P f wStar ≤
        ProbabilityTheory.populationRisk P f w := Iff.rfl

/-- $\sigma$-strong convexity of a real-valued function $g$ on $\mathcal{W}$ with respect to the
seminorm induced by a matrix $\mathsf{H}$:
$g(\alpha u + (1 - \alpha) v) \le
\alpha g(u) + (1 - \alpha) g(v) - \frac{\sigma \alpha (1 - \alpha)}{2} \|u - v\|_{\mathsf{H}}^2$
for all $u, v \in \mathcal{W}$ and $\alpha \in [0, 1]$. -/
def StrongConvexWithSeminorm (W : Set (EuclideanSpace ℝ (Fin d)))
    (H : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    g (α • u + (1 - α) • v) ≤
      α * g u + (1 - α) * g v - σ * α * (1 - α) / 2 * psdSeminormSq H (u - v)

/-- Unfolding characterization of `StrongConvexWithSeminorm`. -/
@[simp]
theorem strongConvexWithSeminorm_iff {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    StrongConvexWithSeminorm W H σ g ↔
      ∀ u ∈ W, ∀ v ∈ W, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
        g (α • u + (1 - α) • v) ≤
          α * g u + (1 - α) * g v - σ * α * (1 - α) / 2 * psdSeminormSq H (u - v) := Iff.rfl

/-- $\eta$-exponential concavity of $g$ on $\mathcal{W}$: $w \mapsto \exp(-\eta g(w))$ is concave
on $\mathcal{W}$. -/
def ExpConcaveOn (W : Set (EuclideanSpace ℝ (Fin d))) (η : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConcaveOn ℝ W (fun w ↦ Real.exp (-η * g w))

/-- Unfolding characterization of `ExpConcaveOn`. -/
@[simp]
theorem expConcaveOn_iff {W : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    ExpConcaveOn W η g ↔ ConcaveOn ℝ W (fun w ↦ Real.exp (-η * g w)) := Iff.rfl

/-- The local seminorm shell
$\mathcal{W}[a, b] = \{w \in \mathcal{W} : a \le \|w - w^*\|_{\mathsf{H}} \le b\}$. -/
def localBall (W : Set (EuclideanSpace ℝ (Fin d))) (H : Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w ∈ W | a ≤ psdSeminorm H (w - wStar) ∧ psdSeminorm H (w - wStar) ≤ b}

/-- Membership characterization for `localBall`. -/
@[simp]
theorem mem_localBall_iff {W : Set (EuclideanSpace ℝ (Fin d))}
    {H : Matrix (Fin d) (Fin d) ℝ} {wStar : EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ localBall W H wStar a b ↔
      w ∈ W ∧ a ≤ psdSeminorm H (w - wStar) ∧ psdSeminorm H (w - wStar) ≤ b := Iff.rfl

/-- **Assumption `as:sc` (Local norm strong convexity and empirical $L_2$-Lipschitz condition)**:
for sample size $n \ge 1$, probability law $P$ on $\mathcal{Z}$, reference set
$\mathcal{W} \subseteq \mathbb{R}^d$, loss $f : \mathbb{R}^d \to \mathcal{Z} \to \mathbb{R}$,
data-dependent matrix map
$\mathsf{H} : (\mathrm{Fin}\,n \to \mathcal{Z}) \to \mathbb{R}^{d \times d}$, and constants
$\sigma, L > 0$:
1. $P$ is a probability measure, $1 \le n$, $\mathcal{W}$ is nonempty and convex, $0 < \sigma$,
   $0 < L$.
2. Measurability and integrability: for each $w \in \mathcal{W}$, $z \mapsto f(w, z)$ is measurable
   and $P$-integrable; $\mathsf{H}$ is measurable and entrywise integrable under $P^{\otimes n}$,
   with $\mathsf{H}(S)$ positive semidefinite for all $S$.
3. Almost surely under $S \sim P^{\otimes n}$, $\widehat{F}(\cdot; S)$ is $\sigma$-strongly convex
   on $\mathcal{W}$ with respect to $\|\cdot\|_{\mathsf{H}(S)}$, and for all $u, v \in \mathcal{W}$,
   $P_n((f(u, Z) - f(v, Z))^2) \le L^2 \|u - v\|_{\mathsf{H}(S)}^2$. -/
def HasLocalNormCondition [MeasurableSpace 𝒵] {n : ℕ} (P : Measure 𝒵)
    (W : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ) (σ L : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧ W.Nonempty ∧ Convex ℝ W ∧ 0 < σ ∧ 0 < L ∧
    (∀ w ∈ W, Measurable (fun z ↦ f w z)) ∧
    (∀ w ∈ W, Integrable (fun z ↦ f w z) P) ∧
    Measurable H ∧
    (∀ i j : Fin d, Integrable (fun S ↦ H S i j) (Measure.pi fun _ : Fin n ↦ P)) ∧
    (∀ S, (H S).PosSemidef) ∧
    (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      StrongConvexWithSeminorm W (H S) σ (empiricalRisk f S) ∧
      ∀ u ∈ W, ∀ v ∈ W,
        ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
          L ^ 2 * psdSeminormSq (H S) (u - v))

/-- Unfolding characterization of `HasLocalNormCondition`. -/
theorem hasLocalNormCondition_iff [MeasurableSpace 𝒵] {n : ℕ} {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ} :
    HasLocalNormCondition P W f H σ L ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧ W.Nonempty ∧ Convex ℝ W ∧ 0 < σ ∧ 0 < L ∧
        (∀ w ∈ W, Measurable (fun z ↦ f w z)) ∧
        (∀ w ∈ W, Integrable (fun z ↦ f w z) P) ∧
        Measurable H ∧
        (∀ i j : Fin d, Integrable (fun S ↦ H S i j) (Measure.pi fun _ : Fin n ↦ P)) ∧
        (∀ S, (H S).PosSemidef) ∧
        (∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
          StrongConvexWithSeminorm W (H S) σ (empiricalRisk f S) ∧
          ∀ u ∈ W, ∀ v ∈ W,
            ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
              L ^ 2 * psdSeminormSq (H S) (u - v)) := Iff.rfl

/-- Classical Euclidean $\sigma$-strong convexity and $L$-Lipschitz condition for Corollary
`co:strongly_convex`: for every $z \in \mathcal{Z}$, $w \mapsto f(w, z)$ is $\sigma$-strongly
convex on $\mathcal{W}$ (with respect to the Euclidean norm) and $L$-Lipschitz on $\mathcal{W}$,
with $z \mapsto f(w, z)$ measurable and $P$-integrable for all $w \in \mathcal{W}$. -/
def StrongConvexLipCondition [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (W : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (σ L : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ W.Nonempty ∧ Convex ℝ W ∧ 0 < σ ∧ 0 < L ∧
    (∀ w ∈ W, Measurable (fun z ↦ f w z)) ∧
    (∀ w ∈ W, Integrable (fun z ↦ f w z) P) ∧
    (∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z)) ∧
    (∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖)

/-- Unfolding characterization of `StrongConvexLipCondition`. -/
theorem strongConvexLipCondition_iff [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {σ L : ℝ} :
    StrongConvexLipCondition P W f σ L ↔
      IsProbabilityMeasure P ∧ W.Nonempty ∧ Convex ℝ W ∧ 0 < σ ∧ 0 < L ∧
        (∀ w ∈ W, Measurable (fun z ↦ f w z)) ∧
        (∀ w ∈ W, Integrable (fun z ↦ f w z) P) ∧
        (∀ z, StrongConvexWithSeminorm W 1 σ (fun w ↦ f w z)) ∧
        (∀ z, ∀ u ∈ W, ∀ v ∈ W, |f u z - f v z| ≤ L * ‖u - v‖) := Iff.rfl

/-- Empirical multiplier average
$P_n \varepsilon g(Z) = \frac{1}{n} \sum_{i=1}^n \varepsilon_i g(Z_i)$ for multiplier weights
$\varepsilon : \mathrm{Fin}\,n \to \mathbb{R}$ and sample $S : \mathrm{Fin}\,n \to \mathcal{Z}$. -/
noncomputable def rademacherMultiplierAvg {n : ℕ} (S : Fin n → 𝒵) (ε : Fin n → ℝ)
    (g : 𝒵 → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ε i * g (S i)

/-- Definitional expansion of `rademacherMultiplierAvg`. -/
theorem rademacherMultiplierAvg_def {n : ℕ} (S : Fin n → 𝒵) (ε : Fin n → ℝ) (g : 𝒵 → ℝ) :
    rademacherMultiplierAvg S ε g = (n : ℝ)⁻¹ * ∑ i : Fin n, ε i * g (S i) := rfl

/-- Evaluation of `rademacherMultiplierAvg`. -/
theorem rademacherMultiplierAvg_apply {n : ℕ} (S : Fin n → 𝒵) (ε : Fin n → ℝ) (g : 𝒵 → ℝ) :
    rademacherMultiplierAvg S ε g = (n : ℝ)⁻¹ * ∑ i : Fin n, ε i * g (S i) := rfl

/-- At the zero function, `rademacherMultiplierAvg` evaluates to `0`. -/
@[simp]
theorem rademacherMultiplierAvg_zero_right {n : ℕ} (S : Fin n → 𝒵) (ε : Fin n → ℝ) :
    rademacherMultiplierAvg S ε (fun _ ↦ 0) = 0 := by
  simp [rademacherMultiplierAvg_apply]

/-- Supremum of the centered empirical multiplier process over a parameter subset $A$:
$\sup_{w \in A} P_n \varepsilon (f(w, Z) - f(w^*, Z))$. -/
noncomputable def localRademacherSup {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (S : Fin n → 𝒵) (ε : Fin n → ℝ) : ℝ :=
  sSup ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) '' A)

/-- Definitional expansion of `localRademacherSup`. -/
theorem localRademacherSup_def {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    (S : Fin n → 𝒵) (ε : Fin n → ℝ) :
    localRademacherSup f A wStar S ε =
      sSup ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z)) '' A) := rfl

/-- On `{wStar}`, `localRademacherSup` evaluates to `0`. -/
@[simp]
theorem localRademacherSup_singleton_self {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (S : Fin n → 𝒵) (ε : Fin n → ℝ) :
    localRademacherSup f {wStar} wStar S ε = 0 := by
  simp [localRademacherSup_def]

/-- Supremum of the local-norm shifted (offset) empirical multiplier process over $A$:
$\sup_{w \in A} \left[ P_n \varepsilon (f(w, Z) - f(w^*, Z)) -
\frac{\sigma}{8} \|w - w^*\|_{\mathsf{H}}^2 \right]$. -/
noncomputable def offsetRademacherSup {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (H : Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (S : Fin n → 𝒵) (ε : Fin n → ℝ) : ℝ :=
  sSup ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
    σ / 8 * psdSeminormSq H (w - wStar)) '' A)

/-- Definitional expansion of `offsetRademacherSup`. -/
theorem offsetRademacherSup_def {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (H : Matrix (Fin d) (Fin d) ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (S : Fin n → 𝒵) (ε : Fin n → ℝ) :
    offsetRademacherSup f A H wStar σ S ε =
      sSup ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
        σ / 8 * psdSeminormSq H (w - wStar)) '' A) := rfl

/-- On `{wStar}`, `offsetRademacherSup` evaluates to `0`. -/
@[simp]
theorem offsetRademacherSup_singleton_self {n : ℕ} (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (wStar : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (S : Fin n → 𝒵) (ε : Fin n → ℝ) :
    offsetRademacherSup f {wStar} H wStar σ S ε = 0 := by
  simp [offsetRademacherSup_def]

/-- Essential-supremum envelope over a parameter subset $A$:
$B = \sup_{w \in A} \mathrm{ess\,sup}_{z \sim P} |f(w, z) - f(w^*, z)|$. -/
noncomputable def localEssSupBound [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun w ↦ (essSup (fun z ↦ ENNReal.ofReal |f w z - f wStar z|) P).toReal) '' A)

/-- Definitional expansion of `localEssSupBound`. -/
theorem localEssSupBound_def [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) :
    localEssSupBound P f A wStar =
      sSup ((fun w ↦ (essSup (fun z ↦ ENNReal.ofReal |f w z - f wStar z|) P).toReal) '' A) := rfl

/-- On `{wStar}`, `localEssSupBound` evaluates to `0`. -/
@[simp]
theorem localEssSupBound_singleton_self [MeasurableSpace 𝒵] (P : Measure 𝒵)
    (f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) :
    localEssSupBound P f {wStar} wStar = 0 := by
  simp only [localEssSupBound_def, Set.image_singleton, sub_self, abs_zero, ENNReal.ofReal_zero,
    csSup_singleton]
  have h0 : essSup (fun _ : 𝒵 ↦ (0 : ℝ≥0∞)) P = 0 :=
    nonpos_iff_eq_zero.mp (essSup_le_of_ae_le 0 (ae_of_all _ fun _ ↦ le_rfl))
  rw [h0, ENNReal.toReal_zero]

end LearningSetup

end Papers.arxiv_2302_10726

end

