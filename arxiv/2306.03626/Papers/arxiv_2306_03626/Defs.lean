/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.MatrixSmoothness
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Core Definitions for SkGD and Randomized Progressive Training

Defines the standing optimization assumptions (Section 1.3), unbiased diagonal coordinate sketches
`UnbiasedCoordSketch` (Section 2.1), the key smoothness constant `L_P` (Section 2.2), and the
i.i.d. SkGD trajectory process for Szlendak, Gasanov, and Richtárik (2023), `arXiv:2306.03626v1`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_03626

/-! ### Standing assumptions and matrix-weighted seminorms -/

section Assumptions

variable {ι : Type*} [Fintype ι]

/-- Matrix-weighted squared seminorm `‖v‖_M^2 = vᵀ M v` on `EuclideanSpace ℝ ι`. -/
def quadNormSq (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  dotProduct v.ofLp (M *ᵥ v.ofLp)

/-- Defining formula for `quadNormSq`. -/
theorem quadNormSq_def (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNormSq M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := by
  unfold quadNormSq; rfl

/-- Evaluation lemma for `quadNormSq`. -/
@[simp, grind =]
theorem quadNormSq_apply (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadNormSq M v = dotProduct v.ofLp (M *ᵥ v.ofLp) := by
  unfold quadNormSq; rfl

/-- For positive semidefinite `M`, `quadNormSq M v ≥ 0`. -/
theorem quadNormSq_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ quadNormSq M v :=
  hM.dotProduct_mulVec_nonneg v.ofLp

/-- Differentiable `μ`-strong convexity (`μ > 0`) on `EuclideanSpace ℝ ι` (Assumption 2):
`f x - f y - ⟪g y, x - y⟫ ≥ (μ / 2) * ‖x - y‖^2` for all `x, y`. -/
def IsStronglyConvexDiff (μ : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  0 < μ ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x y : EuclideanSpace ℝ ι,
      (μ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫

/-- Defining condition for `IsStronglyConvexDiff`. -/
theorem isStronglyConvexDiff_def (μ : ℝ) (f : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsStronglyConvexDiff μ f g =
      (0 < μ ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : EuclideanSpace ℝ ι,
          (μ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫) := by
  unfold IsStronglyConvexDiff; rfl

/-- Equivalence characterization of `IsStronglyConvexDiff`. -/
@[simp, grind =]
theorem isStronglyConvexDiff_iff {μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsStronglyConvexDiff μ f g ↔
      0 < μ ∧ (∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x y : EuclideanSpace ℝ ι,
          (μ / 2) * ‖x - y‖ ^ 2 ≤ f x - f y - ⟪g y, x - y⟫ := Iff.rfl

/-- Bridge from Mathlib's `StrongConvexOn Set.univ μ f` (`μ > 0`) to `IsStronglyConvexDiff`. -/
theorem isStronglyConvexDiff_of_strongConvexOn {μ : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ f)
    (hd : ∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x) :
    IsStronglyConvexDiff μ f g := by
  refine ⟨hμ, hd, fun x y ↦ ?_⟩
  have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hd y) x
  linarith

/-- Quadratic lower growth `(μ / 2) * ‖x - xStar‖^2 ≤ f x - f xStar` at any global minimizer of
a `IsStronglyConvexDiff` function. -/
theorem IsStronglyConvexDiff.half_mul_norm_sub_sq_le_of_isMin {μ : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (h : IsStronglyConvexDiff μ f g) {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn f univ xStar) (x : EuclideanSpace ℝ ι) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - f xStar := by
  have h1 := h.2.2 x xStar
  have hstat : g xStar = 0 := by
    let φ : ℝ → ℝ := fun t ↦ f (xStar + t • g xStar)
    have hloc : IsLocalMin φ 0 :=
      Eventually.of_forall fun t ↦ by simpa [φ] using hmin (mem_univ (xStar + t • g xStar))
    have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • g xStar) (g xStar) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (g xStar)).const_add xStar
    have hd : HasDerivAt φ (‖g xStar‖ ^ 2) 0 := by
      have hf0 : HasFDerivAt f (innerSL ℝ (g xStar)) (xStar + (0 : ℝ) • g xStar) := by
        simpa only [zero_smul, add_zero] using h.2.1 xStar
      have hcomp := (hf0.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
    have hsq : ‖g xStar‖ ^ 2 = 0 := hloc.hasDerivAt_eq_zero hd
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  rw [hstat, inner_zero_left, sub_zero] at h1
  exact h1

end Assumptions

section GlobalMinAssumptions

variable {ι : Type*}

/-- Lower boundedness of `f` by `fStar`: `∀ x, fStar ≤ f x` (Assumption 4). -/
def IsLowerBounded (f : EuclideanSpace ℝ ι → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ ι, fStar ≤ f x

/-- Defining condition for `IsLowerBounded`. -/
theorem isLowerBounded_def (f : EuclideanSpace ℝ ι → ℝ) (fStar : ℝ) :
    IsLowerBounded f fStar = ∀ x : EuclideanSpace ℝ ι, fStar ≤ f x := by
  unfold IsLowerBounded; rfl

/-- Equivalence characterization of `IsLowerBounded`. -/
@[simp, grind =]
theorem isLowerBounded_iff {f : EuclideanSpace ℝ ι → ℝ} {fStar : ℝ} :
    IsLowerBounded f fStar ↔ ∀ x : EuclideanSpace ℝ ι, fStar ≤ f x := Iff.rfl

/-- `xStar` is a global minimizer of `f` on `EuclideanSpace ℝ ι` (Assumption 3). -/
def IsGlobalMin (f : EuclideanSpace ℝ ι → ℝ) (xStar : EuclideanSpace ℝ ι) : Prop :=
  IsMinOn f univ xStar

/-- Defining condition for `IsGlobalMin`. -/
theorem isGlobalMin_def (f : EuclideanSpace ℝ ι → ℝ) (xStar : EuclideanSpace ℝ ι) :
    IsGlobalMin f xStar = IsMinOn f univ xStar := by
  unfold IsGlobalMin; rfl

/-- Equivalence characterization of `IsGlobalMin`. -/
@[simp, grind =]
theorem isGlobalMin_iff {f : EuclideanSpace ℝ ι → ℝ} {xStar : EuclideanSpace ℝ ι} :
    IsGlobalMin f xStar ↔ IsMinOn f univ xStar := Iff.rfl

/-- Global minimizer inequality `f xStar ≤ f x`. -/
theorem IsGlobalMin.le {f : EuclideanSpace ℝ ι → ℝ} {xStar : EuclideanSpace ℝ ι}
    (h : IsGlobalMin f xStar) (x : EuclideanSpace ℝ ι) : f xStar ≤ f x :=
  h (mem_univ x)

/-- Any function with a global minimizer `xStar` is lower-bounded by `f xStar`. -/
theorem IsGlobalMin.isLowerBounded {f : EuclideanSpace ℝ ι → ℝ} {xStar : EuclideanSpace ℝ ι}
    (h : IsGlobalMin f xStar) : IsLowerBounded f (f xStar) :=
  fun x ↦ h.le x

end GlobalMinAssumptions

/-! ### Unbiased diagonal coordinate sketch operator `C` -/

section UnbiasedSketch

/-- An unbiased diagonal coordinate sketch operator `C(ω) = Diag(c(ω))` on `ℝ^ι` induced by a
random coordinate subset `S(ω) ⊆ ι` with strictly positive marginal inclusion probabilities
`p_j = ℙ(j ∈ S(ω)) > 0` (Section 2.1). -/
structure UnbiasedCoordSketch (ι : Type*) [Fintype ι] [DecidableEq ι]
    (Ω₀ : Type*) [MeasurableSpace Ω₀] (μ₀ : Measure Ω₀) where
  /-- Random subset of updated coordinates `S(ω) ⊆ ι`. -/
  activeSet : Ω₀ → Finset ι
  /-- Marginal inclusion probability `p_j = ℙ(j ∈ S(ω))`. -/
  prob : ι → ℝ
  /-- Strict positivity of every marginal inclusion probability. -/
  prob_pos : ∀ j : ι, 0 < prob j
  /-- Measurability of each coordinate inclusion event `{ω | j ∈ activeSet ω}`. -/
  measurableSet_mem : ∀ j : ι, MeasurableSet {ω : Ω₀ | j ∈ activeSet ω}
  /-- Exact marginal inclusion probability `μ₀.real {ω | j ∈ activeSet ω} = prob j`. -/
  prob_eq_measureReal : ∀ j : ι, μ₀.real {ω : Ω₀ | j ∈ activeSet ω} = prob j

namespace UnbiasedCoordSketch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}

/-- Diagonal sketch multiplier `c_j(ω) = 1 / p_j` if `j ∈ S(ω)` and `0` otherwise. -/
def coeff (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) (j : ι) : ℝ :=
  if j ∈ S.activeSet ω then (S.prob j)⁻¹ else 0

/-- Defining formula for `UnbiasedCoordSketch.coeff`. -/
theorem coeff_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) (j : ι) :
    S.coeff ω j = if j ∈ S.activeSet ω then (S.prob j)⁻¹ else 0 := by
  unfold coeff; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.coeff`. -/
@[simp, grind =]
theorem coeff_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) (j : ι) :
    S.coeff ω j = if j ∈ S.activeSet ω then (S.prob j)⁻¹ else 0 := by
  unfold coeff; rfl

/-- Diagonal sketch matrix `C(ω) = Diag(c_1(ω), ..., c_d(ω))` corresponding to subset `A`. -/
def sketchMatrixOfSet (S : UnbiasedCoordSketch ι Ω₀ μ₀) (A : Finset ι) : Matrix ι ι ℝ :=
  diagonal fun j ↦ if j ∈ A then (S.prob j)⁻¹ else 0

/-- Defining formula for `UnbiasedCoordSketch.sketchMatrixOfSet`. -/
theorem sketchMatrixOfSet_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) (A : Finset ι) :
    S.sketchMatrixOfSet A = diagonal fun j ↦ if j ∈ A then (S.prob j)⁻¹ else 0 := by
  unfold sketchMatrixOfSet; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.sketchMatrixOfSet`. -/
@[simp, grind =]
theorem sketchMatrixOfSet_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) (A : Finset ι) :
    S.sketchMatrixOfSet A = diagonal fun j ↦ if j ∈ A then (S.prob j)⁻¹ else 0 := by
  unfold sketchMatrixOfSet; rfl

/-- Diagonal sketch matrix `C(ω) = Diag(c_1(ω), ..., c_d(ω))`. -/
def sketchMatrix (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) : Matrix ι ι ℝ :=
  diagonal (S.coeff ω)

/-- Defining formula for `UnbiasedCoordSketch.sketchMatrix`. -/
theorem sketchMatrix_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) :
    S.sketchMatrix ω = diagonal (S.coeff ω) := by
  unfold sketchMatrix; rfl

/-- `S.sketchMatrix ω` depends on `ω` only through `S.activeSet ω`. -/
theorem sketchMatrix_eq_sketchMatrixOfSet (S : UnbiasedCoordSketch ι Ω₀ μ₀) (ω : Ω₀) :
    S.sketchMatrix ω = S.sketchMatrixOfSet (S.activeSet ω) := by
  unfold sketchMatrix sketchMatrixOfSet coeff; rfl

/-- Probability matrix `P = Diag(p_1, ..., p_d)`. -/
def probMatrix (S : UnbiasedCoordSketch ι Ω₀ μ₀) : Matrix ι ι ℝ :=
  diagonal S.prob

/-- Defining formula for `UnbiasedCoordSketch.probMatrix`. -/
theorem probMatrix_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.probMatrix = diagonal S.prob := by
  unfold probMatrix; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.probMatrix`. -/
@[simp, grind =]
theorem probMatrix_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.probMatrix = diagonal S.prob := by
  unfold probMatrix; rfl

/-- Inverse probability matrix `P^{-1} = Diag(p_1^{-1}, ..., p_d^{-1})`. -/
def invProbMatrix (S : UnbiasedCoordSketch ι Ω₀ μ₀) : Matrix ι ι ℝ :=
  diagonal fun j ↦ (S.prob j)⁻¹

/-- Defining formula for `UnbiasedCoordSketch.invProbMatrix`. -/
theorem invProbMatrix_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.invProbMatrix = diagonal fun j ↦ (S.prob j)⁻¹ := by
  unfold invProbMatrix; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.invProbMatrix`. -/
@[simp, grind =]
theorem invProbMatrix_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.invProbMatrix = diagonal fun j ↦ (S.prob j)⁻¹ := by
  unfold invProbMatrix; rfl

/-- Inverse square-root probability matrix `P^{-1/2} = Diag(p_1^{-1/2}, ..., p_d^{-1/2})`. -/
def invSqrtProbMatrix (S : UnbiasedCoordSketch ι Ω₀ μ₀) : Matrix ι ι ℝ :=
  diagonal fun j ↦ (Real.sqrt (S.prob j))⁻¹

/-- Defining formula for `UnbiasedCoordSketch.invSqrtProbMatrix`. -/
theorem invSqrtProbMatrix_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.invSqrtProbMatrix = diagonal fun j ↦ (Real.sqrt (S.prob j))⁻¹ := by
  unfold invSqrtProbMatrix; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.invSqrtProbMatrix`. -/
@[simp, grind =]
theorem invSqrtProbMatrix_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.invSqrtProbMatrix = diagonal fun j ↦ (Real.sqrt (S.prob j))⁻¹ := by
  unfold invSqrtProbMatrix; rfl

/-- Square-root probability matrix `P^{1/2} = Diag(p_1^{1/2}, ..., p_d^{1/2})`. -/
def sqrtProbMatrix (S : UnbiasedCoordSketch ι Ω₀ μ₀) : Matrix ι ι ℝ :=
  diagonal fun j ↦ Real.sqrt (S.prob j)

/-- Defining formula for `UnbiasedCoordSketch.sqrtProbMatrix`. -/
theorem sqrtProbMatrix_def (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.sqrtProbMatrix = diagonal fun j ↦ Real.sqrt (S.prob j) := by
  unfold sqrtProbMatrix; rfl

/-- Evaluation lemma for `UnbiasedCoordSketch.sqrtProbMatrix`. -/
@[simp, grind =]
theorem sqrtProbMatrix_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.sqrtProbMatrix = diagonal fun j ↦ Real.sqrt (S.prob j) := by
  unfold sqrtProbMatrix; rfl

/-- `P^{-1}` is positive semidefinite. -/
theorem invProbMatrix_posSemidef (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    S.invProbMatrix.PosSemidef :=
  PosSemidef.diagonal fun j ↦ inv_nonneg.2 (S.prob_pos j).le

/-- `P^{-1/2} L P^{-1/2}` is positive semidefinite whenever `L` is positive semidefinite. -/
theorem invSqrtProbMatrix_mul_posSemidef (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    (S.invSqrtProbMatrix * L * S.invSqrtProbMatrix).PosSemidef := by
  have hstar : S.invSqrtProbMatrixᴴ = S.invSqrtProbMatrix := by simp
  have h1 := hL.conjTranspose_mul_mul_same S.invSqrtProbMatrix
  rwa [hstar] at h1

end UnbiasedCoordSketch

/-- **Key smoothness quantity** `L_P := λ_max(P^{-1/2} L P^{-1/2})` (Definition, L256–261). -/
def keySmoothnessConst {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) : ℝ :=
  (S.invSqrtProbMatrix_mul_posSemidef hL).isHermitian.maxEigenvalue

/-- Defining formula for `keySmoothnessConst`. -/
theorem keySmoothnessConst_def {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    keySmoothnessConst L hL S =
      (S.invSqrtProbMatrix_mul_posSemidef hL).isHermitian.maxEigenvalue := by
  unfold keySmoothnessConst; rfl

/-- Nonnegativity of `L_P` for positive semidefinite `L`. -/
theorem keySmoothnessConst_nonneg {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    0 ≤ keySmoothnessConst L hL S := by
  have hpsd := S.invSqrtProbMatrix_mul_posSemidef hL
  exact (hpsd.eigenvalues_nonneg _).trans
    (hpsd.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))

end UnbiasedSketch

/-! ### SkGD trajectory process -/

section TrajectoryDefs

variable {ι Ω₀ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω₀]

/-- Product probability measure on `ℕ → Ω₀` representing an i.i.d. sequence of draws. -/
def skgdTrajectoryMeasure (μ₀ : Measure Ω₀) : Measure (ℕ → Ω₀) :=
  Measure.infinitePi (fun _ : ℕ ↦ μ₀)

/-- Defining formula for `skgdTrajectoryMeasure`. -/
theorem skgdTrajectoryMeasure_def (μ₀ : Measure Ω₀) :
    skgdTrajectoryMeasure μ₀ = Measure.infinitePi (fun _ : ℕ ↦ μ₀) := by
  unfold skgdTrajectoryMeasure; rfl

instance instIsProbabilityMeasureSkgdTrajectoryMeasure (μ₀ : Measure Ω₀)
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (skgdTrajectoryMeasure μ₀) := by
  unfold skgdTrajectoryMeasure
  infer_instance

/-- Iterates `(x^t)_{t = 0}^∞` of SkGD: `x^{t+1} = x^t - γ C^t ∇f(x^t)`. -/
def skgdIterate {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | t + 1 =>
      let xt := skgdIterate S g γ x₀ ω t
      xt - γ • WithLp.toLp 2 (S.sketchMatrix (ω t) *ᵥ (g xt).ofLp)

/-- Initial iterate `skgdIterate ... ω 0 = x₀`. -/
@[simp, grind =]
theorem skgdIterate_zero {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) :
    skgdIterate S g γ x₀ ω 0 = x₀ := by
  conv_lhs => unfold skgdIterate

/-- Step recurrence `skgdIterate ... ω (t + 1) = x^t - γ C(ω t) g(x^t)`. -/
@[simp, grind =]
theorem skgdIterate_succ {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (t : ℕ) :
    skgdIterate S g γ x₀ ω (t + 1) =
      skgdIterate S g γ x₀ ω t -
        γ • WithLp.toLp 2 (S.sketchMatrix (ω t) *ᵥ (g (skgdIterate S g γ x₀ ω t)).ofLp) := by
  conv_lhs => unfold skgdIterate

/-- Discrete trajectory indexed by finite active-set histories `(Fin t → Finset ι)`. -/
def skgdDiscreteIterate {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ∀ t : ℕ, (Fin t → Finset ι) → EuclideanSpace ℝ ι
  | 0, _ => x₀
  | t + 1, h =>
      let xt := skgdDiscreteIterate S g γ x₀ t (Fin.init h)
      xt - γ • WithLp.toLp 2 (S.sketchMatrixOfSet (h (Fin.last t)) *ᵥ (g xt).ofLp)

/-- Initial discrete iterate `skgdDiscreteIterate ... 0 h = x₀`. -/
@[simp, grind =]
theorem skgdDiscreteIterate_zero {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (h : Fin 0 → Finset ι) :
    skgdDiscreteIterate S g γ x₀ 0 h = x₀ := by
  conv_lhs => unfold skgdDiscreteIterate

/-- Step recurrence for `skgdDiscreteIterate`. -/
@[simp, grind =]
theorem skgdDiscreteIterate_succ {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) (h : Fin (t + 1) → Finset ι) :
    skgdDiscreteIterate S g γ x₀ (t + 1) h =
      let xt := skgdDiscreteIterate S g γ x₀ t (Fin.init h)
      xt - γ • WithLp.toLp 2 (S.sketchMatrixOfSet (h (Fin.last t)) *ᵥ (g xt).ofLp) := by
  conv_lhs => unfold skgdDiscreteIterate

/-- `skgdIterate ... ω t` depends only on the finite active-set history
`(S.activeSet (ω 0), ..., S.activeSet (ω (t - 1)))`. -/
theorem skgdIterate_eq_skgdDiscreteIterate {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (ω : ℕ → Ω₀) (t : ℕ) :
    skgdIterate S g γ x₀ ω t =
      skgdDiscreteIterate S g γ x₀ t (fun k : Fin t ↦ S.activeSet (ω k.1)) := by
  induction t with
  | zero => unfold skgdIterate skgdDiscreteIterate; rfl
  | succ t ih =>
      rw [skgdIterate_succ, skgdDiscreteIterate_succ, ih]
      have hinit : Fin.init (fun k : Fin (t + 1) ↦ S.activeSet (ω k.1)) =
          fun k : Fin t ↦ S.activeSet (ω k.1) := by
        ext k
        rfl
      rw [hinit, S.sketchMatrix_eq_sketchMatrixOfSet (ω t)]
      rfl

end TrajectoryDefs

end Papers.arxiv_2306_03626

end
