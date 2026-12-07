module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Quadratic Hyperbolic Valley Example and Flat Minima Witness

This module formalizes the two-dimensional nonconvex valley objective
`f(x₁, x₂) = (x₁ x₂ - 1)²` on `EuclideanSpace ℝ (Fin 2)` together with its global-minima
hyperbola `X⋆ = {(x₁, x₂) | x₁ x₂ = 1}`, explicit gradient, Hessian operator, normalized
Hessian trace `tr̄(x) = x₁² + x₂²`, conserved-quantity gradient-flow limit map `Φ`, flat local
minima at `(1, 1)` and `(-1, -1)`, non-flat minimum at `(2, 1/2)`, and verification of the
local neighborhood assumptions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_15659.exampleFun`: the objective `f(x₁, x₂) = (x₁ x₂ - 1)²`.
- `Papers.arxiv_2305_15659.exampleXStar`: the hyperbola of global minima `{x | x₁ x₂ = 1}`.
- `Papers.arxiv_2305_15659.oneOneVec`, `Papers.arxiv_2305_15659.twoHalfVec`: reference
  points `(1, 1)` and `(2, 1/2)` on `exampleXStar`.
- `Papers.arxiv_2305_15659.gradient_exampleFun`,
  `Papers.arxiv_2305_15659.hessianOperator_exampleFun_apply`,
  `Papers.arxiv_2305_15659.normalizedHessianTrace_exampleFun`: explicit calculus formulas.
- `Papers.arxiv_2305_15659.two_le_normalizedHessianTrace_exampleFun_of_mem`,
  `Papers.arxiv_2305_15659.normalizedHessianTrace_exampleFun_eq_two_iff_of_mem`: attainment of
  minimal normalized Hessian trace `2` on `exampleXStar` precisely at `(1, 1)` and `(-1, -1)`.
- `Papers.arxiv_2305_15659.examplePhi`: explicit gradient-flow limit map determined by the
  conserved quantity `x₁² - x₂²`.
- `Papers.arxiv_2305_15659.isFlatLocalMin_oneOneVec`,
  `Papers.arxiv_2305_15659.isFlatLocalMin_neg_oneOneVec`,
  `Papers.arxiv_2305_15659.not_isFlatLocalMin_twoHalfVec`: flat vs. sharp minima classification.
- `Papers.arxiv_2305_15659.exists_localMinimaNeighborhood_exampleFun`: verification of
  `LocalMinimaNeighborhood` for `exampleFun`, `examplePhi`, and `exampleXStar`.

## Source correspondence

- Quadratic valley example: `main_ICML.tex` (Section 2.2,
  Example 1).
- Flat local minima and local neighborhood assumptions: `main_ICML.tex` (Section 2.2 and Section 3).

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

/-- The two-dimensional valley objective `f(x₁, x₂) = (x₁ x₂ - 1)²`. -/
def exampleFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 0 * x.ofLp 1 - 1) ^ 2

/-- Unfolding lemma for `exampleFun`. -/
theorem exampleFun_def :
    exampleFun = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 0 * x.ofLp 1 - 1) ^ 2 := by rfl

/-- Evaluation of `exampleFun` at `x`. -/
@[simp]
theorem exampleFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exampleFun x = (x.ofLp 0 * x.ofLp 1 - 1) ^ 2 := by rfl

/-- The set of global minima `X⋆ = {(x₁, x₂) | x₁ x₂ = 1}` of `exampleFun`. -/
def exampleXStar : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 * x.ofLp 1 = 1}

/-- Unfolding lemma for `exampleXStar`. -/
theorem exampleXStar_def :
    exampleXStar = {x : EuclideanSpace ℝ (Fin 2) | x.ofLp 0 * x.ofLp 1 = 1} := by rfl

/-- Membership characterization for `exampleXStar`. -/
@[simp]
theorem mem_exampleXStar_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ exampleXStar ↔ x.ofLp 0 * x.ofLp 1 = 1 := by rfl

/-- The flat-minimum point `(1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def oneOneVec : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Unfolding lemma for `oneOneVec`. -/
theorem oneOneVec_def : oneOneVec = !₂[1, 1] := by rfl

/-- First coordinate of `oneOneVec`. -/
@[simp]
theorem oneOneVec_ofLp_zero : oneOneVec.ofLp 0 = 1 := by rfl

/-- Second coordinate of `oneOneVec`. -/
@[simp]
theorem oneOneVec_ofLp_one : oneOneVec.ofLp 1 = 1 := by rfl

/-- The non-flat minimum `(2, 1/2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoHalfVec : EuclideanSpace ℝ (Fin 2) := !₂[2, 1 / 2]

/-- Unfolding lemma for `twoHalfVec`. -/
theorem twoHalfVec_def : twoHalfVec = !₂[2, 1 / 2] := by rfl

/-- First coordinate of `twoHalfVec`. -/
@[simp]
theorem twoHalfVec_ofLp_zero : twoHalfVec.ofLp 0 = 2 := by rfl

/-- Second coordinate of `twoHalfVec`. -/
@[simp]
theorem twoHalfVec_ofLp_one : twoHalfVec.ofLp 1 = 1 / 2 := by rfl

/-- `exampleFun` is nonnegative everywhere. -/
theorem exampleFun_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ exampleFun x := sq_nonneg _

/-- `exampleFun` vanishes precisely on `exampleXStar`. -/
theorem exampleFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    exampleFun x = 0 ↔ x ∈ exampleXStar := by
  rw [exampleFun_apply, mem_exampleXStar_iff, sq_eq_zero_iff, sub_eq_zero]

/-- `(1, 1)` belongs to `exampleXStar`. -/
theorem oneOneVec_mem_exampleXStar : oneOneVec ∈ exampleXStar := by simp

/-- `(-1, -1)` belongs to `exampleXStar`. -/
theorem neg_oneOneVec_mem_exampleXStar : -oneOneVec ∈ exampleXStar := by simp

/-- `(2, 1/2)` belongs to `exampleXStar`. -/
theorem twoHalfVec_mem_exampleXStar : twoHalfVec ∈ exampleXStar := by simp

/-- The origin `(0, 0)` does not lie in `exampleXStar`. -/
theorem zero_notMem_exampleXStar : (0 : EuclideanSpace ℝ (Fin 2)) ∉ exampleXStar := by simp

private theorem contDiff_exampleFun : ContDiff ℝ ∞ exampleFun := by
  rw [exampleFun_def]
  exact (((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).mul
    (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2)))).sub contDiff_const).pow 2

private theorem hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

/-- Explicit formula for the gradient `∇f(x)` of `exampleFun`. -/
theorem gradient_exampleFun (x : EuclideanSpace ℝ (Fin 2)) :
    gradient exampleFun x =
      !₂[2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 1,
        2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 0] := by
  rw [exampleFun_def]
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hf := ((hp0.mul hp1).sub_const 1).pow 2
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The gradient of `exampleFun` vanishes at every point of `exampleXStar`. -/
theorem gradient_exampleFun_eq_zero_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ exampleXStar) :
    gradient exampleFun x = 0 := by
  rw [gradient_exampleFun, (mem_exampleXStar_iff x).mp hx]
  ext i
  fin_cases i <;> simp

/-- Explicit matrix-vector action of the Hessian operator `∇²f(x)` of `exampleFun`. -/
theorem hessianOperator_exampleFun_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator exampleFun x v =
      !₂[2 * x.ofLp 1 ^ 2 * v.ofLp 0 + (4 * x.ofLp 0 * x.ofLp 1 - 2) * v.ofLp 1,
        (4 * x.ofLp 0 * x.ofLp 1 - 2) * v.ofLp 0 + 2 * x.ofLp 0 ^ 2 * v.ofLp 1] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (2 * x.ofLp 1 ^ 2) • p0 + (4 * x.ofLp 0 * x.ofLp 1 - 2) • p1
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (4 * x.ofLp 0 * x.ofLp 1 - 2) • p0 + (2 * x.ofLp 0 ^ 2) • p1
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi ![L0, L1])
  have hcoord0 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 1) L0 x := by
    have hmul := (((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)).sub_const 1).const_mul 2
    refine (hmul.mul (hasFDerivAt_coord 1 x)).congr_fderiv ?_
    ext w
    simp [L0, p0, p1]
    ring
  have hcoord1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 0) L1 x := by
    have hmul := (((hasFDerivAt_coord 0 x).mul (hasFDerivAt_coord 1 x)).sub_const 1).const_mul 2
    refine (hmul.mul (hasFDerivAt_coord 0 x)).congr_fderiv ?_
    ext w
    simp [L1, p0, p1]
    ring
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ![2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 1,
          2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 0])
      (ContinuousLinearMap.pi ![L0, L1]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hcoord0
    · exact hcoord1
  have hgrad : HasFDerivAt (gradient exampleFun) H x := by
    have hfun : gradient exampleFun = fun y ↦ e.symm
        ![2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 1,
          2 * (y.ofLp 0 * y.ofLp 1 - 1) * y.ofLp 0] := by
      ext y i
      rw [gradient_exampleFun]
      rfl
    rw [hfun]
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  rw [← TauCeti.fderiv_gradient, hgrad.fderiv]
  ext i
  fin_cases i <;> simp [H, e, L0, L1, p0, p1]

/-- The normalized Hessian trace of `exampleFun` equals `x₁² + x₂²`. -/
@[simp]
theorem normalizedHessianTrace_exampleFun (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedHessianTrace exampleFun x = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [normalizedHessianTrace_def, finrank_euclideanSpace_fin]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply]
  have hb0 : b 0 = EuclideanSpace.single 0 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = EuclideanSpace.single 1 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hr : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2, b.repr w i = w.ofLp i := by
    intro w i
    simp [b]
  rw [hr, hr, hb0, hb1]
  change ((TauCeti.hessianOperator exampleFun x (EuclideanSpace.single 0 1)).ofLp 0 +
      (TauCeti.hessianOperator exampleFun x (EuclideanSpace.single 1 1)).ofLp 1) /
      (2 : ℕ) = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
  rw [hessianOperator_exampleFun_apply, hessianOperator_exampleFun_apply]
  simp
  ring

/-- The normalized Hessian trace of `exampleFun` is nonnegative everywhere. -/
theorem normalizedHessianTrace_exampleFun_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ normalizedHessianTrace exampleFun x := by
  rw [normalizedHessianTrace_exampleFun]
  positivity

/-- The normalized Hessian trace of `exampleFun` vanishes uniquely at the origin `(0, 0)`. -/
theorem normalizedHessianTrace_exampleFun_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    normalizedHessianTrace exampleFun x = 0 ↔ x = 0 := by
  rw [normalizedHessianTrace_exampleFun]
  constructor
  · intro h
    have h0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have h1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    ext i
    fin_cases i <;> simp [h0, h1]
  · rintro rfl
    simp

/-- On `exampleXStar`, the normalized Hessian trace is bounded below by `2`. -/
theorem two_le_normalizedHessianTrace_exampleFun_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ exampleXStar) :
    2 ≤ normalizedHessianTrace exampleFun x := by
  rw [normalizedHessianTrace_exampleFun]
  have hprod : x.ofLp 0 * x.ofLp 1 = 1 := (mem_exampleXStar_iff x).mp hx
  nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]

/-- Restricted to `exampleXStar`, the normalized Hessian trace attains its minimum value `2`
if and only if `x = (1, 1)` or `x = (-1, -1)`. -/
theorem normalizedHessianTrace_exampleFun_eq_two_iff_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ exampleXStar) :
    normalizedHessianTrace exampleFun x = 2 ↔ x = oneOneVec ∨ x = -oneOneVec := by
  rw [normalizedHessianTrace_exampleFun]
  have hprod : x.ofLp 0 * x.ofLp 1 = 1 := (mem_exampleXStar_iff x).mp hx
  constructor
  · intro htr
    have hdiff : (x.ofLp 0 - x.ofLp 1) ^ 2 = 0 := by nlinarith
    have heq : x.ofLp 0 = x.ofLp 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
    have hsq : x.ofLp 0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left
      ext i
      fin_cases i <;> simp [h1, ← heq]
    · right
      ext i
      fin_cases i <;> simp [hm1, ← heq]
  · rintro (rfl | rfl) <;> simp <;> norm_num

private def phiArgPos (c : ℝ) : ℝ :=
  (c + √(c ^ 2 + 4)) / 2

private def phiArgNeg (c : ℝ) : ℝ :=
  (-c + √(c ^ 2 + 4)) / 2

private theorem phiArg_mul (c : ℝ) : phiArgPos c * phiArgNeg c = 1 := by
  have h4 : (0 : ℝ) ≤ c ^ 2 + 4 := by positivity
  calc
    phiArgPos c * phiArgNeg c = ((√(c ^ 2 + 4)) ^ 2 - c ^ 2) / 4 := by
      dsimp only [phiArgPos, phiArgNeg]
      ring
    _ = 1 := by
      rw [Real.sq_sqrt h4]
      ring

private theorem phiArg_add (c : ℝ) : phiArgPos c + phiArgNeg c = √(c ^ 2 + 4) := by
  dsimp only [phiArgPos, phiArgNeg]
  ring

private theorem two_le_sqrt_sq_add_four (c : ℝ) : 2 ≤ √(c ^ 2 + 4) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c])

private theorem phiArgPos_pos (c : ℝ) : 0 < phiArgPos c := by
  have hmul := phiArg_mul c
  have hadd := phiArg_add c
  have h2 := two_le_sqrt_sq_add_four c
  by_contra! hle
  have hneg : phiArgNeg c ≤ 0 := by nlinarith
  linarith

private theorem phiArgNeg_pos (c : ℝ) : 0 < phiArgNeg c := by
  have hmul := phiArg_mul c
  have hpos := phiArgPos_pos c
  nlinarith

private def examplePhiPos (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  !₂[√(phiArgPos c), √(phiArgNeg c)]

/-- Explicit gradient-flow limit map `Φ` for `exampleFun`, constructed from the conserved
quantity `c = x₁² - x₂²` on each open half-plane separated by `x₁ + x₂ = 0`. On the positive
quadrant `{x | 0 < x₁ ∧ 0 < x₂}`, `Φ(x)` equals
`(√((c + √(c² + 4))/2), √((-c + √(c² + 4))/2))`. -/
def examplePhi (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  let s : ℝ := if 0 ≤ x.ofLp 0 + x.ofLp 1 then 1 else -1
  !₂[s * √((c + √(c ^ 2 + 4)) / 2), s * √((-c + √(c ^ 2 + 4)) / 2)]

/-- Explicit formula for `examplePhi`. -/
theorem examplePhi_def (x : EuclideanSpace ℝ (Fin 2)) :
    examplePhi x =
      let c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
      let s : ℝ := if 0 ≤ x.ofLp 0 + x.ofLp 1 then 1 else -1
      !₂[s * √((c + √(c ^ 2 + 4)) / 2), s * √((-c + √(c ^ 2 + 4)) / 2)] := by
  rfl

/-- Explicit conserved-quantity formula for `examplePhi` on the positive quadrant
`{x | 0 < x₁ ∧ 0 < x₂}`. -/
theorem examplePhi_of_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x.ofLp 0) (hx1 : 0 < x.ofLp 1) :
    examplePhi x =
      let c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
      !₂[√((c + √(c ^ 2 + 4)) / 2), √((-c + √(c ^ 2 + 4)) / 2)] := by
  have hsum : 0 ≤ x.ofLp 0 + x.ofLp 1 := by linarith
  rw [examplePhi_def]
  simp [hsum]

private theorem examplePhi_ofLp_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (examplePhi x).ofLp 0 =
      (if 0 ≤ x.ofLp 0 + x.ofLp 1 then (1 : ℝ) else -1) *
        √(phiArgPos (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)) := by
  rfl

private theorem examplePhi_ofLp_one (x : EuclideanSpace ℝ (Fin 2)) :
    (examplePhi x).ofLp 1 =
      (if 0 ≤ x.ofLp 0 + x.ofLp 1 then (1 : ℝ) else -1) *
        √(phiArgNeg (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)) := by
  rfl

/-- `examplePhi` maps every point into `exampleXStar`. -/
theorem examplePhi_mem_exampleXStar (x : EuclideanSpace ℝ (Fin 2)) :
    examplePhi x ∈ exampleXStar := by
  rw [mem_exampleXStar_iff, examplePhi_ofLp_zero, examplePhi_ofLp_one]
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hmul : √(phiArgPos c) * √(phiArgNeg c) = 1 := by
    rw [← Real.sqrt_mul (phiArgPos_pos c).le, phiArg_mul, Real.sqrt_one]
  split_ifs <;> linear_combination hmul

private theorem examplePhi_sq_sub_sq (x : EuclideanSpace ℝ (Fin 2)) :
    (examplePhi x).ofLp 0 ^ 2 - (examplePhi x).ofLp 1 ^ 2 =
      x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 := by
  rw [examplePhi_ofLp_zero, examplePhi_ofLp_one]
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hp : (√(phiArgPos c)) ^ 2 = (c + √(c ^ 2 + 4)) / 2 :=
    Real.sq_sqrt (phiArgPos_pos c).le
  have hq : (√(phiArgNeg c)) ^ 2 = (-c + √(c ^ 2 + 4)) / 2 :=
    Real.sq_sqrt (phiArgNeg_pos c).le
  split_ifs <;> linear_combination hp - hq

/-- `examplePhi` is idempotent everywhere. -/
@[simp]
theorem examplePhi_idem (x : EuclideanSpace ℝ (Fin 2)) :
    examplePhi (examplePhi x) = examplePhi x := by
  have hc := examplePhi_sq_sub_sq x
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hu0 : 0 < √(phiArgPos c) := Real.sqrt_pos.mpr (phiArgPos_pos c)
  have hu1 : 0 < √(phiArgNeg c) := Real.sqrt_pos.mpr (phiArgNeg_pos c)
  by_cases hsum : 0 ≤ x.ofLp 0 + x.ofLp 1
  · have hy_sum : 0 ≤ (examplePhi x).ofLp 0 + (examplePhi x).ofLp 1 := by
      rw [examplePhi_ofLp_zero, examplePhi_ofLp_one]
      simp only [hsum, ↓reduceIte, one_mul]; linarith
    ext i; fin_cases i
    · dsimp; rw [examplePhi_ofLp_zero (examplePhi x), hc]; simp only [hy_sum, ↓reduceIte]
      rw [examplePhi_ofLp_zero x]; simp only [hsum, ↓reduceIte]; rfl
    · dsimp; rw [examplePhi_ofLp_one (examplePhi x), hc]; simp only [hy_sum, ↓reduceIte]
      rw [examplePhi_ofLp_one x]; simp only [hsum, ↓reduceIte]; rfl
  · have hy_sum : ¬ 0 ≤ (examplePhi x).ofLp 0 + (examplePhi x).ofLp 1 := by
      rw [examplePhi_ofLp_zero, examplePhi_ofLp_one]
      simp only [hsum, ↓reduceIte, neg_mul, one_mul]; linarith
    ext i; fin_cases i
    · dsimp; rw [examplePhi_ofLp_zero (examplePhi x), hc]; simp only [hy_sum, ↓reduceIte]
      rw [examplePhi_ofLp_zero x]; simp only [hsum, ↓reduceIte]; rfl
    · dsimp; rw [examplePhi_ofLp_one (examplePhi x), hc]; simp only [hy_sum, ↓reduceIte]
      rw [examplePhi_ofLp_one x]; simp only [hsum, ↓reduceIte]; rfl

/-- `examplePhi` fixes every point of `exampleXStar`. -/
theorem examplePhi_eq_self_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ exampleXStar) :
    examplePhi x = x := by
  have hprod : x.ofLp 0 * x.ofLp 1 = 1 := (mem_exampleXStar_iff x).mp hx
  have hc := examplePhi_sq_sub_sq x
  have hphi_prod : (examplePhi x).ofLp 0 * (examplePhi x).ofLp 1 = 1 :=
    (mem_exampleXStar_iff (examplePhi x)).mp (examplePhi_mem_exampleXStar x)
  set y := examplePhi x
  have hfac : (y.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 - x.ofLp 0 ^ 2) = 0 := by
    calc
      (y.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 - x.ofLp 0 ^ 2)
        = y.ofLp 0 ^ 2 * (y.ofLp 0 ^ 2 - (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)) -
            (x.ofLp 0 * x.ofLp 1) ^ 2 := by ring
      _ = y.ofLp 0 ^ 2 * (y.ofLp 0 ^ 2 - (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2)) - 1 ^ 2 := by
            rw [← hc, hprod]
      _ = (y.ofLp 0 * y.ofLp 1) ^ 2 - 1 := by ring
      _ = 0 := by rw [hphi_prod]; ring
  have hpos_denom : 0 < y.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    have hx1_ne : x.ofLp 1 ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    positivity
  have hsq0 : y.ofLp 0 ^ 2 = x.ofLp 0 ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos_denom.ne')
  have hsq1 : y.ofLp 1 ^ 2 = x.ofLp 1 ^ 2 := by linarith
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hu0 : 0 < √(phiArgPos c) := Real.sqrt_pos.mpr (phiArgPos_pos c)
  have hu1 : 0 < √(phiArgNeg c) := Real.sqrt_pos.mpr (phiArgNeg_pos c)
  by_cases hx0 : 0 < x.ofLp 0
  · have hx1 : 0 < x.ofLp 1 := by nlinarith
    have hsum : 0 ≤ x.ofLp 0 + x.ofLp 1 := by linarith
    have hy0_pos : 0 < y.ofLp 0 := by
      dsimp only [y]; rw [examplePhi_ofLp_zero]; simp only [hsum, ↓reduceIte, one_mul]; exact hu0
    have hy1_pos : 0 < y.ofLp 1 := by
      dsimp only [y]; rw [examplePhi_ofLp_one]; simp only [hsum, ↓reduceIte, one_mul]; exact hu1
    ext i; fin_cases i <;> dsimp <;> nlinarith
  · have hx0_neg : x.ofLp 0 < 0 := lt_of_le_of_ne (not_lt.mp hx0) (fun h0 ↦ by simp [h0] at hprod)
    have hx1_neg : x.ofLp 1 < 0 := by nlinarith
    have hsum : ¬ 0 ≤ x.ofLp 0 + x.ofLp 1 := by linarith
    have hy0_neg : y.ofLp 0 < 0 := by
      dsimp only [y]; rw [examplePhi_ofLp_zero]
      simp only [hsum, ↓reduceIte, neg_mul, one_mul, Left.neg_neg_iff]; exact hu0
    have hy1_neg : y.ofLp 1 < 0 := by
      dsimp only [y]; rw [examplePhi_ofLp_one]
      simp only [hsum, ↓reduceIte, neg_mul, one_mul, Left.neg_neg_iff]; exact hu1
    ext i; fin_cases i <;> dsimp <;> nlinarith

/-- Composing `normalizedHessianTrace exampleFun` with `examplePhi` yields
`√((x₁² - x₂²)² + 4)` everywhere. -/
theorem normalizedHessianTrace_exampleFun_comp_examplePhi (x : EuclideanSpace ℝ (Fin 2)) :
    (normalizedHessianTrace exampleFun ∘ examplePhi) x =
      √((x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) ^ 2 + 4) := by
  simp only [Function.comp_apply, normalizedHessianTrace_exampleFun, examplePhi_ofLp_zero,
    examplePhi_ofLp_one]
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hp : (√(phiArgPos c)) ^ 2 = (c + √(c ^ 2 + 4)) / 2 :=
    Real.sq_sqrt (phiArgPos_pos c).le
  have hq : (√(phiArgNeg c)) ^ 2 = (-c + √(c ^ 2 + 4)) / 2 :=
    Real.sq_sqrt (phiArgNeg_pos c).le
  split_ifs <;> linear_combination hp + hq

/-- Explicit gradient of `normalizedHessianTrace exampleFun ∘ examplePhi`. -/
theorem gradient_normalizedHessianTrace_comp_examplePhi (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (normalizedHessianTrace exampleFun ∘ examplePhi) x =
      let c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
      !₂[2 * c * x.ofLp 0 / √(c ^ 2 + 4), -(2 * c * x.ofLp 1) / √(c ^ 2 + 4)] := by
  have hfun : normalizedHessianTrace exampleFun ∘ examplePhi =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ √((y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2) ^ 2 + 4) := by
    ext y
    exact normalizedHessianTrace_exampleFun_comp_examplePhi y
  rw [hfun]
  let c : ℝ := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hc_deriv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2) _ x :=
    (hp0.pow 2).sub (hp1.pow 2)
  have hinner : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2) ^ 2 + 4) _ x :=
    (hc_deriv.pow 2).add_const 4
  have h4ne : c ^ 2 + 4 ≠ 0 := by positivity
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(c ^ 2 + 4))) (c ^ 2 + 4) :=
    Real.hasDerivAt_sqrt h4ne
  have htot := hsqrt.comp_hasFDerivAt x hinner
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two, c]
  ring

/-- `(1, 1)` is an exact flat local minimum of `exampleFun`. -/
theorem isFlatLocalMin_oneOneVec :
    IsFlatLocalMin exampleFun examplePhi exampleXStar oneOneVec := by
  rw [isFlatLocalMin_iff]
  refine ⟨oneOneVec_mem_exampleXStar, ?_⟩
  rw [gradient_normalizedHessianTrace_comp_examplePhi]
  ext i
  fin_cases i <;> simp

/-- `(-1, -1)` is an exact flat local minimum of `exampleFun`. -/
theorem isFlatLocalMin_neg_oneOneVec :
    IsFlatLocalMin exampleFun examplePhi exampleXStar (-oneOneVec) := by
  rw [isFlatLocalMin_iff]
  refine ⟨neg_oneOneVec_mem_exampleXStar, ?_⟩
  rw [gradient_normalizedHessianTrace_comp_examplePhi]
  ext i
  fin_cases i <;> simp

/-- `(2, 1/2)` belongs to `exampleXStar` but is not a flat local minimum of `exampleFun`. -/
theorem not_isFlatLocalMin_twoHalfVec :
    ¬ IsFlatLocalMin exampleFun examplePhi exampleXStar twoHalfVec := by
  rw [isFlatLocalMin_iff]
  rintro ⟨_, hgrad⟩
  have h0 : (gradient (normalizedHessianTrace exampleFun ∘ examplePhi) twoHalfVec).ofLp 0 = 0 := by
    rw [hgrad]
    rfl
  rw [gradient_normalizedHessianTrace_comp_examplePhi] at h0
  simp only [twoHalfVec_ofLp_zero, twoHalfVec_ofLp_one, Matrix.cons_val_zero] at h0
  have hpos : (0 : ℝ) < √(((2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2) ^ 2 + 4) := by positivity
  have hnum : (2 : ℝ) * (2 ^ 2 - (1 / 2) ^ 2) * 2 ≠ 0 := by norm_num
  exact div_ne_zero hnum hpos.ne' h0

section NeighborhoodVerification

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def exampleXStarPos : Set E2 :=
  {x ∈ exampleXStar | 0 < x.ofLp 0}

private theorem thickening_pos_subset :
    Metric.thickening (1 / 8) exampleXStarPos ⊆ Metric.thickening (1 / 8) exampleXStar := by
  intro z hz
  rcases Metric.mem_thickening_iff.mp hz with ⟨w, hw, hzw⟩
  exact Metric.mem_thickening_iff.mpr ⟨w, hw.1, hzw⟩

private theorem norm_sq_eq_coords (x : E2) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp

private theorem norm_sub_sq_eq_coords (x y : E2) :
    ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 := by
  rw [norm_sq_eq_coords]
  rfl

private theorem abs_coord_le_norm (x : E2) (i : Fin 2) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_coords]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private theorem neg_gradient_exampleFun_ofLp_zero (z : E2) :
    (-gradient exampleFun z).ofLp 0 = -2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 1 := by
  rw [gradient_exampleFun]
  change -(2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 1) = _
  ring

private theorem neg_gradient_exampleFun_ofLp_one (z : E2) :
    (-gradient exampleFun z).ofLp 1 = -2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 0 := by
  rw [gradient_exampleFun]
  change -(2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 0) = _
  ring

private theorem norm_gradient_exampleFun_sq (x : E2) :
    ‖gradient exampleFun x‖ ^ 2 = 4 * exampleFun x * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_coords, norm_sq_eq_coords, gradient_exampleFun, exampleFun_apply]
  have h0 : (!₂[2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 1,
      2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 0] : E2).ofLp 0 =
      2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 1 := rfl
  have h1 : (!₂[2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 1,
      2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 0] : E2).ofLp 1 =
      2 * (x.ofLp 0 * x.ofLp 1 - 1) * x.ofLp 0 := rfl
  rw [h0, h1]
  ring

private theorem contDiff_examplePhiPos : ContDiff ℝ ∞ examplePhiPos := by
  have hc : ContDiff ℝ ∞ (fun x : E2 ↦ x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) :=
    ((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).pow 2).sub
      ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).pow 2)
  have hrad : ContDiff ℝ ∞ (fun x : E2 ↦ √((x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) ^ 2 + 4)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hne : (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) ^ 2 + 4 ≠ 0 := by positivity
    exact (Real.contDiffAt_sqrt hne).comp x ((hc.pow 2).add contDiff_const).contDiffAt
  have hpos_arg : ContDiff ℝ ∞ (fun x : E2 ↦ phiArgPos (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)) :=
    (hc.add hrad).div_const 2
  have hneg_arg : ContDiff ℝ ∞ (fun x : E2 ↦ phiArgNeg (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2)) :=
    (hc.neg.add hrad).div_const 2
  have h0 : ContDiff ℝ ∞ (fun x : E2 ↦ √(phiArgPos (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_sqrt (phiArgPos_pos _).ne').comp x hpos_arg.contDiffAt
  have h1 : ContDiff ℝ ∞ (fun x : E2 ↦ √(phiArgNeg (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2))) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_sqrt (phiArgNeg_pos _).ne').comp x hneg_arg.contDiffAt
  refine contDiff_piLp' (p := 2) fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

private theorem sum_pos_of_dist_lt_pos {x y : E2} (hy : y ∈ exampleXStarPos)
    (hxy : dist x y < 1 / 8) :
    0 < x.ofLp 0 + x.ofLp 1 := by
  rcases hy with ⟨hy_mem, hy0⟩
  have hprod : y.ofLp 0 * y.ofLp 1 = 1 := (mem_exampleXStar_iff y).mp hy_mem
  have hy1 : 0 < y.ofLp 1 := by nlinarith
  have hysum : 2 ≤ y.ofLp 0 + y.ofLp 1 := by nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1)]
  have hd0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 0
  have hd1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) 1
  rw [dist_eq_norm] at hxy
  linarith [abs_le.mp (hd0.trans hxy.le), abs_le.mp (hd1.trans hxy.le)]

private theorem examplePhi_eq_pos_of_sum_pos {z : E2} (hz : 0 < z.ofLp 0 + z.ofLp 1) :
    examplePhi z = examplePhiPos z := by
  ext i
  fin_cases i
  · dsimp [examplePhiPos]
    rw [examplePhi_ofLp_zero]
    simp [hz.le]
  · dsimp [examplePhiPos]
    rw [examplePhi_ofLp_one]
    simp [hz.le]

private theorem examplePhi_eq_neg_of_sum_neg {z : E2} (hz : z.ofLp 0 + z.ofLp 1 < 0) :
    examplePhi z = -examplePhiPos z := by
  have hnot : ¬ 0 ≤ z.ofLp 0 + z.ofLp 1 := not_le.mpr hz
  ext i
  fin_cases i
  · dsimp [examplePhiPos]
    rw [examplePhi_ofLp_zero]
    simp [hnot]
  · dsimp [examplePhiPos]
    rw [examplePhi_ofLp_one]
    simp [hnot]

private theorem contDiffOn_examplePhi :
    ContDiffOn ℝ 2 examplePhi (Metric.thickening (1 / 8) exampleXStar) := by
  intro x hx
  rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  have hprod : y.ofLp 0 * y.ofLp 1 = 1 := (mem_exampleXStar_iff y).mp hy
  by_cases hy0 : 0 < y.ofLp 0
  · have hsum : 0 < x.ofLp 0 + x.ofLp 1 := sum_pos_of_dist_lt_pos ⟨hy, hy0⟩ hxy
    have hopen : IsOpen {z : E2 | 0 < z.ofLp 0 + z.ofLp 1} :=
      isOpen_lt continuous_const
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
    have heq : examplePhi =ᶠ[𝓝 x] examplePhiPos := by
      filter_upwards [hopen.mem_nhds hsum] with z hz
      exact examplePhi_eq_pos_of_sum_pos hz
    exact ((contDiff_examplePhiPos.contDiffAt.of_le (by decide)).congr_of_eventuallyEq
      heq).contDiffWithinAt
  · have hy0_neg : y.ofLp 0 < 0 :=
      lt_of_le_of_ne (not_lt.mp hy0) (fun h0 ↦ by simp [h0] at hprod)
    have hneg_mem : -y ∈ exampleXStarPos :=
      ⟨by rw [mem_exampleXStar_iff]; simp [hprod], by simp [hy0_neg]⟩
    have hdist_neg : dist (-x) (-y) < 1 / 8 := by simpa [dist_neg_neg] using hxy
    have hsum_neg : 0 < (-x).ofLp 0 + (-x).ofLp 1 := sum_pos_of_dist_lt_pos hneg_mem hdist_neg
    have hsum : x.ofLp 0 + x.ofLp 1 < 0 := by
      have h0 : (-x).ofLp 0 = -x.ofLp 0 := rfl
      have h1 : (-x).ofLp 1 = -x.ofLp 1 := rfl
      linarith
    have hopen : IsOpen {z : E2 | z.ofLp 0 + z.ofLp 1 < 0} :=
      isOpen_lt
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
          ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
        continuous_const
    have heq : examplePhi =ᶠ[𝓝 x] fun z ↦ -examplePhiPos z := by
      filter_upwards [hopen.mem_nhds hsum] with z hz
      exact examplePhi_eq_neg_of_sum_neg hz
    exact (((contDiff_examplePhiPos.neg).contDiffAt.of_le (by decide)).congr_of_eventuallyEq
      heq).contDiffWithinAt

private theorem local_pl_exampleFun {x : E2}
    (hx : x ∈ Metric.thickening (1 / 8) exampleXStar) :
    exampleFun x - exampleFun (examplePhi x) ≤ (1 / (2 * 1)) * ‖gradient exampleFun x‖ ^ 2 := by
  rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  have hy_norm_sq : 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_eq_coords, ← normalizedHessianTrace_exampleFun]
    exact two_le_normalizedHessianTrace_exampleFun_of_mem hy
  have hy_norm : 5 / 4 ≤ ‖y‖ := by
    have hsq : (5 / 4 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := by linarith
    have h54 : (0 : ℝ) ≤ 5 / 4 := by norm_num
    simpa [Real.sqrt_sq h54, Real.sqrt_sq (norm_nonneg y)] using Real.sqrt_le_sqrt hsq
  rw [dist_eq_norm] at hxy
  have hx_norm : 1 ≤ ‖x‖ := by
    have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
    rw [norm_sub_rev y x] at htri
    linarith
  have hx_sq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  have hphi0 : exampleFun (examplePhi x) = 0 :=
    (exampleFun_eq_zero_iff _).mpr (examplePhi_mem_exampleXStar x)
  rw [hphi0, sub_zero, norm_gradient_exampleFun_sq]
  nlinarith [exampleFun_nonneg x]

private theorem examplePhiPos_mem_pos (x : E2) : examplePhiPos x ∈ exampleXStarPos := by
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  refine ⟨?_, Real.sqrt_pos.mpr (phiArgPos_pos c)⟩
  rw [mem_exampleXStar_iff]
  change √(phiArgPos c) * √(phiArgNeg c) = 1
  rw [← Real.sqrt_mul (phiArgPos_pos c).le, phiArg_mul, Real.sqrt_one]

private theorem examplePhiPos_sq_sub_sq (x : E2) :
    (examplePhiPos x).ofLp 0 ^ 2 - (examplePhiPos x).ofLp 1 ^ 2 =
      x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 := by
  set c := x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2
  change (√(phiArgPos c)) ^ 2 - (√(phiArgNeg c)) ^ 2 = c
  rw [Real.sq_sqrt (phiArgPos_pos c).le, Real.sq_sqrt (phiArgNeg_pos c).le]
  dsimp only [phiArgPos, phiArgNeg]
  ring

private theorem norm_sub_examplePhiPos_lt_half {x y : E2} (hy : y ∈ exampleXStarPos)
    (hxy : dist x y < 1 / 8) :
    ‖x - examplePhiPos x‖ < 1 / 2 := by
  set u := examplePhiPos x
  rcases examplePhiPos_mem_pos x with ⟨hu_mem, hu0⟩
  rcases hy with ⟨hy_mem, hy0⟩
  have hu_prod : u.ofLp 0 * u.ofLp 1 = 1 := (mem_exampleXStar_iff u).mp hu_mem
  have hy_prod : y.ofLp 0 * y.ofLp 1 = 1 := (mem_exampleXStar_iff y).mp hy_mem
  have hu1 : 0 < u.ofLp 1 := by nlinarith
  have hy1 : 0 < y.ofLp 1 := by nlinarith
  have hc : u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2 = x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2 :=
    examplePhiPos_sq_sub_sq x
  have hu1_sub : u.ofLp 1 - y.ofLp 1 = -u.ofLp 1 * y.ofLp 1 * (u.ofLp 0 - y.ofLp 0) := by
    calc
      u.ofLp 1 - y.ofLp 1
        = u.ofLp 1 * (y.ofLp 0 * y.ofLp 1) - (u.ofLp 0 * u.ofLp 1) * y.ofLp 1 := by
          rw [hy_prod, hu_prod]; ring
      _ = -u.ofLp 1 * y.ofLp 1 * (u.ofLp 0 - y.ofLp 0) := by ring
  let A := u.ofLp 0 + y.ofLp 0 + u.ofLp 1 ^ 2 * y.ofLp 1 + u.ofLp 1 * y.ofLp 1 ^ 2
  have hcdiff : (x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) - (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2) =
      (u.ofLp 0 - y.ofLp 0) * A := by
    rw [← hc]
    calc
      (u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2) - (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2)
        = (u.ofLp 0 - y.ofLp 0) * (u.ofLp 0 + y.ofLp 0) -
            (u.ofLp 1 - y.ofLp 1) * (u.ofLp 1 + y.ofLp 1) := by ring
      _ = (u.ofLp 0 - y.ofLp 0) * A := by rw [hu1_sub]; dsimp only [A]; ring
  have hA_sq : (1 + u.ofLp 1 ^ 2 * y.ofLp 1 ^ 2) * ‖y‖ ^ 2 ≤ A ^ 2 := by
    rw [norm_sq_eq_coords]
    have hrem : 0 ≤ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 4 * y.ofLp 1 ^ 2 + u.ofLp 1 ^ 2 + y.ofLp 1 ^ 2 +
        2 * u.ofLp 0 * y.ofLp 0 + 2 * u.ofLp 0 * u.ofLp 1 ^ 2 * y.ofLp 1 +
        2 * y.ofLp 0 * u.ofLp 1 * y.ofLp 1 ^ 2 + 2 * u.ofLp 1 ^ 3 * y.ofLp 1 ^ 3 := by positivity
    have hid : A ^ 2 - (1 + u.ofLp 1 ^ 2 * y.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) =
        u.ofLp 0 ^ 2 + u.ofLp 1 ^ 4 * y.ofLp 1 ^ 2 + u.ofLp 1 ^ 2 + y.ofLp 1 ^ 2 +
          2 * u.ofLp 0 * y.ofLp 0 + 2 * u.ofLp 0 * u.ofLp 1 ^ 2 * y.ofLp 1 +
          2 * y.ofLp 0 * u.ofLp 1 * y.ofLp 1 ^ 2 + 2 * u.ofLp 1 ^ 3 * y.ofLp 1 ^ 3 := by
      dsimp only [A]
      calc
        (u.ofLp 0 + y.ofLp 0 + u.ofLp 1 ^ 2 * y.ofLp 1 + u.ofLp 1 * y.ofLp 1 ^ 2) ^ 2 -
            (1 + u.ofLp 1 ^ 2 * y.ofLp 1 ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)
          = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 4 * y.ofLp 1 ^ 2 +
              (2 * (y.ofLp 0 * y.ofLp 1) - (y.ofLp 0 * y.ofLp 1) ^ 2) * u.ofLp 1 ^ 2 +
              (2 * (u.ofLp 0 * u.ofLp 1) - 1) * y.ofLp 1 ^ 2 +
              2 * u.ofLp 0 * y.ofLp 0 + 2 * u.ofLp 0 * u.ofLp 1 ^ 2 * y.ofLp 1 +
              2 * y.ofLp 0 * u.ofLp 1 * y.ofLp 1 ^ 2 + 2 * u.ofLp 1 ^ 3 * y.ofLp 1 ^ 3 := by ring
        _ = _ := by rw [hy_prod, hu_prod]; ring
    linarith
  have hu_sub_sq : ‖u - y‖ ^ 2 * ‖y‖ ^ 2 ≤
      ((x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) - (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2)) ^ 2 := by
    have hnorm_u :
        ‖u - y‖ ^ 2 = (u.ofLp 0 - y.ofLp 0) ^ 2 * (1 + u.ofLp 1 ^ 2 * y.ofLp 1 ^ 2) := by
      rw [norm_sub_sq_eq_coords, hu1_sub]
      ring
    rw [hnorm_u, hcdiff, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hA_sq (sq_nonneg _)
  have hcs : ((x.ofLp 0 ^ 2 - x.ofLp 1 ^ 2) - (y.ofLp 0 ^ 2 - y.ofLp 1 ^ 2)) ^ 2 ≤
      ‖x - y‖ ^ 2 * ‖x + y‖ ^ 2 := by
    rw [norm_sub_sq_eq_coords]
    have hplus : ‖x + y‖ ^ 2 = (x.ofLp 0 + y.ofLp 0) ^ 2 + (x.ofLp 1 + y.ofLp 1) ^ 2 := by
      rw [norm_sq_eq_coords]
      rfl
    rw [hplus]
    nlinarith [sq_nonneg ((x.ofLp 0 - y.ofLp 0) * (x.ofLp 1 + y.ofLp 1) +
      (x.ofLp 1 - y.ofLp 1) * (x.ofLp 0 + y.ofLp 0))]
  rw [dist_eq_norm] at hxy
  have hy_norm_ge : 1 ≤ ‖y‖ := by
    have h2 : 2 ≤ ‖y‖ ^ 2 := by
      rw [norm_sq_eq_coords, ← normalizedHessianTrace_exampleFun]
      exact two_le_normalizedHessianTrace_exampleFun_of_mem hy_mem
    nlinarith [norm_nonneg y]
  have hxy_sum : ‖x + y‖ ≤ 2 * ‖y‖ + ‖x - y‖ := by
    calc
      ‖x + y‖ = ‖(x - y) + 2 • y‖ := by congr 1; ext i; simp; ring
      _ ≤ ‖x - y‖ + ‖(2 : ℝ) • y‖ := norm_add_le _ _
      _ = 2 * ‖y‖ + ‖x - y‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hprod_bound : (‖u - y‖ * ‖y‖) ^ 2 ≤ (‖x - y‖ * (2 * ‖y‖ + ‖x - y‖)) ^ 2 := by
    rw [mul_pow]
    refine (hu_sub_sq.trans hcs).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy_sum 2) (sq_nonneg _)
  have hmul_le : ‖u - y‖ * ‖y‖ ≤ ‖x - y‖ * (2 * ‖y‖ + ‖x - y‖) := by
    have hnonneg : 0 ≤ ‖x - y‖ * (2 * ‖y‖ + ‖x - y‖) := by positivity
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ‖u - y‖ * ‖y‖), Real.sqrt_sq hnonneg] using
      Real.sqrt_le_sqrt hprod_bound
  have hsum_lt : 2 * ‖y‖ + ‖x - y‖ < 3 * ‖y‖ := by linarith
  have hprod_lt : ‖x - y‖ * (2 * ‖y‖ + ‖x - y‖) < (1 / 8) * (3 * ‖y‖) :=
    mul_lt_mul'' hxy hsum_lt (norm_nonneg _) (by positivity)
  have hu_lt : ‖u - y‖ < 3 / 8 :=
    lt_of_mul_lt_mul_right (hmul_le.trans_lt (by linarith)) (by positivity : (0 : ℝ) ≤ ‖y‖)
  have htri := dist_triangle x y u
  simp only [dist_eq_norm, norm_sub_rev y u] at htri
  linarith

private def clampCoord (R s : ℝ) : ℝ :=
  max (-R) (min R s)

private theorem abs_clampCoord_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) :
    |clampCoord R s| ≤ R := by
  dsimp only [clampCoord]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left R s)⟩

private theorem clampCoord_eq_self {R s : ℝ} (hs : |s| ≤ R) :
    clampCoord R s = s := by
  rcases abs_le.mp hs with ⟨h1, h2⟩
  dsimp only [clampCoord]
  rw [min_eq_right h2, max_eq_right h1]

private theorem abs_min_const_sub_le (R s t : ℝ) :
    |min R s - min R t| ≤ |s - t| := by
  rcases le_total R s with hs | hs <;> rcases le_total R t with ht | ht <;>
    simp only [min_eq_left, min_eq_right, hs, ht, abs_le, neg_le] <;>
    exact ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
      by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩

private theorem abs_max_const_sub_le (L s t : ℝ) :
    |max L s - max L t| ≤ |s - t| := by
  rcases le_total L s with hs | hs <;> rcases le_total L t with ht | ht <;>
    simp only [max_eq_left, max_eq_right, hs, ht, abs_le, neg_le] <;>
    exact ⟨by linarith [le_abs_self (s - t), neg_le_abs (s - t)],
      by linarith [le_abs_self (s - t), neg_le_abs (s - t)]⟩

private theorem abs_clampCoord_sub_le (R s t : ℝ) :
    |clampCoord R s - clampCoord R t| ≤ |s - t| :=
  (abs_max_const_sub_le (-R) _ _).trans (abs_min_const_sub_le R s t)

private def clampVec (R : ℝ) (z : E2) : E2 :=
  !₂[clampCoord R (z.ofLp 0), clampCoord R (z.ofLp 1)]

private theorem clampVec_eq_self {R : ℝ} {z : E2} (hz : ‖z‖ ≤ R) :
    clampVec R z = z := by
  ext i; fin_cases i
  · exact clampCoord_eq_self ((abs_coord_le_norm z 0).trans hz)
  · exact clampCoord_eq_self ((abs_coord_le_norm z 1).trans hz)

private def clampedNegGrad (R : ℝ) (z : E2) : E2 :=
  -gradient exampleFun (clampVec R z)

private theorem abs_negGrad_coord_sub_le {R a b a' b' D : ℝ}
    (ha' : |a'| ≤ R) (hb : |b| ≤ R) (hb' : |b'| ≤ R)
    (hda : |a - a'| ≤ D) (hdb : |b - b'| ≤ D) :
    |(-2 * (a * b - 1) * b) - (-2 * (a' * b' - 1) * b')| ≤ (6 * R ^ 2 + 2) * D := by
  have hb2 : b ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hb]
  have hab_sum : |a'| * |b + b'| ≤ 2 * R ^ 2 := by
    have hbb : |b + b'| ≤ 2 * R := by linarith [abs_add_le b b']
    nlinarith [abs_nonneg a', abs_nonneg (b + b')]
  have hid : (-2 * (a * b - 1) * b) - (-2 * (a' * b' - 1) * b') =
      -2 * (a - a') * b ^ 2 - 2 * a' * (b + b') * (b - b') + 2 * (b - b') := by ring
  rw [hid]
  have h1 : |-2 * (a - a') * b ^ 2| ≤ 2 * R ^ 2 * |a - a'| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg b)]
    have h2 : |(-2 : ℝ)| = 2 := by norm_num
    rw [h2]; nlinarith [abs_nonneg (a - a')]
  have h2 : |2 * a' * (b + b') * (b - b')| ≤ 4 * R ^ 2 * |b - b'| := by
    rw [abs_mul, abs_mul, abs_mul]
    have h2' : |(2 : ℝ)| = 2 := by norm_num
    rw [h2']; nlinarith [abs_nonneg (b - b')]
  have h3 : |2 * (b - b')| = 2 * |b - b'| := by rw [abs_mul]; norm_num
  have htri1 := abs_sub (-2 * (a - a') * b ^ 2) (2 * a' * (b + b') * (b - b'))
  have htri2 := abs_add_le (-2 * (a - a') * b ^ 2 - 2 * a' * (b + b') * (b - b')) (2 * (b - b'))
  nlinarith

private theorem lipschitzWith_clampedNegGrad {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith (Real.toNNReal (12 * R ^ 2 + 4)) (clampedNegGrad R) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  let a := clampCoord R (z.ofLp 0)
  let b := clampCoord R (z.ofLp 1)
  let a' := clampCoord R (w.ofLp 0)
  let b' := clampCoord R (w.ofLp 1)
  have hda : |a - a'| ≤ ‖z - w‖ :=
    (abs_clampCoord_sub_le R _ _).trans (abs_coord_le_norm (z - w) 0)
  have hdb : |b - b'| ≤ ‖z - w‖ :=
    (abs_clampCoord_sub_le R _ _).trans (abs_coord_le_norm (z - w) 1)
  have hc0 := abs_negGrad_coord_sub_le
    (abs_clampCoord_le hR _) (abs_clampCoord_le hR _) (abs_clampCoord_le hR _) hda hdb
  have hc1 := abs_negGrad_coord_sub_le
    (abs_clampCoord_le hR _) (abs_clampCoord_le hR _) (abs_clampCoord_le hR _) hdb hda
  have hsq : ‖clampedNegGrad R z - clampedNegGrad R w‖ ^ 2 ≤
      ((12 * R ^ 2 + 4) * ‖z - w‖) ^ 2 := by
    rw [norm_sub_sq_eq_coords]
    have hz0 : (clampedNegGrad R z).ofLp 0 = -2 * (a * b - 1) * b :=
      neg_gradient_exampleFun_ofLp_zero (clampVec R z)
    have hw0 : (clampedNegGrad R w).ofLp 0 = -2 * (a' * b' - 1) * b' :=
      neg_gradient_exampleFun_ofLp_zero (clampVec R w)
    have hz1 : (clampedNegGrad R z).ofLp 1 = -2 * (b * a - 1) * a := by
      dsimp only [clampedNegGrad]; rw [neg_gradient_exampleFun_ofLp_one]
      change -2 * (a * b - 1) * a = _; ring
    have hw1 : (clampedNegGrad R w).ofLp 1 = -2 * (b' * a' - 1) * a' := by
      dsimp only [clampedNegGrad]; rw [neg_gradient_exampleFun_ofLp_one]
      change -2 * (a' * b' - 1) * a' = _; ring
    rw [hz0, hw0, hz1, hw1]
    have hsq0 : ((-2 * (a * b - 1) * b) - (-2 * (a' * b' - 1) * b')) ^ 2 ≤
        ((6 * R ^ 2 + 2) * ‖z - w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
    have hsq1 : ((-2 * (b * a - 1) * a) - (-2 * (b' * a' - 1) * a')) ^ 2 ≤
        ((6 * R ^ 2 + 2) * ‖z - w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
    nlinarith [sq_nonneg (R ^ 2 * ‖z - w‖), norm_nonneg (z - w)]
  have hnonneg : 0 ≤ (12 * R ^ 2 + 4) * ‖z - w‖ := by positivity
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hsq

private theorem hasDerivAt_coord_comp {γ : ℝ → E2} {v : E2} {t : ℝ}
    (hγ : HasDerivAt γ v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ (γ s).ofLp i) (v.ofLp i) t :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ

private theorem hasDerivAt_norm_sub_sq {γ : ℝ → E2} {u : E2} {s : ℝ}
    (hu : u ∈ exampleXStar)
    (hd : HasDerivAt γ (-gradient exampleFun (γ s)) s)
    (hc : (γ s).ofLp 0 ^ 2 - (γ s).ofLp 1 ^ 2 = u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2) :
    HasDerivAt (fun t ↦ ‖γ t - u‖ ^ 2)
      (-2 * (‖γ s‖ ^ 2 + u.ofLp 0 * (γ s).ofLp 0 + u.ofLp 1 * (γ s).ofLp 1) *
        ‖γ s - u‖ ^ 2) s := by
  have hd0 := (hasDerivAt_coord_comp hd 0).sub_const (u.ofLp 0)
  have hd1 := (hasDerivAt_coord_comp hd 1).sub_const (u.ofLp 1)
  have hfun : (fun t ↦ ‖γ t - u‖ ^ 2) =
      fun t ↦ ((γ t).ofLp 0 - u.ofLp 0) ^ 2 + ((γ t).ofLp 1 - u.ofLp 1) ^ 2 := by
    ext t; exact norm_sub_sq_eq_coords (γ t) u
  rw [hfun]
  refine ((hd0.pow 2).add (hd1.pow 2)).congr_deriv ?_
  have hu_prod : u.ofLp 0 * u.ofLp 1 = 1 := (mem_exampleXStar_iff u).mp hu
  rw [neg_gradient_exampleFun_ofLp_zero, neg_gradient_exampleFun_ofLp_one, norm_sq_eq_coords,
    norm_sub_sq_eq_coords (γ s) u]
  dsimp only
  rw [← hu_prod]
  linear_combination 2 * ((γ s).ofLp 0 * ((γ s).ofLp 0 - u.ofLp 0) -
    (γ s).ofLp 1 * ((γ s).ofLp 1 - u.ofLp 1)) * hc

private theorem eq_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn g (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt g 0 t) :
    ∀ t ∈ Icc 0 T, g t = g 0 := by
  have hanti1 : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ by rw [(hderiv t ht).deriv]
  have hanti2 : AntitoneOn (-g) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont.neg ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hderiv t ht).neg.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun t ht ↦ by
        have hn : HasDerivAt (-g) (-0) t := (hderiv t ht).neg
        rw [hn.deriv]; norm_num
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := hanti1 h0 ht ht.1
  have h2 : -g t ≤ -g 0 := hanti2 h0 ht ht.1
  linarith

private theorem isClosed_exampleXStarPos : IsClosed exampleXStarPos := by
  have heq : exampleXStarPos = {z : E2 | z.ofLp 0 * z.ofLp 1 = 1 ∧ 0 ≤ z.ofLp 0} := by
    ext z
    change (z ∈ exampleXStar ∧ 0 < z.ofLp 0) ↔ z.ofLp 0 * z.ofLp 1 = 1 ∧ 0 ≤ z.ofLp 0
    rw [mem_exampleXStar_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
    exact lt_of_le_of_ne h2 (fun h0 ↦ by simp [← h0] at h1)
  rw [heq]
  exact (isClosed_eq
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))
    continuous_const).inter
    (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous))

private theorem inner_closest_neg_gradient_neg {z y : E2}
    (hy : y ∈ exampleXStarPos)
    (hmin : ∀ w ∈ exampleXStarPos, dist z y ≤ dist z w)
    (hpos : 0 < dist z y) (hlt : dist z y < 1 / 8) :
    ⟪z - y, -gradient exampleFun z⟫ < 0 := by
  rcases hy with ⟨hy_mem, hy0⟩
  have hy_prod : y.ofLp 0 * y.ofLp 1 = 1 := (mem_exampleXStar_iff y).mp hy_mem
  have hy1 : 0 < y.ofLp 1 := by nlinarith
  let φ : ℝ → ℝ := fun τ ↦ (z.ofLp 0 - τ) ^ 2 + (z.ofLp 1 - τ⁻¹) ^ 2
  have hloc : IsLocalMin φ (y.ofLp 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hy0] with τ hτ
    have hτ_pos : 0 < τ := hτ
    let w : E2 := !₂[τ, τ⁻¹]
    have hw : w ∈ exampleXStarPos := by
      refine ⟨?_, hτ_pos⟩
      rw [mem_exampleXStar_iff]
      exact mul_inv_cancel₀ hτ_pos.ne'
    have hsq := pow_le_pow_left₀ dist_nonneg (hmin w hw) 2
    rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_eq_coords, norm_sub_sq_eq_coords] at hsq
    have hy1_inv : y.ofLp 1 = (y.ofLp 0)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
    dsimp only [φ, w] at hsq ⊢
    simpa [hy1_inv] using hsq
  have hderiv_phi : HasDerivAt φ
      (-2 * (z.ofLp 0 - y.ofLp 0) +
        2 * (z.ofLp 1 - (y.ofLp 0)⁻¹) * (y.ofLp 0 ^ 2)⁻¹) (y.ofLp 0) := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (z.ofLp 0 - τ) ^ 2)
        (-2 * (z.ofLp 0 - y.ofLp 0)) (y.ofLp 0) := by
      refine (((hasDerivAt_const (y.ofLp 0) (z.ofLp 0)).sub
        (hasDerivAt_id' (y.ofLp 0))).pow 2).congr_deriv ?_
      dsimp; ring
    have h2 : HasDerivAt (fun τ : ℝ ↦ (z.ofLp 1 - τ⁻¹) ^ 2)
        (2 * (z.ofLp 1 - (y.ofLp 0)⁻¹) * (y.ofLp 0 ^ 2)⁻¹) (y.ofLp 0) := by
      refine (((hasDerivAt_const (y.ofLp 0) (z.ofLp 1)).sub
        (hasDerivAt_inv hy0.ne')).pow 2).congr_deriv ?_
      dsimp; ring
    exact h1.add h2
  have hfoc := hloc.hasDerivAt_eq_zero hderiv_phi
  have hy_inv : (y.ofLp 0)⁻¹ = y.ofLp 1 := (eq_inv_of_mul_eq_one_right (by linarith)).symm
  have hy_sq_inv : (y.ofLp 0 ^ 2)⁻¹ = y.ofLp 1 ^ 2 := by rw [← inv_pow, hy_inv]
  rw [hy_inv, hy_sq_inv] at hfoc
  let μ : ℝ := (z.ofLp 1 - y.ofLp 1) * y.ofLp 1
  have hz1_eq : z.ofLp 1 - y.ofLp 1 = μ * y.ofLp 0 := by
    dsimp only [μ]
    calc
      z.ofLp 1 - y.ofLp 1 = (z.ofLp 1 - y.ofLp 1) * (y.ofLp 0 * y.ofLp 1) := by
        rw [hy_prod, mul_one]
      _ = (z.ofLp 1 - y.ofLp 1) * y.ofLp 1 * y.ofLp 0 := by ring
  have hz0_eq : z.ofLp 0 - y.ofLp 0 = μ * y.ofLp 1 := by dsimp only [μ]; linarith
  have hdist_sq : dist z y ^ 2 = μ ^ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
    rw [dist_eq_norm, norm_sub_sq_eq_coords, hz0_eq, hz1_eq]; ring
  have hy_sum_sq : 2 ≤ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
    nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1)]
  have hmu_ne : μ ≠ 0 := by
    intro h0
    exact (pow_pos hpos 2).ne' (by rw [hdist_sq, h0]; ring)
  have hmu_sq : μ ^ 2 < (1 / 8 : ℝ) ^ 2 := by
    have hlt_sq : dist z y ^ 2 < (1 / 8) ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg (by decide)
    nlinarith
  have hmu_abs : |μ| < 1 / 8 := by
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)] using
      Real.sqrt_lt_sqrt (sq_nonneg μ) hmu_sq
  have hmu_bounds := abs_lt.mp hmu_abs
  have hinner_coord : ⟪z - y, -gradient exampleFun z⟫ =
      (z.ofLp 0 - y.ofLp 0) * (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 1) +
        (z.ofLp 1 - y.ofLp 1) * (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 0) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, neg_gradient_exampleFun_ofLp_zero,
      neg_gradient_exampleFun_ofLp_one]
    change (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 1) * (z.ofLp 0 - y.ofLp 0) +
        (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 0) * (z.ofLp 1 - y.ofLp 1) = _
    ring
  rw [hinner_coord]
  have hz0' : z.ofLp 0 = y.ofLp 0 + μ * y.ofLp 1 := by linarith
  have hz1' : z.ofLp 1 = y.ofLp 1 + μ * y.ofLp 0 := by linarith
  have hpoly : (z.ofLp 0 - y.ofLp 0) * (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 1) +
      (z.ofLp 1 - y.ofLp 1) * (-2 * (z.ofLp 0 * z.ofLp 1 - 1) * z.ofLp 0) =
      -2 * μ ^ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + μ) *
        (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 2 * μ) := by
    rw [hz0_eq, hz1_eq, hz0', hz1']
    calc
      μ * y.ofLp 1 * (-2 * ((y.ofLp 0 + μ * y.ofLp 1) * (y.ofLp 1 + μ * y.ofLp 0) - 1) *
          (y.ofLp 1 + μ * y.ofLp 0)) +
        μ * y.ofLp 0 * (-2 * ((y.ofLp 0 + μ * y.ofLp 1) * (y.ofLp 1 + μ * y.ofLp 0) - 1) *
          (y.ofLp 0 + μ * y.ofLp 1))
        = -2 * μ * ((y.ofLp 0 * y.ofLp 1 - 1) + μ * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) +
            μ ^ 2 * (y.ofLp 0 * y.ofLp 1)) *
          (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 2 * μ * (y.ofLp 0 * y.ofLp 1)) := by ring
      _ = -2 * μ ^ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + μ) *
            (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 2 * μ) := by rw [hy_prod]; ring
  rw [hpoly]
  have hmu2_pos : 0 < μ ^ 2 := sq_pos_of_ne_zero hmu_ne
  have hf1 : 0 < y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + μ := by linarith
  have hf2 : 0 < y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 2 * μ := by linarith
  nlinarith [mul_pos (mul_pos hmu2_pos hf1) hf2]

private theorem gradientFlow_pos_branch {x : E2}
    (hx : x ∈ Metric.thickening (1 / 8) exampleXStarPos) :
    ∃ γ : ℝ → E2,
      γ 0 = x ∧
      (∀ t ≥ 0, HasDerivAt γ (-gradient exampleFun (γ t)) t) ∧
      (∀ t ≥ 0, γ t ∈ Metric.thickening (1 / 8) exampleXStarPos) ∧
      Tendsto γ atTop (𝓝 (examplePhiPos x)) := by
  rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
  let u := examplePhiPos x
  have hxu : ‖x - u‖ < 1 / 2 := norm_sub_examplePhiPos_lt_half hy hxy
  rcases examplePhiPos_mem_pos x with ⟨hu_mem, _⟩
  have hu_norm_sq : 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_coords, ← normalizedHessianTrace_exampleFun]
    exact two_le_normalizedHessianTrace_exampleFun_of_mem hu_mem
  let R : ℝ := ‖u‖ + 2
  have hR_nonneg : 0 ≤ R := by positivity
  let hLip := lipschitzWith_clampedNegGrad hR_nonneg
  let γ : ℝ → E2 := ODE.globalSolution (clampedNegGrad R) hLip x
  have hγ0 : γ 0 = x := ODE.globalSolution_zero (clampedNegGrad R) hLip x
  have hγ_ode : ∀ t : ℝ, HasDerivAt γ (clampedNegGrad R (γ t)) t :=
    ODE.hasDerivAt_globalSolution (clampedNegGrad R) hLip x
  have hγ_cont : Continuous γ := ODE.continuous_globalSolution_apply (clampedNegGrad R) hLip x
  have hstep_on : ∀ T ≥ 0, (∀ s ∈ Icc 0 T, ‖γ s - u‖ ≤ 3 / 4) →
      (∀ s ∈ Icc 0 T, HasDerivAt γ (-gradient exampleFun (γ s)) s) ∧
      (∀ s ∈ Icc 0 T, (γ s).ofLp 0 ^ 2 - (γ s).ofLp 1 ^ 2 = u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2) ∧
      ‖γ T - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
    intro T hT hbound
    have htrue : ∀ s ∈ Icc 0 T, HasDerivAt γ (-gradient exampleFun (γ s)) s := by
      intro s hs
      have hnorm : ‖γ s‖ ≤ R := by
        have htri : ‖γ s‖ ≤ ‖u‖ + ‖γ s - u‖ := by
          simpa [add_comm, sub_add_cancel] using norm_add_le u (γ s - u)
        linarith [hbound s hs]
      have hclamp : clampedNegGrad R (γ s) = -gradient exampleFun (γ s) := by
        dsimp only [clampedNegGrad]; rw [clampVec_eq_self hnorm]
      simpa [hclamp] using hγ_ode s
    have hconserved : ∀ s ∈ Icc 0 T,
        (γ s).ofLp 0 ^ 2 - (γ s).ofLp 1 ^ 2 = u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2 := by
      let g : ℝ → ℝ := fun s ↦ (γ s).ofLp 0 ^ 2 - (γ s).ofLp 1 ^ 2
      have hg_cont : ContinuousOn g (Icc 0 T) :=
        ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hγ_cont).pow 2).sub
          (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hγ_cont).pow 2)).continuousOn
      have hg_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt g 0 s := by
        intro s hs
        have hd := htrue s ⟨hs.1.le, hs.2.le⟩
        refine (((hasDerivAt_coord_comp hd 0).pow 2).sub
          ((hasDerivAt_coord_comp hd 1).pow 2)).congr_deriv ?_
        rw [neg_gradient_exampleFun_ofLp_zero, neg_gradient_exampleFun_ofLp_one]
        ring
      intro s hs
      have hge := eq_of_hasDerivAt_zero_on_Icc hT hg_cont hg_deriv s hs
      dsimp only [g] at hge
      rw [hge, hγ0, ← examplePhiPos_sq_sub_sq x]
    let φ : ℝ → ℝ := fun s ↦ ‖γ s - u‖ ^ 2
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      ((hγ_cont.sub continuous_const).norm.pow 2).continuousOn
    have hφ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt φ
        (-2 * (‖γ s‖ ^ 2 + u.ofLp 0 * (γ s).ofLp 0 + u.ofLp 1 * (γ s).ofLp 1) * φ s) s :=
      fun s hs ↦ hasDerivAt_norm_sub_sq hu_mem (htrue s ⟨hs.1.le, hs.2.le⟩)
        (hconserved s ⟨hs.1.le, hs.2.le⟩)
    have hφ_anti : AntitoneOn φ (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hφ_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hφ_deriv s hs).deriv]
        have hb_sq : ‖γ s - u‖ ^ 2 ≤ (3 / 4) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hbound s ⟨hs.1.le, hs.2.le⟩) 2
        have hcoef : 0 ≤ ‖γ s‖ ^ 2 + u.ofLp 0 * (γ s).ofLp 0 + u.ofLp 1 * (γ s).ofLp 1 := by
          nlinarith [norm_sub_sq_eq_coords (γ s) u, norm_sq_eq_coords (γ s), norm_sq_eq_coords u]
        nlinarith [sq_nonneg ‖γ s - u‖]
    exact ⟨htrue, hconserved, by simpa [φ, hγ0] using hφ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT⟩
  have hstay_half : ∀ t ≥ 0, ‖γ t - u‖ ≤ 1 / 2 := by
    intro t₁ ht₁
    by_contra! hgt
    have hxu_sq : ‖x - u‖ ^ 2 < (1 / 2) ^ 2 := pow_lt_pow_left₀ hxu (norm_nonneg _) (by decide)
    by_cases hex : ∃ s ∈ Icc 0 t₁, 3 / 4 ≤ ‖γ s - u‖
    · let S := {s ∈ Icc 0 t₁ | 3 / 4 ≤ ‖γ s - u‖}
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const ((hγ_cont.sub continuous_const).norm))
      have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
      let T := sInf S
      have hT_mem : T ∈ S := hS_closed.csInf_mem hex hS_bdd
      have hsub : ∀ s ∈ Icc 0 T, ‖γ s - u‖ ≤ 3 / 4 := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with h_eq | hs_lt
        · rw [h_eq]
          by_contra! hstrict
          have hT_pos : 0 < T := by
            refine lt_of_le_of_ne hT_mem.1.1 ?_
            intro h0; rw [← h0, hγ0] at hstrict; linarith
          have hev : ∀ᶠ r in 𝓝 T, 3 / 4 < ‖γ r - u‖ :=
            (isOpen_lt continuous_const ((hγ_cont.sub continuous_const).norm)).mem_nhds hstrict
          rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
          let r := max (T / 2) (T - δ / 2)
          have hr_lt : r < T := max_lt (by linarith) (by linarith)
          have hr_dist : dist r T < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
            linarith [le_max_right (T / 2) (T - δ / 2)]
          have hr_S : r ∈ S :=
            ⟨⟨le_trans (by linarith) (le_max_left _ _), hr_lt.le.trans hT_mem.1.2⟩,
              (hball hr_dist).le⟩
          exact not_lt_of_ge (csInf_le hS_bdd hr_S) hr_lt
        · by_contra! hge
          exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs_lt.le.trans hT_mem.1.2⟩, hge.le⟩) hs_lt
      have hle := (hstep_on T hT_mem.1.1 hsub).2.2
      have hT_ge : (3 / 4) ^ 2 ≤ ‖γ T - u‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hT_mem.2 2
      linarith
    · push Not at hex
      have hle := (hstep_on t₁ ht₁ fun s hs ↦ (hex s hs).le).2.2
      have ht₁_gt : (1 / 2) ^ 2 < ‖γ t₁ - u‖ ^ 2 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
  have htrue_all : ∀ t ≥ 0, HasDerivAt γ (-gradient exampleFun (γ t)) t := fun t ht ↦
    (hstep_on t ht fun s hs ↦ (hstay_half s hs.1).trans (by norm_num)).1 t ⟨ht, le_rfl⟩
  have hconserved_all : ∀ t ≥ 0,
      (γ t).ofLp 0 ^ 2 - (γ t).ofLp 1 ^ 2 = u.ofLp 0 ^ 2 - u.ofLp 1 ^ 2 := fun t ht ↦
    (hstep_on t ht fun s hs ↦ (hstay_half s hs.1).trans (by norm_num)).2.1 t ⟨ht, le_rfl⟩
  have htendsto : Tendsto γ atTop (𝓝 u) := by
    let ψ : ℝ → ℝ := fun t ↦ ‖γ t - u‖ ^ 2 * Real.exp t
    have hψ_bound : ∀ t ≥ 0, ψ t ≤ ‖x - u‖ ^ 2 := by
      intro T hT
      have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
        (((hγ_cont.sub continuous_const).norm.pow 2).mul Real.continuous_exp).continuousOn
      have hψ_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt ψ
          ((-2 * (‖γ s‖ ^ 2 + u.ofLp 0 * (γ s).ofLp 0 + u.ofLp 1 * (γ s).ofLp 1) + 1) *
            ‖γ s - u‖ ^ 2 * Real.exp s) s := by
        intro s hs
        have hφ_d := hasDerivAt_norm_sub_sq hu_mem (htrue_all s hs.1.le)
          (hconserved_all s hs.1.le)
        exact (hφ_d.mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
      have hψ_anti : AntitoneOn ψ (Icc 0 T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont ?_ ?_
        · rw [interior_Icc]
          exact fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro s hs
          rw [(hψ_deriv s hs).deriv]
          have hb_sq : ‖γ s - u‖ ^ 2 ≤ (1 / 2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hstay_half s hs.1.le) 2
          have hcoef : 1 ≤ 2 * (‖γ s‖ ^ 2 + u.ofLp 0 * (γ s).ofLp 0 +
              u.ofLp 1 * (γ s).ofLp 1) := by
            nlinarith [norm_sub_sq_eq_coords (γ s) u, norm_sq_eq_coords (γ s), norm_sq_eq_coords u]
          have hexp_pos : 0 ≤ ‖γ s - u‖ ^ 2 * Real.exp s := by positivity
          nlinarith
      simpa [ψ, hγ0] using hψ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_zero : Tendsto (fun t ↦ ‖γ t - u‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ ‖x - u‖ ^ 2 * Real.exp (-t)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc
          ‖γ t - u‖ ^ 2 = ψ t * Real.exp (-t) := by
            dsimp only [ψ]
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ ‖x - u‖ ^ 2 * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (hψ_bound t ht) (Real.exp_nonneg _)
      · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (‖x - u‖ ^ 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Real.sqrt_zero] using hsqrt.congr (fun t ↦ Real.sqrt_sq (norm_nonneg (γ t - u)))
  have hthick : ∀ t ≥ 0, γ t ∈ Metric.thickening (1 / 8) exampleXStarPos := by
    have hne_pos : exampleXStarPos.Nonempty := ⟨oneOneVec, oneOneVec_mem_exampleXStar, by simp⟩
    let d : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) exampleXStarPos
    have hd_cont : Continuous d := (Metric.continuous_infDist_pt exampleXStarPos).comp hγ_cont
    have hd0 : d 0 < 1 / 8 := by
      dsimp only [d]; rw [hγ0, Metric.infDist_lt_iff hne_pos]; exact ⟨y, hy, hxy⟩
    intro t₁ ht₁
    rw [Metric.mem_thickening_iff, ← Metric.infDist_lt_iff hne_pos]
    change d t₁ < 1 / 8
    by_contra! hge
    let r : ℝ := (d 0 + 1 / 8) / 2
    have hr_gt0 : d 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 / 8 := by dsimp only [r]; linarith
    have hr_pos : 0 < r := lt_of_le_of_lt Metric.infDist_nonneg hr_gt0
    let S := {t ∈ Icc 0 t₁ | d t ≤ r}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hd_cont continuous_const)
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, hr_gt0.le⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
    let t₀ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt_t₁ : t₀ < t₁ :=
      lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by rw [heq] at ht₀_mem; linarith [ht₀_mem.2]
    have hd_t₀ : d t₀ = r := by
      refine le_antisymm ht₀_mem.2 ?_
      by_contra! hlt_r
      have hev : ∀ᶠ s in 𝓝 t₀, d s < r :=
        (isOpen_lt hd_cont continuous_const).mem_nhds hlt_r
      rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      let s := min t₁ (t₀ + δ / 2)
      have hs_gt : t₀ < s := lt_min ht₀_lt_t₁ (by linarith)
      have hs_dist : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
        linarith [min_le_right t₁ (t₀ + δ / 2)]
      exact not_lt_of_ge
        (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs_gt.le, min_le_left _ _⟩, (hball hs_dist).le⟩) hs_gt
    rcases isClosed_exampleXStarPos.exists_infDist_eq_dist hne_pos (γ t₀) with
      ⟨yStar, hyStar, hdist_eq⟩
    have hdist_r : dist (γ t₀) yStar = r := hdist_eq.symm.trans hd_t₀
    have hmin : ∀ w ∈ exampleXStarPos, dist (γ t₀) yStar ≤ dist (γ t₀) w := fun w hw ↦ by
      rw [← hdist_eq]; exact Metric.infDist_le_dist_of_mem hw
    have hinner_neg : ⟪γ t₀ - yStar, -gradient exampleFun (γ t₀)⟫ < 0 :=
      inner_closest_neg_gradient_neg hyStar hmin (hdist_r ▸ hr_pos) (hdist_r ▸ hr_lt)
    let g : ℝ → ℝ := fun t ↦ ‖γ t - yStar‖ ^ 2
    have hg_deriv : HasDerivAt g (2 * ⟪γ t₀ - yStar, -gradient exampleFun (γ t₀)⟫) t₀ := by
      have hd := htrue_all t₀ ht₀_mem.1.1
      have hd0 := (hasDerivAt_coord_comp hd 0).sub_const (yStar.ofLp 0)
      have hd1 := (hasDerivAt_coord_comp hd 1).sub_const (yStar.ofLp 1)
      have hg_eq : g = fun t ↦ ((γ t).ofLp 0 - yStar.ofLp 0) ^ 2 +
          ((γ t).ofLp 1 - yStar.ofLp 1) ^ 2 := by
        ext t; exact norm_sub_sq_eq_coords (γ t) yStar
      rw [hg_eq]
      refine ((hd0.pow 2).add (hd1.pow 2)).congr_deriv ?_
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      change (2 : ℕ) * ((γ t₀).ofLp 0 - yStar.ofLp 0) ^ (2 - 1) *
          (-gradient exampleFun (γ t₀)).ofLp 0 +
        (2 : ℕ) * ((γ t₀).ofLp 1 - yStar.ofLp 1) ^ (2 - 1) *
          (-gradient exampleFun (γ t₀)).ofLp 1 =
        2 * ((-gradient exampleFun (γ t₀)).ofLp 0 * ((γ t₀).ofLp 0 - yStar.ofLp 0) +
          (-gradient exampleFun (γ t₀)).ofLp 1 * ((γ t₀).ofLp 1 - yStar.ofLp 1))
      ring
    have hev_neg : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (g (t₀ + h) - g t₀) < 0 :=
      hg_deriv.tendsto_slope_zero_right.eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp; linarith))
    rw [eventually_nhdsWithin_iff] at hev_neg
    rcases Metric.mem_nhds_iff.mp hev_neg with ⟨δ, hδ, hball⟩
    let h := min ((t₁ - t₀) / 2) (δ / 2)
    have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
    have hh_dist : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      linarith [min_le_right ((t₁ - t₀) / 2) (δ / 2)]
    have hslope_neg : h⁻¹ * (g (t₀ + h) - g t₀) < 0 := by
      simpa [smul_eq_mul] using hball hh_dist hh_pos
    have hg_lt : g (t₀ + h) < g t₀ := by
      have hm := mul_lt_mul_of_pos_left hslope_neg hh_pos
      rw [mul_inv_cancel_left₀ hh_pos.ne', mul_zero] at hm
      linarith
    have hdist_lt : dist (γ (t₀ + h)) yStar < r := by
      have hg_t₀ : g t₀ = r ^ 2 := by dsimp only [g]; rw [← dist_eq_norm, hdist_r]
      rw [hg_t₀] at hg_lt
      dsimp only [g] at hg_lt
      rw [← dist_eq_norm] at hg_lt
      simpa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr_pos.le] using
        Real.sqrt_lt_sqrt (sq_nonneg _) hg_lt
    have hs_S : t₀ + h ∈ S :=
      ⟨⟨by linarith [ht₀_mem.1.1], by linarith [min_le_left ((t₁ - t₀) / 2) (δ / 2)]⟩,
        (Metric.infDist_le_dist_of_mem hyStar).trans hdist_lt.le⟩
    linarith [le_csSup hS_bdd hs_S]
  exact ⟨γ, hγ0, htrue_all, hthick, htendsto⟩

private theorem gradient_exampleFun_neg (z : E2) :
    gradient exampleFun (-z) = -gradient exampleFun z := by
  rw [gradient_exampleFun, gradient_exampleFun]
  ext i; fin_cases i <;> (dsimp; ring)

/-- Verification of `LocalMinimaNeighborhood` for `exampleFun` and `examplePhi` on the
positive branch `{x ∈ exampleXStar | 0 < x₁}` with parameters `ζ = 1/8` and `α = 1`. -/
theorem localMinimaNeighborhood_exampleFun_pos :
    LocalMinimaNeighborhood exampleFun examplePhi {x ∈ exampleXStar | 0 < x.ofLp 0} (1 / 8) 1 where
  zeta_pos := by norm_num
  alpha_pos := by norm_num
  xStar_nonempty := ⟨oneOneVec, oneOneVec_mem_exampleXStar, by simp⟩
  gradient_eq_zero_of_mem _ hx := gradient_exampleFun_eq_zero_of_mem hx.1
  contDiffOn_f := (contDiff_exampleFun.of_le (by decide)).contDiffOn
  contDiffOn_Phi := contDiffOn_examplePhi.mono thickening_pos_subset
  Phi_mem_xStar x hx := by
    rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
    rw [examplePhi_eq_pos_of_sum_pos (sum_pos_of_dist_lt_pos hy hxy)]
    exact examplePhiPos_mem_pos x
  Phi_idem x _ := examplePhi_idem x
  Phi_eq_self_of_mem _ hx := examplePhi_eq_self_of_mem hx.1
  gradientFlow_in_neighborhood x hx := by
    rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
    rw [examplePhi_eq_pos_of_sum_pos (sum_pos_of_dist_lt_pos hy hxy)]
    exact gradientFlow_pos_branch hx
  local_pl _ hx := local_pl_exampleFun (thickening_pos_subset hx)

/-- Verification of `LocalMinimaNeighborhood` for `exampleFun` and `examplePhi` on the full
global-minima hyperbola `exampleXStar` with parameters `ζ = 1/8` and `α = 1`. -/
theorem localMinimaNeighborhood_exampleFun :
    LocalMinimaNeighborhood exampleFun examplePhi exampleXStar (1 / 8) 1 where
  zeta_pos := by norm_num
  alpha_pos := by norm_num
  xStar_nonempty := ⟨oneOneVec, oneOneVec_mem_exampleXStar⟩
  gradient_eq_zero_of_mem _ hx := gradient_exampleFun_eq_zero_of_mem hx
  contDiffOn_f := (contDiff_exampleFun.of_le (by decide)).contDiffOn
  contDiffOn_Phi := contDiffOn_examplePhi
  Phi_mem_xStar x _ := examplePhi_mem_exampleXStar x
  Phi_idem x _ := examplePhi_idem x
  Phi_eq_self_of_mem _ hx := examplePhi_eq_self_of_mem hx
  gradientFlow_in_neighborhood x hx := by
    rcases Metric.mem_thickening_iff.mp hx with ⟨y, hy, hxy⟩
    have hprod : y.ofLp 0 * y.ofLp 1 = 1 := (mem_exampleXStar_iff y).mp hy
    by_cases hy0 : 0 < y.ofLp 0
    · have hx_pos : x ∈ Metric.thickening (1 / 8) exampleXStarPos :=
        Metric.mem_thickening_iff.mpr ⟨y, ⟨hy, hy0⟩, hxy⟩
      have hsum : 0 < x.ofLp 0 + x.ofLp 1 := sum_pos_of_dist_lt_pos ⟨hy, hy0⟩ hxy
      rcases gradientFlow_pos_branch hx_pos with ⟨γ, hγ0, hderiv, hthick, htend⟩
      refine ⟨γ, hγ0, hderiv, fun t ht ↦ thickening_pos_subset (hthick t ht), ?_⟩
      rw [examplePhi_eq_pos_of_sum_pos hsum]
      exact htend
    · have hy0_neg : y.ofLp 0 < 0 :=
        lt_of_le_of_ne (not_lt.mp hy0) (fun h0 ↦ by simp [h0] at hprod)
      have hneg_y : -y ∈ exampleXStarPos :=
        ⟨by rw [mem_exampleXStar_iff]; simp [hprod], by simp [hy0_neg]⟩
      have hdist_neg : dist (-x) (-y) < 1 / 8 := by simpa [dist_neg_neg] using hxy
      have hx_neg_pos : -x ∈ Metric.thickening (1 / 8) exampleXStarPos :=
        Metric.mem_thickening_iff.mpr ⟨-y, hneg_y, hdist_neg⟩
      have hsum_neg : 0 < (-x).ofLp 0 + (-x).ofLp 1 := sum_pos_of_dist_lt_pos hneg_y hdist_neg
      have hsum : x.ofLp 0 + x.ofLp 1 < 0 := by
        have h0 : (-x).ofLp 0 = -x.ofLp 0 := rfl
        have h1 : (-x).ofLp 1 = -x.ofLp 1 := rfl
        linarith
      rcases gradientFlow_pos_branch hx_neg_pos with ⟨γ, hγ0, hderiv, hthick, htend⟩
      refine ⟨fun t ↦ -γ t, by simp [hγ0], ?_, ?_, ?_⟩
      · intro t ht
        refine (hderiv t ht).neg.congr_deriv ?_
        rw [gradient_exampleFun_neg (γ t)]
      · intro t ht
        rcases Metric.mem_thickening_iff.mp (hthick t ht) with ⟨z, hz, hdz⟩
        refine Metric.mem_thickening_iff.mpr ⟨-z, ?_, by simpa [dist_neg_neg] using hdz⟩
        rw [mem_exampleXStar_iff]
        have hzp := (mem_exampleXStar_iff z).mp hz.1
        simp [hzp]
      · have hphi_eq : examplePhiPos (-x) = examplePhiPos x := by
          ext i; fin_cases i <;>
            (dsimp [examplePhiPos]; congr 2;
             change ((-x.ofLp 0) ^ 2 - (-x.ofLp 1) ^ 2) = _; ring)
        rw [examplePhi_eq_neg_of_sum_neg hsum, ← hphi_eq]
        exact htend.neg
  local_pl _ hx := local_pl_exampleFun hx

/-- Existential local-minima neighborhood witness on `{x ∈ exampleXStar | 0 < x₁}`. -/
theorem exists_localMinimaNeighborhood_exampleFun_pos :
    ∃ ζ α, LocalMinimaNeighborhood exampleFun examplePhi
      {x ∈ exampleXStar | 0 < x.ofLp 0} ζ α :=
  ⟨1 / 8, 1, localMinimaNeighborhood_exampleFun_pos⟩

/-- Existential local-minima neighborhood witness for `exampleFun`, `examplePhi`, and
`exampleXStar`. -/
theorem exists_localMinimaNeighborhood_exampleFun :
    ∃ ζ α, LocalMinimaNeighborhood exampleFun examplePhi exampleXStar ζ α :=
  ⟨1 / 8, 1, localMinimaNeighborhood_exampleFun⟩

/-- For every `x` in the `(1 / 8)`-neighborhood of `exampleXStar`, `examplePhi x` is a
gradient-flow limit point of `exampleFun` starting at `x`. -/
theorem isGradientFlowLimit_exampleFun
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.thickening (1 / 8) exampleXStar) :
    IsGradientFlowLimit exampleFun x (examplePhi x) :=
  localMinimaNeighborhood_exampleFun.isGradientFlowLimit hx

end NeighborhoodVerification

end Papers.arxiv_2305_15659
