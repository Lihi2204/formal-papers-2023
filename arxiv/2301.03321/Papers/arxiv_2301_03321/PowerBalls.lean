module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Power Distances, Minimum Enclosing Power Balls, and Gaussian Kernel RKHS Lift

Formalization of Sections 2.2 and 3 of Boissonnat and Dutta (arXiv:2301.03321v1) in Lean with
standard axioms:

1. **Power distances and the Gaussian kernel power distance (GKPD)**: `powerDist`,
   `gaussianKernel`, `gaussianKernelDistSq`, `gaussianKernelDist`, `gaussianKernelWeight`, and
   `gkpdSq`, together with basic nonnegativity, symmetry, and upper-bound properties.
2. **Minimum enclosing power balls in complete inner product spaces**: existence and uniqueness of
   the weighted center (`existsUnique_mebPowerCenter`, `mebPowerCenter`) and squared radius
   (`mebPowerRadSq`) without finite-dimensionality assumptions on the ambient Hilbert space;
   convex-hull membership of the center in the active vertices
   (`mebPowerCenter_mem_convexHull_active`, `exists_weights_mebActiveSet`), the variance identity
   (`sum_sq_dist_eq_half_sum_pairwise`), and the pairwise power-distance decomposition and minimax
   dual upper bound (`mebPowerRadSq_eq_half_sum_powerDist`, `half_sum_powerDist_le_mebPowerRadSq`).
3. **Gaussian RKHS lift, lifted decomposition, ambient uniqueness, and ambient counterexample**:
   positive semidefiniteness of `gaussianKernel` on arbitrary inner product spaces
   (`posSemidef_gaussianKernel`), extraction of the complete reproducing kernel Hilbert space
   `GaussianRKHS` and feature map `gaussianFeatureMap`, nonpositivity of `gaussianKernelWeight`
   and nonnegativity of `gkpdSq` via the RKHS distance formula, the lifted decomposition and
   minimax dual theorems (`liftedGKPDRadSq_decomposition`, `liftedGKPDRadSq_minimax_dual`),
   uniqueness of the ambient Euclidean GKPD center (`ambientGKPDUniqueCenter`), and an explicit
   counterexample showing that the pairwise convex-combination decomposition fails for the
   ambient Euclidean squared radius (`not_ambientGKPD_decomposition_real`).

## Main declarations

* `Papers.arxiv_2301_03321.powerDist`, `Papers.arxiv_2301_03321.gaussianKernel`,
  `Papers.arxiv_2301_03321.gaussianKernelDistSq`, `Papers.arxiv_2301_03321.gaussianKernelDist`,
  `Papers.arxiv_2301_03321.gaussianKernelWeight`, `Papers.arxiv_2301_03321.gkpdSq`.
* `Papers.arxiv_2301_03321.mebPowerObj`, `Papers.arxiv_2301_03321.mebPowerCenter`,
  `Papers.arxiv_2301_03321.mebPowerRadSq`, `Papers.arxiv_2301_03321.mebActiveSet`.
* `Papers.arxiv_2301_03321.existsUnique_mebPowerCenter`,
  `Papers.arxiv_2301_03321.mebPowerCenter_mem_convexHull_active`,
  `Papers.arxiv_2301_03321.sum_sq_dist_eq_half_sum_pairwise`,
  `Papers.arxiv_2301_03321.mebPowerRadSq_eq_half_sum_powerDist`,
  `Papers.arxiv_2301_03321.half_sum_powerDist_le_mebPowerRadSq`.
* `Papers.arxiv_2301_03321.posSemidef_gaussianKernel`,
  `Papers.arxiv_2301_03321.GaussianRKHS`, `Papers.arxiv_2301_03321.gaussianFeatureMap`,
  `Papers.arxiv_2301_03321.gaussianKernelWeight_nonpos`,
  `Papers.arxiv_2301_03321.gkpdSq_nonneg`.
* `Papers.arxiv_2301_03321.liftedGKPDCenter`, `Papers.arxiv_2301_03321.liftedGKPDRadSq`,
  `Papers.arxiv_2301_03321.liftedGKPDRadSq_decomposition`,
  `Papers.arxiv_2301_03321.liftedGKPDRadSq_minimax_dual`.
* `Papers.arxiv_2301_03321.ambientGKPDUniqueCenter`,
  `Papers.arxiv_2301_03321.not_ambientGKPD_decomposition_real`.

## Source correspondence

* `KernelsSocg23Arxiv.tex` (`arXiv:2301.03321v1`):
  - Section 2.2: `powerDist`,
    `gaussianKernel`, `gaussianKernelDistSq`, `gaussianKernelDist`, `gaussianKernelWeight`,
    `gkpdSq`.
  - Section 3:
    - `\label{l:uniq-cent-rad}` — `existsUnique_mebPowerCenter`, `mebPowerCenter`, `mebPowerRadSq`.
    - `\label{l:cent-conv-sum}` — `mebPowerCenter_mem_convexHull_active`,
      `exists_weights_mebActiveSet`.
    - `\label{l:var-sq-ex-genl}` — `sum_sq_dist_eq_half_sum_pairwise`.
    - `\label{l:rad-conv-sum}` — `mebPowerRadSq_eq_half_sum_powerDist`,
      `half_sum_powerDist_le_mebPowerRadSq`.
    - `\label{cor:new-props-gkpd}` — lifted version in `GaussianRKHS`:
      `existsUnique_liftedGKPDCenter`, `liftedGKPDRadSq_decomposition`,
      `liftedGKPDRadSq_minimax_dual`; ambient Part 1: `ambientGKPDUniqueCenter`; ambient Part 2
      counterexample: `not_ambientGKPD_decomposition_real`.

## Formalization Notes

* In `arXiv:2301.03321v1`, Section 3, Corollary 7, Part 2 states the
  convex-combination decomposition for the squared radius of a simplex under the Gaussian kernel
  power distance. While uniqueness of the center and radius holds
  in ambient Euclidean space for `σ ≠ 0` (`ambientGKPDUniqueCenter`), the convex-combination
  decomposition holds for the lifted minimum enclosing power ball in the Gaussian RKHS
  (`liftedGKPDRadSq_decomposition`), and need not hold for the ambient Euclidean squared radius:
  for `σ = 1` and `P = {-2, 2}` in `ℝ¹`, every `x ∈ ℝ¹` satisfies
  `max_{p ∈ P} (D_K^2(x, p) - w_P(p)) > 3 / 2`, whereas every convex combination of pairwise GKPDs
  over `P` is `< 1` (`not_ambientGKPD_decomposition_real`).
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2301_03321

/-! ### Section 2.2: Power Distances and Gaussian Kernel Power Distance -/

section PowerAndGaussian

variable {E H : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup H]

/-- The power distance `‖x - p‖ ^ 2 - wx - wp` between two weighted points `(x, wx)` and
`(p, wp)` in a seminormed additive commutative group. -/
def powerDist (x p : H) (wx wp : ℝ) : ℝ :=
  ‖x - p‖ ^ 2 - wx - wp

/-- Unfolding formula for `powerDist`. -/
theorem powerDist_def (x p : H) (wx wp : ℝ) :
    powerDist x p wx wp = ‖x - p‖ ^ 2 - wx - wp := by
  unfold powerDist; rfl

/-- Symmetry of `powerDist` under swapping points and weights simultaneously. -/
theorem powerDist_comm (x p : H) (wx wp : ℝ) :
    powerDist x p wx wp = powerDist p x wp wx := by
  simp only [powerDist, norm_sub_rev]
  ring

/-- Power distance from an unweighted point (`wx = 0`) to a weighted point `(p, wp)`. -/
@[simp, grind =]
theorem powerDist_zero_left (x p : H) (wp : ℝ) :
    powerDist x p 0 wp = ‖x - p‖ ^ 2 - wp := by
  simp [powerDist]

/-- Power distance from a weighted point `(x, wx)` to an unweighted point (`wp = 0`). -/
@[simp, grind =]
theorem powerDist_zero_right (x p : H) (wx : ℝ) :
    powerDist x p wx 0 = ‖x - p‖ ^ 2 - wx := by
  simp [powerDist]

/-- Self power distance between `(x, wx)` and `(x, wp)`. -/
@[simp, grind =]
theorem powerDist_self (x : H) (wx wp : ℝ) :
    powerDist x x wx wp = -wx - wp := by
  simp [powerDist]

/-- The Gaussian kernel `K(x, y) = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))` with bandwidth `σ`. -/
noncomputable def gaussianKernel (σ : ℝ) (x y : E) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding formula for `gaussianKernel`. -/
theorem gaussianKernel_def (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianKernel; rfl

/-- Evaluating the Gaussian kernel on identical points yields `1`. -/
@[simp, grind =]
theorem gaussianKernel_self (σ : ℝ) (x : E) :
    gaussianKernel σ x x = 1 := by
  simp [gaussianKernel]

/-- Symmetry of the Gaussian kernel. -/
theorem gaussianKernel_comm (σ : ℝ) (x y : E) :
    gaussianKernel σ x y = gaussianKernel σ y x := by
  simp [gaussianKernel, norm_sub_rev]

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos (σ : ℝ) (x y : E) :
    0 < gaussianKernel σ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is nonnegative everywhere. -/
theorem gaussianKernel_nonneg (σ : ℝ) (x y : E) :
    0 ≤ gaussianKernel σ x y :=
  (gaussianKernel_pos σ x y).le

/-- The Gaussian kernel is bounded above by `1`. -/
theorem gaussianKernel_le_one (σ : ℝ) (x y : E) :
    gaussianKernel σ x y ≤ 1 := by
  rw [gaussianKernel, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The squared Gaussian kernel distance `D_K^2(x, y) = 2 * (1 - gaussianKernel σ x y)`. -/
noncomputable def gaussianKernelDistSq (σ : ℝ) (x y : E) : ℝ :=
  2 * (1 - gaussianKernel σ x y)

/-- Unfolding formula for `gaussianKernelDistSq`. -/
theorem gaussianKernelDistSq_def (σ : ℝ) (x y : E) :
    gaussianKernelDistSq σ x y = 2 * (1 - gaussianKernel σ x y) := by
  unfold gaussianKernelDistSq; rfl

/-- The squared Gaussian kernel distance from a point to itself vanishes. -/
@[simp, grind =]
theorem gaussianKernelDistSq_self (σ : ℝ) (x : E) :
    gaussianKernelDistSq σ x x = 0 := by
  simp [gaussianKernelDistSq]

/-- Symmetry of the squared Gaussian kernel distance. -/
theorem gaussianKernelDistSq_comm (σ : ℝ) (x y : E) :
    gaussianKernelDistSq σ x y = gaussianKernelDistSq σ y x := by
  simp [gaussianKernelDistSq, gaussianKernel_comm]

/-- The squared Gaussian kernel distance is nonnegative. -/
theorem gaussianKernelDistSq_nonneg (σ : ℝ) (x y : E) :
    0 ≤ gaussianKernelDistSq σ x y := by
  rw [gaussianKernelDistSq]
  linarith [gaussianKernel_le_one σ x y]

/-- The squared Gaussian kernel distance is strictly less than `2`. -/
theorem gaussianKernelDistSq_lt_two (σ : ℝ) (x y : E) :
    gaussianKernelDistSq σ x y < 2 := by
  rw [gaussianKernelDistSq]
  linarith [gaussianKernel_pos σ x y]

/-- The Gaussian kernel distance `D_K(x, y) = Real.sqrt (gaussianKernelDistSq σ x y)`. -/
noncomputable def gaussianKernelDist (σ : ℝ) (x y : E) : ℝ :=
  Real.sqrt (gaussianKernelDistSq σ x y)

/-- Unfolding formula for `gaussianKernelDist`. -/
theorem gaussianKernelDist_def (σ : ℝ) (x y : E) :
    gaussianKernelDist σ x y = Real.sqrt (gaussianKernelDistSq σ x y) := by
  unfold gaussianKernelDist; rfl

/-- The Gaussian kernel distance from a point to itself vanishes. -/
@[simp, grind =]
theorem gaussianKernelDist_self (σ : ℝ) (x : E) :
    gaussianKernelDist σ x x = 0 := by
  simp [gaussianKernelDist]

/-- Symmetry of the Gaussian kernel distance. -/
theorem gaussianKernelDist_comm (σ : ℝ) (x y : E) :
    gaussianKernelDist σ x y = gaussianKernelDist σ y x := by
  simp [gaussianKernelDist, gaussianKernelDistSq_comm]

/-- The Gaussian kernel distance is nonnegative. -/
theorem gaussianKernelDist_nonneg (σ : ℝ) (x y : E) :
    0 ≤ gaussianKernelDist σ x y :=
  Real.sqrt_nonneg _

/-- Squaring `gaussianKernelDist` recovers `gaussianKernelDistSq`. -/
@[simp, grind =]
theorem gaussianKernelDist_sq (σ : ℝ) (x y : E) :
    gaussianKernelDist σ x y ^ 2 = gaussianKernelDistSq σ x y :=
  Real.sq_sqrt (gaussianKernelDistSq_nonneg σ x y)

/-- The Gaussian kernel distance is strictly less than `Real.sqrt 2`. -/
theorem gaussianKernelDist_lt_sqrt_two (σ : ℝ) (x y : E) :
    gaussianKernelDist σ x y < Real.sqrt 2 :=
  Real.sqrt_lt_sqrt (gaussianKernelDistSq_nonneg σ x y) (gaussianKernelDistSq_lt_two σ x y)

/-- The Gaussian kernel weight `w_P(p)` of a point `p` relative to a finite point set `P` and
bandwidth `σ`. -/
noncomputable def gaussianKernelWeight (σ : ℝ) (P : Finset E) (p : E) : ℝ :=
  -((1 / (P.card : ℝ)) * ∑ y ∈ P, gaussianKernelDistSq σ p y -
    (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, gaussianKernelDistSq σ x y)

/-- Unfolding formula for `gaussianKernelWeight`. -/
theorem gaussianKernelWeight_def (σ : ℝ) (P : Finset E) (p : E) :
    gaussianKernelWeight σ P p =
      -((1 / (P.card : ℝ)) * ∑ y ∈ P, gaussianKernelDistSq σ p y -
        (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ x ∈ P, ∑ y ∈ P, gaussianKernelDistSq σ x y) := by
  unfold gaussianKernelWeight; rfl

/-- Expression for `gaussianKernelWeight` in terms of `gaussianKernel` on a nonempty finite set. -/
theorem gaussianKernelWeight_eq_kernel (σ : ℝ) {P : Finset E} (hP : P.Nonempty) (p : E) :
    gaussianKernelWeight σ P p =
      -(1 - (2 / (P.card : ℝ)) * ∑ y ∈ P, gaussianKernel σ p y +
        (1 / (P.card : ℝ) ^ 2) * ∑ x ∈ P, ∑ y ∈ P, gaussianKernel σ x y) := by
  have hn : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  simp only [gaussianKernelWeight, gaussianKernelDistSq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The squared Gaussian kernel power distance (GKPD) from `x` to a finite point set `P` with
bandwidth `σ`. -/
noncomputable def gkpdSq (σ : ℝ) (P : Finset E) (x : E) : ℝ :=
  sInf ((fun p ↦ gaussianKernelDistSq σ x p - gaussianKernelWeight σ P p) '' (P : Set E))

/-- Unfolding formula for `gkpdSq`. -/
theorem gkpdSq_def (σ : ℝ) (P : Finset E) (x : E) :
    gkpdSq σ P x =
      sInf ((fun p ↦ gaussianKernelDistSq σ x p - gaussianKernelWeight σ P p) '' (P : Set E)) := by
  unfold gkpdSq; rfl

/-- On a nonempty finite set `P`, `gkpdSq` equals the finite minimum `P.inf'`. -/
theorem gkpdSq_eq_inf' (σ : ℝ) (P : Finset E) (x : E) (hP : P.Nonempty) :
    gkpdSq σ P x = P.inf' hP fun p ↦ gaussianKernelDistSq σ x p - gaussianKernelWeight σ P p := by
  rw [gkpdSq_def]
  refine IsLeast.csInf_eq ?_
  obtain ⟨p₀, hp₀, hp₀_eq⟩ :=
    P.exists_mem_eq_inf' hP fun p ↦ gaussianKernelDistSq σ x p - gaussianKernelWeight σ P p
  refine ⟨⟨p₀, hp₀, hp₀_eq.symm⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact Finset.inf'_le (fun p ↦ gaussianKernelDistSq σ x p - gaussianKernelWeight σ P p) hp

/-- Expanded sum expression for `gkpdSq` on a nonempty finite set `P`. -/
theorem gkpdSq_eq_inf'_sum (σ : ℝ) (P : Finset E) (x : E) (hP : P.Nonempty) :
    gkpdSq σ P x = P.inf' hP fun p ↦
      gaussianKernelDistSq σ x p + (1 / (P.card : ℝ)) * ∑ y ∈ P, gaussianKernelDistSq σ y p -
        (1 / (2 * (P.card : ℝ) ^ 2)) * ∑ y ∈ P, ∑ z ∈ P, gaussianKernelDistSq σ y z := by
  rw [gkpdSq_eq_inf' σ P x hP]
  congr 1
  ext p
  rw [gaussianKernelWeight_def]
  have hcomm : ∑ y ∈ P, gaussianKernelDistSq σ p y = ∑ y ∈ P, gaussianKernelDistSq σ y p :=
    Finset.sum_congr rfl fun y _ ↦ gaussianKernelDistSq_comm σ p y
  rw [hcomm]
  ring

end PowerAndGaussian

/-! ### Section 3: Minimum Enclosing Power Balls in Complete Inner Product Spaces -/

section MinimumEnclosingPowerBall

variable {H ι : Type*}

/-- Objective function `x ↦ max_{i ∈ σ} (‖x - p i‖ ^ 2 - w i)` defining the minimum enclosing
power ball of a nonempty finite weighted simplex `(σ, p, w)`. -/
noncomputable def mebPowerObj [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) (x : H) : ℝ :=
  σ.sup' hσ fun i ↦ ‖x - p i‖ ^ 2 - w i

/-- Unfolding formula for `mebPowerObj`. -/
theorem mebPowerObj_def [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) (x : H) :
    mebPowerObj p w σ hσ x = σ.sup' hσ fun i ↦ ‖x - p i‖ ^ 2 - w i := by
  unfold mebPowerObj; rfl

/-- Each simplex vertex's unweighted-to-weighted power distance is bounded above by
`mebPowerObj`. -/
theorem le_mebPowerObj [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) (x : H) {i : ι} (hi : i ∈ σ) :
    ‖x - p i‖ ^ 2 - w i ≤ mebPowerObj p w σ hσ x :=
  Finset.le_sup' (fun j ↦ ‖x - p j‖ ^ 2 - w j) hi

/-- Equivalence characterizing upper bounds on `mebPowerObj`. -/
theorem mebPowerObj_le_iff [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) (x : H) (r : ℝ) :
    mebPowerObj p w σ hσ x ≤ r ↔ ∀ i ∈ σ, ‖x - p i‖ ^ 2 - w i ≤ r :=
  Finset.sup'_le_iff (f := fun j ↦ ‖x - p j‖ ^ 2 - w j) hσ

/-- Attainment of `mebPowerObj` by at least one vertex in `σ`. -/
theorem exists_mem_eq_mebPowerObj [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) (x : H) :
    ∃ i ∈ σ, ‖x - p i‖ ^ 2 - w i = mebPowerObj p w σ hσ x := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hσ fun j ↦ ‖x - p j‖ ^ 2 - w j
  exact ⟨i, hi, by rw [mebPowerObj_def, heq]⟩

/-- Continuity of `mebPowerObj p w σ hσ` on `H`. -/
theorem continuous_mebPowerObj [NormedAddCommGroup H] (p : ι → H) (w : ι → ℝ)
    (σ : Finset ι) (hσ : σ.Nonempty) :
    Continuous (mebPowerObj p w σ hσ) := by
  classical
  have hsup : (σ.sup' hσ fun j x ↦ ‖x - p j‖ ^ 2 - w j) =
      fun x ↦ σ.sup' hσ fun i ↦ ‖x - p i‖ ^ 2 - w i := by
    ext x; simp
  rw [funext (mebPowerObj_def p w σ hσ), ← hsup]
  exact Finset.sup'_induction hσ (fun j x ↦ ‖x - p j‖ ^ 2 - w j)
    (fun _ hf _ hg ↦ Continuous.sup hf hg) fun i _ ↦
    (((continuous_id.sub continuous_const).norm).pow 2).sub continuous_const

/-- Convex-combination identity for squared norms in any real inner product space. -/
theorem real_inner_sub_sq_convex_comb [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : ℝ) (x y q : H) :
    ‖(1 - t) • x + t • y - q‖ ^ 2 =
      (1 - t) * ‖x - q‖ ^ 2 + t * ‖y - q‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have hshift : (1 - t) • x + t • y - q = (1 - t) • (x - q) + t • (y - q) := by module
  have hdiff : x - y = (x - q) - (y - q) := by abel
  have h1 : ‖(1 - t) • (x - q) + t • (y - q)‖ ^ 2 =
      (1 - t) ^ 2 * ‖x - q‖ ^ 2 + 2 * (1 - t) * t * ⟪x - q, y - q⟫_ℝ + t ^ 2 * ‖y - q‖ ^ 2 := by
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right]
    rw [mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2 : ‖(x - q) - (y - q)‖ ^ 2 =
      ‖x - q‖ ^ 2 - 2 * ⟪x - q, y - q⟫_ℝ + ‖y - q‖ ^ 2 :=
    norm_sub_sq_real _ _
  rw [hshift, hdiff, h1, h2]
  ring

/-- Strict convexity of `mebPowerObj` along nontrivial segments in a normed inner product space. -/
theorem mebPowerObj_strictConvex_comb [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) {x y : H} (hxy : x ≠ y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    mebPowerObj p w σ hσ ((1 - t) • x + t • y) <
      (1 - t) * mebPowerObj p w σ hσ x + t * mebPowerObj p w σ hσ y := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_mebPowerObj p w σ hσ ((1 - t) • x + t • y)
  rw [← heq, real_inner_sub_sq_convex_comb]
  have hnorm : 0 < t * (1 - t) * ‖x - y‖ ^ 2 := by
    refine mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (sq_pos_of_pos (norm_pos_iff.mpr ?_))
    exact sub_ne_zero.mpr hxy
  have hx : ‖x - p i‖ ^ 2 - w i ≤ mebPowerObj p w σ hσ x := le_mebPowerObj p w σ hσ x hi
  have hy : ‖y - p i‖ ^ 2 - w i ≤ mebPowerObj p w σ hσ y := le_mebPowerObj p w σ hσ y hi
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  nlinarith

/-- Existence and uniqueness of the center of the minimum enclosing power ball in any real inner
product space (without completeness or finite-dimensionality hypotheses on `H`). -/
theorem existsUnique_mebPowerCenter [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    ∃! c : H, IsMinOn (mebPowerObj p w σ hσ) Set.univ c := by
  let S : Submodule ℝ H := Submodule.span ℝ (p '' (σ : Set ι))
  have hfin : (p '' (σ : Set ι)).Finite := σ.finite_toSet.image p
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hfin
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : ProperSpace S := FiniteDimensional.proper_rclike ℝ S
  let i₀ : ι := hσ.choose
  have hi₀ : i₀ ∈ σ := hσ.choose_spec
  have hpi₀ : p i₀ ∈ S := Submodule.subset_span ⟨i₀, hi₀, rfl⟩
  let a : S := ⟨p i₀, hpi₀⟩
  let M : ℝ := mebPowerObj p w σ hσ (a : H)
  let R : ℝ := Real.sqrt (max (M + w i₀) 0) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_sq : M + w i₀ < R ^ 2 := by
    have hs : 0 ≤ Real.sqrt (max (M + w i₀) 0) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (max (M + w i₀) 0) ^ 2 = max (M + w i₀) 0 :=
      Real.sq_sqrt (le_max_right _ _)
    have hR2 : R ^ 2 = max (M + w i₀) 0 + 2 * Real.sqrt (max (M + w i₀) 0) + 1 := by
      dsimp [R]; ring_nf; rw [hsq]
    linarith [le_max_left (M + w i₀) 0]
  let objS : S → ℝ := fun y ↦ mebPowerObj p w σ hσ (y : H)
  have hcontS : Continuous objS := (continuous_mebPowerObj p w σ hσ).comp continuous_subtype_val
  have hcomp : IsCompact (Metric.closedBall a R) := isCompact_closedBall a R
  have hne : (Metric.closedBall a R).Nonempty := ⟨a, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨cS, _, hcS_min⟩ := hcomp.exists_isMinOn hne hcontS.continuousOn
  have hcS_le_M : objS cS ≤ M := hcS_min (Metric.mem_closedBall_self hR_nonneg)
  have hcS_min_S : ∀ y : S, objS cS ≤ objS y := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall a R
    · exact hcS_min hy
    · have hdist : R < ‖(y : H) - p i₀‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, Subtype.dist_eq, a] using hy
      have hsq : R ^ 2 < ‖(y : H) - p i₀‖ ^ 2 :=
        sq_lt_sq' (by linarith [hR_nonneg, norm_nonneg ((y : H) - p i₀)]) hdist
      have hy_gt : M < objS y := by
        have hle := le_mebPowerObj p w σ hσ (y : H) hi₀
        linarith
      exact hcS_le_M.trans hy_gt.le
  have hproj_le (x : H) : mebPowerObj p w σ hσ (S.starProjection x) ≤ mebPowerObj p w σ hσ x := by
    rw [mebPowerObj_le_iff]
    intro i hi
    have hpi : p i ∈ S := Submodule.subset_span ⟨i, hi, rfl⟩
    have horth : ⟪x - S.starProjection x, S.starProjection x - p i⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (S.sub_starProjection_mem_orthogonal x) (S.starProjection x - p i)
        (S.sub_mem (S.starProjection_apply_mem x) hpi)
    have hpyth : ‖x - p i‖ ^ 2 = ‖x - S.starProjection x‖ ^ 2 + ‖S.starProjection x - p i‖ ^ 2 := by
      have heq : x - p i = (x - S.starProjection x) + (S.starProjection x - p i) := by abel
      rw [heq, norm_add_sq_real, horth]
      ring
    have hsq_le : ‖S.starProjection x - p i‖ ^ 2 ≤ ‖x - p i‖ ^ 2 := by
      linarith [sq_nonneg ‖x - S.starProjection x‖]
    exact (sub_le_sub_right hsq_le (w i)).trans (le_mebPowerObj p w σ hσ x hi)
  refine ⟨(cS : H), fun x _ ↦ ?_, fun c' hc' ↦ ?_⟩
  · have hy := hcS_min_S (S.orthogonalProjectionOnto x)
    exact hy.trans (hproj_le x)
  · by_contra hne_c
    have hmin_eq : mebPowerObj p w σ hσ c' = mebPowerObj p w σ hσ (cS : H) :=
      le_antisymm (hc' (Set.mem_univ (cS : H)))
        ((hcS_min_S (S.orthogonalProjectionOnto c')).trans (hproj_le c'))
    have hmid := mebPowerObj_strictConvex_comb p w σ hσ hne_c (t := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    have hm_le : mebPowerObj p w σ hσ c' ≤
        mebPowerObj p w σ hσ ((1 - (1 / 2 : ℝ)) • c' + (1 / 2 : ℝ) • (cS : H)) :=
      hc' (Set.mem_univ _)
    linarith

/-- The unique center of the minimum enclosing power ball of `(σ, p, w)` in `H`. -/
noncomputable def mebPowerCenter [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) : H :=
  Classical.choose (existsUnique_mebPowerCenter p w σ hσ).exists

/-- The center `mebPowerCenter p w σ hσ` globally minimizes `mebPowerObj p w σ hσ`. -/
theorem mebPowerCenter_isMin [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    IsMinOn (mebPowerObj p w σ hσ) Set.univ (mebPowerCenter p w σ hσ) :=
  Classical.choose_spec (existsUnique_mebPowerCenter p w σ hσ).exists

/-- For every `x : H`, `mebPowerObj` at `mebPowerCenter` is at most `mebPowerObj` at `x`. -/
theorem mebPowerCenter_le [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) (x : H) :
    mebPowerObj p w σ hσ (mebPowerCenter p w σ hσ) ≤ mebPowerObj p w σ hσ x :=
  mebPowerCenter_isMin p w σ hσ (Set.mem_univ x)

/-- Any global minimizer of `mebPowerObj p w σ hσ` equals `mebPowerCenter p w σ hσ`. -/
theorem eq_mebPowerCenter_of_isMinOn [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) {c : H}
    (hc : IsMinOn (mebPowerObj p w σ hσ) Set.univ c) :
    c = mebPowerCenter p w σ hσ :=
  (existsUnique_mebPowerCenter p w σ hσ).unique hc (mebPowerCenter_isMin p w σ hσ)

/-- The squared radius of the minimum enclosing power ball of `(σ, p, w)`. -/
noncomputable def mebPowerRadSq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) : ℝ :=
  mebPowerObj p w σ hσ (mebPowerCenter p w σ hσ)

/-- Unfolding formula for `mebPowerRadSq`. -/
theorem mebPowerRadSq_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    mebPowerRadSq p w σ hσ = mebPowerObj p w σ hσ (mebPowerCenter p w σ hσ) := by
  unfold mebPowerRadSq; rfl

/-- Characterization of `mebPowerRadSq` as the global infimum of `mebPowerObj`. -/
theorem mebPowerRadSq_eq_iInf [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    mebPowerRadSq p w σ hσ = ⨅ x : H, mebPowerObj p w σ hσ x :=
  le_antisymm (le_ciInf (mebPowerCenter_le p w σ hσ))
    (ciInf_le ⟨mebPowerRadSq p w σ hσ, Set.forall_mem_range.mpr (mebPowerCenter_le p w σ hσ)⟩ _)

/-- Every vertex in `σ` has squared power distance at most `mebPowerRadSq` from the center. -/
theorem le_mebPowerRadSq_of_mem [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) {i : ι} (hi : i ∈ σ) :
    ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i ≤ mebPowerRadSq p w σ hσ :=
  le_mebPowerObj p w σ hσ (mebPowerCenter p w σ hσ) hi

/-- The active vertex subset `I ⊆ σ` on which the squared power distance to `mebPowerCenter`
attains `mebPowerRadSq`. -/
noncomputable def mebActiveSet [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) : Finset ι := by
  classical
  exact σ.filter fun i ↦
    ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i = mebPowerRadSq p w σ hσ

/-- Unfolding characterization of membership in `mebActiveSet`. -/
@[simp, grind =]
theorem mem_mebActiveSet [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) (i : ι) :
    i ∈ mebActiveSet p w σ hσ ↔
      i ∈ σ ∧ ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i = mebPowerRadSq p w σ hσ := by
  classical
  rw [mebActiveSet]
  simp

/-- The active vertex set is a subset of `σ`. -/
theorem mebActiveSet_subset [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    mebActiveSet p w σ hσ ⊆ σ := by
  intro i hi
  exact (mem_mebActiveSet p w σ hσ i).mp hi |>.1

/-- The active vertex set is nonempty. -/
theorem mebActiveSet_nonempty [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    (mebActiveSet p w σ hσ).Nonempty := by
  obtain ⟨i, hi, heq⟩ := exists_mem_eq_mebPowerObj p w σ hσ (mebPowerCenter p w σ hσ)
  exact ⟨i, (mem_mebActiveSet p w σ hσ i).mpr ⟨hi, heq⟩⟩

/-- Every active vertex achieves equality `‖c - p i‖ ^ 2 - w i = mebPowerRadSq`. -/
theorem eq_mebPowerRadSq_of_mem_active [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) {i : ι}
    (hi : i ∈ mebActiveSet p w σ hσ) :
    ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i = mebPowerRadSq p w σ hσ :=
  ((mem_mebActiveSet p w σ hσ i).mp hi).2

/-- **Convex-hull membership of the weighted center**: `mebPowerCenter` lies in the convex hull
of the images of the active vertices `mebActiveSet`. -/
theorem mebPowerCenter_mem_convexHull_active [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    mebPowerCenter p w σ hσ ∈ convexHull ℝ (p '' (mebActiveSet p w σ hσ : Set ι)) := by
  classical
  let I : Finset ι := mebActiveSet p w σ hσ
  let c : H := mebPowerCenter p w σ hσ
  let r2 : ℝ := mebPowerRadSq p w σ hσ
  let K : Set H := convexHull ℝ (p '' (I : Set ι))
  have hI_ne : I.Nonempty := mebActiveSet_nonempty p w σ hσ
  have hK_ne : K.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    exact ⟨p i₀, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
  have hK_comp : IsComplete K := ((I.finite_toSet.image p).isCompact_convexHull ℝ).isComplete
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  by_contra hc_not
  obtain ⟨c', hc'_mem, hc'_proj⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv c
  have hinner_le : ∀ z ∈ K, ⟪c - c', z - c'⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv hc'_mem).mp hc'_proj
  have hcc'_ne : c - c' ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hc_not (show c ∈ K by rw [heq]; exact hc'_mem)
  have hD_pos : 0 < ‖c - c'‖ := norm_pos_iff.mpr hcc'_ne
  let B : ℝ := (σ.sup' hσ fun k ↦ ‖c - p k‖) + 1
  have hB_pos : 0 < B := by
    obtain ⟨i₀, hi₀⟩ := hI_ne
    have h0 : 0 ≤ σ.sup' hσ fun k ↦ ‖c - p k‖ :=
      (norm_nonneg (c - p i₀)).trans
        (Finset.le_sup' (fun k ↦ ‖c - p k‖) (mebActiveSet_subset _ _ _ _ hi₀))
    linarith
  let rem : Finset ι := σ \ I
  have hθ_exists : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ k ∈ rem, ‖c - θ • (c - c') - p k‖ ^ 2 - w k < r2 := by
    by_cases hrem : rem.Nonempty
    · let m : ℝ := rem.sup' hrem fun k ↦ ‖c - p k‖ ^ 2 - w k
      have hm_lt : m < r2 := by
        obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' hrem fun j ↦ ‖c - p j‖ ^ 2 - w j
        have hk_m : m = ‖c - p k‖ ^ 2 - w k := hk_eq
        rw [hk_m]
        have hkσ : k ∈ σ := (Finset.mem_sdiff.mp hk_mem).1
        have hkI : k ∉ I := (Finset.mem_sdiff.mp hk_mem).2
        refine lt_of_le_of_ne (le_mebPowerRadSq_of_mem p w σ hσ hkσ) fun heq ↦ hkI ?_
        exact (mem_mebActiveSet p w σ hσ k).mpr ⟨hkσ, heq⟩
      let δ : ℝ := r2 - m
      have hδ_pos : 0 < δ := sub_pos.mpr hm_lt
      let denom : ℝ := 2 * B * ‖c - c'‖ + ‖c - c'‖ ^ 2
      have hdenom_pos : 0 < denom := by positivity
      let θ : ℝ := min (1 / 2) (δ / (2 * denom))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have hθ_le : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      refine ⟨θ, hθ_pos, hθ_le, fun k hk ↦ ?_⟩
      have hk_le_m : ‖c - p k‖ ^ 2 - w k ≤ m :=
        Finset.le_sup' (fun j ↦ ‖c - p j‖ ^ 2 - w j) hk
      have hk_le_B : ‖c - p k‖ ≤ B := by
        have hkσ : k ∈ σ := (Finset.mem_sdiff.mp hk).1
        have hsup := Finset.le_sup' (fun j ↦ ‖c - p j‖) hkσ
        linarith
      have hsub : c - θ • (c - c') - p k = (c - p k) - θ • (c - c') := by abel
      have hcs : -⟪c - p k, c - c'⟫_ℝ ≤ ‖c - p k‖ * ‖c - c'‖ := by
        calc -⟪c - p k, c - c'⟫_ℝ ≤ |⟪c - p k, c - c'⟫_ℝ| := neg_le_abs _
          _ ≤ ‖c - p k‖ * ‖c - c'‖ := abs_real_inner_le_norm _ _
      have hexp : ‖c - θ • (c - c') - p k‖ ^ 2 - w k =
          (‖c - p k‖ ^ 2 - w k) - 2 * θ * ⟪c - p k, c - c'⟫_ℝ + θ ^ 2 * ‖c - c'‖ ^ 2 := by
        rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos,
          real_inner_smul_right]
        ring
      have hθ_sq : θ ^ 2 ≤ θ := by
        nlinarith [hθ_pos, hθ_le]
      have hbound : ‖c - θ • (c - c') - p k‖ ^ 2 - w k ≤ m + θ * denom := by
        rw [hexp]
        have h1 : -2 * θ * ⟪c - p k, c - c'⟫_ℝ ≤ 2 * θ * (B * ‖c - c'‖) := by
          have h2 : -⟪c - p k, c - c'⟫_ℝ ≤ B * ‖c - c'‖ :=
            hcs.trans (mul_le_mul_of_nonneg_right hk_le_B hD_pos.le)
          nlinarith [hθ_pos]
        have h2 : θ ^ 2 * ‖c - c'‖ ^ 2 ≤ θ * ‖c - c'‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hθ_sq (sq_nonneg _)
        dsimp [denom]
        linarith
      have hθ_denom : θ * denom ≤ δ / 2 := by
        have hle : θ ≤ δ / (2 * denom) := min_le_right _ _
        calc θ * denom ≤ (δ / (2 * denom)) * denom := mul_le_mul_of_nonneg_right hle hdenom_pos.le
          _ = δ / 2 := by field_simp
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun k hk ↦ ?_⟩
      exfalso
      exact hrem ⟨k, hk⟩
  obtain ⟨θ, hθ_pos, hθ_le, hrem_lt⟩ := hθ_exists
  let cθ : H := c - θ • (c - c')
  have hact_lt : ∀ i ∈ I, ‖cθ - p i‖ ^ 2 - w i < r2 := by
    intro i hi
    have hinner : ⟪c - c', p i - c'⟫_ℝ ≤ 0 :=
      hinner_le (p i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
    have hinner_ge : ‖c - c'‖ ^ 2 ≤ ⟪c - p i, c - c'⟫_ℝ := by
      have heq : c - p i = (c - c') - (p i - c') := by abel
      rw [heq, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (c - c') (p i - c')]
      linarith
    have hsub : cθ - p i = (c - p i) - θ • (c - c') := by dsimp [cθ]; abel
    have hexp : ‖cθ - p i‖ ^ 2 - w i =
        (‖c - p i‖ ^ 2 - w i) - 2 * θ * ⟪c - p i, c - c'⟫_ℝ + θ ^ 2 * ‖c - c'‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos,
        real_inner_smul_right]
      ring
    have heq_r2 : ‖c - p i‖ ^ 2 - w i = r2 := eq_mebPowerRadSq_of_mem_active p w σ hσ hi
    have hdec : 0 < θ * (2 - θ) * ‖c - c'‖ ^ 2 :=
      mul_pos (mul_pos hθ_pos (by linarith)) (sq_pos_of_pos hD_pos)
    rw [hexp, heq_r2]
    nlinarith
  have hobj_lt : mebPowerObj p w σ hσ cθ < r2 := by
    obtain ⟨j, hjσ, hj_eq⟩ := exists_mem_eq_mebPowerObj p w σ hσ cθ
    rw [← hj_eq]
    by_cases hjI : j ∈ I
    · exact hact_lt j hjI
    · exact hrem_lt j (Finset.mem_sdiff.mpr ⟨hjσ, hjI⟩)
  exact (not_le_of_gt hobj_lt) (mebPowerCenter_le p w σ hσ cθ)

/-- Extraction of nonnegative convex combination weights supported on `mebActiveSet` representing
`mebPowerCenter`. -/
theorem exists_weights_mebActiveSet [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ mebActiveSet p w σ hσ, lam i = 0) ∧
      ∑ i ∈ mebActiveSet p w σ hσ, lam i = 1 ∧
      ∑ i ∈ mebActiveSet p w σ hσ, lam i • p i = mebPowerCenter p w σ hσ := by
  classical
  let I : Finset ι := mebActiveSet p w σ hσ
  have hc_mem : mebPowerCenter p w σ hσ ∈ convexHull ℝ (Set.range fun i : I ↦ p i) := by
    simpa [Set.image_eq_range] using mebPowerCenter_mem_convexHull_active p w σ hσ
  rw [convexHull_range_eq_exists_affineCombination] at hc_mem
  obtain ⟨s, μ, hμ0, hμ1, hμ_comb⟩ := hc_mem
  let lam : ι → ℝ := fun i ↦ if hi : i ∈ I then (if ⟨i, hi⟩ ∈ s then μ ⟨i, hi⟩ else 0) else 0
  have hI_univ : I.attach = Finset.univ := Finset.attach_eq_univ
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · by_cases hs : ⟨i, hi⟩ ∈ s <;> simp [lam, hi, hs, hμ0]
    · simp [lam, hi]
  · intro i hi
    exact dite_eq_right (show i ∉ I from hi)
  · calc ∑ i ∈ I, lam i = ∑ i ∈ I.attach, (if i ∈ s then μ i else 0) := by
          rw [← Finset.sum_attach I lam]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [lam, i.property]
      _ = ∑ i ∈ s, μ i := by
          rw [Finset.sum_ite_mem, hI_univ, Finset.univ_inter]
      _ = 1 := hμ1
  · calc ∑ i ∈ I, lam i • p i = ∑ i ∈ I.attach, (if i ∈ s then μ i else 0) • p i := by
          rw [← Finset.sum_attach I (fun i ↦ lam i • p i)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [lam, i.property]
      _ = ∑ i ∈ I.attach, if i ∈ s then μ i • p i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ i ∈ s, μ i • p i := by
          rw [Finset.sum_ite_mem, hI_univ, Finset.univ_inter]
      _ = s.affineCombination ℝ (fun i : I ↦ p i) μ := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hμ1]
      _ = mebPowerCenter p w σ hσ := hμ_comb

/-- **Variance identity**: if `∑ i ∈ I, lam i = 1` and `c = ∑ i ∈ I, lam i • p i`, then
`∑ i ∈ I, lam i * ‖c - p i‖ ^ 2 = (1 / 2) * ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖p i - p j‖ ^ 2`. -/
theorem sum_sq_dist_eq_half_sum_pairwise [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : Finset ι) (lam : ι → ℝ) (p : ι → H) {c : H}
    (hsum : ∑ i ∈ I, lam i = 1) (hc : c = ∑ i ∈ I, lam i • p i) :
    ∑ i ∈ I, lam i * ‖c - p i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖p i - p j‖ ^ 2 := by
  have hzero : ∑ i ∈ I, lam i • (c - p i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, ← hc, sub_self]
  have hcross : ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ⟪c - p i, c - p j⟫_ℝ = 0 := by
    have heq : (∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ⟪c - p i, c - p j⟫_ℝ) =
        ⟪∑ i ∈ I, lam i • (c - p i), ∑ j ∈ I, lam j • (c - p j)⟫_ℝ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [heq, hzero, inner_zero_left]
  have hexp : ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖p i - p j‖ ^ 2 =
      2 * ∑ i ∈ I, lam i * ‖c - p i‖ ^ 2 := by
    have hnorm (i j : ι) : ‖p i - p j‖ ^ 2 =
        ‖c - p i‖ ^ 2 - 2 * ⟪c - p i, c - p j⟫_ℝ + ‖c - p j‖ ^ 2 := by
      have heq : p i - p j = (c - p j) - (c - p i) := by abel
      rw [heq, norm_sub_sq_real, real_inner_comm (c - p j) (c - p i)]
      ring
    simp_rw [hnorm, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖c - p i‖ ^ 2 =
        ∑ i ∈ I, lam i * ‖c - p i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (fun j ↦ lam i * lam j * ‖c - p i‖ ^ 2) =
          fun j ↦ lam j * (lam i * ‖c - p i‖ ^ 2) := funext fun j ↦ by ring
      rw [heq, ← Finset.sum_mul, hsum, one_mul]
    have ht2 : ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * (2 * ⟪c - p i, c - p j⟫_ℝ) = 0 := by
      have heq : (∑ i ∈ I, ∑ j ∈ I, lam i * lam j * (2 * ⟪c - p i, c - p j⟫_ℝ)) =
          2 * ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ⟪c - p i, c - p j⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, hcross, mul_zero]
    have ht3 : ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖c - p j‖ ^ 2 =
        ∑ j ∈ I, lam j * ‖c - p j‖ ^ 2 := by
      have heq : (∑ i ∈ I, ∑ j ∈ I, lam i * lam j * ‖c - p j‖ ^ 2) =
          (∑ i ∈ I, lam i) * ∑ j ∈ I, lam j * ‖c - p j‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, hsum, one_mul]
    rw [ht1, ht2, ht3, sub_zero, two_mul]
  linarith

/-- Variance-shift identity: for `∑ i ∈ σ, μ i = 1` and `m = ∑ i ∈ σ, μ i • p i`, shifting from
the barycenter `m` to any point `c` adds `‖c - m‖ ^ 2`. -/
theorem sum_mul_norm_sub_sq_eq [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (σ : Finset ι) (μ : ι → ℝ) (p : ι → H) (c : H) {m : H}
    (hsum : ∑ i ∈ σ, μ i = 1) (hm : m = ∑ i ∈ σ, μ i • p i) :
    ∑ i ∈ σ, μ i * ‖c - p i‖ ^ 2 = ‖c - m‖ ^ 2 + ∑ i ∈ σ, μ i * ‖m - p i‖ ^ 2 := by
  have hzero : ∑ i ∈ σ, μ i • (m - p i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, ← hm, sub_self]
  have hnorm (i : ι) : ‖c - p i‖ ^ 2 = ‖c - m‖ ^ 2 + 2 * ⟪c - m, m - p i⟫_ℝ + ‖m - p i‖ ^ 2 := by
    have heq : c - p i = (c - m) + (m - p i) := by abel
    rw [heq, norm_add_sq_real]
  simp_rw [hnorm, mul_add, Finset.sum_add_distrib]
  have ht1 : ∑ i ∈ σ, μ i * ‖c - m‖ ^ 2 = ‖c - m‖ ^ 2 := by
    rw [← Finset.sum_mul, hsum, one_mul]
  have ht2 : ∑ i ∈ σ, μ i * (2 * ⟪c - m, m - p i⟫_ℝ) = 0 := by
    have heq : ∑ i ∈ σ, μ i * (2 * ⟪c - m, m - p i⟫_ℝ) =
        2 * ⟪c - m, ∑ i ∈ σ, μ i • (m - p i)⟫_ℝ := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]
      ring
    rw [heq, hzero, inner_zero_right, mul_zero]
  rw [ht1, ht2, add_zero]

private lemma half_sum_powerDist_eq_sum_sub_weight [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (I : Finset ι) (μ : ι → ℝ) (p : ι → H) (w : ι → ℝ)
    (hsum : ∑ i ∈ I, μ i = 1) :
    (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * powerDist (p i) (p j) (w i) (w j) =
      ∑ i ∈ I, μ i * ‖(∑ j ∈ I, μ j • p j) - p i‖ ^ 2 - ∑ i ∈ I, μ i * w i := by
  let m : H := ∑ j ∈ I, μ j • p j
  have hvar := sum_sq_dist_eq_half_sum_pairwise I μ p hsum (c := m) rfl
  have hpair : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * powerDist (p i) (p j) (w i) (w j) =
      ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * ‖p i - p j‖ ^ 2 -
        ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * (w i + w j) := by
    simp only [powerDist, sub_sub]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hw : (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * (w i + w j) = ∑ i ∈ I, μ i * w i := by
    have h1 : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * w i = ∑ i ∈ I, μ i * w i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (fun j ↦ μ i * μ j * w i) = fun j ↦ μ j * (μ i * w i) := funext fun j ↦ by ring
      rw [heq, ← Finset.sum_mul, hsum, one_mul]
    have h2 : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * w j = ∑ j ∈ I, μ j * w j := by
      have heq : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * w j =
          (∑ i ∈ I, μ i) * ∑ j ∈ I, μ j * w j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, hsum, one_mul]
    have hsplit : ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * (w i + w j) =
        ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * w i + ∑ i ∈ I, ∑ j ∈ I, μ i * μ j * w j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]
    ring
  rw [hpair, mul_sub, ← hvar, hw]

/-- **Decomposition Lemma (active vertices)**: `mebPowerRadSq` equals the bilinear average of
pairwise power distances over the active vertices for any barycentric weights representing the
center. -/
theorem mebPowerRadSq_eq_half_sum_powerDist_of_weights [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (p : ι → H) (w : ι → ℝ) (σ : Finset ι)
    (hσ : σ.Nonempty) {I : Finset ι} (hI : I ⊆ mebActiveSet p w σ hσ) (lam : ι → ℝ)
    (hsum : ∑ i ∈ I, lam i = 1) (hc : ∑ i ∈ I, lam i • p i = mebPowerCenter p w σ hσ) :
    mebPowerRadSq p w σ hσ =
      (1 / 2 : ℝ) * ∑ i ∈ I, ∑ j ∈ I, lam i * lam j * powerDist (p i) (p j) (w i) (w j) := by
  rw [half_sum_powerDist_eq_sum_sub_weight I lam p w hsum, hc]
  have hact : ∀ i ∈ I, ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i = mebPowerRadSq p w σ hσ :=
    fun i hi ↦ eq_mebPowerRadSq_of_mem_active p w σ hσ (hI hi)
  calc mebPowerRadSq p w σ hσ
      = (∑ i ∈ I, lam i) * mebPowerRadSq p w σ hσ := by rw [hsum, one_mul]
    _ = ∑ i ∈ I, lam i * (‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - w i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hact i hi]
    _ = ∑ i ∈ I, lam i * ‖mebPowerCenter p w σ hσ - p i‖ ^ 2 - ∑ i ∈ I, lam i * w i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- **Decomposition Lemma**: there exist nonnegative weights `lam` supported on `mebActiveSet`
summing to `1` such that `mebPowerRadSq` equals `(1 / 2)` times the `lam`-quadratic form of the
pairwise power distances over `mebActiveSet` (and over `σ`). -/
theorem mebPowerRadSq_eq_half_sum_powerDist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ mebActiveSet p w σ hσ, lam i = 0) ∧
      ∑ i ∈ σ, lam i = 1 ∧
      mebPowerRadSq p w σ hσ =
        (1 / 2 : ℝ) * ∑ i ∈ σ, ∑ j ∈ σ, lam i * lam j * powerDist (p i) (p j) (w i) (w j) := by
  obtain ⟨lam, h0, hsupp, hsum, hc⟩ := exists_weights_mebActiveSet p w σ hσ
  have hsub := mebActiveSet_subset p w σ hσ
  have hsum_σ : ∑ i ∈ σ, lam i = 1 := by
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ hsupp i hi)]
    exact hsum
  have hrad := mebPowerRadSq_eq_half_sum_powerDist_of_weights p w σ hσ (Finset.Subset.refl _)
    lam hsum hc
  have hdouble :
      ∑ i ∈ σ, ∑ j ∈ σ, lam i * lam j * powerDist (p i) (p j) (w i) (w j) =
        ∑ i ∈ mebActiveSet p w σ hσ, ∑ j ∈ mebActiveSet p w σ hσ,
          lam i * lam j * powerDist (p i) (p j) (w i) (w j) := by
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ by simp [hsupp i hi])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Finset.sum_subset hsub (fun j _ hj ↦ by simp [hsupp j hj])).symm
  exact ⟨lam, h0, hsupp, hsum_σ, by rw [hdouble]; exact hrad⟩

/-- **Minimax dual upper bound**: for every simplex distribution `μ` on `σ`, half the `μ`-bilinear
average of pairwise power distances is at most `mebPowerRadSq p w σ hσ`. -/
theorem half_sum_powerDist_le_mebPowerRadSq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ι → H) (w : ι → ℝ) (σ : Finset ι) (hσ : σ.Nonempty) (μ : ι → ℝ)
    (hμ0 : ∀ i ∈ σ, 0 ≤ μ i) (hμ1 : ∑ i ∈ σ, μ i = 1) :
    (1 / 2 : ℝ) * ∑ i ∈ σ, ∑ j ∈ σ, μ i * μ j * powerDist (p i) (p j) (w i) (w j) ≤
      mebPowerRadSq p w σ hσ := by
  let m : H := ∑ i ∈ σ, μ i • p i
  let c : H := mebPowerCenter p w σ hσ
  rw [half_sum_powerDist_eq_sum_sub_weight σ μ p w hμ1]
  have hshift := sum_mul_norm_sub_sq_eq σ μ p c hμ1 (m := m) rfl
  have hm_le_c : ∑ i ∈ σ, μ i * ‖m - p i‖ ^ 2 ≤ ∑ i ∈ σ, μ i * ‖c - p i‖ ^ 2 := by
    linarith [sq_nonneg ‖c - m‖]
  have hle_rad : ∑ i ∈ σ, μ i * (‖c - p i‖ ^ 2 - w i) ≤ ∑ i ∈ σ, μ i * mebPowerRadSq p w σ hσ :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (le_mebPowerRadSq_of_mem p w σ hσ hi) (hμ0 i hi)
  have hrad_sum : ∑ i ∈ σ, μ i * mebPowerRadSq p w σ hσ = mebPowerRadSq p w σ hσ := by
    rw [← Finset.sum_mul, hμ1, one_mul]
  have hsplit : ∑ i ∈ σ, μ i * (‖c - p i‖ ^ 2 - w i) =
      ∑ i ∈ σ, μ i * ‖c - p i‖ ^ 2 - ∑ i ∈ σ, μ i * w i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

end MinimumEnclosingPowerBall

/-! ### Section 3 (cont.): Gaussian RKHS Lift, Lifted Corollary 7, and Ambient Counterexample -/

section GaussianRKHS

/-- Positive semidefiniteness of `gaussianKernel σ` on any seminormed real inner product space,
for all `σ : ℝ`. -/
theorem posSemidef_gaussianKernel {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Matrix.PosSemidef (gaussianKernel σ (E := E)) := by
  by_cases hσ : σ = 0
  · subst hσ
    have heq : gaussianKernel (0 : ℝ) (E := E) = fun _ _ ↦ (1 : ℝ) := by
      ext x y
      simp [gaussianKernel]
    rw [heq]
    exact TauCeti.posSemidef_const_one
  · let v : E → E := fun x ↦ σ⁻¹ • x
    let d : E → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
    have hgram : Matrix.PosSemidef (fun x y : E ↦ Real.exp ⟪v x, v y⟫_ℝ) :=
      (TauCeti.posSemidef_gram ℝ v).real_exp
    have hrank : Matrix.PosSemidef (fun x y : E ↦ star (d x) * d y) :=
      TauCeti.posSemidef_rankOne d
    have hhad : Matrix.PosSemidef (fun x y : E ↦ (star (d x) * d y) * Real.exp ⟪v x, v y⟫_ℝ) :=
      hrank.hadamard hgram
    have heq : (fun x y : E ↦ (star (d x) * d y) * Real.exp ⟪v x, v y⟫_ℝ) =
        gaussianKernel σ (E := E) := by
      ext x y
      have harg : -‖x‖ ^ 2 / (2 * σ ^ 2) + -‖y‖ ^ 2 / (2 * σ ^ 2) + ⟪v x, v y⟫_ℝ =
          -‖x - y‖ ^ 2 / (2 * σ ^ 2) := by
        have hin : ⟪v x, v y⟫_ℝ = ⟪x, y⟫_ℝ / σ ^ 2 := by
          dsimp [v]
          rw [real_inner_smul_left, real_inner_smul_right]
          field_simp
        rw [hin, norm_sub_sq_real]
        field_simp
        ring
      simp only [star_trivial, d, gaussianKernel]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add, ← add_assoc, harg]
    exact heq ▸ hhad

/-- The canonical complete reproducing kernel Hilbert space associated with `gaussianKernel σ` on
`E`. -/
noncomputable abbrev GaussianRKHS (σ : ℝ) (E : Type*) [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  (posSemidef_gaussianKernel (E := E) σ).KolmogorovSpace

/-- Canonical RKHS feature map `φ : E → GaussianRKHS σ E` satisfying
`⟪φ x, φ y⟫_ℝ = gaussianKernel σ x y`. -/
noncomputable def gaussianFeatureMap {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) : E → GaussianRKHS σ E :=
  (posSemidef_gaussianKernel (E := E) σ).kolmogorovFeature

/-- The inner product of lifted Gaussian features recovers the Gaussian kernel. -/
@[simp, grind =]
theorem inner_gaussianFeatureMap {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (x y : E) :
    ⟪gaussianFeatureMap σ x, gaussianFeatureMap σ y⟫_ℝ = gaussianKernel σ x y :=
  (posSemidef_gaussianKernel (E := E) σ).inner_kolmogorovFeature x y

/-- Every lifted Gaussian feature vector has unit norm. -/
@[simp, grind =]
theorem norm_gaussianFeatureMap {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (x : E) :
    ‖gaussianFeatureMap σ x‖ = 1 := by
  have hsq : ‖gaussianFeatureMap σ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gaussianFeatureMap, gaussianKernel_self]
  nlinarith [norm_nonneg (gaussianFeatureMap σ x)]

/-- The squared Hilbert distance between lifted features equals `gaussianKernelDistSq`. -/
@[simp, grind =]
theorem norm_sub_sq_gaussianFeatureMap {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (x y : E) :
    ‖gaussianFeatureMap σ x - gaussianFeatureMap σ y‖ ^ 2 = gaussianKernelDistSq σ x y := by
  rw [norm_sub_sq_real, norm_gaussianFeatureMap, norm_gaussianFeatureMap, inner_gaussianFeatureMap,
    gaussianKernelDistSq]
  ring

/-- The Hilbert distance between lifted features equals `gaussianKernelDist`. -/
@[simp, grind =]
theorem gaussianKernelDist_eq_norm_feature {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (x y : E) :
    gaussianKernelDist σ x y = ‖gaussianFeatureMap σ x - gaussianFeatureMap σ y‖ := by
  rw [gaussianKernelDist, ← norm_sub_sq_gaussianFeatureMap, Real.sqrt_sq (norm_nonneg _)]

/-- On any inner product space, the Gaussian kernel weight `w_P(p)` equals the negative squared
Hilbert distance between `φ p` and the feature-space centroid `(1 / |P|) • ∑ y ∈ P, φ y`. -/
theorem gaussianKernelWeight_eq_neg_rkhs_dist_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) {P : Finset E} (hP : P.Nonempty) (p : E) :
    gaussianKernelWeight σ P p =
      -‖gaussianFeatureMap σ p -
        (1 / (P.card : ℝ)) • ∑ y ∈ P, gaussianFeatureMap σ y‖ ^ 2 := by
  have hn : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  let φ : E → GaussianRKHS σ E := gaussianFeatureMap σ
  let m : GaussianRKHS σ E := (1 / (P.card : ℝ)) • ∑ y ∈ P, φ y
  have hin : ⟪φ p, m⟫_ℝ = (1 / (P.card : ℝ)) * ∑ y ∈ P, gaussianKernel σ p y := by
    dsimp [m]
    rw [real_inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ inner_gaussianFeatureMap σ p y
  have hmm : ‖m‖ ^ 2 =
      (1 / (P.card : ℝ) ^ 2) * ∑ x ∈ P, ∑ y ∈ P, gaussianKernel σ x y := by
    dsimp [m]
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      sum_inner]
    have hsum : (∑ x ∈ P, ⟪φ x, ∑ y ∈ P, φ y⟫_ℝ) = ∑ x ∈ P, ∑ y ∈ P, gaussianKernel σ x y := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun y _ ↦ inner_gaussianFeatureMap σ x y
    rw [hsum]
    ring
  rw [norm_sub_sq_real, norm_gaussianFeatureMap, hin, hmm, gaussianKernelWeight_eq_kernel σ hP p]
  ring

/-- The Gaussian kernel weight `gaussianKernelWeight σ P p` is always nonpositive on an inner
product space. -/
theorem gaussianKernelWeight_nonpos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (σ : ℝ) (P : Finset E) (p : E) :
    gaussianKernelWeight σ P p ≤ 0 := by
  by_cases hP : P.Nonempty
  · rw [gaussianKernelWeight_eq_neg_rkhs_dist_sq σ hP p]
    exact neg_nonpos.mpr (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, gaussianKernelWeight]
    simp

/-- On an inner product space, the squared GKPD `gkpdSq σ P x` is nonnegative for nonempty `P`. -/
theorem gkpdSq_nonneg {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) {P : Finset E} (hP : P.Nonempty) (x : E) :
    0 ≤ gkpdSq σ P x := by
  rw [gkpdSq_eq_inf' σ P x hP]
  refine (Finset.le_inf'_iff hP _).mpr fun p _ ↦ ?_
  linarith [gaussianKernelDistSq_nonneg σ x p, gaussianKernelWeight_nonpos σ P p]

end GaussianRKHS

section LiftedCorollary7

variable {E ι : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lifted GKPD objective on `GaussianRKHS σ E` for a weighted simplex `(s, p)` with weights
`gaussianKernelWeight σ P`. -/
noncomputable def liftedGKPDObj (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) (z : GaussianRKHS σ E) : ℝ :=
  mebPowerObj (fun i ↦ gaussianFeatureMap σ (p i)) (fun i ↦ gaussianKernelWeight σ P (p i))
    s hs z

/-- Unfolding formula for `liftedGKPDObj`. -/
theorem liftedGKPDObj_def (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) (z : GaussianRKHS σ E) :
    liftedGKPDObj σ P p s hs z =
      s.sup' hs fun i ↦
        ‖z - gaussianFeatureMap σ (p i)‖ ^ 2 - gaussianKernelWeight σ P (p i) := by
  unfold liftedGKPDObj mebPowerObj
  rfl

/-- Unique center of the lifted minimum enclosing power ball in `GaussianRKHS σ E`. -/
noncomputable def liftedGKPDCenter (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) : GaussianRKHS σ E :=
  mebPowerCenter (fun i ↦ gaussianFeatureMap σ (p i)) (fun i ↦ gaussianKernelWeight σ P (p i))
    s hs

/-- Squared radius of the lifted minimum enclosing power ball in `GaussianRKHS σ E`. -/
noncomputable def liftedGKPDRadSq (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) : ℝ :=
  mebPowerRadSq (fun i ↦ gaussianFeatureMap σ (p i)) (fun i ↦ gaussianKernelWeight σ P (p i))
    s hs

/-- Unfolding formula for `liftedGKPDRadSq`. -/
theorem liftedGKPDRadSq_def (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) :
    liftedGKPDRadSq σ P p s hs = liftedGKPDObj σ P p s hs (liftedGKPDCenter σ P p s hs) := by
  unfold liftedGKPDRadSq mebPowerRadSq liftedGKPDObj liftedGKPDCenter
  rfl

/-- **Lifted Corollary 7, Part 1**: the lifted minimum enclosing power ball in `GaussianRKHS σ E`
has a unique center (and therefore a unique squared radius). -/
theorem existsUnique_liftedGKPDCenter (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) :
    ∃! c : GaussianRKHS σ E, IsMinOn (liftedGKPDObj σ P p s hs) Set.univ c :=
  existsUnique_mebPowerCenter _ _ s hs

/-- **Lifted Corollary 7, Part 2**: `liftedGKPDRadSq` equals `(1 / 2)` times a convex combination
of the pairwise Gaussian kernel power distances over `s`. -/
theorem liftedGKPDRadSq_decomposition (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i ∈ s, lam i = 1 ∧
      liftedGKPDRadSq σ P p s hs = (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        lam i * lam j * (gaussianKernelDistSq σ (p i) (p j) -
          gaussianKernelWeight σ P (p i) - gaussianKernelWeight σ P (p j)) := by
  obtain ⟨lam, h0, _, hsum, hrad⟩ :=
    mebPowerRadSq_eq_half_sum_powerDist (fun i ↦ gaussianFeatureMap σ (p i))
      (fun i ↦ gaussianKernelWeight σ P (p i)) s hs
  refine ⟨lam, h0, hsum, ?_⟩
  simpa only [liftedGKPDRadSq, powerDist, norm_sub_sq_gaussianFeatureMap] using hrad

/-- **Lifted Corollary 7, Minimax Dual Optimality**: for every simplex distribution `μ` on `s`,
`(1 / 2)` times the `μ`-quadratic form of pairwise GKPDs is at most `liftedGKPDRadSq`. -/
theorem liftedGKPDRadSq_minimax_dual (σ : ℝ) (P : Finset E) (p : ι → E) (s : Finset ι)
    (hs : s.Nonempty) (μ : ι → ℝ) (hμ0 : ∀ i ∈ s, 0 ≤ μ i) (hμ1 : ∑ i ∈ s, μ i = 1) :
    (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, μ i * μ j * (gaussianKernelDistSq σ (p i) (p j) -
      gaussianKernelWeight σ P (p i) - gaussianKernelWeight σ P (p j)) ≤
      liftedGKPDRadSq σ P p s hs := by
  simpa only [liftedGKPDRadSq, powerDist, norm_sub_sq_gaussianFeatureMap] using
    half_sum_powerDist_le_mebPowerRadSq (fun i ↦ gaussianFeatureMap σ (p i))
      (fun i ↦ gaussianKernelWeight σ P (p i)) s hs μ hμ0 hμ1

end LiftedCorollary7

section AmbientGKPD

/-- Ambient Euclidean GKPD objective `x ↦ max_{i ∈ s} (D_K^2(x, p i) - w_P(p i))` on
`EuclideanSpace ℝ (Fin D)`. -/
noncomputable def ambientGKPDObj {D : ℕ} {ι : Type*} (σ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin D)))
    (p : ι → EuclideanSpace ℝ (Fin D)) (s : Finset ι) (hs : s.Nonempty)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  s.sup' hs fun i ↦ gaussianKernelDistSq σ x (p i) - gaussianKernelWeight σ P (p i)

/-- Unfolding formula for `ambientGKPDObj`. -/
theorem ambientGKPDObj_def {D : ℕ} {ι : Type*} (σ : ℝ) (P : Finset (EuclideanSpace ℝ (Fin D)))
    (p : ι → EuclideanSpace ℝ (Fin D)) (s : Finset ι) (hs : s.Nonempty)
    (x : EuclideanSpace ℝ (Fin D)) :
    ambientGKPDObj σ P p s hs x =
      s.sup' hs fun i ↦ gaussianKernelDistSq σ x (p i) - gaussianKernelWeight σ P (p i) := by
  unfold ambientGKPDObj
  rfl

private theorem gaussianKernelDistSq_strictMono_sq_norm {σ : ℝ} (hσ : σ ≠ 0) {u v : ℝ}
    (huv : u < v) :
    2 * (1 - Real.exp (-u / (2 * σ ^ 2))) < 2 * (1 - Real.exp (-v / (2 * σ ^ 2))) := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have harg : -v / (2 * σ ^ 2) < -u / (2 * σ ^ 2) := div_lt_div_of_pos_right (neg_lt_neg huv) hden
  linarith [Real.exp_lt_exp.mpr harg]

/-- General existence and uniqueness of the ambient minimizer of
`x ↦ max_{i ∈ s} (D_K^2(x, p i) - w i)` in `EuclideanSpace ℝ (Fin D)` whenever `σ ≠ 0`. -/
theorem existsUnique_ambientPowerMin {D : ℕ} {ι : Type*} {σ : ℝ} (hσ : σ ≠ 0)
    (p : ι → EuclideanSpace ℝ (Fin D)) (w : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) :
    ∃! c : EuclideanSpace ℝ (Fin D),
      IsMinOn (fun x ↦ s.sup' hs fun i ↦ gaussianKernelDistSq σ x (p i) - w i) Set.univ c := by
  let F : EuclideanSpace ℝ (Fin D) → ℝ :=
    fun x ↦ s.sup' hs fun i ↦ gaussianKernelDistSq σ x (p i) - w i
  have hcont : Continuous F := by
    classical
    have hsup : (s.sup' hs fun j x ↦ gaussianKernelDistSq σ x (p j) - w j) = F := by
      ext x; simp [F]
    rw [← hsup]
    refine Finset.sup'_induction hs
      (fun j x ↦ gaussianKernelDistSq σ x (p j) - w j)
      (fun _ hf _ hg ↦ Continuous.sup hf hg)
      fun i _ ↦ ?_
    have hnorm : Continuous fun x : EuclideanSpace ℝ (Fin D) ↦ -‖x - p i‖ ^ 2 / (2 * σ ^ 2) :=
      ((((continuous_id.sub continuous_const).norm).pow 2).neg).div_const _
    exact (continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp hnorm))).sub
      continuous_const
  obtain ⟨i₀, hi₀, hi₀_max⟩ := s.exists_mem_eq_sup' hs (fun i ↦ 2 - w i)
  have hM_lt : F 0 < 2 - w i₀ := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hle : 2 - w i ≤ 2 - w i₀ := by
      have hsup : (s.sup' hs fun j ↦ 2 - w j) = 2 - w i₀ := hi₀_max
      rw [← hsup]
      exact Finset.le_sup' (fun j ↦ 2 - w j) hi
    have hlt := gaussianKernelDistSq_lt_two σ 0 (p i)
    linarith
  let δ : ℝ := (2 - w i₀) - F 0
  have hδ_pos : 0 < δ := sub_pos.mpr hM_lt
  let R : ℝ := ‖p i₀‖ + Real.sqrt (4 * σ ^ 2 / δ) + 1
  have hR_nonneg : 0 ≤ R := by positivity
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨c, _, hc_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hc_le_0 : F c ≤ F 0 := hc_min (Metric.mem_closedBall_self hR_nonneg)
  have hc_all : IsMinOn F Set.univ c := by
    intro x _
    by_cases hx : x ∈ Metric.closedBall 0 R
    · exact hc_min hx
    · have hdist : R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hsub_gt : Real.sqrt (4 * σ ^ 2 / δ) < ‖x - p i₀‖ := by
        have htri : ‖x‖ - ‖p i₀‖ ≤ ‖x - p i₀‖ := norm_sub_norm_le x (p i₀)
        dsimp [R] at hdist
        linarith
      have hsq_gt : 4 * σ ^ 2 / δ < ‖x - p i₀‖ ^ 2 := by
        have h1 : Real.sqrt (4 * σ ^ 2 / δ) ^ 2 = 4 * σ ^ 2 / δ := Real.sq_sqrt (by positivity)
        have h2 := sq_lt_sq'
          (by linarith [Real.sqrt_nonneg (4 * σ ^ 2 / δ), norm_nonneg (x - p i₀)])
          hsub_gt
        linarith
      have harg_gt : 2 / δ < ‖x - p i₀‖ ^ 2 / (2 * σ ^ 2) := by
        have hpos : 0 < 2 * σ ^ 2 := by positivity
        have h4 : (4 * σ ^ 2 / δ) / (2 * σ ^ 2) = 2 / δ := by field_simp; ring
        rw [← h4]
        exact div_lt_div_of_pos_right hsq_gt hpos
      let t : ℝ := ‖x - p i₀‖ ^ 2 / (2 * σ ^ 2)
      have ht_pos : 0 < t := lt_trans (by positivity) harg_gt
      have hexp_lt : Real.exp (-t) < δ / 2 := by
        have h1t : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        have hinv : (Real.exp t)⁻¹ < t⁻¹ :=
          inv_strictAnti₀ ht_pos (by linarith)
        rw [Real.exp_neg]
        have ht_inv : t⁻¹ < δ / 2 := by
          rw [inv_lt_iff_one_lt_mul₀ ht_pos]
          have h2δ : 2 / δ * (δ / 2) = 1 := by field_simp
          nlinarith
        exact hinv.trans ht_inv
      have hterm_gt : F 0 < gaussianKernelDistSq σ x (p i₀) - w i₀ := by
        rw [gaussianKernelDistSq, gaussianKernel]
        have heq : -‖x - p i₀‖ ^ 2 / (2 * σ ^ 2) = -t := by dsimp [t]; ring
        rw [heq]
        dsimp [δ] at hexp_lt
        linarith
      have hFx_gt : F 0 < F x :=
        hterm_gt.trans_le (Finset.le_sup' (fun j ↦ gaussianKernelDistSq σ x (p j) - w j) hi₀)
      exact hc_le_0.trans hFx_gt.le
  refine ⟨c, hc_all, fun c' hc' ↦ ?_⟩
  by_contra hne_c
  have hmin_eq : F c' = F c := le_antisymm (hc' (Set.mem_univ c)) (hc_all (Set.mem_univ c'))
  let m : EuclideanSpace ℝ (Fin D) := (1 / 2 : ℝ) • c' + (1 / 2 : ℝ) • c
  have hm_lt : F m < F c := by
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hconv := real_inner_sub_sq_convex_comb (1 / 2 : ℝ) c' c (p i)
    have hnorm_pos : 0 < (1 / 2 : ℝ) * (1 - 1 / 2) * ‖c' - c‖ ^ 2 := by
      refine mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr ?_))
      exact sub_ne_zero.mpr hne_c
    have hsq_lt : ‖m - p i‖ ^ 2 < max (‖c' - p i‖ ^ 2) (‖c - p i‖ ^ 2) := by
      have h1 : (1 - (1 / 2 : ℝ)) * ‖c' - p i‖ ^ 2 + (1 / 2 : ℝ) * ‖c - p i‖ ^ 2 ≤
          max (‖c' - p i‖ ^ 2) (‖c - p i‖ ^ 2) := by
        linarith [le_max_left (‖c' - p i‖ ^ 2) (‖c - p i‖ ^ 2),
          le_max_right (‖c' - p i‖ ^ 2) (‖c - p i‖ ^ 2)]
      have hm_eq : m - p i = (1 - (1 / 2 : ℝ)) • c' + (1 / 2 : ℝ) • c - p i := by
        dsimp [m]; norm_num
      rw [hm_eq, hconv]
      linarith
    have hdk_lt : gaussianKernelDistSq σ m (p i) - w i <
        max (gaussianKernelDistSq σ c' (p i) - w i) (gaussianKernelDistSq σ c (p i) - w i) := by
      by_cases hcase : ‖c' - p i‖ ^ 2 ≤ ‖c - p i‖ ^ 2
      · have hlt : ‖m - p i‖ ^ 2 < ‖c - p i‖ ^ 2 := by
          rwa [max_eq_right hcase] at hsq_lt
        have hm1 := gaussianKernelDistSq_strictMono_sq_norm hσ hlt
        exact lt_of_lt_of_le
          (by simpa [gaussianKernelDistSq, gaussianKernel] using sub_lt_sub_right hm1 (w i))
          (le_max_right _ _)
      · push Not at hcase
        have hlt : ‖m - p i‖ ^ 2 < ‖c' - p i‖ ^ 2 := by
          rwa [max_eq_left hcase.le] at hsq_lt
        have hm1 := gaussianKernelDistSq_strictMono_sq_norm hσ hlt
        exact lt_of_lt_of_le
          (by simpa [gaussianKernelDistSq, gaussianKernel] using sub_lt_sub_right hm1 (w i))
          (le_max_left _ _)
    have hle1 : gaussianKernelDistSq σ c' (p i) - w i ≤ F c := by
      rw [← hmin_eq]
      exact Finset.le_sup' (fun j ↦ gaussianKernelDistSq σ c' (p j) - w j) hi
    have hle2 : gaussianKernelDistSq σ c (p i) - w i ≤ F c :=
      Finset.le_sup' (fun j ↦ gaussianKernelDistSq σ c (p j) - w j) hi
    exact lt_of_lt_of_le hdk_lt (max_le hle1 hle2)
  exact (not_le_of_gt hm_lt) (hc_all (Set.mem_univ m))

/-- **Ambient Corollary 7, Part 1**: for `σ ≠ 0`, the ambient Euclidean GKPD objective
`ambientGKPDObj σ P p s hs` has a unique global minimizer (and hence a unique squared radius). -/
theorem ambientGKPDUniqueCenter {D : ℕ} {ι : Type*} {σ : ℝ} (hσ : σ ≠ 0)
    (P : Finset (EuclideanSpace ℝ (Fin D))) (p : ι → EuclideanSpace ℝ (Fin D))
    (s : Finset ι) (hs : s.Nonempty) :
    ∃! c : EuclideanSpace ℝ (Fin D), IsMinOn (ambientGKPDObj σ P p s hs) Set.univ c :=
  existsUnique_ambientPowerMin hσ p (fun i ↦ gaussianKernelWeight σ P (p i)) s hs

/-- **Erratum 1 counterexample (Corollary 7, Part 2 in ambient Euclidean space)**: for `σ = 1`
and `P = {-2, 2} ⊂ ℝ¹`, every candidate ambient center `x ∈ ℝ¹` has
`ambientGKPDObj 1 P id P hP x > 3 / 2`, whereas every convex combination of pairwise GKPDs over `P`
is strictly less than `1`. Thus the convex-combination decomposition holds in `GaussianRKHS`
(`liftedGKPDRadSq_decomposition`) and fails for the ambient Euclidean squared radius. -/
theorem not_ambientGKPD_decomposition_real :
    let q₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
    let q₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {q₀, q₁}
    have hP : P.Nonempty := ⟨q₀, Finset.mem_insert_self _ _⟩
    (∀ x : EuclideanSpace ℝ (Fin 1), 3 / 2 < ambientGKPDObj 1 P id P hP x) ∧
      ∀ lam : EuclideanSpace ℝ (Fin 1) → ℝ, (∀ p ∈ P, 0 ≤ lam p) → ∑ p ∈ P, lam p = 1 →
        (1 / 2 : ℝ) * ∑ p ∈ P, ∑ q ∈ P, lam p * lam q *
          (gaussianKernelDistSq 1 p q -
            gaussianKernelWeight 1 P p - gaussianKernelWeight 1 P q) < 1 := by
  intro q₀ q₁ P hP
  have hne : q₀ ≠ q₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num [q₀, q₁] at h0
  have hnorm_pair : ‖q₀ - q₁‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [q₀, q₁]
    norm_num
  have hnorm_pair_rev : ‖q₁ - q₀‖ ^ 2 = 16 := by
    rw [norm_sub_rev, hnorm_pair]
  have hdk_pair : gaussianKernelDistSq 1 q₀ q₁ = 2 * (1 - Real.exp (-8)) := by
    rw [gaussianKernelDistSq, gaussianKernel, hnorm_pair]
    norm_num
  have hdk_pair_rev : gaussianKernelDistSq 1 q₁ q₀ = 2 * (1 - Real.exp (-8)) := by
    rw [gaussianKernelDistSq_comm, hdk_pair]
  have hw₀ : gaussianKernelWeight 1 P q₀ = -(1 / 2 : ℝ) * (1 - Real.exp (-8)) := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_pair, hdk_pair_rev]
    norm_num
    ring
  have hw₁ : gaussianKernelWeight 1 P q₁ = -(1 / 2 : ℝ) * (1 - Real.exp (-8)) := by
    rw [gaussianKernelWeight_def, Finset.card_pair hne]
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_pair, hdk_pair_rev]
    norm_num
    ring
  have hexp8_lt : Real.exp (-8) < 1 / 9 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have h8 : Real.exp 8 = Real.exp 4 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have h2 : (1 : ℝ) < (1 / 9 : ℝ) * Real.exp 8 := by nlinarith
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 8)]
    exact h2
  have hexp8_pos : 0 < Real.exp (-8) := Real.exp_pos _
  have h42 : (-4 : ℝ) / (2 * 1 ^ 2) = -2 := by norm_num
  refine ⟨fun x ↦ ?_, fun lam hlam0 hlam1 ↦ ?_⟩
  · have hmax : 4 ≤ max (‖x - q₀‖ ^ 2) (‖x - q₁‖ ^ 2) := by
      have hx0 : ‖x - q₀‖ ^ 2 = (x 0 + 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [q₀]
      have hx1 : ‖x - q₁‖ ^ 2 = (x 0 - 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [q₁]
      rw [hx0, hx1]
      rcases le_total 0 (x 0) with hx | hx
      · exact le_trans (by nlinarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    have hexp2_lt : Real.exp (-2) < 1 / 4 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have h5 : (1 : ℝ) < (1 / 4 : ℝ) * Real.exp 2 := by linarith
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
      exact h5
    rcases le_max_iff.mp hmax with h0 | h1
    · have hm := gaussianKernelDistSq_strictMono_sq_norm
        (σ := 1) one_ne_zero (u := 4) (v := ‖x - q₀‖ ^ 2)
      have hdk_ge : 2 * (1 - Real.exp (-2)) ≤ gaussianKernelDistSq 1 x q₀ := by
        by_cases heq : (4 : ℝ) = ‖x - q₀‖ ^ 2
        · rw [gaussianKernelDistSq, gaussianKernel, ← heq]; norm_num
        · have hlt : (4 : ℝ) < ‖x - q₀‖ ^ 2 := lt_of_le_of_ne h0 heq
          have hlt' := hm hlt
          rw [h42] at hlt'
          simpa [gaussianKernelDistSq, gaussianKernel] using hlt'.le
      have hle := Finset.le_sup'
        (fun p ↦ gaussianKernelDistSq 1 x p - gaussianKernelWeight 1 P p)
        (Finset.mem_insert_self q₀ {q₁})
      dsimp [ambientGKPDObj]
      rw [hw₀] at hle
      linarith
    · have hm := gaussianKernelDistSq_strictMono_sq_norm
        (σ := 1) one_ne_zero (u := 4) (v := ‖x - q₁‖ ^ 2)
      have hdk_ge : 2 * (1 - Real.exp (-2)) ≤ gaussianKernelDistSq 1 x q₁ := by
        by_cases heq : (4 : ℝ) = ‖x - q₁‖ ^ 2
        · rw [gaussianKernelDistSq, gaussianKernel, ← heq]; norm_num
        · have hlt : (4 : ℝ) < ‖x - q₁‖ ^ 2 := lt_of_le_of_ne h1 heq
          have hlt' := hm hlt
          rw [h42] at hlt'
          simpa [gaussianKernelDistSq, gaussianKernel] using hlt'.le
      have hle := Finset.le_sup'
        (fun p ↦ gaussianKernelDistSq 1 x p - gaussianKernelWeight 1 P p)
        (Finset.mem_insert_of_mem (b := q₀) (Finset.mem_singleton_self q₁))
      dsimp [ambientGKPDObj]
      rw [hw₁] at hle
      linarith
  · have hsum_pair : lam q₀ + lam q₁ = 1 := by
      simpa [P, Finset.sum_pair hne] using hlam1
    have h0 : 0 ≤ lam q₀ := hlam0 q₀ (Finset.mem_insert_self _ _)
    have h1 : 0 ≤ lam q₁ := hlam0 q₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [P, Finset.sum_pair hne, gaussianKernelDistSq_self, hdk_pair, hdk_pair_rev, hw₀, hw₁]
    have hquad :
        (1 / 2 : ℝ) * (lam q₀ * lam q₀ * (0 - -(1 / 2 : ℝ) * (1 - Real.exp (-8)) -
              -(1 / 2 : ℝ) * (1 - Real.exp (-8))) +
            lam q₀ * lam q₁ * (2 * (1 - Real.exp (-8)) - -(1 / 2 : ℝ) * (1 - Real.exp (-8)) -
              -(1 / 2 : ℝ) * (1 - Real.exp (-8))) +
          (lam q₁ * lam q₀ * (2 * (1 - Real.exp (-8)) - -(1 / 2 : ℝ) * (1 - Real.exp (-8)) -
              -(1 / 2 : ℝ) * (1 - Real.exp (-8))) +
            lam q₁ * lam q₁ * (0 - -(1 / 2 : ℝ) * (1 - Real.exp (-8)) -
              -(1 / 2 : ℝ) * (1 - Real.exp (-8))))) =
        (1 - Real.exp (-8)) * ((1 / 2 : ℝ) * (lam q₀ + lam q₁) ^ 2 + 2 * lam q₀ * lam q₁) := by ring
    rw [hquad, hsum_pair]
    have hprod : 2 * lam q₀ * lam q₁ ≤ (1 / 2 : ℝ) := by
      nlinarith [sq_nonneg (lam q₀ - lam q₁)]
    nlinarith

end AmbientGKPD

end Papers.arxiv_2301_03321
