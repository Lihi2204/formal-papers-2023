module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, Dongseok Lee, "Singular Layer Physics-Informed Neural Network Method for
   Convection-Dominated Boundary Layer Problems in Two Dimensions", arXiv:2312.03295,
   https://arxiv.org/abs/2312.03295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03295.PolarCoordinates
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Boundary-Fitted Elliptic Coordinates in Two Dimensions

Formalizes the boundary-fitted elliptic coordinate system on an elliptical domain, its Jacobian
bounds, `L²` change-of-variables inequalities, convection-diffusion PDE transformation identity,
and branch-cut-free smooth inverse coordinates outside the focal segment for `arXiv:2312.03295`
under standard Lean axioms.

## Main declarations

* `ellipticMapProd`, `ellipticMap`, `contDiff_ellipticMap`, `ellipticMap_mem_ellipseOmega`:
  boundary-fitted elliptic coordinate map `(η, τ) ↦ (a cosh(R - η) cos τ, a sinh(R - η) sin τ)`.
* `ellipticJacobian_pos`, `ellipticJacobian_ge_on_strip`, `ellipticJacobian_le`: positivity and
  two-sided bounds on the elliptic metric factor `H(η, τ)`.
* `focalSegment`, `ellipticCoshXi`, `ellipticXi`, `ellipticEta`, `ellipticCos`, `ellipticSin`,
  `contDiffAt_ellipticEta`, `contDiffAt_ellipticCos`, `contDiffAt_ellipticSin`: branch-cut-free
  smooth inverse elliptic coordinates on `ℝ² \ ([-a, a] × {0})`.
* `isOpen_ellipticCore`, `focalSegment_subset_ellipticCore`, `ellipticEta_gt_of_mem_core`,
  `ellipticEta_mem_Icc_of_mem_closure_ellipseOmega`,
  `ellipticEta_eq_zero_of_mem_frontier_ellipseOmega`: core neighborhood, closure, and boundary
  characterizations for `ellipticEta`.
* `ellipticMap_injOn`, `ellipticMap_image`, `ae_mem_ellipticMap_image`,
  `hasFDerivAt_ellipticMapProd`, `hasFDerivAt_ellipticMap`, `abs_det_fderiv_ellipticMapProd`:
  injectivity, slit image, and Jacobian determinant of the elliptic coordinate map.
* `lintegral_ellipseOmega_eq_coordDomain`, `eLpNorm_ellipseOmega_le_coordDomain`,
  `eLpNorm_ellipseOmega_le_coordDomainStrip`, `memLp_ellipseOmega_of_coordDomain`,
  `convectionDiffOp_ellipticMap`: `L²` change-of-variables transfer and PDE transformation identity
  `L_ε u = ellipticTransformedOp a R ε (u ∘ ellipticMap a R)`.

## Source correspondence

Corresponds to the elliptic boundary-fitted coordinate transformation
(`Elliptical_Domain.tex:24-37`, `Appendix.tex:31-48`) of `arXiv:2312.03295`.

-/

@[expose] public section

namespace Papers.arxiv_2312_03295

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Laplacian
open scoped ENNReal Topology

/-! ### Elliptic Boundary-Fitted Coordinate Map and Metric Factor -/

/-- Boundary-fitted elliptic coordinate map
`(η, τ) ↦ (a cosh(R - η) cos τ, a sinh(R - η) sin τ)` into `ℝ × ℝ`
(`Elliptical_Domain.tex:26`, `Appendix.tex:32`). -/
noncomputable def ellipticMapProd (a R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * Real.cosh (R - p.1) * Real.cos p.2, a * Real.sinh (R - p.1) * Real.sin p.2)

lemma ellipticMapProd_apply (a R : ℝ) (p : ℝ × ℝ) :
    ellipticMapProd a R p =
      (a * Real.cosh (R - p.1) * Real.cos p.2, a * Real.sinh (R - p.1) * Real.sin p.2) := rfl

/-- Boundary-fitted elliptic coordinate map
`(η, τ) ↦ (a cosh(R - η) cos τ, a sinh(R - η) sin τ)` into `E2`
(`Elliptical_Domain.tex:26`, `Appendix.tex:32`). -/
noncomputable def ellipticMap (a R : ℝ) (p : ℝ × ℝ) : E2 :=
  mkE2 (a * Real.cosh (R - p.1) * Real.cos p.2) (a * Real.sinh (R - p.1) * Real.sin p.2)

lemma ellipticMap_apply (a R : ℝ) (p : ℝ × ℝ) :
    ellipticMap a R p =
      mkE2 (a * Real.cosh (R - p.1) * Real.cos p.2)
        (a * Real.sinh (R - p.1) * Real.sin p.2) := rfl

lemma ellipticMap_eq_comp (a R : ℝ) :
    ellipticMap a R = fun p ↦ prodToE2CLE (ellipticMapProd a R p) := rfl

/-- The boundary-fitted elliptic map is `C^∞` everywhere on `ℝ × ℝ`. -/
theorem contDiff_ellipticMap (a R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (ellipticMap a R) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ R - p.1) := contDiff_const.sub contDiff_fst
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ a * Real.cosh (R - p.1) * Real.cos p.2) :=
    (contDiff_const.mul (Real.contDiff_cosh.comp hsub)).mul (Real.contDiff_cos.comp contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ a * Real.sinh (R - p.1) * Real.sin p.2) :=
    (contDiff_const.mul (Real.contDiff_sinh.comp hsub)).mul (Real.contDiff_sin.comp contDiff_snd)
  exact prodToE2CLE.contDiff.comp (h1.prodMk h2)

/-- `ellipticMap a R` maps `coordDomain R = (0, R) × (0, 2π)` into
`ellipseOmega (a cosh R) (a sinh R)`. -/
theorem ellipticMap_mem_ellipseOmega {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ}
    (hp : p ∈ coordDomain R) :
    ellipticMap a R p ∈ (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) := by
  rw [coordDomain_def] at hp
  rw [mem_ellipseOmega_iff, ellipticMap_apply, mkE2_apply_zero, mkE2_apply_one]
  have hR : 0 < R := hp.1.1.trans hp.1.2
  have hξ_pos : 0 < R - p.1 := by linarith [hp.1.2]
  have hξ_lt : R - p.1 < R := by linarith [hp.1.1]
  have hch_pos : 0 < Real.cosh R := Real.cosh_pos R
  have hsh_pos : 0 < Real.sinh R := Real.sinh_pos_iff.mpr hR
  have hch_lt : Real.cosh (R - p.1) < Real.cosh R := by
    rw [Real.cosh_lt_cosh, abs_of_pos hξ_pos, abs_of_pos hR]; exact hξ_lt
  have hsh_lt : Real.sinh (R - p.1) < Real.sinh R := Real.sinh_strictMono hξ_lt
  have hch_le : (a * Real.cosh (R - p.1) * Real.cos p.2) ^ 2 / (a * Real.cosh R) ^ 2 <
      Real.cos p.2 ^ 2 ∨ Real.cos p.2 = 0 := by
    by_cases hc : Real.cos p.2 = 0
    · exact Or.inr hc
    · left
      rw [div_lt_iff₀ (sq_pos_of_pos (mul_pos ha hch_pos))]
      have h1 : (Real.cosh (R - p.1)) ^ 2 < (Real.cosh R) ^ 2 := by
        nlinarith [Real.cosh_pos (R - p.1)]
      have h2 : 0 < a ^ 2 * Real.cos p.2 ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hc)
      nlinarith
  have hsh_le : (a * Real.sinh (R - p.1) * Real.sin p.2) ^ 2 / (a * Real.sinh R) ^ 2 <
      Real.sin p.2 ^ 2 ∨ Real.sin p.2 = 0 := by
    by_cases hs : Real.sin p.2 = 0
    · exact Or.inr hs
    · left
      rw [div_lt_iff₀ (sq_pos_of_pos (mul_pos ha hsh_pos))]
      have h1 : (Real.sinh (R - p.1)) ^ 2 < (Real.sinh R) ^ 2 := by
        nlinarith [Real.sinh_pos_iff.mpr hξ_pos]
      have h2 : 0 < a ^ 2 * Real.sin p.2 ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hs)
      nlinarith
  have hsc : Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.2
  rcases hch_le with hc1 | hc0 <;> rcases hsh_le with hs1 | hs0
  · linarith
  · rw [hs0] at hsc ⊢
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, add_zero, zero_add] at hsc ⊢
    linarith
  · rw [hc0] at hsc ⊢
    simp only [mul_zero, zero_pow two_ne_zero, zero_div, add_zero, zero_add] at hsc ⊢
    linarith
  · exfalso; rw [hc0, hs0] at hsc; norm_num at hsc

private lemma ellipticJacobian_eq_sinh_sin (a R : ℝ) (p : ℝ × ℝ) :
    ellipticJacobian a R p = a ^ 2 * (Real.sinh (R - p.1) ^ 2 + Real.sin p.2 ^ 2) := by
  rw [ellipticJacobian_apply]
  have h1 : Real.cosh (R - p.1) ^ 2 = Real.sinh (R - p.1) ^ 2 + 1 := Real.cosh_sq (R - p.1)
  have h2 : Real.cos p.2 ^ 2 = 1 - Real.sin p.2 ^ 2 := by linarith [Real.sin_sq_add_cos_sq p.2]
  calc
    (a * Real.sinh (R - p.1) * Real.cos p.2) ^ 2 + (a * Real.cosh (R - p.1) * Real.sin p.2) ^ 2
        = a ^ 2 * Real.sinh (R - p.1) ^ 2 * Real.cos p.2 ^ 2 +
            a ^ 2 * Real.cosh (R - p.1) ^ 2 * Real.sin p.2 ^ 2 := by ring
    _ = a ^ 2 * Real.sinh (R - p.1) ^ 2 * (1 - Real.sin p.2 ^ 2) +
          a ^ 2 * (Real.sinh (R - p.1) ^ 2 + 1) * Real.sin p.2 ^ 2 := by rw [h1, h2]
    _ = a ^ 2 * (Real.sinh (R - p.1) ^ 2 + Real.sin p.2 ^ 2) := by ring

private lemma ellipticJacobian_eq_cosh_cos (a R : ℝ) (p : ℝ × ℝ) :
    ellipticJacobian a R p = a ^ 2 * (Real.cosh (R - p.1) ^ 2 - Real.cos p.2 ^ 2) := by
  rw [ellipticJacobian_eq_sinh_sin]
  have h1 : Real.cosh (R - p.1) ^ 2 = Real.sinh (R - p.1) ^ 2 + 1 := Real.cosh_sq (R - p.1)
  have h2 : Real.sin p.2 ^ 2 + Real.cos p.2 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.2
  have h3 : Real.sinh (R - p.1) ^ 2 + Real.sin p.2 ^ 2 =
      Real.cosh (R - p.1) ^ 2 - Real.cos p.2 ^ 2 := by linarith
  rw [h3]

/-- The elliptic metric factor `H(η, τ)` is strictly positive whenever `a > 0` and `η < R`. -/
theorem ellipticJacobian_pos {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    0 < ellipticJacobian a R p := by
  rw [ellipticJacobian_eq_sinh_sin]
  have hsh : 0 < Real.sinh (R - p.1) := Real.sinh_pos_iff.mpr (by linarith)
  exact mul_pos (sq_pos_of_pos ha) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hsh) (sq_nonneg _))

/-- Uniform positive lower bound for `H(η, τ)` on the collar strip `η ≤ 3R/4`. -/
theorem ellipticJacobian_ge_on_strip {a R : ℝ} (hR : 0 < R) {p : ℝ × ℝ}
    (hp : p.1 ≤ 3 * R / 4) :
    (a * Real.sinh (R / 4)) ^ 2 ≤ ellipticJacobian a R p := by
  rw [ellipticJacobian_eq_sinh_sin, mul_pow]
  have hsh0 : 0 ≤ Real.sinh (R / 4) := (Real.sinh_pos_iff.mpr (by linarith)).le
  have hsh_le : Real.sinh (R / 4) ≤ Real.sinh (R - p.1) :=
    Real.sinh_strictMono.monotone (by linarith)
  have hsq : Real.sinh (R / 4) ^ 2 ≤ Real.sinh (R - p.1) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.sin p.2)]) (sq_nonneg a)

/-- Upper bound `H(η, τ) ≤ (a cosh R)²` for `0 ≤ η ≤ R`. -/
theorem ellipticJacobian_le {a R : ℝ} {p : ℝ × ℝ} (hp0 : 0 ≤ p.1) (hpR : p.1 ≤ R) :
    ellipticJacobian a R p ≤ (a * Real.cosh R) ^ 2 := by
  rw [ellipticJacobian_eq_cosh_cos, mul_pow]
  have hch_le : Real.cosh (R - p.1) ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hsq : Real.cosh (R - p.1) ^ 2 ≤ Real.cosh R ^ 2 := by
    nlinarith [Real.cosh_pos (R - p.1), Real.cosh_pos R]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.cos p.2)]) (sq_nonneg a)

/-! ### Branch-Cut-Free Smooth Inverse Elliptic Coordinates -/

/-- The focal segment `[-a, a] × {0} ⊂ ℝ²` connecting the two foci `(±a, 0)`. -/
def focalSegment (a : ℝ) : Set E2 := {q : E2 | |q 0| ≤ a ∧ q 1 = 0}

lemma focalSegment_def (a : ℝ) : focalSegment a = {q : E2 | |q 0| ≤ a ∧ q 1 = 0} := rfl

/-- Sum of normalized focal distances `cosh ξ(q) = (r₁ + r₂) / (2a)`. -/
noncomputable def ellipticCoshXi (a : ℝ) (q : E2) : ℝ :=
  (Real.sqrt ((q 0 - a) ^ 2 + (q 1) ^ 2) + Real.sqrt ((q 0 + a) ^ 2 + (q 1) ^ 2)) / (2 * a)

lemma ellipticCoshXi_apply (a : ℝ) (q : E2) :
    ellipticCoshXi a q =
      (Real.sqrt ((q 0 - a) ^ 2 + (q 1) ^ 2) +
        Real.sqrt ((q 0 + a) ^ 2 + (q 1) ^ 2)) / (2 * a) := rfl

/-- Inverse radial coordinate `ξ(q) = arccosh(ellipticCoshXi a q)` via logarithm. -/
noncomputable def ellipticXi (a : ℝ) (q : E2) : ℝ :=
  Real.log (ellipticCoshXi a q + Real.sqrt ((ellipticCoshXi a q) ^ 2 - 1))

lemma ellipticXi_apply (a : ℝ) (q : E2) :
    ellipticXi a q = Real.log (ellipticCoshXi a q + Real.sqrt ((ellipticCoshXi a q) ^ 2 - 1)) :=
  rfl

/-- Inverse boundary-fitted normal coordinate `η(q) = R - ξ(q)`. -/
noncomputable def ellipticEta (a R : ℝ) (q : E2) : ℝ := R - ellipticXi a q

lemma ellipticEta_apply (a R : ℝ) (q : E2) : ellipticEta a R q = R - ellipticXi a q := rfl

/-- Inverse elliptic angular cosine `cos τ(q) = q₀ / (a cosh ξ(q))`. -/
noncomputable def ellipticCos (a : ℝ) (q : E2) : ℝ :=
  q 0 / (a * Real.cosh (ellipticXi a q))

lemma ellipticCos_apply (a : ℝ) (q : E2) :
    ellipticCos a q = q 0 / (a * Real.cosh (ellipticXi a q)) := rfl

/-- Inverse elliptic angular sine `sin τ(q) = q₁ / (a sinh ξ(q))`. -/
noncomputable def ellipticSin (a : ℝ) (q : E2) : ℝ :=
  q 1 / (a * Real.sinh (ellipticXi a q))

lemma ellipticSin_apply (a : ℝ) (q : E2) :
    ellipticSin a q = q 1 / (a * Real.sinh (ellipticXi a q)) := rfl

/-- Outside the focal segment `[-a, a] × {0}`, the sum of focal distances strictly exceeds `2a`,
so `1 < ellipticCoshXi a q`. -/
theorem one_lt_ellipticCoshXi_of_notMem_focalSegment {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    1 < ellipticCoshXi a q := by
  rw [focalSegment_def] at hq
  rw [ellipticCoshXi_apply, one_lt_div (by linarith)]
  set r₁ := Real.sqrt ((q 0 - a) ^ 2 + (q 1) ^ 2)
  set r₂ := Real.sqrt ((q 0 + a) ^ 2 + (q 1) ^ 2)
  have hr₁ : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂ : 0 ≤ r₂ := Real.sqrt_nonneg _
  have hr₁_sq : r₁ ^ 2 = (q 0 - a) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (q 0 + a) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hprod_sq : (r₁ * r₂) ^ 2 = ((q 0) ^ 2 + (q 1) ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * (q 1) ^ 2 := by
    have : (r₁ * r₂) ^ 2 = r₁ ^ 2 * r₂ ^ 2 := mul_pow r₁ r₂ 2
    rw [this, hr₁_sq, hr₂_sq]
    ring
  have hsum_gt : a ^ 2 < (q 0) ^ 2 + (q 1) ^ 2 + r₁ * r₂ := by
    by_cases hy : q 1 = 0
    · have hx : a < |q 0| := not_le.mp (fun h ↦ hq ⟨h, hy⟩)
      have hx2 : a ^ 2 < (q 0) ^ 2 := by
        rw [← sq_abs (q 0)]; nlinarith
      nlinarith [mul_nonneg hr₁ hr₂, sq_nonneg (q 1)]
    · have hy2 : 0 < 4 * a ^ 2 * (q 1) ^ 2 := by positivity
      have hlt : ((q 0) ^ 2 + (q 1) ^ 2 - a ^ 2) ^ 2 < (r₁ * r₂) ^ 2 := by linarith
      nlinarith [mul_nonneg hr₁ hr₂]
  have hsq_lt : (2 * a) ^ 2 < (r₁ + r₂) ^ 2 := by nlinarith [hr₁_sq, hr₂_sq]
  nlinarith

/-- Outside `focalSegment a`, `Real.cosh (ellipticXi a q) = ellipticCoshXi a q`. -/
theorem cosh_ellipticXi_of_notMem_focalSegment {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    Real.cosh (ellipticXi a q) = ellipticCoshXi a q := by
  set c := ellipticCoshXi a q
  have hc : 1 < c := one_lt_ellipticCoshXi_of_notMem_focalSegment ha hq
  set s := Real.sqrt (c ^ 2 - 1)
  have hs_sq : s ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hcs_pos : 0 < c + s := by linarith [Real.sqrt_nonneg (c ^ 2 - 1)]
  have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by nlinarith)
  rw [ellipticXi_apply, Real.cosh_eq, Real.exp_log hcs_pos, Real.exp_neg, Real.exp_log hcs_pos,
    hinv]
  ring

/-- Outside `focalSegment a`, `Real.sinh (ellipticXi a q) = √(ellipticCoshXi a q ^ 2 - 1) > 0`. -/
theorem sinh_ellipticXi_pos_of_notMem_focalSegment {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    0 < Real.sinh (ellipticXi a q) := by
  set c := ellipticCoshXi a q
  have hc : 1 < c := one_lt_ellipticCoshXi_of_notMem_focalSegment ha hq
  set s := Real.sqrt (c ^ 2 - 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hcs_pos : 0 < c + s := by linarith
  have hinv : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by nlinarith)
  have hsh : Real.sinh (ellipticXi a q) = s := by
    rw [ellipticXi_apply, Real.sinh_eq, Real.exp_log hcs_pos, Real.exp_neg, Real.exp_log hcs_pos,
      hinv]
    ring
  rw [hsh]
  exact hs_pos

/-- Outside `focalSegment a`, `0 < ellipticXi a q`. -/
theorem ellipticXi_pos_of_notMem_focalSegment {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    0 < ellipticXi a q :=
  Real.sinh_pos_iff.mp (sinh_ellipticXi_pos_of_notMem_focalSegment ha hq)

private lemma contDiffAt_ellipticCoshXi {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ellipticCoshXi a) q := by
  rw [focalSegment_def] at hq
  have h0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E2 ↦ p 0) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E2 ↦ p 1) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hne1 : (q 0 - a) ^ 2 + (q 1) ^ 2 ≠ 0 := by
    intro h
    have hx : q 0 = a := by nlinarith [sq_nonneg (q 0 - a), sq_nonneg (q 1)]
    have hy : q 1 = 0 := by nlinarith [sq_nonneg (q 0 - a), sq_nonneg (q 1)]
    exact hq ⟨by rw [hx, abs_of_pos ha], hy⟩
  have hne2 : (q 0 + a) ^ 2 + (q 1) ^ 2 ≠ 0 := by
    intro h
    have hx : q 0 = -a := by nlinarith [sq_nonneg (q 0 + a), sq_nonneg (q 1)]
    have hy : q 1 = 0 := by nlinarith [sq_nonneg (q 0 + a), sq_nonneg (q 1)]
    exact hq ⟨by rw [hx, abs_neg, abs_of_pos ha], hy⟩
  have hf1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E2 ↦ Real.sqrt ((p 0 - a) ^ 2 + (p 1) ^ 2)) q :=
    (Real.contDiffAt_sqrt hne1).comp q (((h0.sub contDiffAt_const).pow 2).add (h1.pow 2))
  have hf2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E2 ↦ Real.sqrt ((p 0 + a) ^ 2 + (p 1) ^ 2)) q :=
    (Real.contDiffAt_sqrt hne2).comp q (((h0.add contDiffAt_const).pow 2).add (h1.pow 2))
  exact (hf1.add hf2).div_const (2 * a)

private lemma contDiffAt_ellipticXi {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ellipticXi a) q := by
  have hc : 1 < ellipticCoshXi a q := one_lt_ellipticCoshXi_of_notMem_focalSegment ha hq
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (ellipticCoshXi a) q := contDiffAt_ellipticCoshXi ha hq
  have hne_sq : (ellipticCoshXi a q) ^ 2 - 1 ≠ 0 := by nlinarith
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : E2 ↦ Real.sqrt ((ellipticCoshXi a p) ^ 2 - 1)) q :=
    (Real.contDiffAt_sqrt hne_sq).comp q ((hcd.pow 2).sub contDiffAt_const)
  have hpos : ellipticCoshXi a q + Real.sqrt ((ellipticCoshXi a q) ^ 2 - 1) ≠ 0 := by
    linarith [Real.sqrt_nonneg ((ellipticCoshXi a q) ^ 2 - 1)]
  exact (hcd.add hsqrt).log hpos

/-- `ellipticEta a R` is `C^∞` at every point outside the focal segment `[-a, a] × {0}`. -/
theorem contDiffAt_ellipticEta {a R : ℝ} (ha : 0 < a) {q : E2} (hq : q ∉ focalSegment a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ellipticEta a R) q :=
  contDiffAt_const.sub (contDiffAt_ellipticXi ha hq)

/-- `ellipticCos a` is `C^∞` at every point outside the focal segment `[-a, a] × {0}`. -/
theorem contDiffAt_ellipticCos {a : ℝ} (ha : 0 < a) {q : E2} (hq : q ∉ focalSegment a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ellipticCos a) q := by
  have hxi := contDiffAt_ellipticXi ha hq
  have hden : a * Real.cosh (ellipticXi a q) ≠ 0 :=
    (mul_pos ha (Real.cosh_pos _)).ne'
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.div
    (contDiffAt_const.mul (Real.contDiff_cosh.contDiffAt.comp q hxi)) hden

/-- `ellipticSin a` is `C^∞` at every point outside the focal segment `[-a, a] × {0}`. -/
theorem contDiffAt_ellipticSin {a : ℝ} (ha : 0 < a) {q : E2} (hq : q ∉ focalSegment a) :
    ContDiffAt ℝ (⊤ : ℕ∞) (ellipticSin a) q := by
  have hxi := contDiffAt_ellipticXi ha hq
  have hden : a * Real.sinh (ellipticXi a q) ≠ 0 :=
    (mul_pos ha (sinh_ellipticXi_pos_of_notMem_focalSegment ha hq)).ne'
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.div
    (contDiffAt_const.mul (Real.contDiff_sinh.contDiffAt.comp q hxi)) hden

private lemma ellipticCos_sq_add_ellipticSin_sq {a : ℝ} (ha : 0 < a) {q : E2}
    (hq : q ∉ focalSegment a) :
    ellipticCos a q ^ 2 + ellipticSin a q ^ 2 = 1 := by
  set r₁ := Real.sqrt ((q 0 - a) ^ 2 + (q 1) ^ 2)
  set r₂ := Real.sqrt ((q 0 + a) ^ 2 + (q 1) ^ 2)
  set c := ellipticCoshXi a q
  set u := ellipticCos a q
  have hc_pos : 1 < c := one_lt_ellipticCoshXi_of_notMem_focalSegment ha hq
  have hch : Real.cosh (ellipticXi a q) = c := cosh_ellipticXi_of_notMem_focalSegment ha hq
  have hsh_pos : 0 < Real.sinh (ellipticXi a q) :=
    sinh_ellipticXi_pos_of_notMem_focalSegment ha hq
  have hsh_sq : Real.sinh (ellipticXi a q) ^ 2 = c ^ 2 - 1 := by
    rw [← hch]; linarith [Real.cosh_sq_sub_sinh_sq (ellipticXi a q)]
  have hr₁_sq : r₁ ^ 2 = (q 0 - a) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = (q 0 + a) ^ 2 + (q 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hsum : r₁ + r₂ = 2 * a * c := by
    rw [show c = (r₁ + r₂) / (2 * a) from ellipticCoshXi_apply a q]
    field_simp [ha.ne']
  have hqx : q 0 = a * c * u := by
    rw [show u = q 0 / (a * Real.cosh (ellipticXi a q)) from ellipticCos_apply a q, hch]
    have hne : a * c ≠ 0 := (mul_pos ha (by linarith)).ne'
    exact (mul_div_cancel₀ (q 0) hne).symm
  have hdiff : r₂ - r₁ = 2 * a * u := by
    have hmul : (r₂ - r₁) * (2 * a * c) = 4 * a * q 0 := by
      have : (r₂ - r₁) * (r₁ + r₂) = r₂ ^ 2 - r₁ ^ 2 := by ring
      rw [← hsum, this, hr₁_sq, hr₂_sq]; ring
    have hne : 2 * a * c ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [hmul, hqx]; ring
  have hr_sum_sq : r₁ ^ 2 + r₂ ^ 2 = 2 * a ^ 2 * (c ^ 2 + u ^ 2) := by
    have h1 : 2 * r₂ = 2 * a * (c + u) := by linarith
    have h2 : 2 * r₁ = 2 * a * (c - u) := by linarith
    have h3 : (2 * r₁) ^ 2 + (2 * r₂) ^ 2 =
        (2 * a * (c - u)) ^ 2 + (2 * a * (c + u)) ^ 2 := by rw [h1, h2]
    linarith
  have hy_sq : (q 1) ^ 2 = (a * Real.sinh (ellipticXi a q)) ^ 2 * (1 - u ^ 2) := by
    have haux : (q 0) ^ 2 + (q 1) ^ 2 + a ^ 2 = a ^ 2 * (c ^ 2 + u ^ 2) := by
      nlinarith [hr₁_sq, hr₂_sq, hr_sum_sq]
    rw [hqx] at haux
    rw [mul_pow, hsh_sq]
    linear_combination haux
  rw [ellipticSin_apply]
  have hden : a * Real.sinh (ellipticXi a q) ≠ 0 := (mul_pos ha hsh_pos).ne'
  field_simp [hden]
  linarith

/-- On the elliptic image, `ellipticCoshXi a (ellipticMap a R p) = cosh (R - η)` for `η < R`. -/
lemma ellipticCoshXi_ellipticMap {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    ellipticCoshXi a (ellipticMap a R p) = Real.cosh (R - p.1) := by
  rw [ellipticCoshXi_apply, ellipticMap_apply, mkE2_apply_zero, mkE2_apply_one]
  set ξ := R - p.1
  have hch_gt : 1 < Real.cosh ξ := Real.one_lt_cosh.mpr (by linarith)
  have hsh : Real.sinh ξ ^ 2 = Real.cosh ξ ^ 2 - 1 := by linarith [Real.cosh_sq ξ]
  have hsin : Real.sin p.2 ^ 2 = 1 - Real.cos p.2 ^ 2 := by linarith [Real.sin_sq_add_cos_sq p.2]
  have h1 : (a * Real.cosh ξ * Real.cos p.2 - a) ^ 2 + (a * Real.sinh ξ * Real.sin p.2) ^ 2 =
      (a * (Real.cosh ξ - Real.cos p.2)) ^ 2 := by
    calc (a * Real.cosh ξ * Real.cos p.2 - a) ^ 2 + (a * Real.sinh ξ * Real.sin p.2) ^ 2
        = (a * Real.cosh ξ * Real.cos p.2 - a) ^ 2 +
            a ^ 2 * Real.sinh ξ ^ 2 * Real.sin p.2 ^ 2 := by ring
      _ = (a * Real.cosh ξ * Real.cos p.2 - a) ^ 2 +
            a ^ 2 * (Real.cosh ξ ^ 2 - 1) * (1 - Real.cos p.2 ^ 2) := by rw [hsh, hsin]
      _ = (a * (Real.cosh ξ - Real.cos p.2)) ^ 2 := by ring
  have h2 : (a * Real.cosh ξ * Real.cos p.2 + a) ^ 2 + (a * Real.sinh ξ * Real.sin p.2) ^ 2 =
      (a * (Real.cosh ξ + Real.cos p.2)) ^ 2 := by
    calc (a * Real.cosh ξ * Real.cos p.2 + a) ^ 2 + (a * Real.sinh ξ * Real.sin p.2) ^ 2
        = (a * Real.cosh ξ * Real.cos p.2 + a) ^ 2 +
            a ^ 2 * Real.sinh ξ ^ 2 * Real.sin p.2 ^ 2 := by ring
      _ = (a * Real.cosh ξ * Real.cos p.2 + a) ^ 2 +
            a ^ 2 * (Real.cosh ξ ^ 2 - 1) * (1 - Real.cos p.2 ^ 2) := by rw [hsh, hsin]
      _ = (a * (Real.cosh ξ + Real.cos p.2)) ^ 2 := by ring
  have hpos1 : 0 ≤ a * (Real.cosh ξ - Real.cos p.2) :=
    mul_nonneg ha.le (by linarith [Real.cos_le_one p.2])
  have hpos2 : 0 ≤ a * (Real.cosh ξ + Real.cos p.2) :=
    mul_nonneg ha.le (by linarith [Real.neg_one_le_cos p.2])
  rw [h1, h2, Real.sqrt_sq hpos1, Real.sqrt_sq hpos2]
  field_simp [ha.ne']
  ring

/-- `ellipticXi a (ellipticMap a R p) = R - p.1` for `a > 0` and `p.1 < R`. -/
lemma ellipticXi_ellipticMap {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    ellipticXi a (ellipticMap a R p) = R - p.1 := by
  rw [ellipticXi_apply, ellipticCoshXi_ellipticMap ha hp]
  have hsq : Real.cosh (R - p.1) ^ 2 - 1 = Real.sinh (R - p.1) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (R - p.1)]
  have hsh : 0 ≤ Real.sinh (R - p.1) := (Real.sinh_pos_iff.mpr (by linarith)).le
  rw [hsq, Real.sqrt_sq hsh, Real.cosh_add_sinh, Real.log_exp]

/-- `ellipticEta a R (ellipticMap a R p) = p.1` for `a > 0` and `p.1 < R`. -/
lemma ellipticEta_ellipticMap {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    ellipticEta a R (ellipticMap a R p) = p.1 := by
  rw [ellipticEta_apply, ellipticXi_ellipticMap ha hp]
  ring

/-- `ellipticCos a (ellipticMap a R p) = cos p.2` for `a > 0` and `p.1 < R`. -/
lemma ellipticCos_ellipticMap {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    ellipticCos a (ellipticMap a R p) = Real.cos p.2 := by
  rw [ellipticCos_apply, ellipticXi_ellipticMap ha hp, ellipticMap_apply, mkE2_apply_zero,
    mul_div_cancel_left₀ _ (mul_pos ha (Real.cosh_pos _)).ne']

/-- `ellipticSin a (ellipticMap a R p) = sin p.2` for `a > 0` and `p.1 < R`. -/
lemma ellipticSin_ellipticMap {a R : ℝ} (ha : 0 < a) {p : ℝ × ℝ} (hp : p.1 < R) :
    ellipticSin a (ellipticMap a R p) = Real.sin p.2 := by
  rw [ellipticSin_apply, ellipticXi_ellipticMap ha hp, ellipticMap_apply, mkE2_apply_one,
    mul_div_cancel_left₀ _ (mul_pos ha (Real.sinh_pos_iff.mpr (by linarith))).ne']

/-- Sign equivalence `ellipticSin a q < 0 ↔ q 1 < 0` outside the focal segment. -/
lemma ellipticSin_neg_iff {a : ℝ} (ha : 0 < a) {q : E2} (hq : q ∉ focalSegment a) :
    ellipticSin a q < 0 ↔ q 1 < 0 := by
  rw [ellipticSin_apply, div_neg_iff]
  have hpos : 0 < a * Real.sinh (ellipticXi a q) :=
    mul_pos ha (sinh_ellipticXi_pos_of_notMem_focalSegment ha hq)
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, hpos⟩

private lemma ellipse_quad_sub_one_eq {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {q : E2}
    (hq : q ∉ focalSegment a) :
    (q 0) ^ 2 / (a * Real.cosh R) ^ 2 + (q 1) ^ 2 / (a * Real.sinh R) ^ 2 - 1 =
      ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
        (Real.cosh R ^ 2 - ellipticCos a q ^ 2) /
        (Real.cosh R ^ 2 * Real.sinh R ^ 2) := by
  set c := ellipticCoshXi a q
  set u := ellipticCos a q
  set C := Real.cosh R
  set S := Real.sinh R
  have hch : Real.cosh (ellipticXi a q) = c := cosh_ellipticXi_of_notMem_focalSegment ha hq
  have hsh_pos : 0 < Real.sinh (ellipticXi a q) :=
    sinh_ellipticXi_pos_of_notMem_focalSegment ha hq
  have hsh_sq : Real.sinh (ellipticXi a q) ^ 2 = c ^ 2 - 1 := by
    rw [← hch]; linarith [Real.cosh_sq_sub_sinh_sq (ellipticXi a q)]
  have huv : u ^ 2 + ellipticSin a q ^ 2 = 1 := ellipticCos_sq_add_ellipticSin_sq ha hq
  have hx : q 0 = a * c * u := by
    rw [show u = q 0 / (a * Real.cosh (ellipticXi a q)) from ellipticCos_apply a q, hch]
    have hne : a * c ≠ 0 :=
      (mul_pos ha (by linarith [one_lt_ellipticCoshXi_of_notMem_focalSegment ha hq])).ne'
    exact (mul_div_cancel₀ (q 0) hne).symm
  have hy2 : (q 1) ^ 2 = a ^ 2 * (c ^ 2 - 1) * (1 - u ^ 2) := by
    have hy : q 1 = a * Real.sinh (ellipticXi a q) * ellipticSin a q := by
      rw [ellipticSin_apply]
      exact (mul_div_cancel₀ (q 1) (mul_pos ha hsh_pos).ne').symm
    have hs2 : ellipticSin a q ^ 2 = 1 - u ^ 2 := by linarith
    calc (q 1) ^ 2 = a ^ 2 * Real.sinh (ellipticXi a q) ^ 2 * ellipticSin a q ^ 2 := by
          rw [hy]; ring
      _ = a ^ 2 * (c ^ 2 - 1) * (1 - u ^ 2) := by rw [hsh_sq, hs2]
  have hS_sq : S ^ 2 = C ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq R]
  have hC_ne : C ≠ 0 := (Real.cosh_pos R).ne'
  have hS_ne : S ≠ 0 := (Real.sinh_pos_iff.mpr hR).ne'
  rw [hx, hy2]
  field_simp [ha.ne', hC_ne, hS_ne]
  rw [hS_sq]
  ring

/-- The open neighborhood `{q : E2 | ellipticCoshXi a q < Real.cosh (R / 4)}` of `focalSegment a`
is open. -/
theorem isOpen_ellipticCore (a R : ℝ) :
    IsOpen {q : E2 | ellipticCoshXi a q < Real.cosh (R / 4)} := by
  have hcont : Continuous (ellipticCoshXi a) := by
    have h0 : Continuous (fun q : E2 ↦ q 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun q : E2 ↦ q 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hfun : ellipticCoshXi a = fun q ↦
        (Real.sqrt ((q 0 - a) ^ 2 + (q 1) ^ 2) + Real.sqrt ((q 0 + a) ^ 2 + (q 1) ^ 2)) /
          (2 * a) := funext (ellipticCoshXi_apply a)
    rw [hfun]
    exact (((((h0.sub continuous_const).pow 2).add (h1.pow 2)).sqrt).add
      ((((h0.add continuous_const).pow 2).add (h1.pow 2)).sqrt)).div_const (2 * a)
  exact isOpen_lt hcont continuous_const

/-- The focal segment `focalSegment a` is contained in the open elliptic core
`{q | ellipticCoshXi a q < cosh (R / 4)}`. -/
theorem focalSegment_subset_ellipticCore {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    focalSegment a ⊆ {q : E2 | ellipticCoshXi a q < Real.cosh (R / 4)} := by
  intro q hq
  rw [focalSegment_def] at hq
  change ellipticCoshXi a q < Real.cosh (R / 4)
  rw [ellipticCoshXi_apply, hq.2]
  have h1 : Real.sqrt ((q 0 - a) ^ 2 + 0 ^ 2) = a - q 0 := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (by linarith [(abs_le.mp hq.1).2])]
    ring
  have h2 : Real.sqrt ((q 0 + a) ^ 2 + 0 ^ 2) = q 0 + a := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by linarith [(abs_le.mp hq.1).1])]
  rw [h1, h2]
  have heq : (a - q 0 + (q 0 + a)) / (2 * a) = 1 := by field_simp [ha.ne']; ring
  rw [heq]
  exact Real.one_lt_cosh.mpr (by linarith)

/-- On the open elliptic core outside `focalSegment a`, `3R/4 < ellipticEta a R q`. -/
theorem ellipticEta_gt_of_mem_core {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {q : E2}
    (hq : q ∉ focalSegment a) (hcore : ellipticCoshXi a q < Real.cosh (R / 4)) :
    3 * R / 4 < ellipticEta a R q := by
  rw [ellipticEta_apply]
  have hxi_pos : 0 < ellipticXi a q := ellipticXi_pos_of_notMem_focalSegment ha hq
  have hch : Real.cosh (ellipticXi a q) < Real.cosh (R / 4) := by
    rwa [cosh_ellipticXi_of_notMem_focalSegment ha hq]
  rw [Real.cosh_lt_cosh, abs_of_pos hxi_pos, abs_of_pos (by linarith : 0 < R / 4)] at hch
  linarith

/-- On `closure (ellipseOmega (a cosh R) (a sinh R)) \ focalSegment a`,
`ellipticEta a R q ∈ Icc 0 R`. -/
theorem ellipticEta_mem_Icc_of_mem_closure_ellipseOmega {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {q : E2} (hq : q ∈ closure (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2))
    (hnot : q ∉ focalSegment a) :
    ellipticEta a R q ∈ Icc 0 R := by
  have hle1 : (q 0) ^ 2 / (a * Real.cosh R) ^ 2 + (q 1) ^ 2 / (a * Real.sinh R) ^ 2 ≤ 1 := by
    have hclosed : IsClosed
        {p : E2 | (p 0) ^ 2 / (a * Real.cosh R) ^ 2 + (p 1) ^ 2 / (a * Real.sinh R) ^ 2 ≤ 1} := by
      have h0 : Continuous (fun p : E2 ↦ p 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous (fun p : E2 ↦ p 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact isClosed_le
        (((h0.pow 2).div_const _).add ((h1.pow 2).div_const _)) continuous_const
    have hsub : (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) ⊆
        {p : E2 | (p 0) ^ 2 / (a * Real.cosh R) ^ 2 + (p 1) ^ 2 / (a * Real.sinh R) ^ 2 ≤ 1} := by
      intro p hp
      rw [mem_ellipseOmega_iff] at hp
      exact hp.le
    exact closure_minimal hsub hclosed hq
  have hxi_pos : 0 < ellipticXi a q := ellipticXi_pos_of_notMem_focalSegment ha hnot
  have hquad := ellipse_quad_sub_one_eq ha hR hnot
  have hden_pos : 0 < Real.cosh R ^ 2 * Real.sinh R ^ 2 :=
    mul_pos (sq_pos_of_pos (Real.cosh_pos R)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hR))
  have hfac_pos : 0 < Real.cosh R ^ 2 - ellipticCos a q ^ 2 := by
    have huv := ellipticCos_sq_add_ellipticSin_sq ha hnot
    have hC1 : 1 < Real.cosh R := Real.one_lt_cosh.mpr hR.ne'
    nlinarith [sq_nonneg (ellipticSin a q)]
  have hnum_le : ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
      (Real.cosh R ^ 2 - ellipticCos a q ^ 2) ≤ 0 := by
    have hdiv : ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
        (Real.cosh R ^ 2 - ellipticCos a q ^ 2) /
        (Real.cosh R ^ 2 * Real.sinh R ^ 2) ≤ 0 := by linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h ↦ by linarith) (fun h ↦ h.1)
  have hc_le : ellipticCoshXi a q ≤ Real.cosh R := by
    have hsq_le : (ellipticCoshXi a q) ^ 2 ≤ Real.cosh R ^ 2 := by nlinarith
    nlinarith [one_lt_ellipticCoshXi_of_notMem_focalSegment ha hnot, Real.cosh_pos R]
  have hxi_le : ellipticXi a q ≤ R := by
    have hch : Real.cosh (ellipticXi a q) ≤ Real.cosh R := by
      rwa [cosh_ellipticXi_of_notMem_focalSegment ha hnot]
    rwa [Real.cosh_le_cosh, abs_of_pos hxi_pos, abs_of_pos hR] at hch
  rw [ellipticEta_apply]
  exact ⟨by linarith, by linarith⟩

/-- On the ellipse boundary `frontier (ellipseOmega (a cosh R) (a sinh R))`,
`ellipticEta a R q = 0`. -/
theorem ellipticEta_eq_zero_of_mem_frontier_ellipseOmega {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    {q : E2} (hq : q ∈ frontier (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)) :
    ellipticEta a R q = 0 := by
  have hcl : q ∈ closure (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) := hq.1
  have hnot_in : q ∉ (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) := by
    rw [← (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)).isOpen.interior_eq]
    exact hq.2
  have hnot_focal : q ∉ focalSegment a := by
    intro hf
    apply hnot_in
    rw [focalSegment_def] at hf
    rw [mem_ellipseOmega_iff, hf.2, zero_pow two_ne_zero, zero_div, add_zero,
      div_lt_one (sq_pos_of_pos (mul_pos ha (Real.cosh_pos R)))]
    have hC1 : 1 < Real.cosh R := Real.one_lt_cosh.mpr hR.ne'
    have hC2 : 1 < Real.cosh R ^ 2 := by nlinarith
    have hq0 : (q 0) ^ 2 ≤ a ^ 2 := by rw [← sq_abs (q 0)]; nlinarith [abs_nonneg (q 0), hf.1]
    have haC : a ^ 2 < (a * Real.cosh R) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_pos_of_pos ha]
    linarith
  have hle0 : 0 ≤ ellipticEta a R q :=
    (ellipticEta_mem_Icc_of_mem_closure_ellipseOmega ha hR hcl hnot_focal).1
  have hge1 : 1 ≤ (q 0) ^ 2 / (a * Real.cosh R) ^ 2 + (q 1) ^ 2 / (a * Real.sinh R) ^ 2 := by
    rw [mem_ellipseOmega_iff] at hnot_in
    exact not_lt.mp hnot_in
  have hquad := ellipse_quad_sub_one_eq ha hR hnot_focal
  have hden_pos : 0 < Real.cosh R ^ 2 * Real.sinh R ^ 2 :=
    mul_pos (sq_pos_of_pos (Real.cosh_pos R)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hR))
  have hfac_pos : 0 < Real.cosh R ^ 2 - ellipticCos a q ^ 2 := by
    have huv := ellipticCos_sq_add_ellipticSin_sq ha hnot_focal
    have hC1 : 1 < Real.cosh R := Real.one_lt_cosh.mpr hR.ne'
    nlinarith [sq_nonneg (ellipticSin a q)]
  have hnum_ge : 0 ≤ ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
      (Real.cosh R ^ 2 - ellipticCos a q ^ 2) := by
    have hdiv : 0 ≤ ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
        (Real.cosh R ^ 2 - ellipticCos a q ^ 2) /
        (Real.cosh R ^ 2 * Real.sinh R ^ 2) := by linarith
    exact (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hc_ge : Real.cosh R ≤ ellipticCoshXi a q := by
    have hsq_ge : Real.cosh R ^ 2 ≤ (ellipticCoshXi a q) ^ 2 := by nlinarith
    nlinarith [one_lt_ellipticCoshXi_of_notMem_focalSegment ha hnot_focal, Real.cosh_pos R]
  have hxi_ge : R ≤ ellipticXi a q := by
    have hch : Real.cosh R ≤ Real.cosh (ellipticXi a q) := by
      rwa [cosh_ellipticXi_of_notMem_focalSegment ha hnot_focal]
    rwa [Real.cosh_le_cosh, abs_of_pos hR,
      abs_of_pos (ellipticXi_pos_of_notMem_focalSegment ha hnot_focal)] at hch
  rw [ellipticEta_apply] at hle0 ⊢
  linarith

/-! ### Injectivity, Image, Jacobian, `L²` Transfer, and PDE Identity for Elliptic Coordinates -/

/-- `ellipticMap a R` is injective on `coordDomain R = (0, R) × (0, 2π)` for `a > 0`. -/
theorem ellipticMap_injOn {a R : ℝ} (ha : 0 < a) :
    Set.InjOn (ellipticMap a R) (coordDomain R) := by
  intro p hp q hq heq
  rw [coordDomain_def] at hp hq
  have h1 : p.1 = q.1 := by
    have := congrArg (ellipticEta a R) heq
    rwa [ellipticEta_ellipticMap ha hp.1.2, ellipticEta_ellipticMap ha hq.1.2] at this
  have hcos : Real.cos p.2 = Real.cos q.2 := by
    have := congrArg (ellipticCos a) heq
    rwa [ellipticCos_ellipticMap ha hp.1.2, ellipticCos_ellipticMap ha hq.1.2] at this
  have hsin : Real.sin p.2 = Real.sin q.2 := by
    have := congrArg (ellipticSin a) heq
    rwa [ellipticSin_ellipticMap ha hp.1.2, ellipticSin_ellipticMap ha hq.1.2] at this
  exact Prod.ext h1 (eq_of_cos_eq_of_sin_eq_Ioo hp.2 hq.2 hcos hsin)

/-- Image of `coordDomain R` under `ellipticMap a R`: the ellipse slit along `[-a, A) × {0}`. -/
theorem ellipticMap_image {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ellipticMap a R '' coordDomain R =
      (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) \
        {q : E2 | -a ≤ q 0 ∧ q 1 = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨ellipticMap_mem_ellipseOmega ha hp, ?_⟩
    rintro ⟨hx, hy⟩
    rw [coordDomain_def] at hp
    rw [ellipticMap_apply, mkE2_apply_zero] at hx
    rw [ellipticMap_apply, mkE2_apply_one] at hy
    have hsh : 0 < a * Real.sinh (R - p.1) :=
      mul_pos ha (Real.sinh_pos_iff.mpr (by linarith [hp.1.2]))
    have hsin : Real.sin p.2 = 0 := (mul_eq_zero.mp hy).resolve_left hsh.ne'
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hk1 : (k : ℝ) = 1 := by
      have hpos : (0 : ℝ) < k := by nlinarith [hp.2.1, Real.pi_pos]
      have hlt : (k : ℝ) < 2 := by nlinarith [hp.2.2, Real.pi_pos]
      have hki : k = 1 := by
        have h1 : (0 : ℤ) < k := by exact_mod_cast hpos
        have h2 : k < (2 : ℤ) := by exact_mod_cast hlt
        omega
      exact_mod_cast hki
    have hp2 : p.2 = Real.pi := by rw [← hk, hk1, one_mul]
    rw [hp2, Real.cos_pi] at hx
    have hch : 1 < Real.cosh (R - p.1) := Real.one_lt_cosh.mpr (by linarith [hp.1.2])
    nlinarith
  · rintro ⟨hqΩ, hqslit⟩
    have hnot_focal : q ∉ focalSegment a := by
      intro hf
      rw [focalSegment_def] at hf
      exact hqslit ⟨(abs_le.mp hf.1).1, hf.2⟩
    have hxi_pos : 0 < ellipticXi a q := ellipticXi_pos_of_notMem_focalSegment ha hnot_focal
    have hch_eq : Real.cosh (ellipticXi a q) = ellipticCoshXi a q :=
      cosh_ellipticXi_of_notMem_focalSegment ha hnot_focal
    have hsh_pos : 0 < Real.sinh (ellipticXi a q) :=
      sinh_ellipticXi_pos_of_notMem_focalSegment ha hnot_focal
    have hxi_lt : ellipticXi a q < R := by
      rw [mem_ellipseOmega_iff] at hqΩ
      have hquad := ellipse_quad_sub_one_eq ha hR hnot_focal
      have hden_pos : 0 < Real.cosh R ^ 2 * Real.sinh R ^ 2 :=
        mul_pos (sq_pos_of_pos (Real.cosh_pos R)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hR))
      have hfac_pos : 0 < Real.cosh R ^ 2 - ellipticCos a q ^ 2 := by
        have huv := ellipticCos_sq_add_ellipticSin_sq ha hnot_focal
        have hC1 : 1 < Real.cosh R := Real.one_lt_cosh.mpr hR.ne'
        nlinarith [sq_nonneg (ellipticSin a q)]
      have hnum_lt : ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
          (Real.cosh R ^ 2 - ellipticCos a q ^ 2) < 0 := by
        have hdiv : ((ellipticCoshXi a q) ^ 2 - Real.cosh R ^ 2) *
            (Real.cosh R ^ 2 - ellipticCos a q ^ 2) /
            (Real.cosh R ^ 2 * Real.sinh R ^ 2) < 0 := by linarith
        exact (div_neg_iff.mp hdiv).elim (fun h ↦ by linarith) (fun h ↦ h.1)
      have hc_lt : ellipticCoshXi a q < Real.cosh R := by
        have hsq_lt : (ellipticCoshXi a q) ^ 2 < Real.cosh R ^ 2 := by nlinarith
        nlinarith [one_lt_ellipticCoshXi_of_notMem_focalSegment ha hnot_focal, Real.cosh_pos R]
      have hch_lt : Real.cosh (ellipticXi a q) < Real.cosh R := by rwa [hch_eq]
      rwa [Real.cosh_lt_cosh, abs_of_pos hxi_pos, abs_of_pos hR] at hch_lt
    have hnot_uv : ¬(0 ≤ ellipticCos a q ∧ ellipticSin a q = 0) := by
      rintro ⟨h1, h2⟩
      rw [ellipticCos_apply] at h1
      rw [ellipticSin_apply] at h2
      have hx0 : 0 ≤ q 0 :=
        (div_nonneg_iff.mp h1).elim (fun h ↦ h.1)
          (fun h ↦ by linarith [mul_pos ha (Real.cosh_pos (ellipticXi a q))])
      have hy0 : q 1 = 0 :=
        (div_eq_zero_iff.mp h2).resolve_right (mul_pos ha hsh_pos).ne'
      exact hqslit ⟨by linarith, hy0⟩
    obtain ⟨τ, hτ, hcos, hsin⟩ :=
      exists_angle_Ioo (ellipticCos_sq_add_ellipticSin_sq ha hnot_focal) hnot_uv
    refine ⟨(ellipticEta a R q, τ), ?_, ?_⟩
    · rw [coordDomain_def, ellipticEta_apply]
      exact ⟨⟨by linarith, by linarith⟩, hτ⟩
    · rw [ellipticMap_apply, hcos, hsin, ellipticEta_apply, ellipticCos_apply, ellipticSin_apply]
      have hsub : R - (R - ellipticXi a q) = ellipticXi a q := by ring
      rw [hsub, mul_div_cancel₀ _ (mul_pos ha (Real.cosh_pos _)).ne',
        mul_div_cancel₀ _ (mul_pos ha hsh_pos).ne', mkE2_eta]

private lemma ellipticMap_image_ae_eq {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ellipticMap a R '' coordDomain R =ᵐ[volume]
      (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2) := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero,
    measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero⟩
  · rw [ellipticMap_image ha hR] at hq
    exact False.elim (hq.2 hq.1.1)
  · rw [ellipticMap_image ha hR] at hq
    by_contra h1
    exact hq.2 ⟨hq.1, fun h ↦ h1 h.2⟩

/-- Almost every point of `ellipseOmega (a cosh R) (a sinh R)` lies in
`ellipticMap a R '' coordDomain R`. -/
theorem ae_mem_ellipticMap_image {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∀ᵐ q ∂volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2),
      q ∈ ellipticMap a R '' coordDomain R := by
  rw [ae_iff, Measure.restrict_apply₀'
    (ellipseOmega (a * Real.cosh R) (a * Real.sinh R)).isOpen.measurableSet.nullMeasurableSet]
  refine measure_mono_null (fun q hq ↦ ?_) volume_y_eq_zero
  rcases hq with ⟨hq1, hq2⟩
  rw [ellipticMap_image ha hR] at hq1
  by_contra h1
  exact hq1 ⟨hq2, fun h ↦ h1 h.2⟩

/-- Explicit Fréchet derivative of `ellipticMapProd a R` at `p = (η, τ)`. -/
theorem hasFDerivAt_ellipticMapProd (a R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (ellipticMapProd a R)
      (ContinuousLinearMap.prod
        ((-a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hsub := (hasFDerivAt_const R p).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ a * Real.cosh (R - q.1) * Real.cos q.2)
      ((-a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hf := ((Real.hasDerivAt_cosh (R - p.1)).comp_hasFDerivAt p hsub).const_mul a
    have hg := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    convert hf.mul hg using 1
    · funext q; rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ a * Real.sinh (R - q.1) * Real.sin q.2)
      ((-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hf := ((Real.hasDerivAt_sinh (R - p.1)).comp_hasFDerivAt p hsub).const_mul a
    have hg := (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    convert hf.mul hg using 1
    · funext q; rfl
    · apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp
      ring
  exact h1.prodMk h2

/-- Explicit Fréchet derivative of `ellipticMap a R` at `p = (η, τ)`. -/
theorem hasFDerivAt_ellipticMap (a R : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (ellipticMap a R)
      (prodToE2CLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod
          ((-a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((-a * Real.cosh (R - p.1) * Real.sin p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (a * Real.sinh (R - p.1) * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
  prodToE2CLE.hasFDerivAt.comp p (hasFDerivAt_ellipticMapProd a R p)

/-- Jacobian determinant `|det D(ellipticMapProd a R)(η, τ)| = H(η, τ)`. -/
theorem abs_det_fderiv_ellipticMapProd (a R : ℝ) (p : ℝ × ℝ) :
    |LinearMap.det (fderiv ℝ (ellipticMapProd a R) p : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| =
      ellipticJacobian a R p := by
  rw [(hasFDerivAt_ellipticMapProd a R p).fderiv, det_prod_clm, ellipticJacobian_apply]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add]
  have hdet :
      (-a * Real.sinh (R - p.1) * Real.cos p.2) * (a * Real.sinh (R - p.1) * Real.cos p.2) -
        (-a * Real.cosh (R - p.1) * Real.sin p.2) * (-a * Real.cosh (R - p.1) * Real.sin p.2) =
        -((a * Real.sinh (R - p.1) * Real.cos p.2) ^ 2 +
          (a * Real.cosh (R - p.1) * Real.sin p.2) ^ 2) := by ring
  rw [hdet, abs_neg, abs_of_nonneg (by positivity)]

/-- Lebesgue integral change of variables on the ellipse in elliptic coordinates `(η, τ)`. -/
theorem lintegral_ellipseOmega_eq_coordDomain {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (g : E2 → ℝ≥0∞) :
    ∫⁻ q in (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2), g q =
      ∫⁻ p in coordDomain R, ENNReal.ofReal (ellipticJacobian a R p) * g (ellipticMap a R p) := by
  have hs : MeasurableSet (coordDomain R) := by
    rw [coordDomain_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  have h := lintegral_change_of_vars hs (hasFDerivAt_ellipticMapProd a R)
    (ellipticMap_injOn ha) (ellipticMap_image_ae_eq ha hR) g
  rw [h]
  refine setLIntegral_congr_fun hs fun p _ ↦ ?_
  rw [← (hasFDerivAt_ellipticMapProd a R p).fderiv, abs_det_fderiv_ellipticMapProd,
    ellipticMap_eq_comp]

/-- `L²` norm bound on the ellipse from elliptic coordinates (since `√H ≤ a cosh R`). -/
theorem eLpNorm_ellipseOmega_le_coordDomain {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (g : E2 → ℝ) :
    eLpNorm g 2 (volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)) ≤
      ENNReal.ofReal (a * Real.cosh R) *
        eLpNorm (fun p ↦ g (ellipticMap a R p)) 2 (volume.restrict (coordDomain R)) := by
  have hs : MeasurableSet (coordDomain R) := by
    rw [coordDomain_def]; exact measurableSet_Ioo.prod measurableSet_Ioo
  exact eLpNorm_le_of_lintegral_bound (M := a * Real.cosh R) hs (mul_pos ha (Real.cosh_pos R))
    (lintegral_ellipseOmega_eq_coordDomain ha hR)
    (fun p hp ↦ by rw [coordDomain_def] at hp; exact ellipticJacobian_le hp.1.1.le hp.1.2.le)
    (aestronglyMeasurable_of_change_of_vars hs (hasFDerivAt_ellipticMapProd a R)
      (ellipticMap_injOn ha) (ellipticMap_image_ae_eq ha hR))

/-- `L²` norm bound on the ellipse restricted to the collar strip `coordDomainStrip R`. -/
theorem eLpNorm_ellipseOmega_le_coordDomainStrip {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {g : E2 → ℝ}
    (hsupp : ∀ p ∈ coordDomain R, 3 * R / 4 ≤ p.1 → g (ellipticMap a R p) = 0) :
    eLpNorm g 2 (volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)) ≤
      ENNReal.ofReal (a * Real.cosh R) *
        eLpNorm (fun p ↦ g (ellipticMap a R p)) 2 (volume.restrict (coordDomainStrip R)) :=
  (eLpNorm_ellipseOmega_le_coordDomain ha hR g).trans
    (mul_le_mul_of_nonneg_left (eLpNorm_coordDomain_le_strip hsupp) zero_le)

/-- `L²` membership transfer from `coordDomain R` to `ellipseOmega (a cosh R) (a sinh R)`. -/
theorem memLp_ellipseOmega_of_coordDomain {a R : ℝ} (ha : 0 < a) (hR : 0 < R) {g : E2 → ℝ}
    (hg : MemLp (fun p ↦ g (ellipticMap a R p)) 2 (volume.restrict (coordDomain R))) :
    MemLp g 2 (volume.restrict (ellipseOmega (a * Real.cosh R) (a * Real.sinh R) : Set E2)) :=
  (eLpNorm_ellipseOmega_le_coordDomain ha hR g).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg)

/-- Convection-diffusion PDE transformation identity in elliptic coordinates (`Appendix.tex:42-48`):
`L_ε u (ellipticMap a R p) = ellipticTransformedOp a R ε (u ∘ ellipticMap a R) p`. -/
theorem convectionDiffOp_ellipticMap {a R ε : ℝ} (ha : 0 < a) {u : E2 → ℝ} {p : ℝ × ℝ}
    (hp : p.1 < R) (hu : ContDiffAt ℝ 2 u (ellipticMap a R p)) :
    convectionDiffOp ε u (ellipticMap a R p) =
      ellipticTransformedOp a R ε (u ∘ ellipticMap a R) p := by
  rcases p with ⟨η₀, τ₀⟩
  change η₀ < R at hp
  set ch := a * Real.cosh (R - η₀)
  set sh := a * Real.sinh (R - η₀)
  set c := Real.cos τ₀
  set s := Real.sin τ₀
  set e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  set L := fderiv ℝ u (ellipticMap a R (η₀, τ₀))
  set B := fderiv ℝ (fderiv ℝ u) (ellipticMap a R (η₀, τ₀))
  have hH_ne : ellipticJacobian a R (η₀, τ₀) ≠ 0 := (ellipticJacobian_pos ha hp).ne'
  have hu1 : DifferentiableAt ℝ u (ellipticMap a R (η₀, τ₀)) := hu.differentiableAt (by norm_num)
  have hη1 : ∀ η, HasDerivAt (fun t ↦ ellipticMap a R (t, τ₀))
      (mkE2 (-a * Real.sinh (R - η) * c) (-a * Real.cosh (R - η) * s)) η := fun η ↦ by
    have hsub : HasDerivAt (fun t ↦ R - t) (-1) η := (hasDerivAt_id η).const_sub R
    have hfx : HasDerivAt (fun t ↦ a * Real.cosh (R - t) * c)
        (-a * Real.sinh (R - η) * c) η := by
      have h := (((Real.hasDerivAt_cosh (R - η)).comp η hsub).const_mul a).mul_const c
      convert h using 1
      · funext t; simp [Function.comp_apply]
      · ring
    have hfy : HasDerivAt (fun t ↦ a * Real.sinh (R - t) * s)
        (-a * Real.cosh (R - η) * s) η := by
      have h := (((Real.hasDerivAt_sinh (R - η)).comp η hsub).const_mul a).mul_const s
      convert h using 1
      · funext t; simp [Function.comp_apply]
      · ring
    exact hasDerivAt_mkE2_comp hfx hfy
  have hη2 : HasDerivAt
      (fun η ↦ mkE2 (-a * Real.sinh (R - η) * c) (-a * Real.cosh (R - η) * s))
      (mkE2 (ch * c) (sh * s)) η₀ := by
    have hsub : HasDerivAt (fun t ↦ R - t) (-1) η₀ := (hasDerivAt_id η₀).const_sub R
    have hfx : HasDerivAt (fun η ↦ -a * Real.sinh (R - η) * c) (ch * c) η₀ := by
      have h := (((Real.hasDerivAt_sinh (R - η₀)).comp η₀ hsub).const_mul (-a)).mul_const c
      convert h using 1
      · funext t; simp [Function.comp_apply]
      · dsimp only [ch]; ring
    have hfy : HasDerivAt (fun η ↦ -a * Real.cosh (R - η) * s) (sh * s) η₀ := by
      have h := (((Real.hasDerivAt_cosh (R - η₀)).comp η₀ hsub).const_mul (-a)).mul_const s
      convert h using 1
      · funext t; simp [Function.comp_apply]
      · dsimp only [sh]; ring
    exact hasDerivAt_mkE2_comp hfx hfy
  have hτ1 : ∀ τ, HasDerivAt (fun t ↦ ellipticMap a R (η₀, t))
      (mkE2 (-ch * Real.sin τ) (sh * Real.cos τ)) τ := fun τ ↦ by
    have hfx : HasDerivAt (fun t ↦ ch * Real.cos t) (-ch * Real.sin τ) τ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos τ).const_mul ch
    have hfy : HasDerivAt (fun t ↦ sh * Real.sin t) (sh * Real.cos τ) τ := by
      simpa using (Real.hasDerivAt_sin τ).const_mul sh
    exact hasDerivAt_mkE2_comp hfx hfy
  have hτ2 : HasDerivAt (fun τ ↦ mkE2 (-ch * Real.sin τ) (sh * Real.cos τ))
      (mkE2 (-ch * c) (-sh * s)) τ₀ := by
    have hfx : HasDerivAt (fun τ ↦ -ch * Real.sin τ) (-ch * c) τ₀ := by
      simpa using (Real.hasDerivAt_sin τ₀).const_mul (-ch)
    have hfy : HasDerivAt (fun τ ↦ sh * Real.cos τ) (-sh * s) τ₀ := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos τ₀).const_mul sh
    exact hasDerivAt_mkE2_comp hfx hfy
  have hv_eta : partialEta (u ∘ ellipticMap a R) (η₀, τ₀) = -sh * c * L e₀ - ch * s * L e₁ := by
    rw [partialEta_apply]
    have h := deriv_comp_curve (γ := fun t ↦ ellipticMap a R (t, τ₀)) hu1 (hη1 η₀)
    rw [mkE2_eq_smul_single] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    change deriv (fun t ↦ u (ellipticMap a R (t, τ₀))) η₀ = -sh * c * L e₀ - ch * s * L e₁
    rw [h]
    dsimp only [sh, ch]
    ring
  have hv_tau : partialTau (u ∘ ellipticMap a R) (η₀, τ₀) = -ch * s * L e₀ + sh * c * L e₁ := by
    rw [partialTau_apply]
    have h := deriv_comp_curve (γ := fun t ↦ ellipticMap a R (η₀, t)) hu1 (hτ1 τ₀)
    rw [mkE2_eq_smul_single] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    change deriv (fun t ↦ u (ellipticMap a R (η₀, t))) τ₀ = -ch * s * L e₀ + sh * c * L e₁
    rw [h]
  have hv_eta2 : iteratedPartialEtaTau (u ∘ ellipticMap a R) 2 0 (η₀, τ₀) =
      sh ^ 2 * c ^ 2 * B e₀ e₀ + sh * ch * c * s * (B e₀ e₁ + B e₁ e₀) +
        ch ^ 2 * s ^ 2 * B e₁ e₁ + ch * c * L e₀ + sh * s * L e₁ := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ ellipticMap a R (t, τ₀))
      (γ' := fun η ↦ mkE2 (-a * Real.sinh (R - η) * c) (-a * Real.cosh (R - η) * s))
      (v₂ := mkE2 (ch * c) (sh * s)) hu hη1 hη2
    rw [mkE2_eq_smul_single (-a * Real.sinh (R - η₀) * c), mkE2_eq_smul_single (ch * c)] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    change iteratedDeriv 2 (fun t ↦ u (ellipticMap a R (t, τ₀))) η₀ = _
    rw [h]
    dsimp only [sh, ch]
    ring
  have hv_tau2 : iteratedPartialEtaTau (u ∘ ellipticMap a R) 0 2 (η₀, τ₀) =
      ch ^ 2 * s ^ 2 * B e₀ e₀ - ch * sh * s * c * (B e₀ e₁ + B e₁ e₀) +
        sh ^ 2 * c ^ 2 * B e₁ e₁ - ch * c * L e₀ - sh * s * L e₁ := by
    rw [iteratedPartialEtaTau_apply]
    simp only [iteratedDeriv_zero]
    have h := iteratedDeriv_two_comp_curve (γ := fun t ↦ ellipticMap a R (η₀, t))
      (γ' := fun τ ↦ mkE2 (-ch * Real.sin τ) (sh * Real.cos τ))
      (v₂ := mkE2 (-ch * c) (-sh * s)) hu hτ1 hτ2
    rw [mkE2_eq_smul_single (-ch * Real.sin τ₀), mkE2_eq_smul_single (-ch * c)] at h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    change iteratedDeriv 2 (fun t ↦ u (ellipticMap a R (η₀, t))) τ₀ = _
    rw [h]
    ring
  rw [convectionDiffOp_apply, ellipticTransformedOp_apply, laplacian_eq_fderiv_single,
    partialY_eq_fderiv_single hu1, hv_eta, hv_tau, hv_eta2, hv_tau2]
  have hH_eq : ellipticJacobian a R (η₀, τ₀) = (sh * c) ^ 2 + (ch * s) ^ 2 := by
    rw [ellipticJacobian_apply]
  rw [hH_eq] at hH_ne ⊢
  change -ε * (B e₀ e₀ + B e₁ e₁) - L e₁ =
    (1 / ((sh * c) ^ 2 + (ch * s) ^ 2)) *
      (-ε *
          ((sh ^ 2 * c ^ 2 * B e₀ e₀ + sh * ch * c * s * (B e₀ e₁ + B e₁ e₀) +
              ch ^ 2 * s ^ 2 * B e₁ e₁ + ch * c * L e₀ + sh * s * L e₁) +
            (ch ^ 2 * s ^ 2 * B e₀ e₀ - ch * sh * s * c * (B e₀ e₁ + B e₁ e₀) +
              sh ^ 2 * c ^ 2 * B e₁ e₁ - ch * c * L e₀ - sh * s * L e₁)) +
        (ch * s) * (-sh * c * L e₀ - ch * s * L e₁) -
        (sh * c) * (-ch * s * L e₀ + sh * c * L e₁))
  rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ hH_ne]
  ring

end Papers.arxiv_2312_03295
