module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SmoothBoundary.Basic
public import Papers.arxiv_2304_13251.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Worked Elasticity Examples 1–8 and Non-Vacuity Witnesses

Formal verification of the non-vacuity of the canonical domain classes and of the analytical
benchmark formulas in Section 5 (`ManuscriptArXiv.tex:565-1184`, Examples 1–8) of
`arXiv:2304.13251v1` (*Solution of planar elastic stress problems using stress basis functions*,
Tiwari & Chatterjee):

1. **Non-vacuity witnesses**: `IsCompactSmoothDomain` on `closedBall 0 R` and annuli
   `closedBall 0 r₂ \ ball 0 r₁`, inhabited `IsEquilibriumStress`, `IsResidualStress`, and
   `IsBodyForceStress` witnesses.
2. **Example 1 (`L581-606`)**: Pressurized annulus (`r_a = 1/10`, `r_b = 3/10`), Airy solution,
   radial ODE `\ref{pressBVPp}`, boundary tractions, Cartesian `div σ_p = 0`, and incompatibility
   `Δ\bar{σ}_p ≠ 0`.
3. **Example 2 (`L648-738`)**: Unit square discontinuous pressure `\ref{casesintro}` and `C¹`
   polynomial loading `\hat{p}(x) = 256 (x - 1/4)^2 (x - 3/4)^2` (`L705`) with integral `4/15`.
4. **Example 3 (`L739-768`, repaired Airy ODE solution)**: Exact radial/hoop solution from
   `ψ_p = c₁ r + c₂ r² + c₃ r³` solving `\ref{spIH}`:
   `σ_{rrp} = -r_a (r_b - r)² / (r (r_b - r_a)²)` and
   `σ_{θθp} = 2 r_a (r_b - r) / (r_b - r_a)²`, continuity at `r_b`, and `div σ_p = 0`.
5. **Example 4 (`L799-878`)**: Two-density gravitational block (`\ref{V}`,
   `\ref{sigmapHeavyBlock}`), interface continuity at `y = 1/2`, equilibrium `div σ_p + b = 0`,
   and bottom traction.
6. **Example 5 (`L912-988`)**: Polar `m = 1` ansatz, equivalence `div σ = 0 ↔ \ref{eqap}` and
   `Δ\bar{σ} = 0 ↔ \ref{coap}`, verification of `sigmapap`, and net inner force `(-π/10, 0)`.
7. **Example 6 (`L1004-1035`)**: Parabolic traction `f(x) = x(1/2 - x)` (`L1029`) and positive
   net force `1/48`.
8. **Example 7 (`L1054-1134`)**: Piecewise Young's modulus strain discontinuity
   (`\ref{sigmap_JS}`) and continuous graded modulus (`L1120`).
9. **Example 8 (`L1135-1161`)**: Orthotropic plane-strain compliance `anisoCompliance`
   (`\ref{anisoC}`), minor vs major symmetry, and recovery of `planeStrainCompliance`.

## Formalization Notes reflected

- In Example 3 (`ManuscriptArXiv.tex:765`), the printed formula omits the factor `r_a / r` in
  `σ_{rrp}` and `r_a` in `σ_{θθp}`; Section 4 formalizes the repaired exact Airy solution
  satisfying `\ref{spIH}` (the printed formula is disproved in `ErrataCounterexample.lean`).
- In Example 6 (`ManuscriptArXiv.tex:1029` vs `L1031`), Section 7 uses `x * (1 / 2 - x)` matching
  `L1029`.
- In Example 8 (`ManuscriptArXiv.tex:1145`), `anisoCompliance` satisfies `HasMajorSymm` iff
  `ν_xy (1 + ν_xy) / Y_y = ν_xy (1 + ν_xy) / Y_x`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Elasticity Laplacian Matrix MeasureTheory Metric Real Set TauCeti.PDE
open scoped ContDiff Interval InnerProductSpace Matrix.Norms.Frobenius Topology

/-! ### 0. Derivative, Axisymmetric Stress, and Laplacian Helpers on `ℝ²` -/

section PlanarCalcHelpers

private abbrev p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1

private def rSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + x 1 ^ 2

private lemma rSq_eq_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : rSq x = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [rSq]

private lemma rSq_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : 0 < rSq x := by
  rw [rSq_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)

private lemma norm_eq_sqrt_rSq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ = √(rSq x) := by
  rw [rSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]

private lemma hasFDerivAt_coord0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ((1 : ℝ) • p0 + (0 : ℝ) • p1) x := by
  simpa using p0.hasFDerivAt (x := x)

private lemma hasFDerivAt_coord1 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ((0 : ℝ) • p0 + (1 : ℝ) • p1) x := by
  simpa using p1.hasFDerivAt (x := x)

private lemma hasFDerivAt_const_lin (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) ((0 : ℝ) • p0 + (0 : ℝ) • p1) x := by
  simpa using hasFDerivAt_const c x

private lemma hasFDerivAt_add_lin {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • p0 + b₁ • p1) x)
    (hg : HasFDerivAt g (a₂ • p0 + b₂ • p1) x) :
    HasFDerivAt (fun y ↦ f y + g y) ((a₁ + a₂) • p0 + (b₁ + b₂) • p1) x := by
  convert hf.add hg using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_sub_lin {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • p0 + b₁ • p1) x)
    (hg : HasFDerivAt g (a₂ • p0 + b₂ • p1) x) :
    HasFDerivAt (fun y ↦ f y - g y) ((a₁ - a₂) • p0 + (b₁ - b₂) • p1) x := by
  convert hf.sub hg using 1
  ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_neg_lin {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    HasFDerivAt (fun y ↦ -f y) ((-a) • p0 + (-b) • p1) x := by
  convert hf.neg using 1; ext v; simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_const_mul_lin (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    HasFDerivAt (fun y ↦ c * f y) ((c * a) • p0 + (c * b) • p1) x := by
  convert hf.const_mul c using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_mul_lin {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a₁ b₁ a₂ b₂ : ℝ}
    (hf : HasFDerivAt f (a₁ • p0 + b₁ • p1) x)
    (hg : HasFDerivAt g (a₂ • p0 + b₂ • p1) x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((a₁ * g x + f x * a₂) • p0 + (b₁ * g x + f x * b₂) • p1) x := by
  convert hf.mul hg using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_comp_lin {h : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {h' a b : ℝ}
    (hh : HasDerivAt h h' (f x)) (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    HasFDerivAt (fun y ↦ h (f y)) ((h' * a) • p0 + (h' * b) • p1) x :=
  (hh.hasFDerivAt.comp x hf).congr_fderiv (by
    ext v; simp [ContinuousLinearMap.toSpanSingleton_apply]; ring)

private lemma hasFDerivAt_rSq (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt rSq ((2 * x 0) • p0 + (2 * x 1) • p1) x := by
  have h0 := hasFDerivAt_mul_lin (hasFDerivAt_coord0 x) (hasFDerivAt_coord0 x)
  have h1 := hasFDerivAt_mul_lin (hasFDerivAt_coord1 x) (hasFDerivAt_coord1 x)
  convert hasFDerivAt_add_lin h0 h1 using 1
  · ext y; simp [rSq, sq]
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_norm_lin {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖)
      ((x 0 / ‖x‖) • p0 + (x 1 / ‖x‖) • p1) x := by
  have hsq := (hasFDerivAt_rSq x).sqrt (rSq_pos hx).ne'
  have hr : √(rSq x) = ‖x‖ := (norm_eq_sqrt_rSq x).symm
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  convert hsq using 1
  · ext y; exact norm_eq_sqrt_rSq y
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul, hr]; field_simp [hpos.ne']

private lemma hasFDerivAt_norm_inv_lin {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹)
      ((-x 0 / ‖x‖ ^ 3) • p0 + (-x 1 / ‖x‖ ^ 3) • p1) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hasFDerivAt_comp_lin (hasDerivAt_inv hpos.ne') (hasFDerivAt_norm_lin hx)
  convert h using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hpos.ne']

private lemma hasFDerivAt_rSq_inv_lin {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (rSq y)⁻¹)
      ((-2 * x 0 / rSq x ^ 2) • p0 + (-2 * x 1 / rSq x ^ 2) • p1) x := by
  have hne : rSq x ≠ 0 := (rSq_pos hx).ne'
  have h := hasFDerivAt_comp_lin (hasDerivAt_inv hne) (hasFDerivAt_rSq x)
  convert h using 1; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; field_simp [hne]

private lemma hasFDerivAt_u0 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 / ‖y‖)
      ((x 1 ^ 2 / ‖x‖ ^ 3) • p0 + (-x 0 * x 1 / ‖x‖ ^ 3) • p1) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hasFDerivAt_mul_lin (hasFDerivAt_coord0 x) (hasFDerivAt_norm_inv_lin hx)
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [← rSq_eq_norm_sq, rSq]
  convert h using 1
  · ext y; ring
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    have h0 : 1 * ‖x‖⁻¹ + x 0 * (-x 0 / ‖x‖ ^ 3) = x 1 ^ 2 / ‖x‖ ^ 3 := by
      field_simp [hpos.ne']; linarith [hsq]
    have h1 : 0 * ‖x‖⁻¹ + x 0 * (-x 1 / ‖x‖ ^ 3) = -x 0 * x 1 / ‖x‖ ^ 3 := by ring
    rw [h0, h1]

private lemma hasFDerivAt_u1 {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 / ‖y‖)
      ((-x 0 * x 1 / ‖x‖ ^ 3) • p0 + (x 0 ^ 2 / ‖x‖ ^ 3) • p1) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hasFDerivAt_mul_lin (hasFDerivAt_coord1 x) (hasFDerivAt_norm_inv_lin hx)
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [← rSq_eq_norm_sq, rSq]
  convert h using 1
  · ext y; ring
  · ext v; simp only [add_apply, smul_apply, smul_eq_mul]
    have h0 : 0 * ‖x‖⁻¹ + x 1 * (-x 0 / ‖x‖ ^ 3) = -x 0 * x 1 / ‖x‖ ^ 3 := by ring
    have h1 : 1 * ‖x‖⁻¹ + x 1 * (-x 1 / ‖x‖ ^ 3) = x 0 ^ 2 / ‖x‖ ^ 3 := by
      field_simp [hpos.ne']; linarith [hsq]
    rw [h0, h1]

private lemma fderiv_apply_e0 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    fderiv ℝ f x (EuclideanSpace.single 0 (1 : ℝ)) = a := by
  rw [hf.fderiv]; simp

private lemma fderiv_apply_e1 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    fderiv ℝ f x (EuclideanSpace.single 1 (1 : ℝ)) = b := by
  rw [hf.fderiv]; simp

private lemma gradient_apply_of_hasFDerivAt {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hf : HasFDerivAt f (a • p0 + b • p1) x) :
    gradient f x = !₂[a, b] := by
  ext i
  have h : gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [EuclideanSpace.inner_single_right]; simp
  rw [h, inner_gradient_left, hf.fderiv]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private lemma norm_gradient_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by rw [← rSq, rSq_eq_norm_sq]
  have hfe : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = rSq :=
    funext fun y ↦ (rSq_eq_norm_sq y).symm
  rw [hfe, gradient_apply_of_hasFDerivAt (hasFDerivAt_rSq x), PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linear_combination 4 * hsq

private lemma contDiffOn_norm_compl_zero :
    ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ({0}ᶜ) := by
  have hr : ContDiffOn ℝ ⊤ rSq ({0}ᶜ) :=
    ((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).contDiffOn
  exact (hr.sqrt fun x hx ↦ (rSq_pos hx).ne').congr fun x _ ↦ norm_eq_sqrt_rSq x

private lemma laplacian_congr_nhds {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (h : f =ᶠ[𝓝 x] g) : Δ f x = Δ g x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  have hf : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.eventuallyEq_nhds.mono fun _ hy ↦ hy.fderiv_eq
  rw [hf.fderiv_eq]

private lemma laplacian_eq_pd_sum {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 (1 : ℝ))) x
        (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 (1 : ℝ))) x
        (EuclideanSpace.single 1 (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hd,
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]

/-- Axisymmetric stress tensor `σ_θθ(r) I + (σ_rr(r) - σ_θθ(r)) / r² (x ⊗ x)` on `ℝ²`. -/
private def axisymmStress (srr stt : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then stt ‖x‖ else 0) + (srr ‖x‖ - stt ‖x‖) * (x i * x j) / rSq x

private lemma axisymmStress_isSymm (srr stt : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (axisymmStress srr stt x).IsSymm := by
  ext i j; simp [axisymmStress, eq_comm, mul_comm]

private lemma axisymmStress_tensorDiv_eq_zero {srr stt : ℝ → ℝ} {srr' stt' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0)
    (hsrr : HasDerivAt srr srr' ‖x‖) (hstt : HasDerivAt stt stt' ‖x‖)
    (hode : srr' + (srr ‖x‖ - stt ‖x‖) / ‖x‖ = 0) :
    tensorDiv (axisymmStress srr stt) x = 0 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : rSq x = ‖x‖ ^ 2 := rSq_eq_norm_sq x
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (srr ‖y‖ - stt ‖y‖) * (rSq y)⁻¹
  have hq : HasFDerivAt q
      (((srr' - stt') * (x 0 / ‖x‖) * (rSq x)⁻¹ +
          (srr ‖x‖ - stt ‖x‖) * (-2 * x 0 / rSq x ^ 2)) • p0 +
        ((srr' - stt') * (x 1 / ‖x‖) * (rSq x)⁻¹ +
          (srr ‖x‖ - stt ‖x‖) * (-2 * x 1 / rSq x ^ 2)) • p1) x :=
    hasFDerivAt_mul_lin
      (hasFDerivAt_comp_lin (hsrr.sub hstt) (hasFDerivAt_norm_lin hx))
      (hasFDerivAt_rSq_inv_lin hx)
  have hstt_f : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ stt ‖y‖)
      ((stt' * (x 0 / ‖x‖)) • p0 + (stt' * (x 1 / ‖x‖)) • p1) x :=
    hasFDerivAt_comp_lin hstt (hasFDerivAt_norm_lin hx)
  have h00 := hasFDerivAt_add_lin hstt_f
    (hasFDerivAt_mul_lin hq (hasFDerivAt_mul_lin (hasFDerivAt_coord0 x) (hasFDerivAt_coord0 x)))
  have h01 := hasFDerivAt_mul_lin hq (hasFDerivAt_mul_lin (hasFDerivAt_coord0 x)
    (hasFDerivAt_coord1 x))
  have h10 := hasFDerivAt_mul_lin hq (hasFDerivAt_mul_lin (hasFDerivAt_coord1 x)
    (hasFDerivAt_coord0 x))
  have h11 := hasFDerivAt_add_lin hstt_f
    (hasFDerivAt_mul_lin hq (hasFDerivAt_mul_lin (hasFDerivAt_coord1 x) (hasFDerivAt_coord1 x)))
  have heq00 : (fun y ↦ axisymmStress srr stt y 0 0) = fun y ↦ stt ‖y‖ + q y * (y 0 * y 0) := by
    ext y; simp [axisymmStress, q, div_eq_mul_inv]; ring
  have heq01 : (fun y ↦ axisymmStress srr stt y 0 1) = fun y ↦ q y * (y 0 * y 1) := by
    ext y; simp [axisymmStress, q, div_eq_mul_inv]; ring
  have heq10 : (fun y ↦ axisymmStress srr stt y 1 0) = fun y ↦ q y * (y 1 * y 0) := by
    ext y; simp [axisymmStress, q, div_eq_mul_inv]; ring
  have heq11 : (fun y ↦ axisymmStress srr stt y 1 1) = fun y ↦ stt ‖y‖ + q y * (y 1 * y 1) := by
    ext y; simp [axisymmStress, q, div_eq_mul_inv]; ring
  rw [← heq00] at h00; rw [← heq01] at h01; rw [← heq10] at h10; rw [← heq11] at h11
  have hode_mul : srr' * ‖x‖ + (srr ‖x‖ - stt ‖x‖) = 0 := by
    have := congrArg (· * ‖x‖) hode; field_simp [hpos.ne'] at this; linarith
  have hxy : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by rw [← rSq, hsq]
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
    rw [fderiv_apply_e0 h00, fderiv_apply_e1 h01]
    dsimp only [q]; rw [hsq]; field_simp [hpos.ne']; simp only [mul_zero]
    linear_combination x 0 * ‖x‖ ^ 2 * hode_mul +
      x 0 * ((srr' - stt') * ‖x‖ - 2 * (srr ‖x‖ - stt ‖x‖)) * hxy
  · simp only [PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
    rw [fderiv_apply_e0 h10, fderiv_apply_e1 h11]
    dsimp only [q]; rw [hsq]; field_simp [hpos.ne']; simp only [mul_zero]
    linear_combination x 1 * ‖x‖ ^ 2 * hode_mul +
      x 1 * ((srr' - stt') * ‖x‖ - 2 * (srr ‖x‖ - stt ‖x‖)) * hxy

end PlanarCalcHelpers

/-! ### 1. Non-Vacuity Witnesses on Canonical Domains -/

section NonVacuity

/-- Any positive-radius `closedBall 0 R` in `ℝ²` is a canonical `IsCompactSmoothDomain`,
inhabiting `IsResidualStress` (with `0`) and `IsEquilibriumStress` (with `1` and `n`). -/
theorem nonempty_isCompactSmoothDomain_closedBall {R : ℝ} (hR : 0 < R) :
    IsCompactSmoothDomain (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) ∧
      IsResidualStress (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) (closedBall 0 R) univ ∧
      IsEquilibriumStress (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (closedBall 0 R) univ
        (boundaryOutwardUnitNormal (closedBall 0 R)) := by
  have hΩ := isCompactSmoothDomain_closedBall (0 : EuclideanSpace ℝ (Fin 2)) hR
  refine ⟨hΩ, ?_, ?_⟩
  · refine isResidualStress_iff.mpr ⟨IsRegularStressOn.zero _, fun x _ ↦ by simp, fun x _ ↦ ?_⟩
    ext i; simp [tensorDiv_apply]
  · refine isEquilibriumStress_iff.mpr ⟨isTractionAdmissible_iff.mpr
      ⟨isRegularStressOn_iff.mpr ⟨fun _ _ ↦ Matrix.isSymm_one, fun _ _ ↦ contDiffOn_const⟩,
        fun x _ ↦ by ext i; simp [stressTraction_apply, Matrix.one_apply]⟩,
      fun x _ ↦ by ext i; simp [tensorDiv_apply]⟩

/-- Any annulus `closedBall 0 r₁ \ ball 0 r₀` (`0 < r₀ < r₁`) is a canonical
`IsCompactSmoothDomain` inhabiting `IsResidualStress` and `IsBodyForceStress` (`b = (0, -1)`). -/
theorem nonempty_isCompactSmoothDomain_annulus {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr : r₀ < r₁) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 r₁ \ ball 0 r₀
    let σb : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ !![0, 0; 0, x 1]
    IsCompactSmoothDomain Ω ∧
      IsResidualStress (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) Ω univ ∧
      IsBodyForceStress σb Ω univ (fun _ ↦ !₂[0, -1]) (stressTraction σb Ω) := by
  intro Ω σb
  refine ⟨isCompactSmoothDomain_annulus 0 hr₀ hr, ?_, ?_⟩
  · refine isResidualStress_iff.mpr ⟨IsRegularStressOn.zero _, fun x _ ↦ by simp, fun x _ ↦ ?_⟩
    ext i; simp [tensorDiv_apply]
  · have hreg : IsRegularStressOn σb univ := isRegularStressOn_iff.mpr
      ⟨fun x _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [σb],
        fun i j ↦ by
          fin_cases i <;> fin_cases j <;> first
            | simpa [σb] using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ ↦ (0 : ℝ)) univ)
            | simpa [σb] using p1.contDiff.contDiffOn⟩
    refine isBodyForceStress_iff.mpr ⟨isTractionAdmissible_iff.mpr ⟨hreg, fun _ _ ↦ rfl⟩,
      fun x _ ↦ ?_⟩
    have h00 : HasFDerivAt (fun y ↦ σb y 0 0) ((0 : ℝ) • p0 + (0 : ℝ) • p1) x := by
      simpa [σb] using hasFDerivAt_const_lin 0 x
    have h01 : HasFDerivAt (fun y ↦ σb y 0 1) ((0 : ℝ) • p0 + (0 : ℝ) • p1) x := by
      simpa [σb] using hasFDerivAt_const_lin 0 x
    have h10 : HasFDerivAt (fun y ↦ σb y 1 0) ((0 : ℝ) • p0 + (0 : ℝ) • p1) x := by
      simpa [σb] using hasFDerivAt_const_lin 0 x
    have h11 : HasFDerivAt (fun y ↦ σb y 1 1) ((0 : ℝ) • p0 + (1 : ℝ) • p1) x := by
      simpa [σb] using hasFDerivAt_coord1 x
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [PiLp.add_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
      change (fderiv ℝ (fun y ↦ σb y 0 0) x) (EuclideanSpace.single 0 1) +
        (fderiv ℝ (fun y ↦ σb y 0 1) x) (EuclideanSpace.single 1 1) +
        (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 0 = 0
      rw [fderiv_apply_e0 h00, fderiv_apply_e1 h01]; norm_num
    · simp only [PiLp.add_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
      change (fderiv ℝ (fun y ↦ σb y 1 0) x) (EuclideanSpace.single 0 1) +
        (fderiv ℝ (fun y ↦ σb y 1 1) x) (EuclideanSpace.single 1 1) +
        (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) 1 = 0
      rw [fderiv_apply_e0 h10, fderiv_apply_e1 h11]; norm_num

end NonVacuity

/-! ### 2. Example 1: Internally Pressurized Annulus (`ManuscriptArXiv.tex:581-606`) -/

section Example1

/-- Inner radius `r_a = 1 / 10` for the pressurized annulus example. -/
def ex1Ra : ℝ := 1 / 10

/-- Outer radius `r_b = 3 / 10` for the pressurized annulus example. -/
def ex1Rb : ℝ := 3 / 10

/-- First Airy constant `c₁ = -3 / 20` for Example 1. -/
def ex1C1 : ℝ := -3 / 20

/-- Second Airy constant `c₂ = 1 / 4` for Example 1. -/
def ex1C2 : ℝ := 1 / 4

/-- Pressurized annular domain `closedBall 0 (3/10) \ ball 0 (1/10)` for Example 1. -/
def ex1Annulus : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 ex1Rb \ ball 0 ex1Ra

/-- Radial Airy potential `ψ_p(r) = c₁ r + c₂ r²` for Example 1. -/
def ex1Psi (r : ℝ) : ℝ := ex1C1 * r + ex1C2 * r ^ 2

/-- Radial stress component `σ_{rrp}(r) = c₁ / r + 2 c₂` for Example 1. -/
def ex1SigmaRR (r : ℝ) : ℝ := ex1C1 / r + 2 * ex1C2

/-- Constant hoop stress component `σ_{θθp}(r) = 2 c₂` for Example 1. -/
def ex1SigmaTT (_r : ℝ) : ℝ := 2 * ex1C2

/-- Cartesian stress tensor `σ_p(x)` for Example 1 (`axisymmStress ex1SigmaRR ex1SigmaTT`). -/
def ex1Stress (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  axisymmStress ex1SigmaRR ex1SigmaTT x

theorem ex1_radial_ode {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt ex1SigmaRR (-ex1C1 / r ^ 2) r ∧
      (-ex1C1 / r ^ 2) + (ex1SigmaRR r - ex1SigmaTT r) / r = 0 := by
  have hd : HasDerivAt ex1SigmaRR (-ex1C1 / r ^ 2) r :=
    (((hasDerivAt_inv hr).const_mul ex1C1).add
      (hasDerivAt_const r (2 * ex1C2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ex1SigmaRR, div_eq_mul_inv])
      |>.congr_deriv (by ring)
  refine ⟨hd, by simp only [ex1SigmaRR, ex1SigmaTT]; field_simp [hr]; ring⟩

theorem ex1_radial_bc : ex1SigmaRR ex1Ra = -1 ∧ ex1SigmaRR ex1Rb = 0 := by
  simp only [ex1SigmaRR, ex1Ra, ex1Rb, ex1C1, ex1C2]; constructor <;> norm_num

theorem ex1_airy_matches {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt ex1Psi (ex1C1 + 2 * ex1C2 * r) r ∧
      (ex1C1 + 2 * ex1C2 * r) / r = ex1SigmaRR r ∧
      HasDerivAt (fun s ↦ ex1C1 + 2 * ex1C2 * s) (ex1SigmaTT r) r := by
  have h1 : HasDerivAt ex1Psi (ex1C1 + 2 * ex1C2 * r) r :=
    (((hasDerivAt_id r).const_mul ex1C1).add
      ((hasDerivAt_pow 2 r).const_mul ex1C2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ex1Psi]) |>.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ ex1C1 + 2 * ex1C2 * s) (ex1SigmaTT r) r :=
    ((hasDerivAt_const r ex1C1).add ((hasDerivAt_id r).const_mul (2 * ex1C2))).congr_deriv
      (by simp [ex1SigmaTT])
  exact ⟨h1, by simp only [ex1SigmaRR]; field_simp [hr], h2⟩

theorem ex1Stress_isRegularStressOn : IsRegularStressOn ex1Stress ({0}ᶜ) := by
  refine isRegularStressOn_iff.mpr ⟨fun x _ ↦ axisymmStress_isSymm _ _ x, fun i j ↦ ?_⟩
  have hnorm : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) ({0}ᶜ) :=
    contDiffOn_norm_compl_zero.of_le (by simp)
  have hrinv : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹) ({0}ᶜ) :=
    hnorm.inv fun y hy ↦ norm_ne_zero_iff.mpr hy
  have hrsqinv : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (rSq y)⁻¹) ({0}ᶜ) :=
    (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).contDiffOn.of_le le_top).inv
      fun y hy ↦ (rSq_pos hy).ne'
  have hnum : ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ex1C1 * ‖y‖⁻¹ * (y i * y j)) ({0}ᶜ) :=
    (contDiffOn_const.mul hrinv).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn)
  exact ((contDiffOn_const (c := if i = j then 2 * ex1C2 else 0)).add
    (hnum.mul hrsqinv)).congr fun y _ ↦ by
      simp only [ex1Stress, axisymmStress, Matrix.of_apply, ex1SigmaRR, ex1SigmaTT,
        div_eq_mul_inv]
      ring

theorem ex1Stress_tensorDiv_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    tensorDiv ex1Stress x = 0 := by
  have hode := ex1_radial_ode (norm_ne_zero_iff.mpr hx)
  exact axisymmStress_tensorDiv_eq_zero hx hode.1 (hasDerivAt_const ‖x‖ (2 * ex1C2)) hode.2

theorem ex1Stress_isEquilibriumStress :
    IsEquilibriumStress ex1Stress ex1Annulus ({0}ᶜ)
      (fun x ↦ by classical
        exact if x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) ex1Ra then
          -boundaryOutwardUnitNormal ex1Annulus x else 0) := by
  classical
  have hra : 0 < ex1Ra := by norm_num [ex1Ra]
  have hrb : ex1Ra < ex1Rb := by norm_num [ex1Ra, ex1Rb]
  refine isEquilibriumStress_iff.mpr ⟨isTractionAdmissible_iff.mpr
    ⟨ex1Stress_isRegularStressOn, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hfr := frontier_annulus (0 : EuclideanSpace ℝ (Fin 2)) hra hrb
    change x ∈ frontier (closedBall 0 ex1Rb \ ball 0 ex1Ra) at hx
    rw [hfr] at hx
    have hmul : ∀ r : ℝ, 0 < r → x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) r →
        (ex1Stress x).toEuclideanLin (r⁻¹ • x) = ex1SigmaRR r • (r⁻¹ • x) := fun r hr hxr ↦ by
      have hnx : ‖x‖ = r := by simpa [mem_sphere, dist_zero_right] using hxr
      have hsq : rSq x = r ^ 2 := by rw [rSq_eq_norm_sq, hnx]
      have hxy : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by rw [← rSq, hsq]
      ext i; change ∑ j : Fin 2, ex1Stress x i j * (r⁻¹ * x j) = ex1SigmaRR r * (r⁻¹ * x i)
      rw [Fin.sum_univ_two]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [ex1Stress, axisymmStress, Matrix.of_apply, hnx, hsq, zero_ne_one, one_ne_zero,
          ite_true, ite_false]
      · field_simp [hr.ne']; linear_combination (ex1SigmaRR r - ex1SigmaTT r) * x 0 * hxy
      · field_simp [hr.ne']; linear_combination (ex1SigmaRR r - ex1SigmaTT r) * x 1 * hxy
    rcases hx with hxb | hxa
    · have hna : x ∉ sphere (0 : EuclideanSpace ℝ (Fin 2)) ex1Ra := fun h ↦ by
        have h1 : dist x 0 = ex1Rb := mem_sphere.mp hxb
        have h2 : dist x 0 = ex1Ra := mem_sphere.mp h
        linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna]
      have hbd := boundaryOutwardUnitNormal_annulus_outer (by norm_num : 2 ≤ 2) hra hrb hxb
      change boundaryOutwardUnitNormal ex1Annulus x = ex1Rb⁻¹ • (x - 0) at hbd
      rw [sub_zero] at hbd
      rw [stressTraction_def, hbd, hmul ex1Rb (hra.trans hrb) hxb, ex1_radial_bc.2, zero_smul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxa h]
      have hbd := boundaryOutwardUnitNormal_annulus_inner (by norm_num : 2 ≤ 2) hra hrb hxa
      change boundaryOutwardUnitNormal ex1Annulus x = -(ex1Ra⁻¹ • (x - 0)) at hbd
      rw [sub_zero] at hbd
      rw [stressTraction_def, hbd, map_neg, hmul ex1Ra hra hxa, ex1_radial_bc.1, neg_one_smul,
        neg_neg]
  · refine ex1Stress_tensorDiv_eq_zero fun h0 ↦ ?_
    exact hx.2 (mem_ball.mpr (by simp [h0, hra]))

theorem ex1Stress_laplacian_planarTrace_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (fun y ↦ planarTrace (ex1Stress y)) x = ex1C1 / ‖x‖ ^ 3 ∧
      Δ (fun y ↦ planarTrace (ex1Stress y)) x ≠ 0 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let ρ : ℝ → ℝ := fun s ↦ 4 * ex1C2 + ex1C1 * (√s)⁻¹
  have htr : ∀ y ≠ (0 : EuclideanSpace ℝ (Fin 2)),
      planarTrace (ex1Stress y) = ρ (‖y‖ ^ 2) := fun y hy ↦ by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hrp : rSq y = ‖y‖ ^ 2 := rSq_eq_norm_sq y
    have hsy : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by rw [← rSq, hrp]
    rw [planarTrace_apply]
    simp only [ρ, ex1Stress, axisymmStress, Matrix.of_apply, ↓reduceIte, hrp, ex1SigmaRR,
      ex1SigmaTT, Real.sqrt_sq hny.le]
    field_simp [hny.ne']; linear_combination ex1C1 * hsy
  have hs_pos : 0 < ‖x‖ ^ 2 := pow_pos hpos 2
  have hρ_cd : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2) :=
    contDiffAt_const.add (contDiffAt_const.mul
      ((Real.contDiffAt_sqrt hs_pos.ne').inv (Real.sqrt_ne_zero'.mpr hs_pos)))
  have hlap_ρ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ρ (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 4 * deriv ρ (‖x‖ ^ 2) := by
    have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt
    have hcomp := ContDiffAt.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      (x := x) hρ_cd hq
    rw [Function.comp_def, norm_gradient_norm_sq x, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin] at hcomp
    norm_num at hcomp; linarith
  have hd1 : ∀ s, 0 < s → HasDerivAt ρ (-ex1C1 / (2 * s * √s)) s := fun s hs ↦ by
    have hsq_pos : 0 < √s := Real.sqrt_pos.mpr hs
    have hi := ((hasDerivAt_sqrt hs.ne').inv hsq_pos.ne').const_mul ex1C1
    have hc := (hasDerivAt_const s (4 * ex1C2)).add hi
    convert hc using 1; field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hs.le]; ring
  have hd2 : HasDerivAt (fun s ↦ -ex1C1 / (2 * s * √s))
      (3 * ex1C1 / (4 * ‖x‖ ^ 5)) (‖x‖ ^ 2) := by
    have hnum : HasDerivAt (fun _ : ℝ ↦ -ex1C1) 0 (‖x‖ ^ 2) := hasDerivAt_const _ _
    have hden : HasDerivAt (fun s ↦ 2 * s * √s)
        (2 * √(‖x‖ ^ 2) + 2 * (‖x‖ ^ 2) * (2 * √(‖x‖ ^ 2))⁻¹) (‖x‖ ^ 2) := by
      convert ((hasDerivAt_id (‖x‖ ^ 2)).const_mul 2).mul (hasDerivAt_sqrt hs_pos.ne') using 1
      · ext s; simp
      · simp
    have hd := hnum.div hden (mul_ne_zero (by linarith) (Real.sqrt_ne_zero'.mpr hs_pos))
    convert hd using 1; rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']; ring
  have hd_ev : deriv ρ =ᶠ[𝓝 (‖x‖ ^ 2)] fun s ↦ -ex1C1 / (2 * s * √s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with s hs; exact (hd1 s hs).deriv
  have hd1_val : deriv ρ (‖x‖ ^ 2) = -ex1C1 / (2 * ‖x‖ ^ 3) := by
    rw [(hd1 _ hs_pos).deriv, Real.sqrt_sq hpos.le]; ring
  have hd2_val : deriv (deriv ρ) (‖x‖ ^ 2) = 3 * ex1C1 / (4 * ‖x‖ ^ 5) := by
    rw [hd_ev.deriv_eq]; exact hd2.deriv
  have hev : (fun y ↦ planarTrace (ex1Stress y)) =ᶠ[𝓝 x] fun y ↦ ρ (‖y‖ ^ 2) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy; exact htr y hy
  have hfin : Δ (fun y ↦ planarTrace (ex1Stress y)) x = ex1C1 / ‖x‖ ^ 3 := by
    rw [laplacian_congr_nhds hev, hlap_ρ, hd1_val, hd2_val]; field_simp [hpos.ne']; ring
  exact ⟨hfin, by rw [hfin]; exact div_ne_zero (by norm_num [ex1C1]) (pow_ne_zero 3 hpos.ne')⟩

end Example1

/-! ### 3. Example 2: Square Block with Discontinuous and Smooth Pressure (`L648-738`) -/

section Example2

/-- Discontinuous particular stress (`\ref{casesintro}`, `L678-683`) on `(0, 1)²`. -/
def ex2DiscStress (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, if 1 / 4 ≤ x 0 ∧ x 0 ≤ 3 / 4 then -p else 0]

theorem ex2DiscStress_isSymm (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (ex2DiscStress p x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex2DiscStress]

theorem ex2DiscStress_tensorDiv_eq_zero (p : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : x 0 ≠ 1 / 4) (h2 : x 0 ≠ 3 / 4) : tensorDiv (ex2DiscStress p) x = 0 := by
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex2DiscStress p y 1 1) =ᶠ[𝓝 x]
      fun _ ↦ ex2DiscStress p x 1 1 := by
    by_cases hin : 1 / 4 ≤ x 0 ∧ x 0 ≤ 3 / 4
    · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | 1 / 4 < y 0 ∧ y 0 < 3 / 4} :=
        (isOpen_Ioi.preimage p0.continuous).inter (isOpen_Iio.preimage p0.continuous)
      filter_upwards [hopen.mem_nhds
        ⟨lt_of_le_of_ne hin.1 h1.symm, lt_of_le_of_ne hin.2 h2⟩] with y hy
      simp only [ex2DiscStress, Matrix.of_apply, Matrix.cons_val_one]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1.le, hy.2.le⟩ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hin h]
    · have hout : x 0 < 1 / 4 ∨ 3 / 4 < x 0 := by
        rcases lt_or_gt_of_ne h1 with ha | ha
        · exact Or.inl ha
        · exact Or.inr (not_le.mp fun hc ↦ hin ⟨ha.le, hc⟩)
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y 0 < 1 / 4 ∨ 3 / 4 < y 0} :=
        (isOpen_Iio.preimage p0.continuous).union (isOpen_Ioi.preimage p0.continuous)
      filter_upwards [hopen.mem_nhds hout] with y hy
      have hny : ¬(1 / 4 ≤ y 0 ∧ y 0 ≤ 3 / 4) := fun ⟨a, b⟩ ↦ by rcases hy with h | h <;> linarith
      simp only [ex2DiscStress, Matrix.of_apply, Matrix.cons_val_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hny,
        ite_eq_right_iff.mpr fun h ↦ absurd h hin]
  have h11 : fderiv ℝ (fun y ↦ ex2DiscStress p y 1 1) x = 0 := by rw [hev.fderiv_eq]; simp
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp [tensorDiv_apply, ex2DiscStress]
  · simp only [PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
    change (fderiv ℝ (fun y ↦ ex2DiscStress p y 1 0) x) (EuclideanSpace.single 0 1) +
      (fderiv ℝ (fun y ↦ ex2DiscStress p y 1 1) x) (EuclideanSpace.single 1 1) = 0
    rw [h11]; simp [ex2DiscStress]

theorem ex2DiscStress_jump (p : ℝ) :
    ex2DiscStress p !₂[1 / 2, 1 / 2] 1 1 - ex2DiscStress p !₂[1 / 8, 1 / 2] 1 1 = -p := by
  simp [ex2DiscStress]; norm_num

/-- Continuous `C¹` polynomial pressure `\hat{p}` (`ManuscriptArXiv.tex:705`). -/
def ex2SmoothP (x : ℝ) : ℝ :=
  if 1 / 4 ≤ x ∧ x ≤ 3 / 4 then 256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2 else 0

/-- Derivative `\hat{p}'` of `ex2SmoothP`. -/
def ex2SmoothPDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then 0
  else if x ≤ 3 / 4 then
    256 * (2 * (x - 1 / 4) * (x - 3 / 4) ^ 2 + (x - 1 / 4) ^ 2 * (2 * (x - 3 / 4)))
  else 0

private lemma hasDerivAt_ex2SmoothP_poly (x : ℝ) :
    HasDerivAt (fun t ↦ 256 * (t - 1 / 4) ^ 2 * (t - 3 / 4) ^ 2)
      (256 * (2 * (x - 1 / 4) * (x - 3 / 4) ^ 2 + (x - 1 / 4) ^ 2 * (2 * (x - 3 / 4)))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 4) ^ 2) (2 * (x - 1 / 4)) x :=
    (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - 3 / 4) ^ 2) (2 * (x - 3 / 4)) x :=
    (((hasDerivAt_id x).sub_const (3 / 4 : ℝ)).pow 2).congr_deriv (by simp)
  convert (h1.const_mul 256).mul h2 using 1; ring

theorem hasDerivAt_ex2SmoothP (x : ℝ) : HasDerivAt ex2SmoothP (ex2SmoothPDeriv x) x := by
  rcases lt_trichotomy x (1 / 4) with hx1 | rfl | hx1
  · have hev : ex2SmoothP =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hx1] with y hy
      simp only [ex2SmoothP]; rw [ite_eq_right_iff.mpr fun h ↦ by have := mem_Iio.mp hy; linarith]
    have hd : ex2SmoothPDeriv x = 0 := by
      simp only [ex2SmoothPDeriv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1.le h]
    rw [hd]; exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev
  · have hright : HasDerivWithinAt ex2SmoothP 0 (Ici (1 / 4 : ℝ)) (1 / 4) := by
      have hp : HasDerivWithinAt (fun t ↦ 256 * (t - 1 / 4) ^ 2 * (t - 3 / 4) ^ 2)
          0 (Ici (1 / 4 : ℝ)) (1 / 4) := by
        convert (hasDerivAt_ex2SmoothP_poly (1 / 4)).hasDerivWithinAt using 1; ring
      refine hp.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds
        (by norm_num : (1 / 4 : ℝ) < 3 / 4)), self_mem_nhdsWithin] with y hy_lt hy_ge
      simp only [ex2SmoothP]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy_ge, hy_lt.le⟩ h]
    have hleft : HasDerivWithinAt ex2SmoothP 0 (Iic (1 / 4 : ℝ)) (1 / 4) := by
      refine (hasDerivAt_const (1 / 4 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
        ?_ (mem_Iic.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with y hy
      by_cases hy4 : y = 1 / 4
      · subst hy4; norm_num [ex2SmoothP]
      · simp only [ex2SmoothP]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm hy h.1) hy4]
    rw [show ex2SmoothPDeriv (1 / 4) = 0 by norm_num [ex2SmoothPDeriv] ]
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hleft.union hright)
  · rcases lt_trichotomy x (3 / 4) with hx2 | rfl | hx2
    · have hev : ex2SmoothP =ᶠ[𝓝 x] fun t ↦ 256 * (t - 1 / 4) ^ 2 * (t - 3 / 4) ^ 2 := by
        filter_upwards [(isOpen_Ioo (a := (1 / 4 : ℝ)) (b := 3 / 4)).mem_nhds ⟨hx1, hx2⟩]
          with y hy
        simp only [ex2SmoothP]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy.1.le, hy.2.le⟩ h]
      have hd : ex2SmoothPDeriv x =
          256 * (2 * (x - 1 / 4) * (x - 3 / 4) ^ 2 + (x - 1 / 4) ^ 2 * (2 * (x - 3 / 4))) := by
        simp only [ex2SmoothPDeriv]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_left_iff.mpr fun h ↦ absurd hx2.le h]
      rw [hd]; exact (hasDerivAt_ex2SmoothP_poly x).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt ex2SmoothP 0 (Iic (3 / 4 : ℝ)) (3 / 4) := by
        have hp : HasDerivWithinAt (fun t ↦ 256 * (t - 1 / 4) ^ 2 * (t - 3 / 4) ^ 2)
            0 (Iic (3 / 4 : ℝ)) (3 / 4) := by
          convert (hasDerivAt_ex2SmoothP_poly (3 / 4)).hasDerivWithinAt using 1; ring
        refine hp.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
        filter_upwards
          [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 / 4 : ℝ) < 3 / 4)),
          self_mem_nhdsWithin] with y hy_gt hy_le
        simp only [ex2SmoothP]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hy_gt.le, hy_le⟩ h]
      have hright : HasDerivWithinAt ex2SmoothP 0 (Ici (3 / 4 : ℝ)) (3 / 4) := by
        refine (hasDerivAt_const (3 / 4 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          ?_ (mem_Ici.mpr le_rfl)
        filter_upwards [self_mem_nhdsWithin] with y hy
        by_cases hy4 : y = 3 / 4
        · subst hy4; norm_num [ex2SmoothP]
        · simp only [ex2SmoothP]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (le_antisymm h.2 hy) hy4]
      rw [show ex2SmoothPDeriv (3 / 4) = 0 by norm_num [ex2SmoothPDeriv] ]
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici]; exact hleft.union hright)
    · have hev : ex2SmoothP =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hx2] with y hy
        simp only [ex2SmoothP]
        rw [ite_eq_right_iff.mpr fun h ↦ by have := mem_Ioi.mp hy; linarith]
      have hd : ex2SmoothPDeriv x = 0 := by
        simp only [ex2SmoothPDeriv]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_right_iff.mpr fun h ↦ by linarith]
      rw [hd]; exact (hasDerivAt_const x 0).congr_of_eventuallyEq hev

theorem contDiff_one_ex2SmoothP : ContDiff ℝ 1 ex2SmoothP := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_ex2SmoothP x).differentiableAt, ?_⟩
  rw [show deriv ex2SmoothP = ex2SmoothPDeriv from funext fun x ↦ (hasDerivAt_ex2SmoothP x).deriv]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun a ha ↦ ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
    intro a ha; rw [ha]; norm_num
  · rw [ha]; split_ifs <;> norm_num

theorem ex2SmoothP_peak_and_integral :
    ex2SmoothP (1 / 2) = 1 ∧ ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), ex2SmoothP x = 4 / 15 := by
  refine ⟨by norm_num [ex2SmoothP], ?_⟩
  let F : ℝ → ℝ := fun x ↦
    256 * ((x - 1 / 4) ^ 5 / 5 - (x - 1 / 4) ^ 4 / 4 + (x - 1 / 4) ^ 3 / 12)
  have hF : ∀ x ∈ uIcc (1 / 4 : ℝ) (3 / 4),
      HasDerivAt F (256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2) x := fun x _ ↦ by
    have h1 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 5).div_const 5
    have h2 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 4).div_const 4
    have h3 := (((hasDerivAt_id x).sub_const (1 / 4 : ℝ)).pow 3).div_const 12
    refine ((h1.sub h2).add h3).const_mul 256 |>.congr_deriv ?_
    simp; ring
  have hcongr : ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), ex2SmoothP x =
      ∫ x in (1 / 4 : ℝ)..(3 / 4 : ℝ), 256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at hx
    simp only [ex2SmoothP]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (show 1 / 4 ≤ x ∧ x ≤ 3 / 4 from hx) h]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ ↦
      256 * (x - 1 / 4) ^ 2 * (x - 3 / 4) ^ 2).intervalIntegrable _ _)]
  norm_num [F]

/-- Particular stress `diag(0, -\hat{p}(x₀))` induced by smooth pressure `ex2SmoothP`. -/
def ex2SmoothStress (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, -ex2SmoothP (x 0)]

theorem ex2SmoothStress_regular_and_div_zero :
    IsRegularStressOn ex2SmoothStress univ ∧ ∀ x, tensorDiv ex2SmoothStress x = 0 := by
  have hcd : ContDiff ℝ 1 ex2SmoothP := contDiff_one_ex2SmoothP
  refine ⟨isRegularStressOn_iff.mpr ⟨fun x _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex2SmoothStress], fun i j ↦ ?_⟩, fun x ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | simpa [ex2SmoothStress] using (contDiffOn_const : ContDiffOn ℝ 1 (fun _ ↦ (0 : ℝ)) univ)
      | exact ((hcd.comp p0.contDiff).neg).contDiffOn
  · have h11 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ex2SmoothStress y 1 1)
        ((-ex2SmoothPDeriv (x 0)) • p0 + (0 : ℝ) • p1) x := by
      simpa [ex2SmoothStress] using
        hasFDerivAt_neg_lin (hasFDerivAt_comp_lin (hasDerivAt_ex2SmoothP (x 0))
          (hasFDerivAt_coord0 x))
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [tensorDiv_apply, ex2SmoothStress]
    · simp only [PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
      change (fderiv ℝ (fun y ↦ ex2SmoothStress y 1 0) x) (EuclideanSpace.single 0 1) +
        (fderiv ℝ (fun y ↦ ex2SmoothStress y 1 1) x) (EuclideanSpace.single 1 1) = 0
      rw [fderiv_apply_e1 h11]; simp [ex2SmoothStress]

end Example2

/-! ### 4. Example 3: Irregularly Shaped Body with Pressurized Hole (`L739-768`, Repaired) -/

section Example3

/-- Exact radial stress from `ψ_p = c₁ r + c₂ r² + c₃ r³` solving `\ref{spIH}`:
`-r_a (r_b - r)² / (r (r_b - r_a)²)` for `r ≤ r_b` and `0` for `r > r_b`. -/
def ex3SigmaRR (ra rb r : ℝ) : ℝ :=
  if r ≤ rb then -ra * (rb - r) ^ 2 / (r * (rb - ra) ^ 2) else 0

/-- Exact hoop stress from `ψ_p = c₁ r + c₂ r² + c₃ r³` solving `\ref{spIH}`:
`2 r_a (r_b - r) / (r_b - r_a)²` for `r ≤ r_b` and `0` for `r > r_b`. -/
def ex3SigmaTT (ra rb r : ℝ) : ℝ :=
  if r ≤ rb then 2 * ra * (rb - r) / (rb - ra) ^ 2 else 0

/-- Cubic radial Airy stress function `ψ_p = c₁ r + c₂ r² + c₃ r³` for Example 3. -/
def ex3Psi (ra rb r : ℝ) : ℝ :=
  (-ra * rb ^ 2 / (rb - ra) ^ 2) * r + (ra * rb / (rb - ra) ^ 2) * r ^ 2 +
    (-ra / (3 * (rb - ra) ^ 2)) * r ^ 3

theorem ex3_airy_matches {ra rb r : ℝ} (hra : 0 < ra) (hr : ra < rb)
    (hrI : r ∈ Icc ra rb) :
    HasDerivAt (ex3Psi ra rb)
        ((-ra * rb ^ 2 / (rb - ra) ^ 2) + 2 * (ra * rb / (rb - ra) ^ 2) * r +
          3 * (-ra / (3 * (rb - ra) ^ 2)) * r ^ 2) r ∧
      ((-ra * rb ^ 2 / (rb - ra) ^ 2) + 2 * (ra * rb / (rb - ra) ^ 2) * r +
          3 * (-ra / (3 * (rb - ra) ^ 2)) * r ^ 2) / r = ex3SigmaRR ra rb r ∧
      HasDerivAt (fun s ↦ (-ra * rb ^ 2 / (rb - ra) ^ 2) +
          2 * (ra * rb / (rb - ra) ^ 2) * s + 3 * (-ra / (3 * (rb - ra) ^ 2)) * s ^ 2)
        (ex3SigmaTT ra rb r) r := by
  have hrpos : 0 < r := hra.trans_le hrI.1
  have hba : rb - ra ≠ 0 := sub_ne_zero.mpr hr.ne'
  have h1 : HasDerivAt (ex3Psi ra rb)
      ((-ra * rb ^ 2 / (rb - ra) ^ 2) + 2 * (ra * rb / (rb - ra) ^ 2) * r +
        3 * (-ra / (3 * (rb - ra) ^ 2)) * r ^ 2) r :=
    ((((hasDerivAt_id r).const_mul (-ra * rb ^ 2 / (rb - ra) ^ 2)).add
      ((hasDerivAt_pow 2 r).const_mul (ra * rb / (rb - ra) ^ 2))).add
      ((hasDerivAt_pow 3 r).const_mul (-ra / (3 * (rb - ra) ^ 2)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ex3Psi]) |>.congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun s ↦ (-ra * rb ^ 2 / (rb - ra) ^ 2) +
      2 * (ra * rb / (rb - ra) ^ 2) * s + 3 * (-ra / (3 * (rb - ra) ^ 2)) * s ^ 2)
      (ex3SigmaTT ra rb r) r := by
    have ha := ((hasDerivAt_const r (-ra * rb ^ 2 / (rb - ra) ^ 2)).add
      ((hasDerivAt_id r).const_mul (2 * (ra * rb / (rb - ra) ^ 2)))).add
      ((hasDerivAt_pow 2 r).const_mul (3 * (-ra / (3 * (rb - ra) ^ 2))))
    refine (ha.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
    simp only [ex3SigmaTT, hrI.2, ↓reduceIte]; simp; field_simp [hba]; ring
  refine ⟨h1, ?_, h2⟩
  simp only [ex3SigmaRR, hrI.2, ↓reduceIte]; field_simp [hrpos.ne', hba]; ring

theorem ex3_radial_ode_and_bc {ra rb : ℝ} (hra : 0 < ra) (hr : ra < rb) :
    ex3SigmaRR ra rb ra = -1 ∧ ContinuousAt (ex3SigmaRR ra rb) rb ∧
      ContinuousAt (ex3SigmaTT ra rb) rb ∧ ∀ r ∈ Ioo ra rb,
        HasDerivAt (ex3SigmaRR ra rb) (-(ex3SigmaRR ra rb r - ex3SigmaTT ra rb r) / r) r := by
  have hba : rb - ra ≠ 0 := sub_ne_zero.mpr hr.ne'
  refine ⟨?_, ?_, ?_, fun r hrI ↦ ?_⟩
  · simp only [ex3SigmaRR, hr.le, ↓reduceIte]; field_simp [hra.ne', hba]
  · let g : ℝ → ℝ := fun r ↦
      if r ≤ rb then -ra * (rb - r) ^ 2 / (max r (ra / 2) * (rb - ra) ^ 2) else 0
    have hg : Continuous g := by
      refine Continuous.if_le ?_ continuous_const continuous_id continuous_const fun a ha ↦ ?_
      · refine Continuous.div (by fun_prop)
          ((continuous_id.max continuous_const).mul continuous_const) fun a ↦ ?_
        have hm : 0 < max a (ra / 2) := lt_max_of_lt_right (by linarith)
        exact mul_ne_zero hm.ne' (pow_ne_zero 2 hba)
      · rw [ha]; simp
    have hev : g =ᶠ[𝓝 rb] ex3SigmaRR ra rb := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : ra / 2 < rb)] with s hs
      dsimp only [g, ex3SigmaRR]; rw [max_eq_left (mem_Ioi.mp hs).le]
    exact hg.continuousAt.congr hev
  · exact (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      fun a ha ↦ by simp [show a = rb from ha]).continuousAt
  · have hrpos : 0 < r := hra.trans hrI.1
    have hev : ex3SigmaRR ra rb =ᶠ[𝓝 r] fun s ↦ -ra * (rb - s) ^ 2 / (s * (rb - ra) ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hrI.2] with s hs
      simp only [ex3SigmaRR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hs).le h]
    have hpoly : HasDerivAt (fun s ↦ -ra * (rb - s) ^ 2 / (s * (rb - ra) ^ 2))
        (-(ex3SigmaRR ra rb r - ex3SigmaTT ra rb r) / r) r := by
      have hnum : HasDerivAt (fun s : ℝ ↦ -ra * (rb - s) ^ 2) (2 * ra * (rb - r)) r :=
        ((((hasDerivAt_const r rb).sub (hasDerivAt_id r)).pow 2).const_mul (-ra))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp; ring)
      have hden : HasDerivAt (fun s : ℝ ↦ s * (rb - ra) ^ 2) ((rb - ra) ^ 2) r :=
        ((hasDerivAt_id r).mul_const ((rb - ra) ^ 2)).congr_deriv (by simp)
      convert hnum.div hden (mul_ne_zero hrpos.ne' (pow_ne_zero 2 hba)) using 1
      simp only [ex3SigmaRR, ex3SigmaTT, hrI.2.le, ↓reduceIte]; field_simp [hrpos.ne', hba]; ring
    exact hpoly.congr_of_eventuallyEq hev

/-- Axisymmetric Cartesian stress tensor for Example 3 on `ℝ²`. -/
def ex3Stress (ra rb : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  axisymmStress (ex3SigmaRR ra rb) (ex3SigmaTT ra rb) x

theorem ex3Stress_tensorDiv_eq_zero {ra rb : ℝ} (hra : 0 < ra) (hr : ra < rb)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ∈ Ioo ra rb ∨ rb < ‖x‖) :
    tensorDiv (ex3Stress ra rb) x = 0 := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by
    rcases hx with h | h <;> [exact (hra.trans h.1).ne'; exact ((hra.trans hr).trans h).ne'])
  rcases hx with hI | hout
  · have hode := (ex3_radial_ode_and_bc hra hr).2.2.2 ‖x‖ hI
    have hev : ex3SigmaTT ra rb =ᶠ[𝓝 ‖x‖] fun s ↦ 2 * ra * (rb - s) / (rb - ra) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds hI.2] with s hs
      simp only [ex3SigmaTT]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hs).le h]
    have hstt : HasDerivAt (ex3SigmaTT ra rb) (-2 * ra / (rb - ra) ^ 2) ‖x‖ :=
      ((((hasDerivAt_const ‖x‖ rb).sub (hasDerivAt_id ‖x‖)).const_mul (2 * ra)).div_const
        ((rb - ra) ^ 2)).congr_of_eventuallyEq hev |>.congr_deriv (by simp)
    refine axisymmStress_tensorDiv_eq_zero hx0 hode hstt ?_
    field_simp [(hra.trans hI.1).ne']; ring
  · have hev1 : ex3SigmaRR ra rb =ᶠ[𝓝 ‖x‖] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hout] with s hs
      simp only [ex3SigmaRR]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]
    have hev2 : ex3SigmaTT ra rb =ᶠ[𝓝 ‖x‖] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hout] with s hs
      simp only [ex3SigmaTT]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hs)]
    refine axisymmStress_tensorDiv_eq_zero hx0
      ((hasDerivAt_const ‖x‖ 0).congr_of_eventuallyEq hev1)
      ((hasDerivAt_const ‖x‖ 0).congr_of_eventuallyEq hev2) ?_
    simp [ex3SigmaRR, ex3SigmaTT, not_le.mpr hout]

end Example3

/-! ### 5. Example 4: Two-Density Square Block under Gravity (`L799-878`) -/

section Example4

/-- Piecewise-constant vertical density taking values `rho2` below `1/2` and `rho1` above. -/
def ex4Density (rho1 rho2 y : ℝ) : ℝ := if y < 1 / 2 then rho2 else rho1

/-- Gravitational potential `V` (`\ref{V}`, `L847-855`). -/
def ex4Potential (g rho1 rho2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x 1 < 1 / 2 then rho2 * g * x 1 else (rho2 - rho1) * g / 2 + rho1 * g * x 1

/-- Gravity-equilibrated particular stress `σ_p` (`\ref{sigmapHeavyBlock}`, `L871-876`). -/
def ex4Stress (g rho1 rho2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, if x 1 ≤ 1 / 2 then g * (rho2 * x 1 - (rho1 + rho2) / 2) else g * rho1 * (x 1 - 1)]

theorem ex4_continuous_interface (g rho1 rho2 : ℝ) :
    Continuous (ex4Potential g rho1 rho2) ∧ Continuous (ex4Stress g rho1 rho2) := by
  have hpot : Continuous (fun y : ℝ ↦
      if y ≤ 1 / 2 then rho2 * g * y else (rho2 - rho1) * g / 2 + rho1 * g * y) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun a ha ↦ by rw [ha]; ring
  have hpot_eq : ex4Potential g rho1 rho2 = fun x ↦
      if x 1 ≤ 1 / 2 then rho2 * g * x 1 else (rho2 - rho1) * g / 2 + rho1 * g * x 1 := by
    ext x; dsimp only [ex4Potential]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd h1.le h2
    · rw [le_antisymm h3 (not_lt.mp h1)]; ring
    · rfl
  have h11 : Continuous (fun y : ℝ ↦
      if y ≤ 1 / 2 then g * (rho2 * y - (rho1 + rho2) / 2) else g * rho1 * (y - 1)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun a ha ↦ by rw [ha]; ring
  refine ⟨hpot_eq ▸ hpot.comp p1.continuous, continuous_matrix fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [ex4Stress, Matrix.of_apply] <;>
    first | exact continuous_const | exact h11.comp p1.continuous

theorem ex4_equilibrium_strips (g rho1 rho2 : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 ∈ Ioo 0 (1 / 2) ∨ x 1 ∈ Ioo (1 / 2) 1) :
    -gradient (ex4Potential g rho1 rho2) x = !₂[0, -ex4Density rho1 rho2 (x 1) * g] ∧
      tensorDiv (ex4Stress g rho1 rho2) x + !₂[0, -ex4Density rho1 rho2 (x 1) * g] = 0 := by
  rcases hx with hlo | hhi
  · have hx1 : x 1 < 1 / 2 := hlo.2
    have hdens : ex4Density rho1 rho2 (x 1) = rho2 := by
      rw [ex4Density, ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
    have hV : HasFDerivAt (ex4Potential g rho1 rho2) ((0 : ℝ) • p0 + (rho2 * g) • p1) x := by
      have hev : ex4Potential g rho1 rho2 =ᶠ[𝓝 x] fun y ↦ rho2 * g * y 1 := by
        filter_upwards [(isOpen_Iio.preimage p1.continuous).mem_nhds hlo.2] with y hy
        have hy' : y 1 < 1 / 2 := mem_Iio.mp (mem_preimage.mp hy)
        simp only [ex4Potential]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
      exact ((hasFDerivAt_const_mul_lin (rho2 * g) (hasFDerivAt_coord1 x)).congr_of_eventuallyEq
        hev).congr_fderiv (by ext v; simp)
    have hS11 : HasFDerivAt (fun y ↦ ex4Stress g rho1 rho2 y 1 1)
        ((0 : ℝ) • p0 + (g * rho2) • p1) x := by
      have hev : (fun y ↦ ex4Stress g rho1 rho2 y 1 1) =ᶠ[𝓝 x]
          fun y ↦ g * (rho2 * y 1 - (rho1 + rho2) / 2) := by
        filter_upwards [(isOpen_Iio.preimage p1.continuous).mem_nhds hlo.2] with y hy
        have hy' : y 1 < 1 / 2 := mem_Iio.mp (mem_preimage.mp hy)
        change (if y 1 ≤ 1 / 2 then g * (rho2 * y 1 - (rho1 + rho2) / 2)
          else g * rho1 * (y 1 - 1)) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy'.le h]
      exact (hasFDerivAt_const_mul_lin g (hasFDerivAt_sub_lin
        (hasFDerivAt_const_mul_lin rho2 (hasFDerivAt_coord1 x))
        (hasFDerivAt_const_lin ((rho1 + rho2) / 2) x))).congr_of_eventuallyEq hev
        |>.congr_fderiv (by ext v; simp)
    refine ⟨?_, ?_⟩
    · rw [gradient_apply_of_hasFDerivAt hV, hdens]
      ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
    · rw [hdens]; ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [tensorDiv_apply, ex4Stress]
      · simp only [PiLp.add_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
        change (fderiv ℝ (fun y ↦ ex4Stress g rho1 rho2 y 1 0) x) (EuclideanSpace.single 0 1) +
          (fderiv ℝ (fun y ↦ ex4Stress g rho1 rho2 y 1 1) x) (EuclideanSpace.single 1 1) +
          (!₂[0, -rho2 * g] : EuclideanSpace ℝ (Fin 2)) 1 = 0
        rw [fderiv_apply_e1 hS11]; simp [ex4Stress]; ring
  · have hx1 : ¬(x 1 < 1 / 2) := not_lt.mpr hhi.1.le
    have hdens : ex4Density rho1 rho2 (x 1) = rho1 := by
      rw [ex4Density, ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
    have hV : HasFDerivAt (ex4Potential g rho1 rho2) ((0 : ℝ) • p0 + (rho1 * g) • p1) x := by
      have hev : ex4Potential g rho1 rho2 =ᶠ[𝓝 x]
          fun y ↦ (rho2 - rho1) * g / 2 + rho1 * g * y 1 := by
        filter_upwards [(isOpen_Ioi.preimage p1.continuous).mem_nhds hhi.1] with y hy
        have hy' : 1 / 2 < y 1 := mem_Ioi.mp (mem_preimage.mp hy)
        simp only [ex4Potential]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
      exact (hasFDerivAt_add_lin (hasFDerivAt_const_lin ((rho2 - rho1) * g / 2) x)
        (hasFDerivAt_const_mul_lin (rho1 * g) (hasFDerivAt_coord1 x))).congr_of_eventuallyEq hev
        |>.congr_fderiv (by ext v; simp)
    have hS11 : HasFDerivAt (fun y ↦ ex4Stress g rho1 rho2 y 1 1)
        ((0 : ℝ) • p0 + (g * rho1) • p1) x := by
      have hev : (fun y ↦ ex4Stress g rho1 rho2 y 1 1) =ᶠ[𝓝 x] fun y ↦ g * rho1 * (y 1 - 1) := by
        filter_upwards [(isOpen_Ioi.preimage p1.continuous).mem_nhds hhi.1] with y hy
        have hy' : 1 / 2 < y 1 := mem_Ioi.mp (mem_preimage.mp hy)
        change (if y 1 ≤ 1 / 2 then g * (rho2 * y 1 - (rho1 + rho2) / 2)
          else g * rho1 * (y 1 - 1)) = _
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
      exact (hasFDerivAt_const_mul_lin (g * rho1)
        (hasFDerivAt_sub_lin (hasFDerivAt_coord1 x)
          (hasFDerivAt_const_lin 1 x))).congr_of_eventuallyEq hev
        |>.congr_fderiv (by ext v; simp)
    refine ⟨?_, ?_⟩
    · rw [gradient_apply_of_hasFDerivAt hV, hdens]
      ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
    · rw [hdens]; ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp [tensorDiv_apply, ex4Stress]
      · simp only [PiLp.add_apply, PiLp.zero_apply, tensorDiv_apply, Fin.sum_univ_two]
        change (fderiv ℝ (fun y ↦ ex4Stress g rho1 rho2 y 1 0) x) (EuclideanSpace.single 0 1) +
          (fderiv ℝ (fun y ↦ ex4Stress g rho1 rho2 y 1 1) x) (EuclideanSpace.single 1 1) +
          (!₂[0, -rho1 * g] : EuclideanSpace ℝ (Fin 2)) 1 = 0
        rw [fderiv_apply_e1 hS11]; simp [ex4Stress]; ring

theorem ex4_boundary_and_special (g rho1 rho2 : ℝ) (x₀ : ℝ) :
    ex4Stress g rho1 rho2 !₂[x₀, 0] 1 1 = -(rho1 + rho2) * g / 2 ∧
      ex4Stress g rho1 rho2 !₂[x₀, 1] 1 1 = 0 ∧
      ex4Stress 1 1 3 !₂[x₀, 0] 1 1 = -2 ∧
      ex4Stress 1 1 3 !₂[x₀, 1 / 2] 1 1 = -1 / 2 := by
  simp only [ex4Stress, Matrix.of_apply, Matrix.cons_val_one]
  exact ⟨by norm_num; ring, by norm_num, by norm_num, by norm_num⟩

end Example4

/-! ### 6. Example 5: Annulus with Azimuthal Mode `m = 1` (`L912-988`) -/

section Example5

/-- Polar-to-Cartesian `m = 1` stress field (`σ_rr(r) cos θ`, `σ_θθ(r) cos θ`,
`σ_rθ(r) sin θ`). -/
def polarM1Stress (srr stt srt : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let u0 := x 0 / ‖x‖
  let u1 := x 1 / ‖x‖
  let s00 := srr ‖x‖ * u0 ^ 3 + (stt ‖x‖ - 2 * srt ‖x‖) * (u0 * u1 ^ 2)
  let s01 := (srr ‖x‖ - stt ‖x‖) * (u0 ^ 2 * u1) + srt ‖x‖ * (u1 * (u0 ^ 2 - u1 ^ 2))
  let s11 := srr ‖x‖ * (u0 * u1 ^ 2) + stt ‖x‖ * u0 ^ 3 + 2 * srt ‖x‖ * (u0 * u1 ^ 2)
  !![s00, s01; s01, s11]

theorem polarM1Stress_isSymm (srr stt srt : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (polarM1Stress srr stt srt x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [polarM1Stress]

theorem polarM1Stress_planarTrace (srr stt srt : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    planarTrace (polarM1Stress srr stt srt x) = (srr ‖x‖ + stt ‖x‖) * (x 0 / ‖x‖) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by rw [← rSq, rSq_eq_norm_sq]
  rw [planarTrace_apply]
  simp only [polarM1Stress, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hpos.ne']
  calc x 0 * (srr ‖x‖ * x 0 ^ 2 + (stt ‖x‖ - 2 * srt ‖x‖) * x 1 ^ 2 +
          (srr ‖x‖ * x 1 ^ 2 + x 0 ^ 2 * stt ‖x‖ + 2 * srt ‖x‖ * x 1 ^ 2))
      = x 0 * (x 0 ^ 2 + x 1 ^ 2) * (srr ‖x‖ + stt ‖x‖) := by ring
    _ = x 0 * ‖x‖ ^ 2 * (srr ‖x‖ + stt ‖x‖) := by rw [hsq]

private lemma norm_polarPt {r θ : ℝ} (hr : 0 < r) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [norm_eq_sqrt_rSq, rSq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hid, Real.sqrt_sq hr.le]

theorem polarM1_tensorDiv_eq {srr stt srt : ℝ → ℝ} {srr' srt' r θ : ℝ} (hr : 0 < r)
    (hsrr : HasDerivAt srr srr' r) (hstt : DifferentiableAt ℝ stt r)
    (hsrt : HasDerivAt srt srt' r) :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]
    let e1 := srr' + (srt r + srr r - stt r) / r
    let e2 := srt' + (2 * srt r - stt r) / r
    tensorDiv (polarM1Stress srr stt srt) x =
      !₂[e1 * Real.cos θ ^ 2 - e2 * Real.sin θ ^ 2,
         (e1 + e2) * Real.sin θ * Real.cos θ] := by
  intro x e1 e2
  have hnx : ‖x‖ = r := norm_polarPt hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hnx ▸ hr.ne')
  have hfr : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ srr ‖y‖)
      ((srr' * (x 0 / ‖x‖)) • p0 + (srr' * (x 1 / ‖x‖)) • p1) x :=
    hasFDerivAt_comp_lin (hnx ▸ hsrr) (hasFDerivAt_norm_lin hx)
  have hft : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ stt ‖y‖)
      ((deriv stt r * (x 0 / ‖x‖)) • p0 + (deriv stt r * (x 1 / ‖x‖)) • p1) x :=
    hasFDerivAt_comp_lin (hnx ▸ hstt.hasDerivAt) (hasFDerivAt_norm_lin hx)
  have hfs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ srt ‖y‖)
      ((srt' * (x 0 / ‖x‖)) • p0 + (srt' * (x 1 / ‖x‖)) • p1) x :=
    hasFDerivAt_comp_lin (hnx ▸ hsrt) (hasFDerivAt_norm_lin hx)
  have hu0 := hasFDerivAt_u0 hx
  have hu1 := hasFDerivAt_u1 hx
  have hu02 := hasFDerivAt_mul_lin hu0 hu0
  have hu12 := hasFDerivAt_mul_lin hu1 hu1
  have hu03 := hasFDerivAt_mul_lin hu0 hu02
  have hu012 := hasFDerivAt_mul_lin hu0 hu12
  have hu021 := hasFDerivAt_mul_lin hu02 hu1
  have hu1_sq := hasFDerivAt_mul_lin hu1 (hasFDerivAt_sub_lin hu02 hu12)
  have h00 := hasFDerivAt_add_lin (hasFDerivAt_mul_lin hfr hu03)
    (hasFDerivAt_mul_lin (hasFDerivAt_sub_lin hft (hasFDerivAt_const_mul_lin 2 hfs)) hu012)
  have h01 := hasFDerivAt_add_lin
    (hasFDerivAt_mul_lin (hasFDerivAt_sub_lin hfr hft) hu021) (hasFDerivAt_mul_lin hfs hu1_sq)
  have h11 := hasFDerivAt_add_lin (hasFDerivAt_add_lin (hasFDerivAt_mul_lin hfr hu012)
    (hasFDerivAt_mul_lin hft hu03)) (hasFDerivAt_mul_lin (hasFDerivAt_const_mul_lin 2 hfs) hu012)
  have heq00 : (fun y ↦ polarM1Stress srr stt srt y 0 0) =
      fun y ↦ srr ‖y‖ * ((y 0 / ‖y‖) * ((y 0 / ‖y‖) * (y 0 / ‖y‖))) +
        (stt ‖y‖ - 2 * srt ‖y‖) * ((y 0 / ‖y‖) * ((y 1 / ‖y‖) * (y 1 / ‖y‖))) := by
    ext y; simp [polarM1Stress]; ring
  have heq01 : (fun y ↦ polarM1Stress srr stt srt y 0 1) =
      fun y ↦ (srr ‖y‖ - stt ‖y‖) * ((y 0 / ‖y‖) * (y 0 / ‖y‖) * (y 1 / ‖y‖)) +
        srt ‖y‖ * ((y 1 / ‖y‖) * ((y 0 / ‖y‖) * (y 0 / ‖y‖) - (y 1 / ‖y‖) * (y 1 / ‖y‖))) := by
    ext y; simp [polarM1Stress]; ring
  have heq10 : (fun y ↦ polarM1Stress srr stt srt y 1 0) =
      fun y ↦ polarM1Stress srr stt srt y 0 1 := by
    ext y; simp [polarM1Stress]
  have heq11 : (fun y ↦ polarM1Stress srr stt srt y 1 1) =
      fun y ↦ srr ‖y‖ * ((y 0 / ‖y‖) * ((y 1 / ‖y‖) * (y 1 / ‖y‖))) +
        stt ‖y‖ * ((y 0 / ‖y‖) * ((y 0 / ‖y‖) * (y 0 / ‖y‖))) +
        2 * srt ‖y‖ * ((y 0 / ‖y‖) * ((y 1 / ‖y‖) * (y 1 / ‖y‖))) := by
    ext y; simp [polarM1Stress]; ring
  rw [← heq00] at h00; rw [← heq01] at h01; rw [← heq11] at h11
  have h10 : HasFDerivAt (fun y ↦ polarM1Stress srr stt srt y 1 0) _ x := heq10 ▸ h01
  have hx0 : x 0 = r * Real.cos θ := rfl
  have hx1 : x 1 = r * Real.sin θ := rfl
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [tensorDiv_apply, Fin.sum_univ_two]
    rw [fderiv_apply_e0 h00, fderiv_apply_e1 h01, hnx, hx0, hx1]
    simp only [Matrix.cons_val_zero]
    dsimp only [e1, e2]
    field_simp [hr.ne']
    linear_combination (r * srr' * Real.cos θ ^ 2 - r * srt' * Real.sin θ ^ 2 +
        srr r * Real.cos θ ^ 2 + stt r * (Real.sin θ ^ 2 - Real.cos θ ^ 2) +
        srt r * (Real.cos θ ^ 2 - 2 * Real.sin θ ^ 2)) * hcs
  · simp only [tensorDiv_apply, Fin.sum_univ_two]
    rw [fderiv_apply_e0 h10, fderiv_apply_e1 h11, hnx, hx0, hx1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [e1, e2]
    field_simp [hr.ne']
    linear_combination Real.sin θ * Real.cos θ *
      (r * srr' + r * srt' + srr r - 2 * stt r + 3 * srt r) * hcs

theorem polarM1_tensorDiv_eq_zero_iff {srr stt srt : ℝ → ℝ} {srr' srt' r : ℝ} (hr : 0 < r)
    (hsrr : HasDerivAt srr srr' r) (hstt : DifferentiableAt ℝ stt r)
    (hsrt : HasDerivAt srt srt' r) :
    (∀ θ : ℝ, tensorDiv (polarM1Stress srr stt srt) !₂[r * Real.cos θ, r * Real.sin θ] = 0) ↔
      srr' + (srt r + srr r - stt r) / r = 0 ∧ srt' + (2 * srt r - stt r) / r = 0 := by
  constructor
  · intro h
    have h0 := h 0
    have hp := h (Real.pi / 2)
    rw [polarM1_tensorDiv_eq hr hsrr hstt hsrt] at h0 hp
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have hp' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hp
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      PiLp.zero_apply, Matrix.cons_val_zero] at h0' hp'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ θ
    rw [polarM1_tensorDiv_eq hr hsrr hstt hsrt, h1, h2]
    ext i; fin_cases i <;> simp

theorem polarM1_laplacian_planarTrace_eq {srr stt srt : ℝ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hsrr : ContDiffOn ℝ 2 srr (Ioi 0)) (hstt : ContDiffOn ℝ 2 stt (Ioi 0)) :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]
    let f : ℝ → ℝ := fun s ↦ srr s + stt s
    Δ (fun y ↦ planarTrace (polarM1Stress srr stt srt y)) x =
      (deriv (deriv f) r + deriv f r / r - f r / r ^ 2) * Real.cos θ := by
  intro x f
  have hnx : ‖x‖ = r := norm_polarPt hr
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hnx ▸ hr.ne')
  have hf_on : ContDiffOn ℝ 2 f (Ioi 0) := hsrr.add hstt
  have hfd_on : ContDiffOn ℝ 1 (deriv f) (Ioi 0) :=
    hf_on.deriv_of_isOpen isOpen_Ioi (by norm_num)
  let g : ℝ → ℝ := fun s ↦ f √s / √s
  have hsq_pos : 0 < r ^ 2 := pow_pos hr 2
  have hsqrt_cd : ContDiffOn ℝ 2 (fun s : ℝ ↦ √s) (Ioi 0) :=
    contDiffOn_id.sqrt fun s hs ↦ ne_of_gt hs
  have hg_cd : ContDiffAt ℝ 2 g (r ^ 2) :=
    ((hf_on.comp hsqrt_cd fun s hs ↦ Real.sqrt_pos.mpr hs).div hsqrt_cd
      fun s hs ↦ (Real.sqrt_pos.mpr hs).ne') (r ^ 2) hsq_pos |>.contDiffAt
      (isOpen_Ioi.mem_nhds hsq_pos)
  have hg_cd_x : ContDiffAt ℝ 2 g (‖x‖ ^ 2) := by rwa [hnx]
  have hev : (fun y ↦ planarTrace (polarM1Stress srr stt srt y)) =ᶠ[𝓝 x]
      fun y ↦ g (‖y‖ ^ 2) * y 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    rw [polarM1Stress_planarTrace srr stt srt hy]
    simp only [g, f, Real.sqrt_sq (norm_nonneg y)]; ring
  have hq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt
  have hgq : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖y‖ ^ 2)) x := by
    change ContDiffAt ℝ 2 (g ∘ fun y ↦ ‖y‖ ^ 2) x
    exact hg_cd_x.comp x hq
  have hmul_lap :
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖y‖ ^ 2) * y 0) x =
        g (‖x‖ ^ 2) * Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x +
          2 * ⟪gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖y‖ ^ 2)) x,
            gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x⟫_ℝ +
          x 0 * Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖y‖ ^ 2)) x :=
    ContDiffAt.laplacian_fun_mul hgq p0.contDiff.contDiffAt
  have hgrad_x : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x = !₂[1, 0] :=
    gradient_apply_of_hasFDerivAt (hasFDerivAt_coord0 x)
  have hlap_x0 : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x = 0 := by
    change Δ (⇑p0) x = 0
    rw [laplacian_eq_pd_sum p0.contDiff.contDiffAt,
      show (fun y ↦ fderiv ℝ (⇑p0) y (EuclideanSpace.single 0 (1 : ℝ))) = fun _ ↦ 1 from
        funext fun y ↦ fderiv_apply_e0 (hasFDerivAt_coord0 y),
      show (fun y ↦ fderiv ℝ (⇑p0) y (EuclideanSpace.single 1 (1 : ℝ))) = fun _ ↦ 0 from
        funext fun y ↦ fderiv_apply_e1 (hasFDerivAt_coord0 y)]
    simp
  have hgrad_g : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (‖y‖ ^ 2)) x =
      !₂[2 * deriv g (‖x‖ ^ 2) * x 0, 2 * deriv g (‖x‖ ^ 2) * x 1] := by
    have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        ((2 * x 0) • p0 + (2 * x 1) • p1) x :=
      (hasFDerivAt_rSq x).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (rSq_eq_norm_sq y).symm)
    have hf1 : HasFDerivAt (fun y ↦ g (‖y‖ ^ 2))
        ((deriv g (rSq x) * (2 * x 0)) • p0 + (deriv g (rSq x) * (2 * x 1)) • p1) x :=
      hasFDerivAt_comp_lin (by simpa [rSq_eq_norm_sq, hnx] using
        (hg_cd.differentiableAt (by norm_num)).hasDerivAt) hnsq
    rw [gradient_apply_of_hasFDerivAt hf1, rSq_eq_norm_sq]
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp <;> ring
  have hlap_g := ContDiffAt.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
    (x := x) hg_cd_x hq
  rw [Function.comp_def, norm_gradient_norm_sq x, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin] at hlap_g
  have hinner_g : ⟪gradient (fun y ↦ g (‖y‖ ^ 2)) x, gradient (fun y ↦ y 0) x⟫_ℝ =
      2 * deriv g (‖x‖ ^ 2) * x 0 := by
    rw [hgrad_g, hgrad_x, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hd_g : ∀ s : ℝ, 0 < s → HasDerivAt g ((deriv f √s * √s - f √s) / (2 * s * √s)) s :=
    fun s hs ↦ by
      have hsq_pos_s : 0 < √s := Real.sqrt_pos.mpr hs
      have hfs_at : HasDerivAt f (deriv f √s) √s :=
        ((hf_on.differentiableOn (by norm_num)).differentiableAt
          (isOpen_Ioi.mem_nhds hsq_pos_s)).hasDerivAt
      have hd := (hfs_at.comp s (hasDerivAt_sqrt hs.ne')).div
        (hasDerivAt_sqrt hs.ne') hsq_pos_s.ne'
      convert hd using 1
      · ext t; dsimp [g]
      · dsimp; rw [Real.sq_sqrt hs.le]; field_simp [hsq_pos_s.ne', hs.ne']
  have hdg_ev : deriv g =ᶠ[𝓝 (r ^ 2)] fun s ↦ (deriv f √s * √s - f √s) / (2 * s * √s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hsq_pos] with s hs; exact (hd_g s hs).deriv
  have hdg1 : deriv g (‖x‖ ^ 2) = (deriv f r * r - f r) / (2 * r ^ 3) := by
    rw [hnx, (hd_g (r ^ 2) hsq_pos).deriv, Real.sqrt_sq hr.le]; ring
  have hdg2 : deriv (deriv g) (‖x‖ ^ 2) =
      (deriv (deriv f) r * r ^ 2 - 3 * deriv f r * r + 3 * f r) / (4 * r ^ 5) := by
    rw [hnx, hdg_ev.deriv_eq]
    have hfd_at : HasDerivAt (deriv f) (deriv (deriv f) r) (√(r ^ 2)) := by
      rw [Real.sqrt_sq hr.le]
      exact ((hfd_on.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hf_at1 : HasDerivAt f (deriv f r) (√(r ^ 2)) := by
      rw [Real.sqrt_sq hr.le]
      exact ((hf_on.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hsqrt_r := hasDerivAt_sqrt hsq_pos.ne'
    have hnum1 : HasDerivAt (fun s ↦ deriv f √s * √s - f √s)
        ((deriv (deriv f) r * r + deriv f r - deriv f r) * (2 * r)⁻¹) (r ^ 2) := by
      have h1 := ((hfd_at.comp (r ^ 2) hsqrt_r).mul hsqrt_r).sub (hf_at1.comp (r ^ 2) hsqrt_r)
      convert h1 using 1
      · ext s; simp
      · dsimp; rw [Real.sqrt_sq hr.le]; ring
    have hden1 : HasDerivAt (fun s ↦ 2 * s * √s) (2 * r + 2 * r ^ 2 * (2 * r)⁻¹) (r ^ 2) := by
      have h := ((hasDerivAt_id (r ^ 2)).const_mul 2).mul hsqrt_r
      convert h using 1
      · ext s; simp
      · rw [Real.sqrt_sq hr.le]; simp
    have hd : HasDerivAt (fun s ↦ (deriv f √s * √s - f √s) / (2 * s * √s))
        (((deriv (deriv f) r * r + deriv f r - deriv f r) * (2 * r)⁻¹ * (2 * r ^ 2 * √(r ^ 2)) -
          (deriv f √(r ^ 2) * √(r ^ 2) - f √(r ^ 2)) * (2 * r + 2 * r ^ 2 * (2 * r)⁻¹)) /
          (2 * r ^ 2 * √(r ^ 2)) ^ 2) (r ^ 2) :=
      hnum1.div hden1 (by rw [Real.sqrt_sq hr.le]; positivity)
    rw [hd.deriv, Real.sqrt_sq hr.le]; field_simp [hr.ne']; ring
  rw [laplacian_congr_nhds hev, hmul_lap, hlap_x0, mul_zero, zero_add, hinner_g, hlap_g,
    hdg1, hdg2, hnx]
  have hx0 : x 0 = r * Real.cos θ := rfl
  rw [hx0]; push_cast; field_simp [hr.ne']; ring

/-- Example 5 particular radial stress component `σ_{rrp}`. -/
def ex5Srr (r : ℝ) : ℝ := r / 3 - 13 / 120 + (3 / 4000) / r ^ 2 + (1 / 10) / r

/-- Example 5 particular hoop stress component `σ_{θθp}`. -/
def ex5Stt (r : ℝ) : ℝ := -(13 / 60) + r

/-- Example 5 particular shear stress component `σ_{rθp}`. -/
def ex5Srt (r : ℝ) : ℝ := r / 3 - 13 / 120 + (3 / 4000) / r ^ 2

theorem ex5_ode_and_bc :
    (∀ r : ℝ, r ≠ 0 →
      HasDerivAt ex5Srr (1 / 3 - (3 / 2000) / r ^ 3 - (1 / 10) / r ^ 2) r ∧
      HasDerivAt ex5Srt (1 / 3 - (3 / 2000) / r ^ 3) r ∧
      (1 / 3 - (3 / 2000) / r ^ 3 - (1 / 10) / r ^ 2) + (ex5Srt r + ex5Srr r - ex5Stt r) / r = 0 ∧
      (1 / 3 - (3 / 2000) / r ^ 3) + (2 * ex5Srt r - ex5Stt r) / r = 0) ∧
    ex5Srr (1 / 10) = 1 ∧ ex5Srt (1 / 10) = 0 ∧
    ex5Srr (3 / 10) = 1 / 3 ∧ ex5Srt (3 / 10) = 0 := by
  refine ⟨fun r hr ↦ ?_, by norm_num [ex5Srr], by norm_num [ex5Srt],
    by norm_num [ex5Srr], by norm_num [ex5Srt]⟩
  have hinv1 : HasDerivAt (fun s : ℝ ↦ (1 / 10) / s) (-(1 / 10) / r ^ 2) r :=
    ((hasDerivAt_inv hr).const_mul (1 / 10 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
  have hinv2 : HasDerivAt (fun s : ℝ ↦ (3 / 4000) / s ^ 2) (-(3 / 2000) / r ^ 3) r :=
    (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (3 / 4000 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring) |>.congr_deriv
      (by field_simp [hr]; ring)
  have hsrr : HasDerivAt ex5Srr (1 / 3 - (3 / 2000) / r ^ 3 - (1 / 10) / r ^ 2) r :=
    ((((hasDerivAt_id r).div_const 3).sub (hasDerivAt_const r (13 / 120 : ℝ))).add
      hinv2 |>.add hinv1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ex5Srr]) |>.congr_deriv (by ring)
  have hsrt : HasDerivAt ex5Srt (1 / 3 - (3 / 2000) / r ^ 3) r :=
    ((((hasDerivAt_id r).div_const 3).sub (hasDerivAt_const r (13 / 120 : ℝ))).add
      hinv2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [ex5Srt]) |>.congr_deriv (by ring)
  refine ⟨hsrr, hsrt, ?_, ?_⟩
  · simp only [ex5Srr, ex5Stt, ex5Srt]; field_simp [hr]; ring
  · simp only [ex5Stt, ex5Srt]; field_simp [hr]; ring

/-- Net inner-boundary traction force of Example 5 (`r_a = 1/10`) is `(-π/10, 0) ≠ 0`. -/
theorem ex5_inner_net_force :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / 10 : ℝ) * (-Real.cos θ * Real.cos θ)) = -Real.pi / 10 ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / 10 : ℝ) * (-Real.cos θ * Real.sin θ)) = 0 := by
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 10 : ℝ) * (-Real.cos θ * Real.cos θ)) =
      -(1 / 10 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 / 10 : ℝ) * (-Real.cos θ * Real.sin θ)) =
      -(1 / 10 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [h1, integral_cos_sq, h2, integral_sin_mul_cos₁]; simp [Real.sin_two_pi]; ring

end Example5

/-! ### 7. Example 6: Parabolic Traction on Multiply-Connected Body (`L1004-1035`) -/

section Example6

/-- Parabolic traction component `f(x) = x (0.5 - x)` (`ManuscriptArXiv.tex:1029`). -/
def ex6TractionY (x : ℝ) : ℝ := x * (1 / 2 - x)

theorem ex6TractionY_properties :
    ex6TractionY 0 = 0 ∧ ex6TractionY (1 / 2) = 0 ∧
      ContDiff ℝ ⊤ ex6TractionY ∧
      (∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ ex6TractionY x) ∧
      ∫ x in (0 : ℝ)..(1 / 2 : ℝ), ex6TractionY x = 1 / 48 := by
  refine ⟨by norm_num [ex6TractionY], by norm_num [ex6TractionY],
    by change ContDiff ℝ ⊤ (fun x : ℝ ↦ x * (1 / 2 - x)); fun_prop,
    fun x hx ↦ mul_nonneg hx.1 (sub_nonneg.mpr hx.2), ?_⟩
  let F : ℝ → ℝ := fun x ↦ x ^ 2 / 4 - x ^ 3 / 3
  have hF : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt F (ex6TractionY x) x := fun x _ ↦ by
    have h := ((hasDerivAt_pow 2 x).div_const 4).sub ((hasDerivAt_pow 3 x).div_const 3)
    convert h using 1; simp [ex6TractionY]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by change Continuous (fun x : ℝ ↦ x * (1 / 2 - x)); fun_prop :
      Continuous ex6TractionY).intervalIntegrable _ _)]
  norm_num [F]

end Example6

/-! ### 8. Example 7: Piecewise and Graded Young's Modulus (`L1054-1134`) -/

section Example7

/-- Left-half Young's modulus `Y₁ = 1` for Example 7. -/
def ex7Y1 : ℝ := 1

/-- Right-half Young's modulus `Y₂ = 3` for Example 7. -/
def ex7Y2 : ℝ := 3

/-- Poisson's ratio `ν = 33 / 100` for Example 7. -/
def ex7Nu : ℝ := 33 / 100

/-- Constant compressive stress `diag(0, -1)` for Example 7. -/
def ex7Stress : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -1]

/-- Discontinuous plane-strain tensor induced by piecewise modulus `(ex7Y1, ex7Y2)`. -/
def ex7Strain (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  applyMatrix (planeStrainCompliance (if y < 1 / 2 then ex7Y1 else ex7Y2) ex7Nu) ex7Stress

theorem ex7Strain_formula_and_jump :
    (∀ y, ex7Strain y 0 0 = ex7Nu * (1 + ex7Nu) / (if y < 1 / 2 then ex7Y1 else ex7Y2) ∧
      ex7Strain y 1 1 = (-1 + ex7Nu ^ 2) / (if y < 1 / 2 then ex7Y1 else ex7Y2) ∧
      ex7Strain y 0 1 = 0) ∧
    ex7Strain (1 / 4) 0 0 ≠ ex7Strain (3 / 4) 0 0 ∧
    ex7Strain (1 / 4) 1 1 ≠ ex7Strain (3 / 4) 1 1 := by
  have hsymm : ex7Stress.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex7Stress]
  have hcomp : ∀ y, ex7Strain y 0 0 = ex7Nu * (1 + ex7Nu) / (if y < 1 / 2 then ex7Y1 else ex7Y2) ∧
      ex7Strain y 1 1 = (-1 + ex7Nu ^ 2) / (if y < 1 / 2 then ex7Y1 else ex7Y2) ∧
      ex7Strain y 0 1 = 0 := fun y ↦ by
    rcases applyMatrix_planeStrainCompliance_apply
        (if y < 1 / 2 then ex7Y1 else ex7Y2) ex7Nu hsymm with ⟨h00, h11, h01⟩
    dsimp only [ex7Strain]
    rw [h00, h11, h01]
    simp only [ex7Stress, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨hcomp, ?_, ?_⟩
  · rw [(hcomp (1 / 4)).1, (hcomp (3 / 4)).1]; norm_num [ex7Y1, ex7Y2, ex7Nu]
  · rw [(hcomp (1 / 4)).2.1, (hcomp (3 / 4)).2.1]; norm_num [ex7Y1, ex7Y2, ex7Nu]

/-- Piecewise-linear functionally graded Young's modulus (`ManuscriptArXiv.tex:1120`). -/
def ex7GradedY (ζ y : ℝ) : ℝ :=
  if y ≤ 1 / 2 - ζ then ex7Y2
  else if y ≤ 1 / 2 + ζ then (ex7Y1 - ex7Y2) / (2 * ζ) * (y - 1 / 2) + (ex7Y1 + ex7Y2) / 2
  else ex7Y1

theorem ex7GradedY_continuous_and_pos {ζ : ℝ} (hζ : 0 < ζ) :
    Continuous (ex7GradedY ζ) ∧ (∀ y, 0 < ex7GradedY ζ y) ∧ ex7GradedY (1 / 20) (1 / 2) = 2 := by
  have hcont : Continuous (ex7GradedY ζ) := by
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun a ha ↦ ?_
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        fun a ha ↦ ?_
      rw [ha]; field_simp [hζ.ne']; norm_num [ex7Y1, ex7Y2]; ring
    · rw [ha]; split_ifs with h
      · field_simp [hζ.ne']; norm_num [ex7Y1, ex7Y2]; ring
      · exfalso; exact h (by linarith)
  refine ⟨hcont, fun y ↦ ?_, ?_⟩
  · dsimp only [ex7GradedY]
    split_ifs with h1 h2
    · norm_num [ex7Y2]
    · have hlo : 1 / 2 - ζ < y := lt_of_not_ge h1
      have hstep1 : 0 < y - (1 / 2 - ζ) := by linarith
      have hstep2 : 0 ≤ (1 / 2 + ζ) - y := by linarith
      have hid : (ex7Y1 - ex7Y2) / (2 * ζ) * (y - 1 / 2) + (ex7Y1 + ex7Y2) / 2 =
          ((y - (1 / 2 - ζ)) * ex7Y1 + ((1 / 2 + ζ) - y) * ex7Y2) / (2 * ζ) := by
        field_simp [hζ.ne']; ring
      rw [hid]; norm_num [ex7Y1, ex7Y2]; positivity
    · norm_num [ex7Y1]
  · norm_num [ex7GradedY, ex7Y1, ex7Y2]

end Example7

/-! ### 9. Example 8: Orthotropic Plane-Strain Compliance (`L1135-1161`, `\ref{anisoC}`) -/

section Example8

/-- Orthotropic plane-strain compliance 4th-order tensor (`\ref{anisoC}`, `L1147-1149`):
minor-symmetric; major-symmetric iff `ν_xy (1 + ν_xy) / Y_y = ν_xy (1 + ν_xy) / Y_x`. -/
def anisoCompliance (Yx Yy νxy Gxy : ℝ) : FourthOrderTensor (Fin 2) :=
  fun i j k l ↦
    match i, j, k, l with
    | 0, 0, 0, 0 => (1 - νxy ^ 2) / Yx
    | 0, 0, 1, 1 => -νxy * (1 + νxy) / Yy
    | 1, 1, 0, 0 => -νxy * (1 + νxy) / Yx
    | 1, 1, 1, 1 => (1 - νxy ^ 2) / Yy
    | 0, 1, 0, 1 => 1 / (4 * Gxy)
    | 0, 1, 1, 0 => 1 / (4 * Gxy)
    | 1, 0, 0, 1 => 1 / (4 * Gxy)
    | 1, 0, 1, 0 => 1 / (4 * Gxy)
    | _, _, _, _ => 0

theorem hasMinorSymm_anisoCompliance (Yx Yy νxy Gxy : ℝ) :
    HasMinorSymm (anisoCompliance Yx Yy νxy Gxy) := by
  rw [Elasticity.hasMinorSymm_iff]
  intro i j k l; constructor <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

theorem applyMatrix_anisoCompliance_apply (Yx Yy νxy Gxy : ℝ)
    {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    applyMatrix (anisoCompliance Yx Yy νxy Gxy) σ 0 0 =
        (1 - νxy ^ 2) * σ 0 0 / Yx - νxy * (1 + νxy) * σ 1 1 / Yy ∧
      applyMatrix (anisoCompliance Yx Yy νxy Gxy) σ 1 1 =
        -νxy * (1 + νxy) * σ 0 0 / Yx + (1 - νxy ^ 2) * σ 1 1 / Yy ∧
      applyMatrix (anisoCompliance Yx Yy νxy Gxy) σ 0 1 = σ 0 1 / (2 * Gxy) := by
  have h01 : σ 1 0 = σ 0 1 := hσ.apply 0 1
  simp only [applyMatrix_apply, Fin.sum_univ_two, anisoCompliance, zero_mul, add_zero, zero_add]
  refine ⟨by ring, by ring, ?_⟩
  rw [h01]; ring

theorem hasMajorSymm_anisoCompliance_iff (Yx Yy νxy Gxy : ℝ) :
    HasMajorSymm (anisoCompliance Yx Yy νxy Gxy) ↔
      νxy * (1 + νxy) / Yy = νxy * (1 + νxy) / Yx := by
  rw [Elasticity.hasMajorSymm_iff]
  constructor
  · intro h
    have h0 := h 0 0 1 1
    simp only [anisoCompliance, neg_mul, neg_div] at h0
    linarith
  · intro heq i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [anisoCompliance, neg_mul, neg_div] <;> linarith

theorem anisoCompliance_isotropic_eq {Y ν : ℝ} (hY : Y ≠ 0) (h1 : 1 + ν ≠ 0)
    {σ : Matrix (Fin 2) (Fin 2) ℝ} (hσ : σ.IsSymm) :
    applyMatrix (anisoCompliance Y Y ν (Y / (2 * (1 + ν)))) σ =
      applyMatrix (planeStrainCompliance Y ν) σ := by
  rcases applyMatrix_anisoCompliance_apply Y Y ν (Y / (2 * (1 + ν))) hσ with ⟨a00, a11, a01⟩
  rcases applyMatrix_planeStrainCompliance_apply Y ν hσ with ⟨p00, p11, p01⟩
  have hsymm1 : (applyMatrix (anisoCompliance Y Y ν (Y / (2 * (1 + ν)))) σ).IsSymm :=
    applyMatrix_isSymm (hasMinorSymm_anisoCompliance _ _ _ _) σ
  have hsymm2 : (applyMatrix (planeStrainCompliance Y ν) σ).IsSymm :=
    applyMatrix_isSymm (isHookeTensor_iff.mp (isHookeTensor_planeStrainCompliance Y ν)).1 σ
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [a00, p00]; ring
  · rw [a01, p01]; field_simp [hY, h1]
  · rw [hsymm1.apply 0 1, hsymm2.apply 0 1, a01, p01]; field_simp [hY, h1]
  · rw [a11, p11]; ring

end Example8

end Papers.arxiv_2304_13251

end
