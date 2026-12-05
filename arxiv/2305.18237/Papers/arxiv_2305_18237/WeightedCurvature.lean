module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, Dae Won Yoon,
   "Timelike General Rotational Surfaces in Minkowski 4-Space with Density", arXiv:2305.18237
   (v1), https://arxiv.org/abs/2305.18237. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18237.SurfaceCurvature

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Mean and Weighted Gaussian Curvatures in Minkowski 4-Space with Density

This module formalizes the general weighted curvature formulas of Section 3 of *Timelike General
Rotational Surfaces in Minkowski 4-Space with Density* (`arXiv:2305.18237v1`, Kazan, Altın, and
Yoon, 2023) in Minkowski 4-space $\mathbb{E}_1^4$ equipped with Gaussian-type density
$e^{\phi(x, y, z, t)}$, $\phi(x, y, z, t) = \lambda_1 x^2 + \lambda_2 y^2 + \lambda_3 z^2 +
\lambda_4 t^2$, under standard Lean axioms.

## Main declarations

- `densityExp`, `minkowski31Grad`, `minkowski31Laplacian`, `densityDelta`: quadratic density
  exponent $\phi$, ambient Minkowski gradient $\nabla^{\mathbb{E}_1^4}\phi$, and ambient
  Minkowski Laplacian $\Delta_{\mathbb{E}_1^4}\phi = 2(\lambda_1 + \lambda_2 + \lambda_3 -
  \lambda_4) = 2\delta$.
- `weightedMeanCurvComp`, `weightedMeanCurvVec`, `weightedMeanCurv`: $j$-th weighted mean
  curvature $(H_j)_\phi = H_j - \frac{1}{2}\frac{d\phi}{dn_j}$ (`(s13)`), weighted mean
  curvature vector (`(s12)`), and weighted mean curvature $H_\phi = \|\overrightarrow{H_\phi}\|$.
- `rotWeightedMeanCurvCompExpr`, `weightedMeanCurvComp_rotNormal_rotSurface`: repaired formula
  (`(s14)`) for $(H_j^{\mathcal{S}_i})_\phi$.
- `rotWeightedMeanCurvExpr`, `weightedMeanCurv_rotSurface`: **Proposition 1** (`(s15)`, repaired
  for $\mathcal{S}_1$).
- `symmDensityLam`, `rotSymmWeightedMeanCurvExpr`, `weightedMeanCurv_rotSurface_symm`,
  `IsWeightedMinimalAt`, `rotWeightedMinimalODE`, `isWeightedMinimalAt_rotSurface_iff`:
  symmetric density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ (`(ss16)`) and **Theorem 1** (`(s17)`).
- `weightedGaussCurv`, `rotWeightedGaussCurvExpr`, `weightedGaussCurv_rotSurface`,
  `IsWeightedFlatAt`, `rotWeightedFlatODE`, `isWeightedFlatAt_rotSurface_iff`,
  `isWeightedFlatAt_rotSurface_of_densityDelta_eq_zero`,
  `isWeightedFlatAt_rotSurface_of_linear_dep`: **Proposition 2** (`(s39)`), **Theorem 6**
  (`(s40)`), **Corollary 3** (`(s41)`), and **Theorem 7**.

## Formalization notes

- Because `(s9)`–`(s10)` omit the sign factor `(-1)^i` (`k.sign`) on the unweighted mean curvature
  for $\mathcal{S}_1$, equations `(s14)`–`(s17)` inherit the opposite sign on the term
  `f' * g'' - f'' * g'` when $i = 1$ ($\mathcal{S}_1$) while holding verbatim for $\mathcal{S}_2$.
  The declarations here include the exact factor `k.sign`.
-/

@[expose] public section

open PseudoEuclidean Real Matrix

namespace Papers.arxiv_2305_18237

noncomputable section

/-! ### 1. Quadratic Density Exponent, Minkowski Gradient, and Ambient Laplacian -/

/-- Quadratic density exponent $\phi(x, y, z, t) = \lambda_1 x^2 + \lambda_2 y^2 + \lambda_3 z^2
+ \lambda_4 t^2$ in $\mathbb{E}_1^4$. -/
def densityExp (lam : Fin 4 → ℝ) (w : Fin 4 → ℝ) : ℝ :=
  lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2

/-- Ambient Minkowski gradient $\nabla^{\mathbb{E}_1^4}\phi$ of a scalar function $\phi$ on
$\mathbb{E}_1^4$, defined so that `minkowski31Inner (minkowski31Grad φ w) v` is the directional
derivative $d\phi_w(v)$. -/
def minkowski31Grad (φ : (Fin 4 → ℝ) → ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![deriv (fun s ↦ φ ![s, w 1, w 2, w 3]) (w 0),
    deriv (fun s ↦ φ ![w 0, s, w 2, w 3]) (w 1),
    deriv (fun s ↦ φ ![w 0, w 1, s, w 3]) (w 2),
    -deriv (fun s ↦ φ ![w 0, w 1, w 2, s]) (w 3)]

/-- Ambient Minkowski Laplacian $\Delta_{\mathbb{E}_1^4}\phi = \partial_x^2\phi +
\partial_y^2\phi + \partial_z^2\phi - \partial_t^2\phi$ on $\mathbb{E}_1^4$. -/
def minkowski31Laplacian (φ : (Fin 4 → ℝ) → ℝ) (w : Fin 4 → ℝ) : ℝ :=
  deriv (deriv (fun s ↦ φ ![s, w 1, w 2, w 3])) (w 0) +
  deriv (deriv (fun s ↦ φ ![w 0, s, w 2, w 3])) (w 1) +
  deriv (deriv (fun s ↦ φ ![w 0, w 1, s, w 3])) (w 2) -
  deriv (deriv (fun s ↦ φ ![w 0, w 1, w 2, s])) (w 3)

/-- Density parameter $\delta = \lambda_1 + \lambda_2 + \lambda_3 - \lambda_4$. -/
def densityDelta (lam : Fin 4 → ℝ) : ℝ :=
  lam 0 + lam 1 + lam 2 - lam 3

lemma densityExp_def (lam w : Fin 4 → ℝ) :
    densityExp lam w = lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2 := rfl

lemma densityDelta_def (lam : Fin 4 → ℝ) :
    densityDelta lam = lam 0 + lam 1 + lam 2 - lam 3 := rfl

private lemma deriv_quad_coord (a c : ℝ) (x : ℝ) :
    deriv (fun s ↦ a * s ^ 2 + c) x = 2 * a * x := by
  have h := ((hasDerivAt_pow 2 x).const_mul a).add_const c
  simp [h.deriv, mul_comm, mul_left_comm]

private lemma secondDeriv_quad_coord (a c : ℝ) (x : ℝ) :
    deriv (deriv (fun s ↦ a * s ^ 2 + c)) x = 2 * a := by
  have hfun : deriv (fun s ↦ a * s ^ 2 + c) = fun s ↦ 2 * a * s :=
    funext (deriv_quad_coord a c)
  rw [hfun]
  have h : HasDerivAt (fun s ↦ 2 * a * s) ((2 * a) * 1) x :=
    (hasDerivAt_id x).const_mul (2 * a)
  simp [h.deriv]

/-- Minkowski gradient of `densityExp lam` at `w`. -/
theorem minkowski31Grad_densityExp (lam w : Fin 4 → ℝ) :
    minkowski31Grad (densityExp lam) w =
      ![2 * lam 0 * w 0, 2 * lam 1 * w 1, 2 * lam 2 * w 2, -(2 * lam 3 * w 3)] := by
  have h0 : (fun s ↦ densityExp lam ![s, w 1, w 2, w 3]) =
      fun s ↦ lam 0 * s ^ 2 + (lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h1 : (fun s ↦ densityExp lam ![w 0, s, w 2, w 3]) =
      fun s ↦ lam 1 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h2 : (fun s ↦ densityExp lam ![w 0, w 1, s, w 3]) =
      fun s ↦ lam 2 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h3 : (fun s ↦ densityExp lam ![w 0, w 1, w 2, s]) =
      fun s ↦ lam 3 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2) := by
    ext s; simp [densityExp]; ring
  simp only [minkowski31Grad, h0, h1, h2, h3, deriv_quad_coord]

/-- Directional derivative $d\phi_w(n)$ of $\phi = \text{densityExp lam}$ along `n`. -/
lemma directionalDeriv_densityExp (lam w n : Fin 4 → ℝ) :
    minkowski31Inner (minkowski31Grad (densityExp lam) w) n =
      2 * lam 0 * w 0 * n 0 + 2 * lam 1 * w 1 * n 1 +
        2 * lam 2 * w 2 * n 2 + 2 * lam 3 * w 3 * n 3 := by
  rw [minkowski31Grad_densityExp, minkowski31Inner_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

/-- Ambient Minkowski Laplacian $\Delta_{\mathbb{E}_1^4}\phi = 2\delta$ of `densityExp lam`. -/
theorem minkowski31Laplacian_densityExp (lam w : Fin 4 → ℝ) :
    minkowski31Laplacian (densityExp lam) w = 2 * densityDelta lam := by
  have h0 : (fun s ↦ densityExp lam ![s, w 1, w 2, w 3]) =
      fun s ↦ lam 0 * s ^ 2 + (lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h1 : (fun s ↦ densityExp lam ![w 0, s, w 2, w 3]) =
      fun s ↦ lam 1 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 2 * w 2 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h2 : (fun s ↦ densityExp lam ![w 0, w 1, s, w 3]) =
      fun s ↦ lam 2 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 3 * w 3 ^ 2) := by
    ext s; simp [densityExp]; ring
  have h3 : (fun s ↦ densityExp lam ![w 0, w 1, w 2, s]) =
      fun s ↦ lam 3 * s ^ 2 + (lam 0 * w 0 ^ 2 + lam 1 * w 1 ^ 2 + lam 2 * w 2 ^ 2) := by
    ext s; simp [densityExp]; ring
  simp only [minkowski31Laplacian, densityDelta_def, h0, h1, h2, h3, secondDeriv_quad_coord]
  ring

/-! ### 2. Weighted Mean Curvature Vector and Components (`(s12)`–`(s15)`) -/

/-- $j$-th weighted mean curvature $(H_j)_\phi = H_j - \frac{1}{2}\frac{d\phi}{dn_j}$ (`(s13)`). -/
def weightedMeanCurvComp (φ : (Fin 4 → ℝ) → ℝ) (X N : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : ℝ :=
  meanCurv minkowski31Sign X N p -
    (1 / 2 : ℝ) * minkowski31Inner (minkowski31Grad φ (X p)) (N p)

/-- Weighted mean curvature vector $\overrightarrow{H_\phi} = (H_1)_\phi N_1 + (H_2)_\phi N_2$
(`(s12)`). -/
def weightedMeanCurvVec (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  weightedMeanCurvComp φ X N₁ p • N₁ p + weightedMeanCurvComp φ X N₂ p • N₂ p

/-- Weighted mean curvature function $H_\phi = \|\overrightarrow{H_\phi}\|$. -/
def weightedMeanCurv (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (minkowski31Quad (weightedMeanCurvVec φ X N₁ N₂ p))

/-- Pointwise weighted minimality $\overrightarrow{H_\phi} = 0$. -/
def IsWeightedMinimalAt (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : Prop :=
  weightedMeanCurvVec φ X N₁ N₂ p = 0

lemma weightedMeanCurvComp_def (φ : (Fin 4 → ℝ) → ℝ) (X N : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) :
    weightedMeanCurvComp φ X N p =
      meanCurv minkowski31Sign X N p -
        (1 / 2 : ℝ) * minkowski31Inner (minkowski31Grad φ (X p)) (N p) := rfl

lemma weightedMeanCurvVec_def (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) :
    weightedMeanCurvVec φ X N₁ N₂ p =
      weightedMeanCurvComp φ X N₁ p • N₁ p + weightedMeanCurvComp φ X N₂ p • N₂ p := rfl

lemma weightedMeanCurv_def (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) :
    weightedMeanCurv φ X N₁ N₂ p =
      Real.sqrt (minkowski31Quad (weightedMeanCurvVec φ X N₁ N₂ p)) := rfl

/-- For an orthonormal spacelike normal frame `(N₁, N₂)`, `H_φ = √((H₁)_φ² + (H₂)_φ²)`. -/
theorem weightedMeanCurv_eq_sqrt_sum_sq {φ : (Fin 4 → ℝ) → ℝ}
    {X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ} {p : Fin 2 → ℝ}
    (h1 : minkowski31Inner (N₁ p) (N₁ p) = 1)
    (h2 : minkowski31Inner (N₂ p) (N₂ p) = 1)
    (h12 : minkowski31Inner (N₁ p) (N₂ p) = 0) :
    weightedMeanCurv φ X N₁ N₂ p =
      Real.sqrt (weightedMeanCurvComp φ X N₁ p ^ 2 + weightedMeanCurvComp φ X N₂ p ^ 2) := by
  rw [weightedMeanCurv_def, minkowski31Quad_def, weightedMeanCurvVec_def]
  have hquad : minkowski31Inner
      (weightedMeanCurvComp φ X N₁ p • N₁ p + weightedMeanCurvComp φ X N₂ p • N₂ p)
      (weightedMeanCurvComp φ X N₁ p • N₁ p + weightedMeanCurvComp φ X N₂ p • N₂ p) =
      weightedMeanCurvComp φ X N₁ p ^ 2 + weightedMeanCurvComp φ X N₂ p ^ 2 := by
    simp only [minkowski31Inner_def, signedInner_add_left, signedInner_add_right,
      signedInner_smul_left, signedInner_smul_right]
    rw [← minkowski31Inner_def, ← minkowski31Inner_def, ← minkowski31Inner_def,
      ← minkowski31Inner_def, h1, h2, h12, minkowski31Inner_comm (N₂ p) (N₁ p), h12]
    ring
  rw [hquad]

/-- For an orthonormal spacelike normal frame `(N₁, N₂)`, `H_φ = 0` iff
`IsWeightedMinimalAt φ X N₁ N₂ p`. -/
theorem isWeightedMinimalAt_iff_weightedMeanCurv_eq_zero {φ : (Fin 4 → ℝ) → ℝ}
    {X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ} {p : Fin 2 → ℝ}
    (h1 : minkowski31Inner (N₁ p) (N₁ p) = 1)
    (h2 : minkowski31Inner (N₂ p) (N₂ p) = 1)
    (h12 : minkowski31Inner (N₁ p) (N₂ p) = 0) :
    IsWeightedMinimalAt φ X N₁ N₂ p ↔ weightedMeanCurv φ X N₁ N₂ p = 0 := by
  rw [weightedMeanCurv_eq_sqrt_sum_sq h1 h2 h12, Real.sqrt_eq_zero']
  constructor
  · intro h
    have hcomp1 : weightedMeanCurvComp φ X N₁ p = 0 := by
      have := congr_arg (fun w ↦ minkowski31Inner w (N₁ p)) h
      simp only [weightedMeanCurvVec_def, minkowski31Inner_def, signedInner_add_left,
        signedInner_smul_left, signedInner_zero_left] at this
      rw [← minkowski31Inner_def, ← minkowski31Inner_def, h1, minkowski31Inner_comm, h12] at this
      linarith
    have hcomp2 : weightedMeanCurvComp φ X N₂ p = 0 := by
      have := congr_arg (fun w ↦ minkowski31Inner w (N₂ p)) h
      simp only [weightedMeanCurvVec_def, minkowski31Inner_def, signedInner_add_left,
        signedInner_smul_left, signedInner_zero_left] at this
      rw [← minkowski31Inner_def, ← minkowski31Inner_def, h12, h2] at this
      linarith
    rw [hcomp1, hcomp2]
    norm_num
  · intro hsum
    have hsq1 : weightedMeanCurvComp φ X N₁ p = 0 := by
      nlinarith [sq_nonneg (weightedMeanCurvComp φ X N₁ p),
        sq_nonneg (weightedMeanCurvComp φ X N₂ p)]
    have hsq2 : weightedMeanCurvComp φ X N₂ p = 0 := by
      nlinarith [sq_nonneg (weightedMeanCurvComp φ X N₁ p),
        sq_nonneg (weightedMeanCurvComp φ X N₂ p)]
    simp [IsWeightedMinimalAt, weightedMeanCurvVec_def, hsq1, hsq2]

private lemma sin_two_mul' (x : ℝ) : sin (2 * x) = 2 * sin x * cos x := by
  rw [two_mul, sin_add]; ring

private lemma cos_two_mul' (x : ℝ) : cos (2 * x) = 2 * cos x ^ 2 - 1 := by
  rw [two_mul, cos_add, ← cos_sq_add_sin_sq x]; ring

private lemma sinh_two_mul' (x : ℝ) : sinh (2 * x) = 2 * sinh x * cosh x := by
  rw [two_mul, sinh_add]; ring

private lemma cosh_two_mul' (x : ℝ) : cosh (2 * x) = cosh x ^ 2 + sinh x ^ 2 := by
  rw [two_mul, cosh_add]; ring

/-- **Repaired equation `(s14)`**: closed-form expression for $(H_j^{\mathcal{S}_i})_\phi$
(with the sign factor `k.sign` on the unweighted curvature numerator when `k = j`). -/
def rotWeightedMeanCurvCompExpr (k j : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if k = j then
    ((k.sign * (lam 3 - lam 2) + (lam 2 + lam 3) * cosh (2 * (β * v))) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * g u * deriv f u +
        k.sign * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * (α * v))) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * f u * deriv g u +
        k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)) *
        (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) +
      k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) *
        (deriv f u ^ 2 - k.sign * deriv g u ^ 2)
    |> fun num ↦
      num / (2 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ))
  else
    -(f u * g u *
        (k.sign * β * (lam 0 - lam 1) * sin (2 * (α * v)) +
          α * (lam 2 + lam 3) * sinh (2 * (β * v)))) /
      (2 * Real.sqrt (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2))

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add_of_nonneg hx (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num

/-- **Repaired equation `(s14)`**: $j$-th weighted mean curvature $(H_j^{\mathcal{S}_i})_\phi$
of `rotSurface` in $\mathbb{E}_1^4$ with density $e^{\phi}$. -/
theorem weightedMeanCurvComp_rotNormal_rotSurface {k j : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    weightedMeanCurvComp (densityExp lam) (rotSurface k α β f g)
        (rotNormal k j α β f g) ![u, v] =
      rotWeightedMeanCurvCompExpr k j lam α β f g u v := by
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hs_ne : Real.sqrt (speedFactor k f g u) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
  have hr_ne : Real.sqrt (radiusFactor k α β f g u) ≠ 0 := (Real.sqrt_pos.mpr hrd).ne'
  have hrpow : speedFactor k f g u ^ (3 / 2 : ℝ) =
      speedFactor k f g u * Real.sqrt (speedFactor k f g u) :=
    rpow_three_halves_eq_mul_sqrt hsp.le
  have htrig : cos (α * v) ^ 2 + sin (α * v) ^ 2 = 1 := cos_sq_add_sin_sq (α * v)
  have hhyp : cosh (β * v) ^ 2 - sinh (β * v) ^ 2 = 1 := cosh_sq_sub_sinh_sq (β * v)
  rw [weightedMeanCurvComp_def, meanCurv_rotNormal_rotSurface (v := v) hreg]
  cases k <;> cases j
  · simp only [rotMeanCurvExpr_def, rotWeightedMeanCurvCompExpr, rotNormal_first, rotNormal1_first,
      rotSurface_first, directionalDeriv_densityExp, RotType.sign_first, ↓reduceIte,
      speedFactor_first, one_mul, neg_one_mul, neg_neg,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      cos_two_mul', cosh_two_mul']
    have hsp1 : 0 < deriv f u ^ 2 + deriv g u ^ 2 := by simpa [speedFactor_first] using hsp
    have hG_ne : α ^ 2 * f u ^ 2 + -(β ^ 2 * g u ^ 2) ≠ 0 := by
      simpa [firstCoeffG_first, sub_eq_add_neg] using hreg.firstCoeffG_ne_zero
    have hs1_ne : Real.sqrt (deriv f u ^ 2 + deriv g u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsp1).ne'
    have hrpow1 : (deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        (deriv f u ^ 2 + deriv g u ^ 2) * Real.sqrt (deriv f u ^ 2 + deriv g u ^ 2) := by
      simpa [speedFactor_first] using hrpow
    rw [hrpow1]
    field_simp [hs1_ne, hG_ne, hsp1.ne']
    linear_combination
      -(2 * f u * deriv g u * (α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2) *
        (deriv f u ^ 2 + deriv g u ^ 2) * lam 1) * htrig +
      (g u * deriv f u * (α ^ 2 * f u ^ 2 - β ^ 2 * g u ^ 2) *
        (deriv f u ^ 2 + deriv g u ^ 2) * (lam 2 - lam 3)) * hhyp
  · simp only [rotMeanCurvExpr_def, rotWeightedMeanCurvCompExpr, rotNormal_second, rotNormal2_first,
      rotSurface_first, directionalDeriv_densityExp, RotType.sign_first, reduceCtorEq, ↓reduceIte,
      radiusFactor_first,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      sin_two_mul', sinh_two_mul']
    have hr1_ne : Real.sqrt (-(α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) ≠ 0 := by
      simpa [radiusFactor_first] using hr_ne
    field_simp [hr1_ne]
    ring
  · simp only [rotMeanCurvExpr_def, rotWeightedMeanCurvCompExpr, rotNormal_first, rotNormal1_second,
      rotSurface_second, directionalDeriv_densityExp, RotType.sign_second, reduceCtorEq, ↓reduceIte,
      radiusFactor_second,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      sin_two_mul', sinh_two_mul']
    have hr2_ne : Real.sqrt (α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2) ≠ 0 := by
      simpa [radiusFactor_second] using hr_ne
    field_simp [hr2_ne]
    ring
  · simp only [rotMeanCurvExpr_def, rotWeightedMeanCurvCompExpr, rotNormal_second,
      rotNormal2_second, rotSurface_second, directionalDeriv_densityExp, RotType.sign_second,
      ↓reduceIte, speedFactor_second, one_mul, neg_one_mul,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      cos_two_mul', cosh_two_mul']
    have hsp2 : 0 < -deriv f u ^ 2 + deriv g u ^ 2 := by simpa [speedFactor_second] using hsp
    have hG_ne : α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 ≠ 0 := by
      simpa [firstCoeffG_second] using hreg.firstCoeffG_ne_zero
    have hs2_ne : Real.sqrt (-deriv f u ^ 2 + deriv g u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsp2).ne'
    have hrpow2 : (-deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        (-deriv f u ^ 2 + deriv g u ^ 2) * Real.sqrt (-deriv f u ^ 2 + deriv g u ^ 2) := by
      simpa [speedFactor_second] using hrpow
    rw [hrpow2]
    field_simp [hs2_ne, hG_ne, hsp2.ne']
    linear_combination
      (2 * f u * deriv g u * (α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2) *
        (deriv f u ^ 2 - deriv g u ^ 2) * lam 1) * htrig +
      (g u * deriv f u * (α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2) *
        (deriv f u ^ 2 - deriv g u ^ 2) * (lam 3 - lam 2)) * hhyp

/-- **Repaired Proposition 1 (`(s15)`)**: closed-form expression for the weighted mean curvature
$H_\phi^{\mathcal{S}_i}$ in $\mathbb{E}_1^4$ with density $e^{\phi}$. -/
def rotWeightedMeanCurvExpr (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  Real.sqrt
    ((((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          (k.sign * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * (α * v))) *
              f u * deriv g u * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
            k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)) +
        ((k.sign * (lam 3 - lam 2) + (lam 2 + lam 3) * cosh (2 * (β * v))) *
            (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) * deriv f u * g u +
          k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u)) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2)) ^ 2 +
        f u ^ 2 * g u ^ 2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
          (k.sign * β * (lam 0 - lam 1) * sin (2 * (α * v)) +
            α * (lam 2 + lam 3) * sinh (2 * (β * v))) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3) /
      (4 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3))

lemma rotWeightedMeanCurvExpr_def (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f g : ℝ → ℝ) (u v : ℝ) :
    rotWeightedMeanCurvExpr k lam α β f g u v =
      Real.sqrt
        ((((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
              (k.sign * (lam 0 + lam 1 + (lam 0 - lam 1) * cos (2 * (α * v))) *
                  f u * deriv g u * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
                k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)) +
            ((k.sign * (lam 3 - lam 2) + (lam 2 + lam 3) * cosh (2 * (β * v))) *
                (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) * deriv f u * g u +
              k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u)) *
              (deriv f u ^ 2 - k.sign * deriv g u ^ 2)) ^ 2 +
            f u ^ 2 * g u ^ 2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
              (k.sign * β * (lam 0 - lam 1) * sin (2 * (α * v)) +
                α * (lam 2 + lam 3) * sinh (2 * (β * v))) ^ 2 *
              (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3) /
          (4 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3)) := rfl

/-- **Proposition 1 (`(s15)`, repaired for $\mathcal{S}_1$)**: weighted mean curvature
$H_\phi^{\mathcal{S}_i}$ of `rotSurface` in $\mathbb{E}_1^4$ with density $e^{\phi}$. -/
theorem weightedMeanCurv_rotSurface {k : RotType} {lam : Fin 4 → ℝ} {α β : ℝ}
    {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    weightedMeanCurv (densityExp lam) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] =
      rotWeightedMeanCurvExpr k lam α β f g u v := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have h1 : minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) = 1 := by
    have := hfr.signedInner_self 2
    rw [← minkowski31Inner_def] at this; cases k <;> simpa using this
  have h2 : minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 1 := by
    have := hfr.signedInner_self 3
    rw [← minkowski31Inner_def] at this; cases k <;> simpa using this
  have h12 : minkowski31Inner (rotNormal1 k α β f g ![u, v])
      (rotNormal2 k α β f g ![u, v]) = 0 := by
    have := hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 3)
    rw [← minkowski31Inner_def] at this; exact this
  rw [weightedMeanCurv_eq_sqrt_sum_sq h1 h2 h12,
    ← rotNormal_first k α β f g, ← rotNormal_second k α β f g,
    weightedMeanCurvComp_rotNormal_rotSurface (v := v) hreg,
    weightedMeanCurvComp_rotNormal_rotSurface (v := v) hreg,
    rotWeightedMeanCurvExpr]
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hrpow : speedFactor k f g u ^ (3 / 2 : ℝ) =
      speedFactor k f g u * Real.sqrt (speedFactor k f g u) :=
    rpow_three_halves_eq_mul_sqrt hsp.le
  congr 1
  cases k
  · simp only [rotWeightedMeanCurvCompExpr, RotType.sign_first, ↓reduceIte, reduceCtorEq,
      one_mul, neg_one_mul, neg_neg]
    have hsp1 : 0 < deriv f u ^ 2 + deriv g u ^ 2 := by simpa [speedFactor_first] using hsp
    have hrd1 : 0 < -(α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 := by simpa [radiusFactor_first] using hrd
    have hG1 : α ^ 2 * f u ^ 2 + -(β ^ 2 * g u ^ 2) =
        -(-(α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) := by ring
    have hrpow1 : (deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        (deriv f u ^ 2 + deriv g u ^ 2) * Real.sqrt (deriv f u ^ 2 + deriv g u ^ 2) := by
      simpa [speedFactor_first] using hrpow
    rw [hrpow1, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hsp1.le, Real.sq_sqrt hrd1.le, hG1]
    field_simp [hsp1.ne', hrd1.ne']
    ring
  · simp only [rotWeightedMeanCurvCompExpr, RotType.sign_second, ↓reduceIte, reduceCtorEq,
      one_mul, neg_one_mul]
    have hsp2 : 0 < -deriv f u ^ 2 + deriv g u ^ 2 := by simpa [speedFactor_second] using hsp
    have hrd2 : 0 < α ^ 2 * f u ^ 2 + β ^ 2 * g u ^ 2 := by simpa [radiusFactor_second] using hrd
    have hrpow2 : (-deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
        (-deriv f u ^ 2 + deriv g u ^ 2) * Real.sqrt (-deriv f u ^ 2 + deriv g u ^ 2) := by
      simpa [speedFactor_second] using hrpow
    rw [hrpow2, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hsp2.le, Real.sq_sqrt hrd2.le]
    field_simp [hsp2.ne', hrd2.ne']
    ring

/-! ### 3. Symmetric Density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ and Theorem 1 (`(ss16)`–`(s17)`) -/

/-- Parameter tuple `(λ, λ, μ, -μ)` corresponding to density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$. -/
def symmDensityLam (lam mu : ℝ) : Fin 4 → ℝ :=
  ![lam, lam, mu, -mu]

@[simp, grind =] lemma symmDensityLam_zero (lam mu : ℝ) : symmDensityLam lam mu 0 = lam := rfl
@[simp, grind =] lemma symmDensityLam_one (lam mu : ℝ) : symmDensityLam lam mu 1 = lam := rfl
@[simp, grind =] lemma symmDensityLam_two (lam mu : ℝ) : symmDensityLam lam mu 2 = mu := rfl
@[simp, grind =] lemma symmDensityLam_three (lam mu : ℝ) : symmDensityLam lam mu 3 = -mu := rfl

/-- **Repaired equation `(ss16)`**: weighted mean curvature $H_\phi^{\mathcal{S}_i}$ for
symmetric density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$. -/
def rotSymmWeightedMeanCurvExpr (k : RotType) (lam mu α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  |((k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) -
        2 * k.sign * mu * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          deriv f u * g u) *
        (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
      (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
        (2 * k.sign * lam * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * f u * deriv g u +
          k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)))| /
    (2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ))

lemma rotSymmWeightedMeanCurvExpr_def (k : RotType) (lam mu α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotSymmWeightedMeanCurvExpr k lam mu α β f g u =
      |((k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) -
            2 * k.sign * mu * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
              deriv f u * g u) *
            (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
          (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
            (2 * k.sign * lam * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * f u * deriv g u +
              k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)))| /
        (2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) := rfl

/-- **Equation `(ss16)` (repaired for $\mathcal{S}_1$)**: weighted mean curvature of `rotSurface`
with density $e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ is independent of `v` and equals
`rotSymmWeightedMeanCurvExpr`. -/
theorem weightedMeanCurv_rotSurface_symm {k : RotType} {lam mu α β : ℝ}
    {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    weightedMeanCurv (densityExp (symmDensityLam lam mu)) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] =
      rotSymmWeightedMeanCurvExpr k lam mu α β f g u := by
  rw [weightedMeanCurv_rotSurface hreg, rotWeightedMeanCurvExpr, rotSymmWeightedMeanCurvExpr]
  simp only [symmDensityLam_zero, symmDensityLam_one, symmDensityLam_two, symmDensityLam_three,
    sub_self, zero_mul, mul_zero, add_zero, zero_add]
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hrpow : speedFactor k f g u ^ (3 / 2 : ℝ) =
      speedFactor k f g u * Real.sqrt (speedFactor k f g u) :=
    rpow_three_halves_eq_mul_sqrt hsp.le
  set N : ℝ :=
    ((k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) -
        2 * k.sign * mu * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          deriv f u * g u) *
        (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
      (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
        (2 * k.sign * lam * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * f u * deriv g u +
          k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)))
  have hnum_eq :
      ((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          (k.sign * (lam + lam) * f u * deriv g u *
              (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
            k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u)) +
        ((k.sign * (-mu - mu) + (mu + -mu) * cosh (2 * (β * v))) *
            (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) * deriv f u * g u +
          k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u)) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2)) ^ 2 +
        f u ^ 2 * g u ^ 2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
          (α * (mu + -mu) * sinh (2 * (β * v))) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3 = N ^ 2 := by
    dsimp only [N]; ring
  rw [hnum_eq]
  have hden_pos : 0 < 2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) := by
    have hr1 : 0 < k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 := by
      simpa [radiusFactor_def] using hrd
    have hs1 : 0 < -k.sign * deriv f u ^ 2 + deriv g u ^ 2 := by
      simpa [speedFactor_def] using hsp
    exact mul_pos (mul_pos (by norm_num) hr1) (Real.rpow_pos_of_pos hs1 _)
  have hden_sq : 4 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3 =
      (2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 := by
    have hsign_sq : (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) ^ 2 =
        (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 := by
      cases k <;> simp; ring
    have hpow3 : ((-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 =
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3 := by
      have hs1 : 0 ≤ -k.sign * deriv f u ^ 2 + deriv g u ^ 2 := by
        simpa [speedFactor_def] using hsp.le
      have hrp : (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) =
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) *
            Real.sqrt (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) := by
        simpa [speedFactor_def] using hrpow
      rw [hrp, mul_pow, Real.sq_sqrt hs1]; ring
    calc 4 * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 3
        = 4 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) ^ 2 *
            ((-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [hsign_sq, hpow3]
      _ = (2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ)) ^ 2 := by ring
  rw [hden_sq, Real.sqrt_div (sq_nonneg N), Real.sqrt_sq_eq_abs, Real.sqrt_sq hden_pos.le]

/-- **Repaired equation `(s17)`**: weighted minimality ODE for `rotSurface` with density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$. -/
def rotWeightedMinimalODE (k : RotType) (lam mu α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : Prop :=
  ((-2 * k.sign * mu * α ^ 2 * f u ^ 2 + k.sign * β ^ 2) * deriv f u * g u +
      k.sign * α ^ 2 * f u * deriv g u - 2 * β ^ 2 * mu * g u ^ 3 * deriv f u) *
      (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
    (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
      ((-2 * lam * f u * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) -
          k.sign * deriv (deriv f) u) * deriv g u +
        k.sign * deriv f u * deriv (deriv g) u) = 0

lemma rotWeightedMinimalODE_def (k : RotType) (lam mu α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotWeightedMinimalODE k lam mu α β f g u ↔
      ((-2 * k.sign * mu * α ^ 2 * f u ^ 2 + k.sign * β ^ 2) * deriv f u * g u +
          k.sign * α ^ 2 * f u * deriv g u - 2 * β ^ 2 * mu * g u ^ 3 * deriv f u) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
        (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          ((-2 * lam * f u * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) -
              k.sign * deriv (deriv f) u) * deriv g u +
            k.sign * deriv f u * deriv (deriv g) u) = 0 := Iff.rfl

/-- **Theorem 1 (`(s17)`, repaired for $\mathcal{S}_1$)**: `rotSurface` with density
$e^{\lambda(x^2+y^2)+\mu(z^2-t^2)}$ is weighted minimal at `![u, v]` iff
`rotWeightedMinimalODE` holds at `u`. -/
theorem isWeightedMinimalAt_rotSurface_iff {k : RotType} {lam mu α β : ℝ}
    {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    IsWeightedMinimalAt (densityExp (symmDensityLam lam mu)) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] ↔
      rotWeightedMinimalODE k lam mu α β f g u := by
  have hfr := isPseudoOrthonormalFrame_rotFrame (v := v) hreg
  have h1 : minkowski31Inner (rotNormal1 k α β f g ![u, v]) (rotNormal1 k α β f g ![u, v]) = 1 := by
    have := hfr.signedInner_self 2
    rw [← minkowski31Inner_def] at this; cases k <;> simpa using this
  have h2 : minkowski31Inner (rotNormal2 k α β f g ![u, v]) (rotNormal2 k α β f g ![u, v]) = 1 := by
    have := hfr.signedInner_self 3
    rw [← minkowski31Inner_def] at this; cases k <;> simpa using this
  have h12 : minkowski31Inner (rotNormal1 k α β f g ![u, v])
      (rotNormal2 k α β f g ![u, v]) = 0 := by
    have := hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 3)
    rw [← minkowski31Inner_def] at this; exact this
  rw [isWeightedMinimalAt_iff_weightedMeanCurv_eq_zero h1 h2 h12,
    weightedMeanCurv_rotSurface_symm hreg, rotSymmWeightedMeanCurvExpr]
  have hsp : 0 < speedFactor k f g u := hreg.speedFactor_pos
  have hrd : 0 < radiusFactor k α β f g u := hreg.radiusFactor_pos
  have hden_ne : 2 * (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := by
    have hr1 : k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2 ≠ 0 := by
      simpa [radiusFactor_def] using hrd.ne'
    have hs1 : 0 < -k.sign * deriv f u ^ 2 + deriv g u ^ 2 := by
      simpa [speedFactor_def] using hsp
    exact mul_ne_zero (mul_ne_zero (by norm_num) hr1) (Real.rpow_pos_of_pos hs1 _).ne'
  rw [div_eq_zero_iff, or_iff_left hden_ne, abs_eq_zero, rotWeightedMinimalODE]
  have hid :
      ((k.sign * (α ^ 2 * f u * deriv g u + β ^ 2 * g u * deriv f u) -
          2 * k.sign * mu * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
            deriv f u * g u) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
        (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          (2 * k.sign * lam * (deriv f u ^ 2 - k.sign * deriv g u ^ 2) * f u * deriv g u +
            k.sign * (deriv f u * deriv (deriv g) u - deriv (deriv f) u * deriv g u))) =
      ((-2 * k.sign * mu * α ^ 2 * f u ^ 2 + k.sign * β ^ 2) * deriv f u * g u +
          k.sign * α ^ 2 * f u * deriv g u - 2 * β ^ 2 * mu * g u ^ 3 * deriv f u) *
          (deriv f u ^ 2 - k.sign * deriv g u ^ 2) +
        (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) *
          ((-2 * lam * f u * (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) -
              k.sign * deriv (deriv f) u) * deriv g u +
            k.sign * deriv f u * deriv (deriv g) u) := by
    cases k <;> (simp; ring)
  rw [hid]

/-! ### 4. Weighted Gaussian Curvature, Proposition 2, Theorem 6, Corollary 3, and Theorem 7 -/

/-- Weighted Gaussian curvature $K_\phi = K - \Delta_{\mathbb{E}_1^4}\phi$. -/
def weightedGaussCurv (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : ℝ :=
  surfaceGaussCurv X N₁ N₂ p - minkowski31Laplacian φ (X p)

/-- Pointwise weighted flatness $K_\phi = 0$. -/
def IsWeightedFlatAt (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) : Prop :=
  weightedGaussCurv φ X N₁ N₂ p = 0

lemma IsWeightedFlatAt_def (φ : (Fin 4 → ℝ) → ℝ) (X N₁ N₂ : (Fin 2 → ℝ) → Fin 4 → ℝ)
    (p : Fin 2 → ℝ) :
    IsWeightedFlatAt φ X N₁ N₂ p ↔ weightedGaussCurv φ X N₁ N₂ p = 0 := Iff.rfl

/-- **Equation `(s39)`**: closed-form expression for the weighted Gaussian curvature
$K_\phi^{\mathcal{S}_i}$. -/
def rotWeightedGaussCurvExpr (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (-2 * densityDelta lam * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 +
      α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
        (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
      (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
        (β ^ 2 * g u * deriv f u + α ^ 2 * f u * deriv g u) *
        (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u)) /
    ((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2)

lemma rotWeightedGaussCurvExpr_def (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ)
    (f g : ℝ → ℝ) (u : ℝ) :
    rotWeightedGaussCurvExpr k lam α β f g u =
      (-2 * densityDelta lam * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 +
          α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
            (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
          (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
            (β ^ 2 * g u * deriv f u + α ^ 2 * f u * deriv g u) *
            (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u)) /
        ((α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2) := rfl

/-- **Proposition 2 (`(s39)`)**: weighted Gaussian curvature $K_\phi^{\mathcal{S}_i}$ of
`rotSurface` in $\mathbb{E}_1^4$ with density $e^{\phi}$. -/
theorem weightedGaussCurv_rotSurface {k : RotType} {lam : Fin 4 → ℝ} {α β : ℝ}
    {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    weightedGaussCurv (densityExp lam) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] =
      rotWeightedGaussCurvExpr k lam α β f g u := by
  rw [weightedGaussCurv, surfaceGaussCurv_rotSurface hreg, minkowski31Laplacian_densityExp,
    rotGaussCurvExpr_def, rotWeightedGaussCurvExpr]
  have hG_ne : α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2) ≠ 0 := hreg.firstCoeffG_ne_zero
  have hs_ne : -k.sign * deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := by
    simpa [speedFactor_def] using hreg.speedFactor_pos.ne'
  have hD : (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hG_ne) (pow_ne_zero 2 hs_ne)
  rw [div_sub' hD]
  congr 1
  ring

/-- **Equation `(s40)`**: weighted flatness ODE for `rotSurface`. -/
def rotWeightedFlatODE (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) : Prop :=
  -2 * densityDelta lam * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 +
    α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
    (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
      (β ^ 2 * g u * deriv f u + α ^ 2 * f u * deriv g u) *
      (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u) = 0

lemma rotWeightedFlatODE_def (k : RotType) (lam : Fin 4 → ℝ) (α β : ℝ) (f g : ℝ → ℝ) (u : ℝ) :
    rotWeightedFlatODE k lam α β f g u ↔
      -2 * densityDelta lam * (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 +
        α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
        (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
          (β ^ 2 * g u * deriv f u + α ^ 2 * f u * deriv g u) *
          (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u) = 0 := Iff.rfl

/-- **Theorem 6 (`(s40)`)**: `rotSurface` is weighted flat at `![u, v]` iff
`rotWeightedFlatODE` holds at `u`. -/
theorem isWeightedFlatAt_rotSurface_iff {k : RotType} {lam : Fin 4 → ℝ} {α β : ℝ}
    {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u) :
    IsWeightedFlatAt (densityExp lam) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] ↔
      rotWeightedFlatODE k lam α β f g u := by
  rw [IsWeightedFlatAt, weightedGaussCurv_rotSurface hreg, rotWeightedGaussCurvExpr,
    rotWeightedFlatODE]
  have hG_ne : α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2) ≠ 0 := hreg.firstCoeffG_ne_zero
  have hs_ne : -k.sign * deriv f u ^ 2 + deriv g u ^ 2 ≠ 0 := by
    simpa [speedFactor_def] using hreg.speedFactor_pos.ne'
  have hden_ne : (α ^ 2 * f u ^ 2 + k.sign * (β ^ 2 * g u ^ 2)) ^ 2 *
      (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hG_ne) (pow_ne_zero 2 hs_ne)
  rw [div_eq_zero_iff, or_iff_left hden_ne]

/-- **Corollary 3 (`(s41)`)**: when $\delta = \lambda_1 + \lambda_2 + \lambda_3 - \lambda_4 = 0$,
`rotSurface` is weighted flat at `![u, v]` iff `(s41)` holds. -/
theorem isWeightedFlatAt_rotSurface_iff_of_densityDelta_eq_zero {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u)
    (hdelta : densityDelta lam = 0) :
    IsWeightedFlatAt (densityExp lam) (rotSurface k α β f g)
        (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] ↔
      α ^ 2 * β ^ 2 * (g u * deriv f u - f u * deriv g u) ^ 2 *
          (-k.sign * deriv f u ^ 2 + deriv g u ^ 2) +
        (k.sign * (α ^ 2 * f u ^ 2) + β ^ 2 * g u ^ 2) *
          (β ^ 2 * g u * deriv f u + α ^ 2 * f u * deriv g u) *
          (deriv (deriv f) u * deriv g u - deriv f u * deriv (deriv g) u) = 0 := by
  rw [isWeightedFlatAt_rotSurface_iff hreg, rotWeightedFlatODE, hdelta]
  simp

/-- **Theorem 7**: when $\lambda_1 + \lambda_2 + \lambda_3 = \lambda_4$ (`densityDelta lam = 0`)
and `f, g` are linearly dependent (`∃ c, g = c • f` or `∃ c, f = c • g`), `rotSurface` is
weighted flat. -/
theorem isWeightedFlatAt_rotSurface_of_linear_dep {k : RotType} {lam : Fin 4 → ℝ}
    {α β : ℝ} {f g : ℝ → ℝ} {u v : ℝ} (hreg : IsRotRegularAt k α β f g u)
    (hdelta : densityDelta lam = 0)
    (hdep : (∃ c : ℝ, g = fun t ↦ c * f t) ∨ (∃ c : ℝ, f = fun t ↦ c * g t)) :
    IsWeightedFlatAt (densityExp lam) (rotSurface k α β f g)
      (rotNormal1 k α β f g) (rotNormal2 k α β f g) ![u, v] := by
  rw [isWeightedFlatAt_rotSurface_iff_of_densityDelta_eq_zero hreg hdelta]
  rcases hdep with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hd1 : deriv (fun t ↦ c * f t) u = c * deriv f u := deriv_const_mul_field c
    have hd2 : deriv (deriv (fun t ↦ c * f t)) u = c * deriv (deriv f) u := by
      have hfun : deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
        funext fun t ↦ deriv_const_mul_field c
      rw [hfun, deriv_const_mul_field c]
    rw [hd1, hd2]
    ring
  · have hd1 : deriv (fun t ↦ c * g t) u = c * deriv g u := deriv_const_mul_field c
    have hd2 : deriv (deriv (fun t ↦ c * g t)) u = c * deriv (deriv g) u := by
      have hfun : deriv (fun t ↦ c * g t) = fun t ↦ c * deriv g t :=
        funext fun t ↦ deriv_const_mul_field c
      rw [hfun, deriv_const_mul_field c]
    rw [hd1, hd2]
    ring

end

end Papers.arxiv_2305_18237
