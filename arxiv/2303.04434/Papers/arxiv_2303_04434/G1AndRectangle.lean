module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Optimal $G^1$ Six-Patch Approximation and Spherical Rectangle Patches

This module formalizes the $G^1$ six-patch spherical spline analysis and the rectangular
spherical patch setup for tensor-product quadratic Bézier approximation of the unit sphere
$\mathcal{S} \subset \mathbb{R}^3$.

## Main declarations

* `Papers.«arxiv-2303.04434».vec3Cross`: cross product on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.«arxiv-2303.04434».sixPatchParam` and
  `Papers.«arxiv-2303.04434».isAdmissibleSquareParam_sixPatchParam`: projected half-side length
  $a = \sqrt{3} / 3$ for a six-patch cubic decomposition of $\mathcal{S}$.
* `Papers.«arxiv-2303.04434».patchPartialU` and `Papers.«arxiv-2303.04434».patchPartialV`:
  partial derivatives $\partial \mathbf{p} / \partial u$ and $\partial \mathbf{p} / \partial v$
  of the symmetric spherical square Bézier patch, together with
  `Papers.«arxiv-2303.04434».hasDerivAt_bezierSquarePatch_u`,
  `Papers.«arxiv-2303.04434».hasDerivAt_bezierSquarePatch_v`, and
  `Papers.«arxiv-2303.04434».cornerCrossProduct_sixPatch`.
* `Papers.«arxiv-2303.04434».optimalG1Alpha`, `Papers.«arxiv-2303.04434».optimalG1Alpha_unique`,
  `Papers.«arxiv-2303.04434».optimalG1Beta`, and `Papers.«arxiv-2303.04434».optimalG1Beta_unique`:
  uniqueness of the $G^1$ six-patch parameters $\alpha_G = 3 / 4$ and $\beta_G = 7 \sqrt{3} / 6$.
* `Papers.«arxiv-2303.04434».g1CenterRadialError`, `Papers.«arxiv-2303.04434».g1OneSided`, and
  `Papers.«arxiv-2303.04434».g1CenterRadialError_gt`: center radial error
  $(5\sqrt{3} - 8) / 8 > 1/13$ and global one-sidedness ($f \ge 0$, $g \ge 0$ on $[-1, 1]^2$) of
  the $G^1$ six-patch spline.
* `Papers.«arxiv-2303.04434».IsAdmissibleRectParam`,
  `Papers.«arxiv-2303.04434».isAdmissibleRectParam_iff_lt_min`,
  `Papers.«arxiv-2303.04434».sphericalRectControlPoint`,
  `Papers.«arxiv-2303.04434».bezierRectPatch`,
  `Papers.«arxiv-2303.04434».rectSimplifiedRadialError`, and
  `Papers.«arxiv-2303.04434».IsRectBoundaryMinCandidate`: spherical rectangle control net,
  tensor-product quadratic Bézier patch, simplified radial error, and boundary-minimum system.

## Source correspondence

* Section 4 (`sec:G1_approximation`), Section 5 (`sec:rectangle`, `eq:b_rectangle`,
  `ineq:rectangular`), and Section 6 (`fig:G1_approximant`, one-sidedness of the $G^1$ spline) of
  `arXiv:2303.04434v1`.
* Along the shared edge $u = 1$ in Section 4 (`tensor_sphere.tex:694, 697`), the partial
  derivatives in `optimalG1Beta_unique` are evaluated at $(1, v)$ (rather than $(-1, v)$).
* In Section 5 (`tensor_sphere.tex:761–762, 770–773`), the rectangular error shorthand $f$ is
  formalized consistently as `rectSimplifiedRadialError` ($f_r$).
-/

public section

namespace Papers.arxiv_2303_04434

open scoped Matrix

/-! ### Section 4: Optimal $G^1$ Six-Patch Approximation -/

/-- Cross product of two vectors in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vec3Cross (v w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (v.ofLp ⨯₃ w.ofLp)

@[simp]
lemma vec3Cross_ofLp_zero (v w : EuclideanSpace ℝ (Fin 3)) :
    (vec3Cross v w).ofLp 0 = v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1 := by
  unfold vec3Cross
  rfl

@[simp]
lemma vec3Cross_ofLp_one (v w : EuclideanSpace ℝ (Fin 3)) :
    (vec3Cross v w).ofLp 1 = v.ofLp 2 * w.ofLp 0 - v.ofLp 0 * w.ofLp 2 := by
  unfold vec3Cross
  rfl

@[simp]
lemma vec3Cross_ofLp_two (v w : EuclideanSpace ℝ (Fin 3)) :
    (vec3Cross v w).ofLp 2 = v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0 := by
  unfold vec3Cross
  rfl

lemma vec3Cross_mkVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3Cross (mkVec3 x₁ y₁ z₁) (mkVec3 x₂ y₂ z₂) =
      mkVec3 (y₁ * z₂ - z₁ * y₂) (z₁ * x₂ - x₁ * z₂) (x₁ * y₂ - y₁ * x₂) := by
  ext i
  fin_cases i <;> simp

private lemma mkVec3_eq {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (hx : x₁ = x₂) (hy : y₁ = y₂) (hz : z₁ = z₂) :
    mkVec3 x₁ y₁ z₁ = mkVec3 x₂ y₂ z₂ := by
  rw [hx, hy, hz]

private lemma inner_mkVec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (mkVec3 x₁ y₁ z₁) (mkVec3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma mkVec3_eq_linComb (x y z : ℝ) :
    mkVec3 x y z = x • mkVec3 1 0 0 + y • mkVec3 0 1 0 + z • mkVec3 0 0 1 := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_mkVec3 {fx fy fz : ℝ → ℝ} {fx' fy' fz' t : ℝ}
    (hx : HasDerivAt fx fx' t) (hy : HasDerivAt fy fy' t) (hz : HasDerivAt fz fz' t) :
    HasDerivAt (fun s ↦ mkVec3 (fx s) (fy s) (fz s)) (mkVec3 fx' fy' fz') t := by
  have hfun : (fun s ↦ mkVec3 (fx s) (fy s) (fz s)) =
      fun s ↦ fx s • mkVec3 1 0 0 + fy s • mkVec3 0 1 0 + fz s • mkVec3 0 0 1 := by
    funext s
    exact mkVec3_eq_linComb (fx s) (fy s) (fz s)
  rw [hfun, mkVec3_eq_linComb fx' fy' fz']
  exact ((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)

/-- Projected half-side length `a = √3 / 3` for a six-patch cubic decomposition of `S`. -/
noncomputable def sixPatchParam : ℝ :=
  Real.sqrt 3 / 3

private lemma sixPatchParam_sq : sixPatchParam ^ 2 = 1 / 3 := by
  unfold sixPatchParam
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma one_sub_two_sixPatchParam_sq : 1 - 2 * sixPatchParam ^ 2 = 1 / 3 := by
  linarith [sixPatchParam_sq]

private lemma sqrt_one_sub_two_sixPatchParam_sq :
    Real.sqrt (1 - 2 * sixPatchParam ^ 2) = sixPatchParam := by
  rw [one_sub_two_sixPatchParam_sq]
  unfold sixPatchParam
  have h3 : (1 / 3 : ℝ) = 3 / 3 ^ 2 := by norm_num
  rw [h3, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The six-patch parameter `a = √3 / 3` satisfies `0 < a ≤ √2 / 2`. -/
lemma isAdmissibleSquareParam_sixPatchParam : IsAdmissibleSquareParam sixPatchParam := by
  rw [isAdmissibleSquareParam_iff]
  refine ⟨?_, ?_⟩
  · unfold sixPatchParam
    positivity
  · have h1 : sixPatchParam ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      rw [sixPatchParam_sq, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : 0 ≤ sixPatchParam := by unfold sixPatchParam; positivity
    have h3 : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith

/-- Partial derivative `∂p/∂u(u, v, α, β)` of `bezierSquarePatch` with respect to `u`. -/
noncomputable def patchPartialU (a α β u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (1 - 2 * a ^ 2)
  mkVec3
    (a * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2)
    (a * u * v * (1 - 2 * α))
    (u * (s * (1 + v ^ 2) - 4 * α * s * v ^ 2 - β * (1 - v ^ 2)) / 2)

/-- Partial derivative `∂p/∂v(u, v, α, β)` of `bezierSquarePatch` with respect to `v`. -/
noncomputable def patchPartialV (a α β u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (1 - 2 * a ^ 2)
  mkVec3
    (a * u * v * (1 - 2 * α))
    (a * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2)
    (v * (s * (1 + u ^ 2) - 4 * α * s * u ^ 2 - β * (1 - u ^ 2)) / 2)

/-- Derivative of `u ↦ bezierSquarePatch a α β u v` at `u`. -/
theorem hasDerivAt_bezierSquarePatch_u (a α β u v : ℝ) :
    HasDerivAt (fun t ↦ bezierSquarePatch a α β t v) (patchPartialU a α β u v) u := by
  have hfn : (fun t ↦ bezierSquarePatch a α β t v) = fun t ↦
      mkVec3
        (a * t * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2)
        (a * v * (1 + t ^ 2 + 2 * α * (1 - t ^ 2)) / 2)
        ((Real.sqrt (1 - 2 * a ^ 2) * (1 + t ^ 2) * (1 + v ^ 2)
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - t ^ 2 * v ^ 2)
          + β * (1 - t ^ 2) * (1 - v ^ 2)) / 4) := by
    funext t
    exact bezierSquarePatch_eq_mkVec3 a α β t v
  rw [hfn]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa using hid.fun_pow 2
  have hx : HasDerivAt (fun t ↦ a * t * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2)
      (a * (1 + v ^ 2 + 2 * α * (1 - v ^ 2)) / 2) u := by
    convert ((hid.const_mul a).mul_const (1 + v ^ 2 + 2 * α * (1 - v ^ 2))).div_const 2 using 1
    ring
  have hy : HasDerivAt (fun t ↦ a * v * (1 + t ^ 2 + 2 * α * (1 - t ^ 2)) / 2)
      (a * u * v * (1 - 2 * α)) u := by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).add hsq).add
      (((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul (2 * α))
    convert (h1.const_mul (a * v)).div_const 2 using 1
    ring
  have hz : HasDerivAt (fun t ↦ (Real.sqrt (1 - 2 * a ^ 2) * (1 + t ^ 2) * (1 + v ^ 2)
      + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - t ^ 2 * v ^ 2)
      + β * (1 - t ^ 2) * (1 - v ^ 2)) / 4)
      (u * (Real.sqrt (1 - 2 * a ^ 2) * (1 + v ^ 2)
        - 4 * α * Real.sqrt (1 - 2 * a ^ 2) * v ^ 2 - β * (1 - v ^ 2)) / 2) u := by
    have ht1 := (((hasDerivAt_const u (1 : ℝ)).add hsq).const_mul
      (Real.sqrt (1 - 2 * a ^ 2))).mul_const (1 + v ^ 2)
    have ht2 := ((hasDerivAt_const u (1 : ℝ)).sub (hsq.mul_const (v ^ 2))).const_mul
      (4 * α * Real.sqrt (1 - 2 * a ^ 2))
    have ht3 := (((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul β).mul_const (1 - v ^ 2)
    convert ((ht1.add ht2).add ht3).div_const 4 using 1
    ring
  exact hasDerivAt_mkVec3 hx hy hz

/-- Derivative of `v ↦ bezierSquarePatch a α β u v` at `v`. -/
theorem hasDerivAt_bezierSquarePatch_v (a α β u v : ℝ) :
    HasDerivAt (fun t ↦ bezierSquarePatch a α β u t) (patchPartialV a α β u v) v := by
  have hfn : (fun t ↦ bezierSquarePatch a α β u t) = fun t ↦
      mkVec3
        (a * u * (1 + t ^ 2 + 2 * α * (1 - t ^ 2)) / 2)
        (a * t * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2)
        ((Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) * (1 + t ^ 2)
          + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 2 * t ^ 2)
          + β * (1 - u ^ 2) * (1 - t ^ 2)) / 4) := by
    funext t
    exact bezierSquarePatch_eq_mkVec3 a α β u t
  rw [hfn]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v) v := by
    simpa using hid.fun_pow 2
  have hx : HasDerivAt (fun t ↦ a * u * (1 + t ^ 2 + 2 * α * (1 - t ^ 2)) / 2)
      (a * u * v * (1 - 2 * α)) v := by
    have h1 := ((hasDerivAt_const v (1 : ℝ)).add hsq).add
      (((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul (2 * α))
    convert (h1.const_mul (a * u)).div_const 2 using 1
    ring
  have hy : HasDerivAt (fun t ↦ a * t * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2)
      (a * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) v := by
    convert ((hid.const_mul a).mul_const (1 + u ^ 2 + 2 * α * (1 - u ^ 2))).div_const 2 using 1
    ring
  have hz : HasDerivAt (fun t ↦ (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) * (1 + t ^ 2)
      + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 2 * t ^ 2)
      + β * (1 - u ^ 2) * (1 - t ^ 2)) / 4)
      (v * (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2)
        - 4 * α * Real.sqrt (1 - 2 * a ^ 2) * u ^ 2 - β * (1 - u ^ 2)) / 2) v := by
    have ht1 := ((hasDerivAt_const v (1 : ℝ)).add hsq).const_mul
      (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2))
    have ht2 := ((hasDerivAt_const v (1 : ℝ)).sub (hsq.const_mul (u ^ 2))).const_mul
      (4 * α * Real.sqrt (1 - 2 * a ^ 2))
    have ht3 := ((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul (β * (1 - u ^ 2))
    convert ((ht1.add ht2).add ht3).div_const 4 using 1
    ring
  exact hasDerivAt_mkVec3 hx hy hz

/-- Corner normal cross product `∂p/∂u(-1, -1) × ∂p/∂v(-1, -1)` for `a = √3 / 3`. -/
theorem cornerCrossProduct_sixPatch (α β : ℝ) :
    vec3Cross (patchPartialU sixPatchParam α β (-1) (-1))
      (patchPartialV sixPatchParam α β (-1) (-1)) =
      mkVec3 (2 / 3 * (1 - 2 * α) * α) (2 / 3 * (1 - 2 * α) * α) (4 / 3 * (1 - α) * α) := by
  simp only [patchPartialU, patchPartialV, sqrt_one_sub_two_sixPatchParam_sq, vec3Cross_mkVec3]
  have ha2 : sixPatchParam ^ 2 = 1 / 3 := sixPatchParam_sq
  apply mkVec3_eq
  · calc
      _ = sixPatchParam ^ 2 * (2 * (1 - 2 * α) * α) := by ring
      _ = 2 / 3 * (1 - 2 * α) * α := by rw [ha2]; ring
  · calc
      _ = sixPatchParam ^ 2 * (2 * (1 - 2 * α) * α) := by ring
      _ = 2 / 3 * (1 - 2 * α) * α := by rw [ha2]; ring
  · calc
      _ = sixPatchParam ^ 2 * (4 * (1 - α) * α) := by ring
      _ = 4 / 3 * (1 - α) * α := by rw [ha2]; ring

/-- Optimal $G^1$ six-patch edge parameter `α_G = 3 / 4`. -/
noncomputable def optimalG1Alpha : ℝ := 3 / 4

private lemma sphericalSquareControlPoint_sixPatch_zero_zero (α β : ℝ) :
    sphericalSquareControlPoint sixPatchParam α β 0 0 =
      mkVec3 (-sixPatchParam) (-sixPatchParam) sixPatchParam := by
  rw [sphericalSquareControlPoint_zero_zero, sqrt_one_sub_two_sixPatchParam_sq]

/-- Uniqueness of `α_G = 3 / 4` from corner tangent-plane alignment with the unit sphere. -/
theorem optimalG1Alpha_unique {α β : ℝ} (hα : 0 < α) :
    (∃ c : ℝ, vec3Cross (patchPartialU sixPatchParam α β (-1) (-1))
      (patchPartialV sixPatchParam α β (-1) (-1)) =
      c • sphericalSquareControlPoint sixPatchParam α β 0 0) ↔
      α = optimalG1Alpha := by
  rw [cornerCrossProduct_sixPatch, sphericalSquareControlPoint_sixPatch_zero_zero]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hc
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hc
    simp only [PiLp.smul_apply, smul_eq_mul, mkVec3_ofLp_zero, mkVec3_ofLp_two] at h0 h2
    have hsum : 2 / 3 * α * (3 - 4 * α) = 0 := by linarith
    rcases mul_eq_zero.mp hsum with hzero | hlin
    · linarith
    · unfold optimalG1Alpha
      linarith
  · rintro rfl
    refine ⟨Real.sqrt 3 / 4, ?_⟩
    have ha : sixPatchParam = Real.sqrt 3 / 3 := rfl
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ext i
    fin_cases i <;> simp [optimalG1Alpha, ha] <;> ring_nf <;> rw [h3] <;> norm_num

/-- Optimal $G^1$ six-patch center parameter `β_G = 7 √3 / 6`. -/
noncomputable def optimalG1Beta : ℝ :=
  7 * Real.sqrt 3 / 6

private lemma edgeG1Inner_sixPatch (β v : ℝ) :
    inner ℝ
      (vec3Cross (patchPartialU sixPatchParam optimalG1Alpha β 1 v)
        (patchPartialV sixPatchParam optimalG1Alpha β 1 v))
      (vec3Cross (bezierSquarePatch sixPatchParam optimalG1Alpha β 1 (-1))
        (bezierSquarePatch sixPatchParam optimalG1Alpha β 1 1)) =
      -(Real.sqrt 3 / 18) * (1 - v ^ 2) * (2 * β - 7 * Real.sqrt 3 / 3) := by
  rw [bezierSquarePatch_eq_mkVec3, bezierSquarePatch_eq_mkVec3]
  simp only [patchPartialU, patchPartialV, sqrt_one_sub_two_sixPatchParam_sq,
    vec3Cross_mkVec3, inner_mkVec3, optimalG1Alpha]
  have ha2 : sixPatchParam ^ 2 = 1 / 3 := sixPatchParam_sq
  have ha3 : sixPatchParam ^ 3 = sixPatchParam ^ 2 * sixPatchParam := by ring
  have ha4 : sixPatchParam ^ 4 = (sixPatchParam ^ 2) ^ 2 := by ring
  have ha : sixPatchParam = Real.sqrt 3 / 3 := rfl
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [ha4, ha3, ha2, ha]
  ring_nf
  rw [h3]
  ring

/-- Uniqueness of `β_G = 7 √3 / 6` from edge $G^1$ tangent-plane symmetry along `u = 1`. -/
theorem optimalG1Beta_unique {β : ℝ} :
    (∀ v ∈ Set.Icc (-1 : ℝ) 1,
      inner ℝ
        (vec3Cross (patchPartialU sixPatchParam optimalG1Alpha β 1 v)
          (patchPartialV sixPatchParam optimalG1Alpha β 1 v))
        (vec3Cross (bezierSquarePatch sixPatchParam optimalG1Alpha β 1 (-1))
          (bezierSquarePatch sixPatchParam optimalG1Alpha β 1 1)) = 0) ↔
      β = optimalG1Beta := by
  simp only [edgeG1Inner_sixPatch]
  constructor
  · intro h
    have h0 := h 0 ⟨by norm_num, by norm_num⟩
    have hpos : 0 < Real.sqrt 3 / 18 := by positivity
    have hfac : 2 * β - 7 * Real.sqrt 3 / 3 = 0 := by nlinarith
    unfold optimalG1Beta
    linarith
  · rintro rfl v _
    unfold optimalG1Beta
    ring

private lemma g1SimplifiedRadialError_formula (u v : ℝ) :
    192 * simplifiedRadialError sixPatchParam optimalG1Alpha optimalG1Beta u v =
      8 * ((1 - u ^ 2) - (1 - v ^ 2)) ^ 2
      + 8 * (1 - u ^ 2) * (1 - v ^ 2) * ((1 - u ^ 2) + (1 - v ^ 2))
      + 8 * (1 - u ^ 2) * (1 - v ^ 2)
      + 9 * (1 - u ^ 2) ^ 2 * (1 - v ^ 2) ^ 2 := by
  rw [simplifiedRadialError_eq, sqrt_one_sub_two_sixPatchParam_sq]
  have ha2 : sixPatchParam ^ 2 = 1 / 3 := sixPatchParam_sq
  have ha : sixPatchParam = Real.sqrt 3 / 3 := rfl
  have hβ : optimalG1Beta = 7 / 2 * sixPatchParam := by
    unfold optimalG1Beta
    rw [ha]
    ring
  rw [hβ]
  have h1 : 192 * ((sixPatchParam * u * (1 + v ^ 2 + 2 * optimalG1Alpha * (1 - v ^ 2)) / 2) ^ 2 +
      (sixPatchParam * v * (1 + u ^ 2 + 2 * optimalG1Alpha * (1 - u ^ 2)) / 2) ^ 2 +
      ((sixPatchParam * (1 + u ^ 2) * (1 + v ^ 2) +
        4 * optimalG1Alpha * sixPatchParam * (1 - u ^ 2 * v ^ 2) +
        7 / 2 * sixPatchParam * (1 - u ^ 2) * (1 - v ^ 2)) / 4) ^ 2 - 1) =
      sixPatchParam ^ 2 * (675 - 150 * u ^ 2 + 180 * u ^ 2 * v ^ 2 - 78 * u ^ 2 * v ^ 4 +
        75 * u ^ 4 - 78 * u ^ 4 * v ^ 2 + 27 * u ^ 4 * v ^ 4 - 150 * v ^ 2 + 75 * v ^ 4) - 192 := by
    simp only [optimalG1Alpha]
    ring
  rw [h1, ha2]
  ring

/-- Center radial error `|g(0, 0, α_G, β_G)| = (5 √3 - 8) / 8` of the $G^1$ six-patch spline. -/
theorem g1CenterRadialError :
    |radialError sixPatchParam optimalG1Alpha optimalG1Beta 0 0| = (5 * Real.sqrt 3 - 8) / 8 := by
  have hf : simplifiedRadialError sixPatchParam optimalG1Alpha optimalG1Beta 0 0 = 11 / 64 := by
    have h0 := g1SimplifiedRadialError_formula 0 0
    linarith
  have hsq : ((5 * Real.sqrt 3) / 8) ^ 2 = 11 / 64 + 1 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 ≤ 5 * Real.sqrt 3 / 8 := by positivity
  rw [radialError_eq_sqrt, hf, ← hsq, Real.sqrt_sq hpos]
  have hgt : 0 ≤ (5 * Real.sqrt 3 - 8) / 8 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsub : 5 * Real.sqrt 3 / 8 - 1 = (5 * Real.sqrt 3 - 8) / 8 := by ring
  rw [hsub, abs_of_nonneg hgt]

/-- Global one-sidedness of the $G^1$ six-patch spline: `f ≥ 0` and `g ≥ 0` on `[-1, 1]^2`. -/
theorem g1OneSided :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ simplifiedRadialError sixPatchParam optimalG1Alpha optimalG1Beta u v ∧
        0 ≤ radialError sixPatchParam optimalG1Alpha optimalG1Beta u v := by
  intro u hu v hv
  have hs : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have ht : 0 ≤ 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have h192 := g1SimplifiedRadialError_formula u v
  have hsum : 0 ≤ 8 * ((1 - u ^ 2) - (1 - v ^ 2)) ^ 2
      + 8 * (1 - u ^ 2) * (1 - v ^ 2) * ((1 - u ^ 2) + (1 - v ^ 2))
      + 8 * (1 - u ^ 2) * (1 - v ^ 2)
      + 9 * (1 - u ^ 2) ^ 2 * (1 - v ^ 2) ^ 2 := by positivity
  have hf : 0 ≤ simplifiedRadialError sixPatchParam optimalG1Alpha optimalG1Beta u v := by
    linarith
  refine ⟨hf, ?_⟩
  rw [radialError_eq_sqrt]
  have h1 : (1 : ℝ) ≤
      Real.sqrt (simplifiedRadialError sixPatchParam optimalG1Alpha optimalG1Beta u v + 1) :=
    Real.one_le_sqrt.mpr (by linarith)
  linarith

/-- Lower bound `1 / 13 < (5 √3 - 8) / 8` on the $G^1$ six-patch radial error. -/
theorem g1CenterRadialError_gt : 1 / 13 < (5 * Real.sqrt 3 - 8) / 8 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-! ### Section 5: Rectangular Case -/

/-- Admissibility condition `0 < b < a` and `a^2 + b^2 < 1` for a spherical rectangle with
projected side lengths `2a` and `2b`. -/
def IsAdmissibleRectParam (a b : ℝ) : Prop :=
  0 < b ∧ b < a ∧ a ^ 2 + b ^ 2 < 1

lemma IsAdmissibleRectParam.pos_b {a b : ℝ} (hab : IsAdmissibleRectParam a b) : 0 < b := hab.1

lemma IsAdmissibleRectParam.b_lt_a {a b : ℝ} (hab : IsAdmissibleRectParam a b) : b < a := hab.2.1

lemma IsAdmissibleRectParam.pos_a {a b : ℝ} (hab : IsAdmissibleRectParam a b) : 0 < a :=
  lt_trans hab.1 hab.2.1

lemma IsAdmissibleRectParam.sq_add_sq_lt_one {a b : ℝ} (hab : IsAdmissibleRectParam a b) :
    a ^ 2 + b ^ 2 < 1 := hab.2.2

lemma IsAdmissibleRectParam.one_sub_sq_sub_sq_pos {a b : ℝ} (hab : IsAdmissibleRectParam a b) :
    0 < 1 - a ^ 2 - b ^ 2 := by
  linarith [hab.2.2]

lemma IsAdmissibleRectParam.one_sub_sq_sub_sq_nonneg {a b : ℝ} (hab : IsAdmissibleRectParam a b) :
    0 ≤ 1 - a ^ 2 - b ^ 2 :=
  le_of_lt hab.one_sub_sq_sub_sq_pos

/-- Equivalence of `IsAdmissibleRectParam a b` with `0 < b < min a (√(1 - a^2))`. -/
theorem isAdmissibleRectParam_iff_lt_min (a b : ℝ) :
    IsAdmissibleRectParam a b ↔ 0 < b ∧ b < min a (Real.sqrt (1 - a ^ 2)) := by
  unfold IsAdmissibleRectParam
  rw [lt_min_iff]
  constructor
  · rintro ⟨hb, hba, hab⟩
    refine ⟨hb, hba, ?_⟩
    have hsq : b ^ 2 < 1 - a ^ 2 := by linarith
    have hpos : 0 ≤ 1 - a ^ 2 := by nlinarith
    have hr := Real.sqrt_lt_sqrt (sq_nonneg b) hsq
    rwa [Real.sqrt_sq (le_of_lt hb)] at hr
  · rintro ⟨hb, hba, hbr⟩
    refine ⟨hb, hba, ?_⟩
    have hrpos : 0 < Real.sqrt (1 - a ^ 2) := lt_trans hb hbr
    have hpos : 0 < 1 - a ^ 2 := Real.sqrt_pos.mp hrpos
    have hsq : b ^ 2 < Real.sqrt (1 - a ^ 2) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_of_lt hpos)] at hsq
    linarith

/-- Symmetric `3 × 3` Bézier control net `c_{ij}(a, b, α₁, α₂, β) ∈ ℝ³` for a spherical
rectangle with projected half-sides `a`, `b`, edge parameters `α₁, α₂`, and center `β`. -/
noncomputable def sphericalRectControlPoint (a b α₁ α₂ β : ℝ) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := Real.sqrt (1 - a ^ 2 - b ^ 2)
  match i.1, j.1 with
  | 0, 0 => mkVec3 (-a) (-b) s
  | 2, 0 => mkVec3 a (-b) s
  | 0, 2 => mkVec3 (-a) b s
  | 2, 2 => mkVec3 a b s
  | 1, 0 => mkVec3 0 (-2 * b * α₁) (2 * α₁ * s)
  | 0, 1 => mkVec3 (-2 * a * α₂) 0 (2 * α₂ * s)
  | 2, 1 => mkVec3 (2 * a * α₂) 0 (2 * α₂ * s)
  | 1, 2 => mkVec3 0 (2 * b * α₁) (2 * α₁ * s)
  | _, _ => mkVec3 0 0 β

/-- The tensor-product quadratic Bézier patch `p_r(u, v, α₁, α₂, β)` for a spherical rectangle. -/
noncomputable def bezierRectPatch (a b α₁ α₂ β u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (bernsteinQuad i u * bernsteinQuad j v) • sphericalRectControlPoint a b α₁ α₂ β i j

/-- Explicit Cartesian coordinates of `bezierRectPatch a b α₁ α₂ β u v`. -/
lemma bezierRectPatch_eq_mkVec3 (a b α₁ α₂ β u v : ℝ) :
    bezierRectPatch a b α₁ α₂ β u v =
      mkVec3
        (a * u * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2)
        (b * v * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2)
        ((Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 + v ^ 2)
          + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2) * (1 + v ^ 2)
          + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 - v ^ 2)
          + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4) := by
  ext k
  fin_cases k <;>
    simp [bezierRectPatch, sphericalRectControlPoint, Fin.sum_univ_three] <;>
    ring

/-- The rectangular Bézier patch interpolates the four vertices of the spherical rectangle
at `(±1, ±1)`. -/
theorem bezierRectPatch_corner_mem_unitSphere {a b α₁ α₂ β : ℝ}
    (hab : IsAdmissibleRectParam a b) {u v : ℝ}
    (hu : u = -1 ∨ u = 1) (hv : v = -1 ∨ v = 1) :
    bezierRectPatch a b α₁ α₂ β u v ∈ unitSphere := by
  rw [bezierRectPatch_eq_mkVec3, mkVec3_mem_unitSphere_iff]
  have hs : Real.sqrt (1 - a ^ 2 - b ^ 2) ^ 2 = 1 - a ^ 2 - b ^ 2 :=
    Real.sq_sqrt hab.one_sub_sq_sub_sq_nonneg
  ring_nf at hs
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    · norm_num
      ring_nf
      linarith

/-- Specialization of `bezierRectPatch` to the square case `b = a`, `α₁ = α₂ = α`. -/
theorem bezierRectPatch_eq_square (a α β u v : ℝ) :
    bezierRectPatch a a α α β u v = bezierSquarePatch a α β u v := by
  rw [bezierRectPatch_eq_mkVec3, bezierSquarePatch_eq_mkVec3]
  have hs : 1 - a ^ 2 - a ^ 2 = 1 - 2 * a ^ 2 := by ring
  rw [hs]
  apply mkVec3_eq <;> ring

/-- Simplified radial error `f_r(u, v, α₁, α₂, β) = ‖p_r(u, v, α₁, α₂, β)‖^2 - 1`. -/
noncomputable def rectSimplifiedRadialError (a b α₁ α₂ β u v : ℝ) : ℝ :=
  ‖bezierRectPatch a b α₁ α₂ β u v‖ ^ 2 - 1

lemma rectSimplifiedRadialError_eq (a b α₁ α₂ β u v : ℝ) :
    rectSimplifiedRadialError a b α₁ α₂ β u v =
      (a * u * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2) ^ 2
      + (b * v * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 + v ^ 2)
          + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2) * (1 + v ^ 2)
          + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 - v ^ 2)
          + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4) ^ 2 - 1 := by
  rw [rectSimplifiedRadialError, bezierRectPatch_eq_mkVec3, norm_sq_mkVec3]

/-- Evenness of `rectSimplifiedRadialError` in `u`. -/
theorem rectSimplifiedRadialError_neg_left (a b α₁ α₂ β u v : ℝ) :
    rectSimplifiedRadialError a b α₁ α₂ β (-u) v = rectSimplifiedRadialError a b α₁ α₂ β u v := by
  simp only [rectSimplifiedRadialError_eq]
  ring

/-- Evenness of `rectSimplifiedRadialError` in `v`. -/
theorem rectSimplifiedRadialError_neg_right (a b α₁ α₂ β u v : ℝ) :
    rectSimplifiedRadialError a b α₁ α₂ β u (-v) = rectSimplifiedRadialError a b α₁ α₂ β u v := by
  simp only [rectSimplifiedRadialError_eq]
  ring

/-- Partial derivative `∂f_r/∂u(u, v, α₁, α₂, β)` of `rectSimplifiedRadialError`. -/
noncomputable def rectSimplifiedRadialErrorPartialU (a b α₁ α₂ β u v : ℝ) : ℝ :=
  let s := Real.sqrt (1 - a ^ 2 - b ^ 2)
  let x := a * u * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2
  let y := b * v * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2
  let z := (s * (1 + u ^ 2) * (1 + v ^ 2) + 2 * α₁ * s * (1 - u ^ 2) * (1 + v ^ 2)
    + 2 * α₂ * s * (1 + u ^ 2) * (1 - v ^ 2) + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4
  let dx := a * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2
  let dy := b * u * v * (1 - 2 * α₁)
  let dz := u * (s * (1 + v ^ 2) - 2 * α₁ * s * (1 + v ^ 2)
    + 2 * α₂ * s * (1 - v ^ 2) - β * (1 - v ^ 2)) / 2
  2 * (x * dx + y * dy + z * dz)

/-- Partial derivative `∂f_r/∂v(u, v, α₁, α₂, β)` of `rectSimplifiedRadialError`. -/
noncomputable def rectSimplifiedRadialErrorPartialV (a b α₁ α₂ β u v : ℝ) : ℝ :=
  let s := Real.sqrt (1 - a ^ 2 - b ^ 2)
  let x := a * u * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2
  let y := b * v * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2
  let z := (s * (1 + u ^ 2) * (1 + v ^ 2) + 2 * α₁ * s * (1 - u ^ 2) * (1 + v ^ 2)
    + 2 * α₂ * s * (1 + u ^ 2) * (1 - v ^ 2) + β * (1 - u ^ 2) * (1 - v ^ 2)) / 4
  let dx := a * u * v * (1 - 2 * α₂)
  let dy := b * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2
  let dz := v * (s * (1 + u ^ 2) + 2 * α₁ * s * (1 - u ^ 2)
    - 2 * α₂ * s * (1 + u ^ 2) - β * (1 - u ^ 2)) / 2
  2 * (x * dx + y * dy + z * dz)

/-- Derivative of `u ↦ rectSimplifiedRadialError a b α₁ α₂ β u v` at `u`. -/
theorem hasDerivAt_rectSimplifiedRadialError_u (a b α₁ α₂ β u v : ℝ) :
    HasDerivAt (fun t ↦ rectSimplifiedRadialError a b α₁ α₂ β t v)
      (rectSimplifiedRadialErrorPartialU a b α₁ α₂ β u v) u := by
  have hfn : (fun t ↦ rectSimplifiedRadialError a b α₁ α₂ β t v) = fun t ↦
      (a * t * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2) ^ 2
      + (b * v * (1 + t ^ 2 + 2 * α₁ * (1 - t ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + t ^ 2) * (1 + v ^ 2)
          + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - t ^ 2) * (1 + v ^ 2)
          + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + t ^ 2) * (1 - v ^ 2)
          + β * (1 - t ^ 2) * (1 - v ^ 2)) / 4) ^ 2 - 1 := by
    funext t
    exact rectSimplifiedRadialError_eq a b α₁ α₂ β t v
  rw [hfn]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 u := hasDerivAt_id u
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by simpa using hid.fun_pow 2
  have hx : HasDerivAt (fun t ↦ a * t * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2)
      (a * (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2)) / 2) u := by
    convert ((hid.const_mul a).mul_const (1 + v ^ 2 + 2 * α₂ * (1 - v ^ 2))).div_const 2 using 1
    ring
  have hy : HasDerivAt (fun t ↦ b * v * (1 + t ^ 2 + 2 * α₁ * (1 - t ^ 2)) / 2)
      (b * u * v * (1 - 2 * α₁)) u := by
    have h1 := ((hasDerivAt_const u (1 : ℝ)).add hsq).add
      (((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul (2 * α₁))
    convert (h1.const_mul (b * v)).div_const 2 using 1
    ring
  have hz : HasDerivAt (fun t ↦ (Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + t ^ 2) * (1 + v ^ 2)
      + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - t ^ 2) * (1 + v ^ 2)
      + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + t ^ 2) * (1 - v ^ 2)
      + β * (1 - t ^ 2) * (1 - v ^ 2)) / 4)
      (u * (Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + v ^ 2)
        - 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + v ^ 2)
        + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - v ^ 2) - β * (1 - v ^ 2)) / 2) u := by
    have ht1 := (((hasDerivAt_const u (1 : ℝ)).add hsq).const_mul
      (Real.sqrt (1 - a ^ 2 - b ^ 2))).mul_const (1 + v ^ 2)
    have ht2 := (((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul
      (2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2))).mul_const (1 + v ^ 2)
    have ht3 := (((hasDerivAt_const u (1 : ℝ)).add hsq).const_mul
      (2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2))).mul_const (1 - v ^ 2)
    have ht4 := (((hasDerivAt_const u (1 : ℝ)).sub hsq).const_mul β).mul_const (1 - v ^ 2)
    convert (((ht1.add ht2).add ht3).add ht4).div_const 4 using 1
    ring
  convert (((hx.fun_pow 2).add (hy.fun_pow 2)).add (hz.fun_pow 2)).sub_const (1 : ℝ) using 1
  unfold rectSimplifiedRadialErrorPartialU
  ring

/-- Derivative of `v ↦ rectSimplifiedRadialError a b α₁ α₂ β u v` at `v`. -/
theorem hasDerivAt_rectSimplifiedRadialError_v (a b α₁ α₂ β u v : ℝ) :
    HasDerivAt (fun t ↦ rectSimplifiedRadialError a b α₁ α₂ β u t)
      (rectSimplifiedRadialErrorPartialV a b α₁ α₂ β u v) v := by
  have hfn : (fun t ↦ rectSimplifiedRadialError a b α₁ α₂ β u t) = fun t ↦
      (a * u * (1 + t ^ 2 + 2 * α₂ * (1 - t ^ 2)) / 2) ^ 2
      + (b * t * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2) ^ 2
      + ((Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 + t ^ 2)
          + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2) * (1 + t ^ 2)
          + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 - t ^ 2)
          + β * (1 - u ^ 2) * (1 - t ^ 2)) / 4) ^ 2 - 1 := by
    funext t
    exact rectSimplifiedRadialError_eq a b α₁ α₂ β u t
  rw [hfn]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 v := hasDerivAt_id v
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v) v := by simpa using hid.fun_pow 2
  have hx : HasDerivAt (fun t ↦ a * u * (1 + t ^ 2 + 2 * α₂ * (1 - t ^ 2)) / 2)
      (a * u * v * (1 - 2 * α₂)) v := by
    have h1 := ((hasDerivAt_const v (1 : ℝ)).add hsq).add
      (((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul (2 * α₂))
    convert (h1.const_mul (a * u)).div_const 2 using 1
    ring
  have hy : HasDerivAt (fun t ↦ b * t * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2)
      (b * (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2)) / 2) v := by
    convert ((hid.const_mul b).mul_const (1 + u ^ 2 + 2 * α₁ * (1 - u ^ 2))).div_const 2 using 1
    ring
  have hz : HasDerivAt (fun t ↦ (Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 + t ^ 2)
      + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2) * (1 + t ^ 2)
      + 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) * (1 - t ^ 2)
      + β * (1 - u ^ 2) * (1 - t ^ 2)) / 4)
      (v * (Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2)
        + 2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2)
        - 2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2) - β * (1 - u ^ 2)) / 2) v := by
    have ht1 := ((hasDerivAt_const v (1 : ℝ)).add hsq).const_mul
      (Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2))
    have ht2 := ((hasDerivAt_const v (1 : ℝ)).add hsq).const_mul
      (2 * α₁ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 - u ^ 2))
    have ht3 := ((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul
      (2 * α₂ * Real.sqrt (1 - a ^ 2 - b ^ 2) * (1 + u ^ 2))
    have ht4 := ((hasDerivAt_const v (1 : ℝ)).sub hsq).const_mul (β * (1 - u ^ 2))
    convert (((ht1.add ht2).add ht3).add ht4).div_const 4 using 1
    ring
  convert (((hx.fun_pow 2).add (hy.fun_pow 2)).add (hz.fun_pow 2)).sub_const (1 : ℝ) using 1
  unfold rectSimplifiedRadialErrorPartialV
  ring

/-- Nonlinear boundary-minimum candidate system (`\eqref{ineq:rectangular}`) for a spherical
rectangle patch: `(u₀, -1)` with `u₀ ∈ (-1, 0)` is a stationary point of `u ↦ f_r(u, -1)`
with `∂f_r/∂v(u₀, -1) ≥ 0`, `f_r(0, -1) ≥ f_r(0, 0)`, and `f_r(0, -1) ≥ f_r(-1, 0)`. -/
def IsRectBoundaryMinCandidate (a b α₁ α₂ β : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < β ∧
    ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 0,
      rectSimplifiedRadialErrorPartialU a b α₁ α₂ β u₀ (-1) = 0 ∧
      0 ≤ rectSimplifiedRadialErrorPartialV a b α₁ α₂ β u₀ (-1) ∧
      rectSimplifiedRadialError a b α₁ α₂ β 0 0 ≤ rectSimplifiedRadialError a b α₁ α₂ β 0 (-1) ∧
      rectSimplifiedRadialError a b α₁ α₂ β (-1) 0 ≤ rectSimplifiedRadialError a b α₁ α₂ β 0 (-1)

/-- Equality threshold system defining `(b_a, α_a, β_a)` at the onset of boundary minima. -/
def IsRectBoundaryMinThreshold (a b α₁ α₂ β : ℝ) : Prop :=
  0 < α₁ ∧ 0 < α₂ ∧ 0 < β ∧
    ∃ u₀ ∈ Set.Ioo (-1 : ℝ) 0,
      rectSimplifiedRadialErrorPartialU a b α₁ α₂ β u₀ (-1) = 0 ∧
      rectSimplifiedRadialErrorPartialV a b α₁ α₂ β u₀ (-1) = 0 ∧
      rectSimplifiedRadialError a b α₁ α₂ β 0 (-1) = rectSimplifiedRadialError a b α₁ α₂ β 0 0 ∧
      rectSimplifiedRadialError a b α₁ α₂ β 0 (-1) = rectSimplifiedRadialError a b α₁ α₂ β (-1) 0

/-- Every threshold solution of the boundary-minimum equality system satisfies the
inequality system `IsRectBoundaryMinCandidate`. -/
lemma IsRectBoundaryMinThreshold.toCandidate {a b α₁ α₂ β : ℝ}
    (h : IsRectBoundaryMinThreshold a b α₁ α₂ β) :
    IsRectBoundaryMinCandidate a b α₁ α₂ β := by
  rcases h with ⟨h1, h2, h3, u₀, hu₀, hdu, hdv, h00, hm10⟩
  exact ⟨h1, h2, h3, u₀, hu₀, hdu, le_of_eq hdv.symm, le_of_eq h00.symm, le_of_eq hm10.symm⟩

/-- Admissibility check for the Figure 3 parameters `a = 3 / 4` and `b = 1 / 5`. -/
theorem isAdmissibleRectParam_fig3 : IsAdmissibleRectParam (3 / 4) (1 / 5) := by
  unfold IsAdmissibleRectParam
  norm_num

end Papers.arxiv_2303_04434
