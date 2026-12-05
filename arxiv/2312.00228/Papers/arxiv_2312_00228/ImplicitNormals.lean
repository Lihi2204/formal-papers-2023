module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ergun Akleman, Alan Freed, "Multi-Axis and
   Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate
   Gradients of Real Functions", arXiv:2312.00228, https://arxiv.org/abs/2312.00228v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Implicit Surface Unit Normals & Cosine / Gray-Level Error Metrics

This module formalizes Section 5.1 of Akleman and Freed (`arXiv:2312.00228`), covering:

1. **Implicit Surface Unit Normals & Scale Invariance**:
   - `unitNormal`: normalized gradient
     $\vec{\mathbf{n}} = \frac{\nabla F(\mathbf{p})}{\|\nabla F(\mathbf{p})\|}$.
   - `norm_unitNormal` and `unitNormal_const_mul`: unit-norm normalization and invariance under
     multiplication by any positive constant $c > 0$.
   - `circleImplicit0`, `circleImplicit1`, `circleImplicit2`, `circleImplicit3`, and
     `unitNormal_circleImplicit_eq`: exact gradient formulas and exact agreement of the unit
     normal vectors across all four implicit representations of the circle in $\mathbb{R}^2$
     for every $\mathbf{p} \ne 0$, $r > 0$, $a > 0$.
2. **Cosine & Gray-Level Error Metrics**:
   - `cosineError` ($\cos\theta = \langle \vec{\mathbf{n}}_n, \vec{\mathbf{n}}_{gt}\rangle$) and
     `grayLevelError` ($\epsilon = \frac{\cos\theta + 1}{2}$).
   - `grayLevelError_mem_Icc`: bounds $\cos\theta \in [-1, 1]$ and $\epsilon \in [0, 1]$ for unit
     vectors.
   - `grayLevelError_eq_one_iff` and `grayLevelError_eq_zero_iff`: exact characterizations of
     maximum brightness $\epsilon = 1$ ($u = v$) and minimum brightness $\epsilon = 0$ ($u = -v$).

## Main declarations

- `Papers.arxiv_2312_00228.unitNormal`, `Papers.arxiv_2312_00228.norm_unitNormal`,
  `Papers.arxiv_2312_00228.unitNormal_const_mul`
- `Papers.arxiv_2312_00228.circleImplicit0`, `Papers.arxiv_2312_00228.circleImplicit1`,
  `Papers.arxiv_2312_00228.circleImplicit2`, `Papers.arxiv_2312_00228.circleImplicit3`,
  `Papers.arxiv_2312_00228.unitNormal_circleImplicit_eq`
- `Papers.arxiv_2312_00228.cosineError`, `Papers.arxiv_2312_00228.grayLevelError`,
  `Papers.arxiv_2312_00228.grayLevelError_mem_Icc`,
  `Papers.arxiv_2312_00228.grayLevelError_eq_one_iff`,
  `Papers.arxiv_2312_00228.grayLevelError_eq_zero_iff`

## Source correspondence

- `main.tex`:
  - Section 5.1 (lines 367–408): `unitNormal`, `norm_unitNormal`, `unitNormal_const_mul`,
    `circleImplicit0`, `circleImplicit1`, `circleImplicit2`, `circleImplicit3`,
    `unitNormal_circleImplicit_eq`, `cosineError`, `grayLevelError`,
    `grayLevelError_mem_Icc`, `grayLevelError_eq_one_iff`, `grayLevelError_eq_zero_iff`.

## Formalization Notes

- Section 5.1 (`main.tex:380`) prints $F_3(\mathbf{p}) = (x^2 + y^2)^a - r^2 a$ instead of
  $(x^2 + y^2)^a - r^{2a}$; since the additive constant has zero gradient, both expressions share
  the identical gradient and unit normal (`circleImplicit3`, `unitNormal_circleImplicit_eq`).
-/

@[expose] public section

open scoped Gradient RealInnerProductSpace

namespace Papers.arxiv_2312_00228

section ImplicitNormalsAndError

/-- Unit normal vector $\vec{\mathbf{n}} = \frac{\nabla F(\mathbf{p})}{\|\nabla F(\mathbf{p})\|}$
of an implicit function $F : \mathbb{R}^n \to \mathbb{R}$ at $\mathbf{p}$. -/
noncomputable def unitNormal {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖∇ F p‖⁻¹ • ∇ F p

/-- Pointwise evaluation of `unitNormal`. -/
@[simp, grind =]
theorem unitNormal_apply {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    unitNormal F p = ‖∇ F p‖⁻¹ • ∇ F p :=
  rfl

/-- Whenever $\nabla F(\mathbf{p}) \ne 0$, `unitNormal F p` has Euclidean norm $1$. -/
theorem norm_unitNormal {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ F p ≠ 0) :
    ‖unitNormal F p‖ = 1 := by
  rw [unitNormal_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad)]

/-- Positive scale invariance of `unitNormal`: multiplying an implicit function $F$ by any
constant $c > 0$ leaves `unitNormal` unchanged. -/
theorem unitNormal_const_mul {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F p) {c : ℝ} (hc : 0 < c) :
    unitNormal (fun q ↦ c * F q) p = unitNormal F p := by
  have hgrad : ∇ (fun q ↦ c * F q) p = c • ∇ F p := by
    have hf : HasGradientAt (fun q ↦ c * F q) (c • ∇ F p) p := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact HasFDerivAt.const_mul hF.hasGradientAt c
    exact hf.gradient
  rw [unitNormal_apply, unitNormal_apply, hgrad, norm_smul, Real.norm_of_nonneg hc.le,
    mul_inv, ← mul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- First implicit circle representation $F_0(x, y) = x^2 + y^2 - r^2$. -/
def circleImplicit0 (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 - r ^ 2

/-- Second implicit circle representation $F_1(x, y) = (x/r)^2 + (y/r)^2 - 1$. -/
noncomputable def circleImplicit1 (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 / r) ^ 2 + (p 1 / r) ^ 2 - 1

/-- Third implicit circle representation (signed distance) $F_2(x, y) = \sqrt{x^2 + y^2} - r$. -/
noncomputable def circleImplicit2 (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - r

/-- Fourth implicit circle representation $F_3(x, y) = (x^2 + y^2)^a - r^{2a}$. -/
noncomputable def circleImplicit3 (r a : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2) ^ a - r ^ (2 * a)

private lemma norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))).symm

private lemma hasGradientAt_norm_sq_fin2 (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2) ((2 : ℝ) • p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2) =
      fun q ↦ ⟪q, q⟫ := funext fun q ↦ by
    rw [real_inner_self_eq_norm_sq, norm_sq_fin2]
  rw [heq]
  refine (HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq,
    InnerProductSpace.toDual_apply_apply, real_inner_smul_left, real_inner_comm p v]
  ring

/-- Exact gradients and identical unit normals of all four circle implicit functions
$F_0, F_1, F_2, F_3$ at every point $\mathbf{p} \ne 0$ for $r > 0$ and $a > 0$
(Section 5.1, lines 376–389). -/
theorem unitNormal_circleImplicit_eq {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    ∇ (circleImplicit0 r) p = (2 : ℝ) • p ∧
    ∇ (circleImplicit1 r) p = (2 / r ^ 2) • p ∧
    ∇ (circleImplicit2 r) p = ‖p‖⁻¹ • p ∧
    ∇ (circleImplicit3 r a) p = (2 * a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1)) • p ∧
    unitNormal (circleImplicit0 r) p = ‖p‖⁻¹ • p ∧
    unitNormal (circleImplicit1 r) p = ‖p‖⁻¹ • p ∧
    unitNormal (circleImplicit2 r) p = ‖p‖⁻¹ • p ∧
    unitNormal (circleImplicit3 r a) p = ‖p‖⁻¹ • p := by
  have hpnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hpsq : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rw [norm_sq_fin2]
    exact sq_pos_of_pos hpnorm
  have hg0 : ∇ (circleImplicit0 r) p = (2 : ℝ) • p := by
    have h : circleImplicit0 r = fun q ↦ (q 0 ^ 2 + q 1 ^ 2) - r ^ 2 := rfl
    rw [h]
    exact HasGradientAt.gradient (HasFDerivAt.sub_const (r ^ 2) (hasGradientAt_norm_sq_fin2 p))
  have hg1 : ∇ (circleImplicit1 r) p = (2 / r ^ 2) • p := by
    have h : circleImplicit1 r = fun q ↦ (1 / r ^ 2) * (q 0 ^ 2 + q 1 ^ 2) - 1 := by
      ext q
      simp only [circleImplicit1]
      field_simp [hr.ne']
    rw [h]
    have h1 : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / r ^ 2) * (q 0 ^ 2 + q 1 ^ 2) - 1) p =
        (1 / r ^ 2) • ((2 : ℝ) • p) := by
      have hf :
          HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / r ^ 2) * (q 0 ^ 2 + q 1 ^ 2) - 1)
            ((1 / r ^ 2) • ((2 : ℝ) • p)) p := by
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        exact HasFDerivAt.sub_const (1 : ℝ)
          (HasFDerivAt.const_mul (hasGradientAt_norm_sq_fin2 p) (1 / r ^ 2))
      exact hf.gradient
    rw [h1, ← mul_smul]
    congr 1
    ring
  have hg2 : ∇ (circleImplicit2 r) p = ‖p‖⁻¹ • p := by
    have h : circleImplicit2 r = fun q ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - r := rfl
    rw [h]
    have hsqrt := HasFDerivAt.sqrt (hasGradientAt_norm_sq_fin2 p) hpsq.ne'
    have hf : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - r) p =
        (1 / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) • ((2 : ℝ) • p) := by
      have hg : HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (q 0 ^ 2 + q 1 ^ 2) - r)
          ((1 / (2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2))) • ((2 : ℝ) • p)) p := by
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        exact HasFDerivAt.sub_const r hsqrt
      exact hg.gradient
    rw [hf, norm_sq_fin2, Real.sqrt_sq hpnorm.le, ← mul_smul]
    congr 1
    field_simp [hpnorm.ne']
  have hg3 : ∇ (circleImplicit3 r a) p = (2 * a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1)) • p := by
    have h : circleImplicit3 r a = fun q ↦ (q 0 ^ 2 + q 1 ^ 2) ^ a - r ^ (2 * a) := rfl
    rw [h]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1))
        (p 0 ^ 2 + p 1 ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpsq.ne')
    have hcomp : ∇ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 + q 1 ^ 2) ^ a - r ^ (2 * a)) p =
        (a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1)) • ((2 : ℝ) • p) := by
      have hg :
          HasGradientAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 + q 1 ^ 2) ^ a - r ^ (2 * a))
            ((a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1)) • ((2 : ℝ) • p)) p := by
        rw [hasGradientAt_iff_hasFDerivAt, map_smul]
        simpa [Function.comp_def] using HasFDerivAt.sub_const (r ^ (2 * a))
          (hpow.comp_hasFDerivAt p (hasGradientAt_norm_sq_fin2 p))
      exact hg.gradient
    rw [hcomp, ← mul_smul]
    congr 1
    ring
  have hun0 : unitNormal (circleImplicit0 r) p = ‖p‖⁻¹ • p := by
    rw [unitNormal_apply, hg0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      mul_inv, ← mul_smul, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]
  have hun1 : unitNormal (circleImplicit1 r) p = ‖p‖⁻¹ • p := by
    have hc : 0 < 2 / r ^ 2 := div_pos two_pos (sq_pos_of_pos hr)
    rw [unitNormal_apply, hg1, norm_smul, Real.norm_of_nonneg hc.le,
      mul_inv, ← mul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  have hun2 : unitNormal (circleImplicit2 r) p = ‖p‖⁻¹ • p := by
    rw [unitNormal_apply, hg2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpnorm.le),
      inv_mul_cancel₀ hpnorm.ne', inv_one, one_smul]
  have hun3 : unitNormal (circleImplicit3 r a) p = ‖p‖⁻¹ • p := by
    have hc : 0 < 2 * a * (p 0 ^ 2 + p 1 ^ 2) ^ (a - 1) :=
      mul_pos (mul_pos two_pos ha) (Real.rpow_pos_of_pos hpsq _)
    rw [unitNormal_apply, hg3, norm_smul, Real.norm_of_nonneg hc.le,
      mul_inv, ← mul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  exact ⟨hg0, hg1, hg2, hg3, hun0, hun1, hun2, hun3⟩

/-- Directional cosine similarity $\cos\theta = \langle \vec{\mathbf{n}}_n, \vec{\mathbf{n}}_{gt}
\rangle$ between two unit normal vectors (Section 5.1). -/
noncomputable def cosineError {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, v⟫

/-- Pointwise evaluation of `cosineError`. -/
@[simp, grind =]
theorem cosineError_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    cosineError u v = ⟪u, v⟫ :=
  rfl

/-- Gray-level visual error transformation $\epsilon = \frac{\cos\theta + 1}{2}$ mapping
$[-1, 1]$ onto $[0, 1]$ (Section 5.1). -/
noncomputable def grayLevelError {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (cosineError u v + 1) / 2

/-- Pointwise evaluation of `grayLevelError`. -/
@[simp, grind =]
theorem grayLevelError_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    grayLevelError u v = (⟪u, v⟫ + 1) / 2 :=
  rfl

/-- For unit vectors $\|u\| = 1, \|v\| = 1$, `cosineError u v` lies in $[-1, 1]$ and
`grayLevelError u v` lies in $[0, 1]$. -/
theorem grayLevelError_mem_Icc {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    cosineError u v ∈ Set.Icc (-1 : ℝ) 1 ∧ grayLevelError u v ∈ Set.Icc (0 : ℝ) 1 := by
  have habs : |⟪u, v⟫| ≤ 1 := by
    have hcs := abs_real_inner_le_norm u v
    rwa [hu, hv, mul_one] at hcs
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  rw [cosineError_apply, grayLevelError_apply]
  refine ⟨⟨hlo, hhi⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Maximum brightness `grayLevelError u v = 1` characterizes exact unit-normal agreement
$u = v$. -/
theorem grayLevelError_eq_one_iff {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    grayLevelError u v = 1 ↔ u = v := by
  rw [grayLevelError_apply]
  constructor
  · intro h
    have hinner : ⟪u, v⟫ = 1 := by linarith
    have hnorm_sq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, hinner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  · rintro rfl
    have hinner : ⟪u, u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    linarith

/-- Minimum brightness `grayLevelError u v = 0` characterizes opposite unit normals $u = -v$. -/
theorem grayLevelError_eq_zero_iff {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    grayLevelError u v = 0 ↔ u = -v := by
  rw [grayLevelError_apply]
  constructor
  · intro h
    have hinner : ⟪u, v⟫ = -1 := by linarith
    have hnorm_sq : ‖u + v‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, hinner]
      ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  · rintro rfl
    have hinner : ⟪-v, v⟫ = -1 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hv, one_pow]
    linarith

end ImplicitNormalsAndError

end Papers.arxiv_2312_00228

end
