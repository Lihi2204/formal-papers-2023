module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomi Saleva, Jukka Tuomela, "A Method for
   Finding Exact Solutions to the 2D and 3D Euler-Boussinesq Equations in Lagrangian
   Coordinates", arXiv:2309.09692, https://arxiv.org/abs/2309.09692v1, DOI:
   https://doi.org/10.1007/s00021-023-00835-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2309_09692.Defs
public import Papers.arxiv_2309_09692.ThreeDimM3

/-!
# Three-Dimensional Exact Solutions: Case $m = 5$ and $m = 7$ Extensions (Section 5.2)

This module formalizes Section 5.2 ($m = 5$ lifted families, columnar elliptic/hyperbolic/
parabolic families Eqs. (5.3)--(5.5), and $m = 7$ columnar extensions) of Tomi Saleva and
Jukka Tuomela, *A Method for Finding Exact Solutions to the 2D and 3D Euler--Boussinesq
Equations in Lagrangian Coordinates* (`arXiv:2309.09692v1`).
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

private lemma crossProduct_apply_zero (u v : Fin 3 → ℝ) :
    crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private lemma crossProduct_apply_one (u v : Fin 3 → ℝ) :
    crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private lemma crossProduct_apply_two (u v : Fin 3 → ℝ) :
    crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-! ### Section 5.2: Case $n = 3, m = 5$ and $m = 7$ Columnar Extensions (`main.tex:806-907`) -/

/-! #### Lifted $3\times 5$ families with $\rho = r(z_3)$ (`main.tex:810-840`) -/

/-- First $3\times 5$ matrix family from `main.tex:811-815` (anti-CR case lifted from
`[toju2, Section 5.1]`). -/
noncomputable def matrix3D5Toju1 (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  let s := Real.sqrt (deriv θ t)
  Matrix.of ![![Real.cos (θ t) / s, -Real.sin (θ t) / s, 0, Real.cos (θ t) / s, Real.sin (θ t) / s],
    ![Real.sin (θ t) / s, Real.cos (θ t) / s, 0, -Real.sin (θ t) / s, Real.cos (θ t) / s],
    ![0, 0, deriv θ t, 0, 0]]

lemma matrix3D5Toju1_def (θ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Toju1 θ t =
      let s := Real.sqrt (deriv θ t)
      Matrix.of ![![Real.cos (θ t) / s, -Real.sin (θ t) / s, 0,
          Real.cos (θ t) / s, Real.sin (θ t) / s],
        ![Real.sin (θ t) / s, Real.cos (θ t) / s, 0,
          -Real.sin (θ t) / s, Real.cos (θ t) / s],
        ![0, 0, deriv θ t, 0, 0]] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = 1 - (f^1_{100})^2 - (f^1_{010})^2$ for
`matrix3D5Toju1` when $(f^1, f^2)$ is an anti-CR pair with respect to $(z_1, z_2)$
(`main.tex:817`). -/
theorem separatedDet3D_matrix3D5Toju1 (D : Set (Fin 3 → ℝ)) (θ : ℝ → ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : z ∈ D) (hcr : IsAntiCRPair3D D f₁ f₂) (hθ' : 0 < deriv θ t) :
    separatedDet3D (matrix3D5Toju1 θ) (spatialVec3D5 f₁ f₂) z t =
      1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) := by
  rcases (isAntiCRPair3D_iff D f₁ f₂).mp hcr z hz with ⟨hcr1, hcr2⟩
  have hs_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ'
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ')
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Toju1_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5_def, spatialGrad_apply, partialDeriv_id_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  field_simp [hs_ne]; rw [hsq]
  linear_combination
    deriv θ t * (1 + (partialDeriv 0 (fun w ↦ f₁ w) z * partialDeriv 1 (fun w ↦ f₂ w) z -
      partialDeriv 1 (fun w ↦ f₁ w) z * partialDeriv 0 (fun w ↦ f₂ w) z)) *
      Real.cos_sq_add_sin_sq (θ t) +
    deriv θ t * (partialDeriv 0 (fun w ↦ f₁ w) z +
      (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2)) * hcr1 +
    deriv θ t * (partialDeriv 1 (fun w ↦ f₁ w) z -
      2 * Real.sin (θ t) * Real.cos (θ t)) * hcr2

/-- For $\rho(z) = r(z_3)$, the buoyancy cross-product term $\nabla \rho \times \nabla \varphi_3$
vanishes for `matrix3D5Toju1` (`main.tex:819`). -/
theorem buoyancyCross_matrix3D5Toju1_eq_zero (θ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hr : DifferentiableAt ℝ r (z 2)) :
    crossProduct (spatialGrad (fun w : Fin 3 → ℝ ↦ r (w 2)) z)
      (spatialGrad (fun w ↦ separatedFlow (matrix3D5Toju1 θ) (spatialVec3D5 f₁ f₂) w t 2) z) =
      0 := by
  have hflow2 : (fun w ↦ separatedFlow (matrix3D5Toju1 θ) (spatialVec3D5 f₁ f₂) w t 2) =
      fun w : Fin 3 → ℝ ↦ deriv θ t * w 2 := by
    ext w; simp [separatedFlow_apply, Fin.sum_univ_five, matrix3D5Toju1_def, spatialVec3D5_def]
  rw [hflow2, spatialGrad_comp_coord 2 hr,
    spatialGrad_const_mul (deriv θ t) (differentiableAt_pi.mp differentiableAt_id 2),
    spatialGrad_coord]
  ext c; fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
        crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
        Pi.smul_apply, stdBasisVec_apply, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring

/-- Cauchy invariant evaluation and time-independence for `matrix3D5Toju1` with $\rho(z) = r(z_3)$
(`main.tex:811-819`): $Q_{01} = 2$, $Q_{34} = -2$, and all other column Wronskians vanish. -/
theorem separatedCauchy3D_matrix3D5Toju1_eq (θ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (y : Fin 5 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ : DifferentiableAt ℝ θ t) (hθ' : DifferentiableAt ℝ (deriv θ) t)
    (hθ_pos : 0 < deriv θ t) (hr : DifferentiableAt ℝ r (z 2))
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₃ : y 3 t = 0) (hy₄ : y 4 t = 0) :
    separatedCauchy3D (matrix3D5Toju1 θ) (spatialVec3D5 f₁ f₂) (fun w ↦ r (w 2)) y z t =
      (2 : ℝ) • spatialCrossGrad (spatialVec3D5 f₁ f₂) 0 1 z -
        (2 : ℝ) • spatialCrossGrad (spatialVec3D5 f₁ f₂) 3 4 z := by
  have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) t :=
    hθ'.sqrt (ne_of_gt hθ_pos)
  have hg_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ_pos
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ_pos)
  have hneg_d :
      deriv (fun τ ↦ -Real.sin (θ τ) / Real.sqrt (deriv θ τ)) t =
        -deriv (fun τ ↦ Real.sin (θ τ) / Real.sqrt (deriv θ τ)) t := by
    have h : (fun τ ↦ -Real.sin (θ τ) / Real.sqrt (deriv θ τ)) =
        -(fun τ ↦ Real.sin (θ τ) / Real.sqrt (deriv θ τ)) := by ext τ; simp [neg_div]
    rw [h, deriv.neg]
  have hw := wronskian_div_scale (fun τ ↦ Real.sqrt (deriv θ τ))
    (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.sin (θ τ)) t
    hg hθ.cos hθ.sin hg_ne
  have hnum : deriv (fun τ ↦ Real.cos (θ τ)) t * Real.sin (θ t) -
      deriv (fun τ ↦ Real.sin (θ τ)) t * Real.cos (θ t) = -deriv θ t := by
    rw [hθ.hasDerivAt.cos.deriv, hθ.hasDerivAt.sin.deriv]
    linear_combination -deriv θ t * Real.cos_sq_add_sin_sq (θ t)
  rw [hnum, hsq, neg_div, div_self (ne_of_gt hθ_pos)] at hw
  have hcross2 : crossProduct (spatialGrad (fun w : Fin 3 → ℝ ↦ r (w 2)) z)
      (spatialGrad (fun w ↦ spatialVec3D5 f₁ f₂ w 2) z) = 0 := by
    rw [spatialGrad_comp_coord 2 hr]; ext c; fin_cases c <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
          crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
          Pi.smul_apply, stdBasisVec_apply, spatialVec3D5_def, Matrix.cons_val,
          spatialGrad_apply, partialDeriv_id_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
          Fin.reduceEq]; ring
  rw [separatedCauchy3D_fin_five_eq, hcross2, hy₀, hy₁, hy₃, hy₄]; ext c
  simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
    matrix3D5Toju1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, deriv_const, hneg_d, zero_smul, smul_zero,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  linear_combination
    (2 * spatialCrossGrad (spatialVec3D5 f₁ f₂) 3 4 z c -
      2 * spatialCrossGrad (spatialVec3D5 f₁ f₂) 0 1 z c) * hw

/-- Second $3\times 5$ matrix family from `main.tex:821-825` (hyperbolic case lifted from
`[toju2, Section 5]`). -/
noncomputable def matrix3D5Toju2 (b ℓ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![b t, 0, 0, 0, b t * ℓ t], ![0, b t * ℓ t, 0, b t, 0],
    ![0, 0, 1 / ((b t) ^ 2 * ℓ t), 0, 0]]

lemma matrix3D5Toju2_def (b ℓ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Toju2 b ℓ t =
      Matrix.of ![![b t, 0, 0, 0, b t * ℓ t], ![0, b t * ℓ t, 0, b t, 0],
        ![0, 0, 1 / ((b t) ^ 2 * ℓ t), 0, 0]] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = 1 - f^1_{100} f^2_{010}$ for `matrix3D5Toju2`
when $f^1 = f^1(z_1, z_3)$ and $f^2 = f^2(z_2, z_3)$ (`main.tex:826-827`). -/
theorem separatedDet3D_matrix3D5Toju2 (b ℓ : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hb : b t ≠ 0) (hℓ : ℓ t ≠ 0)
    (hf₁ : partialDeriv 1 f₁ z = 0) (hf₂ : partialDeriv 0 f₂ z = 0) :
    separatedDet3D (matrix3D5Toju2 b ℓ) (spatialVec3D5 f₁ f₂) z t =
      1 - partialDeriv 0 f₁ z * partialDeriv 1 f₂ z := by
  have hprod : (b t) ^ 2 * ℓ t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hb) hℓ
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Toju2_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5_def, spatialGrad_apply, partialDeriv_id_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, hf₁, hf₂]
  field_simp [hprod]; ring

/-- Cauchy invariant evaluation and time-independence for `matrix3D5Toju2` when
$b(t)^2 \ell'(t) = 1$ and $\rho(z) = r(z_3)$ (`main.tex:829, 839`). -/
theorem separatedCauchy3D_matrix3D5Toju2_eq (b ℓ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (y : Fin 5 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hb : DifferentiableAt ℝ b t) (hℓ : DifferentiableAt ℝ ℓ t) (hr : DifferentiableAt ℝ r (z 2))
    (hode : (b t) ^ 2 * deriv ℓ t = 1)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₃ : y 3 t = 0) (hy₄ : y 4 t = 0) :
    separatedCauchy3D (matrix3D5Toju2 b ℓ) (spatialVec3D5 f₁ f₂) (fun w ↦ r (w 2)) y z t =
      spatialCrossGrad (spatialVec3D5 f₁ f₂) 1 3 z -
        spatialCrossGrad (spatialVec3D5 f₁ f₂) 0 4 z := by
  have hd_bℓ : deriv (fun s ↦ b s * ℓ s) t = deriv b t * ℓ t + b t * deriv ℓ t :=
    deriv_mul hb hℓ
  have hcross2 : crossProduct (spatialGrad (fun w : Fin 3 → ℝ ↦ r (w 2)) z)
      (spatialGrad (fun w ↦ spatialVec3D5 f₁ f₂ w 2) z) = 0 := by
    rw [spatialGrad_comp_coord 2 hr]; ext c; fin_cases c <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
          crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
          Pi.smul_apply, stdBasisVec_apply, spatialVec3D5_def, Matrix.cons_val,
          spatialGrad_apply, partialDeriv_id_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
          Fin.reduceEq]; ring
  rw [separatedCauchy3D_fin_five_eq, hcross2, hy₀, hy₁, hy₃, hy₄]; ext c
  simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
    matrix3D5Toju2_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd_bℓ, zero_smul, smul_zero,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  linear_combination
    (spatialCrossGrad (spatialVec3D5 f₁ f₂) 1 3 z c -
      spatialCrossGrad (spatialVec3D5 f₁ f₂) 0 4 z c) * hode

/-- Third $3\times 5$ matrix family from `main.tex:831-835` (parabolic case lifted from
`[toju2, Section 5]`). -/
noncomputable def matrix3D5Toju3 (b ℓ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![0, 0, 0, b t, b t * ℓ t], ![b t * ℓ t, b t, 0, 0, 0], ![0, 0, 1 / (b t) ^ 2, 0, 0]]

lemma matrix3D5Toju3_def (b ℓ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Toju3 b ℓ t =
      Matrix.of ![![0, 0, 0, b t, b t * ℓ t], ![b t * ℓ t, b t, 0, 0, 0],
        ![0, 0, 1 / (b t) ^ 2, 0, 0]] := by rfl

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z) + z_2 f^2_{100}(z), f^2(z))$ for the parabolic
$m = 5$ family (`main.tex:836`). -/
noncomputable def spatialVec3D5Parabolic (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![z 0, z 1, z 2, f₁ z + z 1 * partialDeriv 0 f₂ z, f₂ z]

lemma spatialVec3D5Parabolic_def (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D5Parabolic f₁ f₂ z =
      ![z 0, z 1, z 2, f₁ z + z 1 * partialDeriv 0 f₂ z, f₂ z] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = f^1_{100} + z_2 f^2_{200}$ for
`matrix3D5Toju3` when $f^1, f^2$ depend only on $(z_1, z_3)$ (`main.tex:837`). -/
theorem separatedDet3D_matrix3D5Toju3 (b ℓ : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hb : b t ≠ 0) (hf₁_diff : DifferentiableAt ℝ f₁ z)
    (hf₂'_diff : DifferentiableAt ℝ (partialDeriv 0 f₂) z)
    (hf₁ : partialDeriv 1 f₁ z = 0) (hf₂ : partialDeriv 1 f₂ z = 0)
    (hf₂' : partialDeriv 1 (partialDeriv 0 f₂) z = 0) :
    separatedDet3D (matrix3D5Toju3 b ℓ) (spatialVec3D5Parabolic f₁ f₂) z t =
      partialDeriv 0 f₁ z + z 1 * partialDeriv 0 (partialDeriv 0 f₂) z := by
  have hb2 : (b t) ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hz1_diff : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hmul_diff : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1 * partialDeriv 0 f₂ w) z :=
    hz1_diff.mul hf₂'_diff
  have hp0_v3 : partialDeriv 0 (fun w ↦ f₁ w + w 1 * partialDeriv 0 f₂ w) z =
      partialDeriv 0 f₁ z + z 1 * partialDeriv 0 (partialDeriv 0 f₂) z := by
    rw [partialDeriv_add 0 hf₁_diff hmul_diff,
      partialDeriv_mul 0 hz1_diff hf₂'_diff, partialDeriv_id_apply]; simp
  have hp1_v3 : partialDeriv 1 (fun w ↦ f₁ w + w 1 * partialDeriv 0 f₂ w) z =
      partialDeriv 0 f₂ z := by
    rw [partialDeriv_add 1 hf₁_diff hmul_diff,
      partialDeriv_mul 1 hz1_diff hf₂'_diff, partialDeriv_id_apply, hf₁, hf₂']; simp
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Toju3_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5Parabolic_def, spatialGrad_apply, partialDeriv_id_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, hp0_v3, hp1_v3, hf₂]
  field_simp [hb2]; ring

/-- Cauchy invariant evaluation and time-independence for `matrix3D5Toju3` when
$b(t)^2 \ell'(t) = 1$ and $\rho(z) = r(z_3)$ (`main.tex:839`). -/
theorem separatedCauchy3D_matrix3D5Toju3_eq (b ℓ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ)
    (y : Fin 5 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hb : DifferentiableAt ℝ b t) (hℓ : DifferentiableAt ℝ ℓ t) (hr : DifferentiableAt ℝ r (z 2))
    (hode : (b t) ^ 2 * deriv ℓ t = 1)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₃ : y 3 t = 0) (hy₄ : y 4 t = 0) :
    separatedCauchy3D (matrix3D5Toju3 b ℓ) (spatialVec3D5Parabolic f₁ f₂)
        (fun w ↦ r (w 2)) y z t =
      spatialCrossGrad (spatialVec3D5Parabolic f₁ f₂) 0 1 z -
        spatialCrossGrad (spatialVec3D5Parabolic f₁ f₂) 3 4 z := by
  have hd_bℓ : deriv (fun s ↦ b s * ℓ s) t = deriv b t * ℓ t + b t * deriv ℓ t :=
    deriv_mul hb hℓ
  have hcross2 : crossProduct (spatialGrad (fun w : Fin 3 → ℝ ↦ r (w 2)) z)
      (spatialGrad (fun w ↦ spatialVec3D5Parabolic f₁ f₂ w 2) z) = 0 := by
    rw [spatialGrad_comp_coord 2 hr]; ext c; fin_cases c <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply,
          crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
          Pi.smul_apply, stdBasisVec_apply, spatialVec3D5Parabolic_def, Matrix.cons_val,
          spatialGrad_apply, partialDeriv_id_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
          Fin.reduceEq]; ring
  rw [separatedCauchy3D_fin_five_eq, hcross2, hy₀, hy₁, hy₃, hy₄]; ext c
  simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
    matrix3D5Toju3_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd_bℓ, zero_smul, smul_zero,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  linear_combination
    (spatialCrossGrad (spatialVec3D5Parabolic f₁ f₂) 0 1 z c -
      spatialCrossGrad (spatialVec3D5Parabolic f₁ f₂) 3 4 z c) * hode

/-! #### Columnar $3\times 5$ families Eqs. (5.3)--(5.5) (`main.tex:841-890`) -/


private lemma columnWronskian_rotMatrix3DZ_mul {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j : Fin m) (s : ℝ)
    (hθ : DifferentiableAt ℝ θ s)
    (hBi : ∀ r : Fin 3, DifferentiableAt ℝ (fun τ ↦ B τ r i) s)
    (hBj : ∀ r : Fin 3, DifferentiableAt ℝ (fun τ ↦ B τ r j) s) :
    columnWronskian (fun τ ↦ rotMatrix3DZ (θ τ) * B τ) i j s =
      columnWronskian B i j s + 2 * deriv θ s * (B s 0 i * B s 1 j - B s 1 i * B s 0 j) := by
  rw [columnWronskian_mul_orthogonal (fun τ ↦ rotMatrix3DZ (θ τ)) B i j s
      (rotMatrix3DZ_transpose_mul_self (θ s)) (rotMatrix3DZ_skew θ s hθ)
      (diff_rotMatrix3DZ θ s hθ) hBi hBj,
    rotationAngularVec_rotMatrix3DZ θ s hθ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **Eq. (5.3) (`\label{ell-m=5}`, `main.tex:843-854`)**: columnar $3\times 5$ matrix $A(t)$
for the elliptic anti-CR case $G_{14} + G_{25} = G_{15} - G_{24} = 0$. -/
noncomputable def matrix3D5Elliptic (k₁ k₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  let s := Real.sqrt (deriv θ t)
  Matrix.of ![![Real.cos (k₁ * θ t) / s, -Real.sin (k₁ * θ t) / s, 0,
      Real.cos (k₂ * θ t) / s, -Real.sin (k₂ * θ t) / s],
    ![Real.sin (k₁ * θ t) / s, Real.cos (k₁ * θ t) / s, 0,
      Real.sin (k₂ * θ t) / s, Real.cos (k₂ * θ t) / s],
    ![0, 0, deriv θ t, 0, 0]]

lemma matrix3D5Elliptic_def (k₁ k₂ : ℝ) (θ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Elliptic k₁ k₂ θ t =
      let s := Real.sqrt (deriv θ t)
      Matrix.of ![![Real.cos (k₁ * θ t) / s, -Real.sin (k₁ * θ t) / s, 0,
          Real.cos (k₂ * θ t) / s, -Real.sin (k₂ * θ t) / s],
        ![Real.sin (k₁ * θ t) / s, Real.cos (k₁ * θ t) / s, 0,
          Real.sin (k₂ * θ t) / s, Real.cos (k₂ * θ t) / s],
        ![0, 0, deriv θ t, 0, 0]] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = 1 - |\nabla f^1|^2$ for Eq. (5.3)
(`\label{ell-m=5}`, `main.tex:850`) when $(f^1, f^2)$ is an anti-CR pair independent of $z_3$. -/
theorem separatedDet3D_matrix3D5Elliptic (D : Set (Fin 3 → ℝ)) (k₁ k₂ : ℝ) (θ : ℝ → ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : z ∈ D) (hcr : IsAntiCRPair3D D f₁ f₂) (hθ' : 0 < deriv θ t) :
    separatedDet3D (matrix3D5Elliptic k₁ k₂ θ) (spatialVec3D5 f₁ f₂) z t =
      1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) := by
  rcases (isAntiCRPair3D_iff D f₁ f₂).mp hcr z hz with ⟨hcr1, hcr2⟩
  have hs_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ'
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ')
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Elliptic_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5_def, spatialGrad_apply, partialDeriv_id_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq]
  field_simp [hs_ne]; rw [hsq, show θ t * k₂ = k₂ * θ t by ring]
  linear_combination
    deriv θ t * Real.cos_sq_add_sin_sq (k₁ * θ t) +
    deriv θ t * (partialDeriv 0 (fun w ↦ f₁ w) z * partialDeriv 1 (fun w ↦ f₂ w) z -
      partialDeriv 1 (fun w ↦ f₁ w) z * partialDeriv 0 (fun w ↦ f₂ w) z) *
      Real.cos_sq_add_sin_sq (k₂ * θ t) +
    deriv θ t * (partialDeriv 0 (fun w ↦ f₁ w) z +
      Real.sin (k₁ * θ t) * Real.sin (k₂ * θ t) +
      Real.cos (k₁ * θ t) * Real.cos (k₂ * θ t)) * hcr1 +
    deriv θ t * (partialDeriv 1 (fun w ↦ f₁ w) z -
      Real.sin (k₁ * θ t) * Real.cos (k₂ * θ t) +
      Real.cos (k₁ * θ t) * Real.sin (k₂ * θ t)) * hcr2

/-- Vorticity balance `vorticityLHS3D = 0` for the columnar elliptic family Eq. (5.3)
(`\label{ell-m=5}`, `main.tex:841-854`) with $\rho(z) = r(z_3)$. -/
theorem vorticityLHS3D_matrix3D5Elliptic_eq_zero (D : Set (Fin 3 → ℝ)) (k₁ k₂ : ℝ)
    (θ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : z ∈ D) (hcr : IsAntiCRPair3D D f₁ f₂)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Elliptic k₁ k₂ θ τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Elliptic k₁ k₂ θ) s i j) t)
    (hf₁_diff : DifferentiableAt ℝ f₁ z) (hf₂_diff : DifferentiableAt ℝ f₂ z)
    (hf₁_z3 : partialDeriv 2 f₁ z = 0) (hf₂_z3 : partialDeriv 2 f₂ z = 0)
    (hr : DifferentiableAt ℝ r (z 2)) :
    vorticityLHS3D (separatedFlow (matrix3D5Elliptic k₁ k₂ θ) (spatialVec3D5 f₁ f₂))
      (fun w ↦ r (w 2)) z t = 0 := by
  rcases (isAntiCRPair3D_iff D f₁ f₂).mp hcr z hz with ⟨hcr1, hcr2⟩
  have hneg_d : ∀ (k : ℝ) (s : ℝ),
      deriv (fun τ ↦ -Real.sin (k * θ τ) / Real.sqrt (deriv θ τ)) s =
        -deriv (fun τ ↦ Real.sin (k * θ τ) / Real.sqrt (deriv θ τ)) s := fun k s ↦ by
    have h : (fun τ ↦ -Real.sin (k * θ τ) / Real.sqrt (deriv θ τ)) =
        -(fun τ ↦ Real.sin (k * θ τ) / Real.sqrt (deriv θ τ)) := by ext τ; simp [neg_div]
    rw [h, deriv.neg]
  have hQ_rot : ∀ (k : ℝ) (s : ℝ),
      (let g := fun τ ↦ Real.sqrt (deriv θ τ)
       deriv (fun τ ↦ Real.cos (k * θ τ) / g τ) s * (-Real.sin (k * θ s) / g s) +
         deriv (fun τ ↦ Real.sin (k * θ τ) / g τ) s * (Real.cos (k * θ s) / g s) -
         (deriv (fun τ ↦ -Real.sin (k * θ τ) / g τ) s * (Real.cos (k * θ s) / g s) +
           deriv (fun τ ↦ Real.cos (k * θ τ) / g τ) s * (Real.sin (k * θ s) / g s))) =
      2 * k := by
    intro k s; dsimp only
    have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
      (hθ' s).sqrt (ne_of_gt (hθ_pos s))
    have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    have hkθ : HasDerivAt (fun τ ↦ k * θ τ) (k * deriv θ s) s := (hθ s).hasDerivAt.const_mul k
    rw [hneg_d k s]
    have hw := wronskian_div_scale (fun τ ↦ Real.sqrt (deriv θ τ))
      (fun τ ↦ Real.cos (k * θ τ)) (fun τ ↦ Real.sin (k * θ τ)) s
      hg hkθ.cos.differentiableAt hkθ.sin.differentiableAt hg_ne
    have hnum : deriv (fun τ ↦ Real.cos (k * θ τ)) s * Real.sin (k * θ s) -
        deriv (fun τ ↦ Real.sin (k * θ τ)) s * Real.cos (k * θ s) = -k * deriv θ s := by
      rw [hkθ.cos.deriv, hkθ.sin.deriv]
      linear_combination -k * deriv θ s * Real.cos_sq_add_sin_sq (k * θ s)
    rw [hnum, hsq, mul_div_cancel_right₀ (-k) (ne_of_gt (hθ_pos s))] at hw
    simp only [neg_div, mul_neg]; linarith [hw]
  have hQ01 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 1 = fun _ ↦ 2 * k₁ := by
    ext s; simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    exact hQ_rot k₁ s
  have hQ34 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 3 4 = fun _ ↦ 2 * k₂ := by
    ext s; simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    exact hQ_rot k₂ s
  have hQ02 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Fin.sum_univ_three]
  have hQ12 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 1 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Fin.sum_univ_three]
  have hQ23 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 2 3 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Fin.sum_univ_three]
  have hQ24 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 2 4 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Fin.sum_univ_three]
  have hQ14 : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 1 4 =
      columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 3 := by
    ext s; simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Elliptic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d k₁ s, hneg_d k₂ s]; ring
  have hQ13 : deriv (columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 1 3) t =
      -deriv (columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 4) t := by
    have heq : columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 1 3 =
        -columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 4 := by
      ext s; simp only [Pi.neg_apply, columnWronskian_def, dotProduct, matrixCol_apply,
        matrixTimeDeriv_apply, matrix3D5Elliptic_def, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hneg_d k₁ s, hneg_d k₂ s]; ring
    rw [heq, deriv.neg]
  rw [vorticityLHS3D_separatedFlow_wronskian _ _ _ z t hA hA'
    (diff_spatialVec3D5 hf₁_diff hf₂_diff)]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, ↓reduceIte,
    Fin.lt_one_iff, Nat.reduceAdd, zero_add, Fin.reduceLT, add_zero, one_ne_zero,
    Fin.reduceEq, lt_self_iff_false, hQ01, hQ34, hQ02, hQ12, hQ23, hQ24, hQ14, hQ13,
    deriv_const, zero_smul]
  rw [spatialGrad_comp_coord 2 hr]; ext c
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, matrix3D5Elliptic_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, spatialCrossGrad_def,
      crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
      spatialGrad_apply, spatialVec3D5_def, partialDeriv_id_apply, stdBasisVec_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, hf₁_z3, hf₂_z3]
  · ring
  · ring
  · linear_combination
      deriv (columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 3) t * hcr2 +
      deriv (columnWronskian (matrix3D5Elliptic k₁ k₂ θ) 0 4) t * hcr1

/-- **Eq. (5.3) (`\label{ell-m=5}`, `main.tex:841-854`)**: the columnar elliptic anti-CR flow
with $\rho(z) = r(z_3)$ solves the 3D Euler--Boussinesq equations. -/
theorem isEulerBoussinesqSolution3D_matrix3D5Elliptic (D : Set (Fin 3 → ℝ)) (k₁ k₂ : ℝ)
    (θ r : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (hcr : IsAntiCRPair3D D f₁ f₂)
    (hdet_ne : ∀ z ∈ D, 1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2) ≠ 0)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Elliptic k₁ k₂ θ τ i j) s)
    (hA' : ∀ t i j,
      DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Elliptic k₁ k₂ θ) s i j) t)
    (hf₁_diff : ∀ z ∈ D, DifferentiableAt ℝ f₁ z) (hf₂_diff : ∀ z ∈ D, DifferentiableAt ℝ f₂ z)
    (hf₁_z3 : ∀ z ∈ D, partialDeriv 2 f₁ z = 0) (hf₂_z3 : ∀ z ∈ D, partialDeriv 2 f₂ z = 0)
    (hr : ∀ z ∈ D, DifferentiableAt ℝ r (z 2)) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (matrix3D5Elliptic k₁ k₂ θ) (spatialVec3D5 f₁ f₂))
      (fun z _ ↦ r (z 2)) :=
  isEulerBoussinesqSolution3D_of_separated_fin_five D (matrix3D5Elliptic k₁ k₂ θ)
    (spatialVec3D5 f₁ f₂) (fun w ↦ r (w 2))
    (fun z ↦ 1 - ((partialDeriv 0 f₁ z) ^ 2 + (partialDeriv 1 f₁ z) ^ 2))
    (fun z hz ↦ diff_spatialVec3D5 (hf₁_diff z hz) (hf₂_diff z hz))
    (fun z hz t ↦ separatedDet3D_matrix3D5Elliptic D k₁ k₂ θ f₁ f₂ z t hz hcr (hθ_pos t))
    hdet_ne fun z hz t ↦
      vorticityLHS3D_matrix3D5Elliptic_eq_zero D k₁ k₂ θ r f₁ f₂ z t hz hcr hθ hθ' hθ_pos
        hA (hA' t) (hf₁_diff z hz) (hf₂_diff z hz) (hf₁_z3 z hz) (hf₂_z3 z hz) (hr z hz)

/-- Upper $3\times 5$ factor of Eq. (5.4) (`\label{hyp-m=5}`, `main.tex:859-867`). -/
noncomputable def upperMatrix3D5Hyperbolic (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  let s := Real.sqrt (deriv θ t)
  Matrix.of ![![Real.exp (θ t) / s, 0, 0, 0, Real.exp (-θ t) / s],
    ![0, Real.exp (-θ t) / s, 0, Real.exp (θ t) / s, 0],
    ![0, 0, deriv θ t, 0, 0]]

lemma upperMatrix3D5Hyperbolic_def (θ : ℝ → ℝ) (t : ℝ) :
    upperMatrix3D5Hyperbolic θ t =
      let s := Real.sqrt (deriv θ t)
      Matrix.of ![![Real.exp (θ t) / s, 0, 0, 0, Real.exp (-θ t) / s],
        ![0, Real.exp (-θ t) / s, 0, Real.exp (θ t) / s, 0],
        ![0, 0, deriv θ t, 0, 0]] := by rfl

/-- **Eq. (5.4) (`\label{hyp-m=5}`, `main.tex:857-872`)**: columnar $3\times 5$ matrix $A(t)$
for the hyperbolic case $G_{14} = G_{25} = 0$. -/
noncomputable def matrix3D5Hyperbolic (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  rotMatrix3DZ (θ t) * upperMatrix3D5Hyperbolic θ t

lemma matrix3D5Hyperbolic_def (θ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Hyperbolic θ t = rotMatrix3DZ (θ t) * upperMatrix3D5Hyperbolic θ t := by rfl

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z_1), f^2(z_2))$ for Eq. (5.4) (`\label{hyp-m=5}`,
`main.tex:868`). -/
def spatialVec3D5Hyperbolic (f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![z 0, z 1, z 2, f₁ (z 0), f₂ (z 1)]

lemma spatialVec3D5Hyperbolic_def (f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D5Hyperbolic f₁ f₂ z = ![z 0, z 1, z 2, f₁ (z 0), f₂ (z 1)] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = 1 - (f^1)'(z_1) (f^2)'(z_2)$ for Eq. (5.4)
(`\label{hyp-m=5}`, `main.tex:869`). -/
theorem separatedDet3D_matrix3D5Hyperbolic (θ f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ' : 0 < deriv θ t) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 1)) :
    separatedDet3D (matrix3D5Hyperbolic θ) (spatialVec3D5Hyperbolic f₁ f₂) z t =
      1 - deriv f₁ (z 0) * deriv f₂ (z 1) := by
  have hs_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ'
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ')
  have hsin2 : Real.sin (θ t) ^ 2 = 1 - Real.cos (θ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ t)]
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Hyperbolic_def, rotMatrix3DZ_def, upperMatrix3D5Hyperbolic_def, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5Hyperbolic_def, spatialGrad_apply, partialDeriv_id_apply,
    partialDeriv_comp_coord _ 0 hf₁, partialDeriv_comp_coord _ 1 hf₂,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, Real.exp_neg, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, zero_sub]
  field_simp [hs_ne, Real.exp_ne_zero (θ t)]; rw [hsq, hsin2]; ring

private lemma diff_spatialVec3D5Hyperbolic {f₁ f₂ : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 1)) :
    ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ spatialVec3D5Hyperbolic f₁ f₂ w k) z := by
  intro k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialVec3D5Hyperbolic_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  · exact differentiableAt_pi.mp differentiableAt_id 0
  · exact differentiableAt_pi.mp differentiableAt_id 1
  · exact differentiableAt_pi.mp differentiableAt_id 2
  · exact hf₁.comp z (differentiableAt_pi.mp differentiableAt_id 0)
  · exact hf₂.comp z (differentiableAt_pi.mp differentiableAt_id 1)

/-- Vorticity balance `vorticityLHS3D = 0` for the columnar hyperbolic family Eq. (5.4)
(`\label{hyp-m=5}`, `main.tex:857-872`) with $\rho(z) = r(z_3)$. -/
theorem vorticityLHS3D_matrix3D5Hyperbolic_eq_zero (θ r f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Hyperbolic θ τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Hyperbolic θ) s i j) t)
    (hf₁_diff : DifferentiableAt ℝ f₁ (z 0)) (hf₂_diff : DifferentiableAt ℝ f₂ (z 1))
    (hr : DifferentiableAt ℝ r (z 2)) :
    vorticityLHS3D (separatedFlow (matrix3D5Hyperbolic θ) (spatialVec3D5Hyperbolic f₁ f₂))
      (fun w ↦ r (w 2)) z t = 0 := by
  have hv_diff : ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ spatialVec3D5Hyperbolic f₁ f₂ w k) z :=
    diff_spatialVec3D5Hyperbolic hf₁_diff hf₂_diff
  have hB_diff : ∀ (s : ℝ) (k : Fin 5), k ≠ 2 →
      ∀ r : Fin 3, DifferentiableAt ℝ (fun τ ↦ upperMatrix3D5Hyperbolic θ τ r k) s := by
    intro s k hk r
    have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
      (hθ' s).sqrt (ne_of_gt (hθ_pos s))
    have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    fin_cases k <;> try (exfalso; exact hk rfl)
    all_goals
      fin_cases r <;> simp only [upperMatrix3D5Hyperbolic_def, Matrix.of_apply] <;>
        first | exact differentiableAt_const 0 |
          exact (Real.differentiableAt_exp.comp s (hθ s)).div hg hg_ne |
          exact (Real.differentiableAt_exp.comp s (hθ s).neg).div hg hg_ne
  have hQ_exp : ∀ s : ℝ, columnWronskian (upperMatrix3D5Hyperbolic θ) 0 4 s = 2 := by
    intro s
    have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
      (hθ' s).sqrt (ne_of_gt (hθ_pos s))
    have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    have hexp1 : HasDerivAt (fun τ ↦ Real.exp (θ τ)) (Real.exp (θ s) * deriv θ s) s :=
      (hθ s).hasDerivAt.exp
    have hexp2 : HasDerivAt (fun τ ↦ Real.exp (-θ τ)) (Real.exp (-θ s) * -deriv θ s) s :=
      (hθ s).hasDerivAt.neg.exp
    have hw := wronskian_div_scale (fun τ ↦ Real.sqrt (deriv θ τ))
      (fun τ ↦ Real.exp (θ τ)) (fun τ ↦ Real.exp (-θ τ)) s
      hg hexp1.differentiableAt hexp2.differentiableAt hg_ne
    have hnum : deriv (fun τ ↦ Real.exp (θ τ)) s * Real.exp (-θ s) -
        deriv (fun τ ↦ Real.exp (-θ τ)) s * Real.exp (θ s) = 2 * deriv θ s := by
      rw [hexp1.deriv, hexp2.deriv]
      have h1 : Real.exp (θ s) * Real.exp (-θ s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination 2 * deriv θ s * h1
    rw [hnum, hsq, mul_div_cancel_right₀ 2 (ne_of_gt (hθ_pos s))] at hw
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Hyperbolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    exact hw
  have hQ01 : columnWronskian (matrix3D5Hyperbolic θ) 0 1 = fun _ ↦ 2 := by
    ext s; rw [show matrix3D5Hyperbolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Hyperbolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 0 1 s (hθ s)
        (hB_diff s 0 (by decide)) (hB_diff s 1 (by decide))]
    have hs_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Hyperbolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero, Real.exp_neg]
    field_simp [hs_ne, Real.exp_ne_zero (θ s)]; rw [hsq]; ring
  have hQ34 : columnWronskian (matrix3D5Hyperbolic θ) 3 4 = fun _ ↦ -2 := by
    ext s; rw [show matrix3D5Hyperbolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Hyperbolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 3 4 s (hθ s)
        (hB_diff s 3 (by decide)) (hB_diff s 4 (by decide))]
    have hs_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Hyperbolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero, Real.exp_neg]
    field_simp [hs_ne, Real.exp_ne_zero (θ s)]; rw [hsq]; ring
  have hQ04 : columnWronskian (matrix3D5Hyperbolic θ) 0 4 = fun _ ↦ 2 := by
    ext s; rw [show matrix3D5Hyperbolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Hyperbolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 0 4 s (hθ s)
        (hB_diff s 0 (by decide)) (hB_diff s 4 (by decide)), hQ_exp s]
    simp [upperMatrix3D5Hyperbolic_def]
  have hQ13 : columnWronskian (matrix3D5Hyperbolic θ) 1 3 = fun _ ↦ -2 := by
    ext s; rw [show matrix3D5Hyperbolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Hyperbolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 1 3 s (hθ s)
        (hB_diff s 1 (by decide)) (hB_diff s 3 (by decide))]
    have h13_eq : columnWronskian (upperMatrix3D5Hyperbolic θ) 1 3 s =
        -columnWronskian (upperMatrix3D5Hyperbolic θ) 0 4 s := by
      simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
        upperMatrix3D5Hyperbolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [h13_eq, hQ_exp s]; simp [upperMatrix3D5Hyperbolic_def]
  have hQ02 : columnWronskian (matrix3D5Hyperbolic θ) 0 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Hyperbolic_def, rotMatrix3DZ_def, upperMatrix3D5Hyperbolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ12 : columnWronskian (matrix3D5Hyperbolic θ) 1 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Hyperbolic_def, rotMatrix3DZ_def, upperMatrix3D5Hyperbolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ23 : columnWronskian (matrix3D5Hyperbolic θ) 2 3 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Hyperbolic_def, rotMatrix3DZ_def, upperMatrix3D5Hyperbolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ24 : columnWronskian (matrix3D5Hyperbolic θ) 2 4 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Hyperbolic_def, rotMatrix3DZ_def, upperMatrix3D5Hyperbolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  rw [vorticityLHS3D_separatedFlow_wronskian _ _ _ z t hA hA' hv_diff]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, ↓reduceIte,
    Fin.lt_one_iff, Nat.reduceAdd, zero_add, Fin.reduceLT, add_zero, one_ne_zero,
    Fin.reduceEq, lt_self_iff_false, hQ01, hQ34, hQ04, hQ13, hQ02, hQ12, hQ23, hQ24,
    deriv_const, zero_smul]
  rw [spatialGrad_comp_coord 2 hr]; ext c
  fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, matrix3D5Hyperbolic_def, rotMatrix3DZ_def,
        upperMatrix3D5Hyperbolic_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, spatialCrossGrad_def,
        crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
        spatialGrad_apply, spatialVec3D5Hyperbolic_def, partialDeriv_id_apply,
        partialDeriv_comp_coord _ 0 hf₁_diff, partialDeriv_comp_coord _ 1 hf₂_diff,
        stdBasisVec_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring

/-- **Eq. (5.4) (`\label{hyp-m=5}`, `main.tex:857-872`)**: the columnar hyperbolic flow with
$\rho(z) = r(z_3)$ solves the 3D Euler--Boussinesq equations. -/
theorem isEulerBoussinesqSolution3D_matrix3D5Hyperbolic (D : Set (Fin 3 → ℝ))
    (θ r f₁ f₂ : ℝ → ℝ)
    (hdet_ne : ∀ z ∈ D, 1 - deriv f₁ (z 0) * deriv f₂ (z 1) ≠ 0)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Hyperbolic θ τ i j) s)
    (hA' : ∀ t i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Hyperbolic θ) s i j) t)
    (hf₁_diff : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 0))
    (hf₂_diff : ∀ z ∈ D, DifferentiableAt ℝ f₂ (z 1))
    (hr : ∀ z ∈ D, DifferentiableAt ℝ r (z 2)) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (matrix3D5Hyperbolic θ) (spatialVec3D5Hyperbolic f₁ f₂))
      (fun z _ ↦ r (z 2)) :=
  isEulerBoussinesqSolution3D_of_separated_fin_five D (matrix3D5Hyperbolic θ)
    (spatialVec3D5Hyperbolic f₁ f₂) (fun w ↦ r (w 2))
    (fun z ↦ 1 - deriv f₁ (z 0) * deriv f₂ (z 1))
    (fun z hz ↦ diff_spatialVec3D5Hyperbolic (hf₁_diff z hz) (hf₂_diff z hz))
    (fun z hz t ↦ separatedDet3D_matrix3D5Hyperbolic θ f₁ f₂ z t (hθ_pos t)
      (hf₁_diff z hz) (hf₂_diff z hz))
    hdet_ne fun z hz t ↦
      vorticityLHS3D_matrix3D5Hyperbolic_eq_zero θ r f₁ f₂ z t hθ hθ' hθ_pos hA (hA' t)
        (hf₁_diff z hz) (hf₂_diff z hz) (hr z hz)

/-- Upper $3\times 5$ factor of Eq. (5.5) (`\label{par-m=5}`, `main.tex:877-885`). -/
noncomputable def upperMatrix3D5Parabolic (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  let s := Real.sqrt (deriv θ t)
  Matrix.of ![![0, 0, 0, 1 / s, θ t / s], ![θ t / s, 1 / s, 0, 0, 0], ![0, 0, deriv θ t, 0, 0]]

lemma upperMatrix3D5Parabolic_def (θ : ℝ → ℝ) (t : ℝ) :
    upperMatrix3D5Parabolic θ t =
      let s := Real.sqrt (deriv θ t)
      Matrix.of ![![0, 0, 0, 1 / s, θ t / s], ![θ t / s, 1 / s, 0, 0, 0],
        ![0, 0, deriv θ t, 0, 0]] := by rfl

/-- **Eq. (5.5) (`\label{par-m=5}`, `main.tex:875-890`)**: columnar $3\times 5$ matrix $A(t)$
for the parabolic case $G_{14} + G_{25} = G_{15} = 0$. -/
noncomputable def matrix3D5Parabolic (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  rotMatrix3DZ (θ t) * upperMatrix3D5Parabolic θ t

lemma matrix3D5Parabolic_def (θ : ℝ → ℝ) (t : ℝ) :
    matrix3D5Parabolic θ t = rotMatrix3DZ (θ t) * upperMatrix3D5Parabolic θ t := by rfl

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z_1) + z_2 (f^2)'(z_1), f^2(z_1))$ for Eq. (5.5)
(`\label{par-m=5}`, `main.tex:886`). -/
noncomputable def spatialVec3D5ColumnarParabolic (f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![z 0, z 1, z 2, f₁ (z 0) + z 1 * deriv f₂ (z 0), f₂ (z 0)]

lemma spatialVec3D5ColumnarParabolic_def (f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D5ColumnarParabolic f₁ f₂ z =
      ![z 0, z 1, z 2, f₁ (z 0) + z 1 * deriv f₂ (z 0), f₂ (z 0)] := by rfl

/-- Jacobian determinant expansion $\det(d\varphi) = (f^1)'(z_1) + z_2 (f^2)''(z_1)$ for Eq. (5.5)
(`\label{par-m=5}`, `main.tex:887`). -/
theorem separatedDet3D_matrix3D5Parabolic (θ f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ' : 0 < deriv θ t) (hf₁ : DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : DifferentiableAt ℝ f₂ (z 0)) (hf₂' : DifferentiableAt ℝ (deriv f₂) (z 0)) :
    separatedDet3D (matrix3D5Parabolic θ) (spatialVec3D5ColumnarParabolic f₁ f₂) z t =
      deriv f₁ (z 0) + z 1 * deriv (deriv f₂) (z 0) := by
  have hs_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ'
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ')
  have hsin2 : Real.sin (θ t) ^ 2 = 1 - Real.cos (θ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ t)]
  have hz0 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 0) z :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hz1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hf1z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₁ (w 0)) z := hf₁.comp z hz0
  have hf2'z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ deriv f₂ (w 0)) z :=
    DifferentiableAt.comp (g := deriv f₂) z hf₂' hz0
  have hmul : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1 * deriv f₂ (w 0)) z := hz1.mul hf2'z
  have hp_v3 : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ f₁ (w 0) + w 1 * deriv f₂ (w 0)) z =
        (if (0 : Fin 3) = i then deriv f₁ (z 0) else 0) +
          ((if (1 : Fin 3) = i then 1 else 0) * deriv f₂ (z 0) +
            z 1 * if (0 : Fin 3) = i then deriv (deriv f₂) (z 0) else 0) := fun i ↦ by
    rw [partialDeriv_add i hf1z hmul, partialDeriv_comp_coord i 0 hf₁,
      partialDeriv_mul i hz1 hf2'z, partialDeriv_id_apply, partialDeriv_comp_coord i 0 hf₂']
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D5Parabolic_def, rotMatrix3DZ_def, upperMatrix3D5Parabolic_def, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5ColumnarParabolic_def, spatialGrad_apply, partialDeriv_id_apply,
    hp_v3, partialDeriv_comp_coord _ 0 hf₂, Fin.isValue, ↓reduceIte, Fin.reduceEq,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
  field_simp [hs_ne]; rw [hsq, hsin2]; ring

private lemma diff_spatialVec3D5ColumnarParabolic {f₁ f₂ : ℝ → ℝ} {z : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (hf₂' : DifferentiableAt ℝ (deriv f₂) (z 0)) :
    ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ spatialVec3D5ColumnarParabolic f₁ f₂ w k) z := by
  have hz0 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 0) z :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hz1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  intro k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialVec3D5ColumnarParabolic_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  · exact hz0
  · exact hz1
  · exact differentiableAt_pi.mp differentiableAt_id 2
  · exact (hf₁.comp z hz0).add (hz1.mul (DifferentiableAt.comp (g := deriv f₂) z hf₂' hz0))
  · exact hf₂.comp z hz0

/-- Vorticity balance `vorticityLHS3D = 0` for the columnar parabolic family Eq. (5.5)
(`\label{par-m=5}`, `main.tex:875-890`) with $\rho(z) = r(z_3)$. -/
theorem vorticityLHS3D_matrix3D5Parabolic_eq_zero (θ r f₁ f₂ : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Parabolic θ τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Parabolic θ) s i j) t)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 0))
    (hf₂' : DifferentiableAt ℝ (deriv f₂) (z 0)) (hr : DifferentiableAt ℝ r (z 2)) :
    vorticityLHS3D (separatedFlow (matrix3D5Parabolic θ) (spatialVec3D5ColumnarParabolic f₁ f₂))
      (fun w ↦ r (w 2)) z t = 0 := by
  have hz0 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 0) z :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hz1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hf1z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₁ (w 0)) z := hf₁.comp z hz0
  have hf2'z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ deriv f₂ (w 0)) z :=
    DifferentiableAt.comp (g := deriv f₂) z hf₂' hz0
  have hmul : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1 * deriv f₂ (w 0)) z := hz1.mul hf2'z
  have hv_diff : ∀ k : Fin 5,
      DifferentiableAt ℝ (fun w ↦ spatialVec3D5ColumnarParabolic f₁ f₂ w k) z :=
    diff_spatialVec3D5ColumnarParabolic hf₁ hf₂ hf₂'
  have hB_diff : ∀ (s : ℝ) (k : Fin 5), k ≠ 2 →
      ∀ r : Fin 3, DifferentiableAt ℝ (fun τ ↦ upperMatrix3D5Parabolic θ τ r k) s := by
    intro s k hk r
    have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
      (hθ' s).sqrt (ne_of_gt (hθ_pos s))
    have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    fin_cases k <;> try (exfalso; exact hk rfl)
    all_goals
      fin_cases r <;> simp only [upperMatrix3D5Parabolic_def, Matrix.of_apply] <;>
        first | exact differentiableAt_const 0 |
          exact (differentiableAt_const 1).div hg hg_ne |
          exact (hθ s).div hg hg_ne
  have hQ_par : ∀ s : ℝ, columnWronskian (upperMatrix3D5Parabolic θ) 0 1 s = 1 := by
    intro s
    have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
      (hθ' s).sqrt (ne_of_gt (hθ_pos s))
    have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    have hw := wronskian_div_scale (fun τ ↦ Real.sqrt (deriv θ τ)) θ (fun _ ↦ 1) s
      hg (hθ s) (differentiableAt_const 1) hg_ne
    rw [deriv_const, mul_one, zero_mul, sub_zero, hsq, div_self (ne_of_gt (hθ_pos s))] at hw
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Parabolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_add, add_zero]
    exact hw
  have hQ01 : columnWronskian (matrix3D5Parabolic θ) 0 1 = fun _ ↦ 1 := by
    ext s; rw [show matrix3D5Parabolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Parabolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 0 1 s (hθ s)
        (hB_diff s 0 (by decide)) (hB_diff s 1 (by decide)), hQ_par s]
    simp [upperMatrix3D5Parabolic_def]
  have hQ34 : columnWronskian (matrix3D5Parabolic θ) 3 4 = fun _ ↦ -1 := by
    ext s; rw [show matrix3D5Parabolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Parabolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 3 4 s (hθ s)
        (hB_diff s 3 (by decide)) (hB_diff s 4 (by decide))]
    have h34_eq : columnWronskian (upperMatrix3D5Parabolic θ) 3 4 s =
        -columnWronskian (upperMatrix3D5Parabolic θ) 0 1 s := by
      simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
        upperMatrix3D5Parabolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [h34_eq, hQ_par s]; simp [upperMatrix3D5Parabolic_def]
  have hQ13 : columnWronskian (matrix3D5Parabolic θ) 1 3 = fun _ ↦ -2 := by
    ext s; rw [show matrix3D5Parabolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Parabolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 1 3 s (hθ s)
        (hB_diff s 1 (by decide)) (hB_diff s 3 (by decide))]
    have hs_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr (hθ_pos s)
    have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt (hθ_pos s))
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Parabolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero]
    field_simp [hs_ne]; rw [hsq]; ring
  have hQ14 : columnWronskian (matrix3D5Parabolic θ) 1 4 =
      columnWronskian (matrix3D5Parabolic θ) 0 3 := by
    ext s; rw [show matrix3D5Parabolic θ = fun τ ↦ rotMatrix3DZ (θ τ) *
      upperMatrix3D5Parabolic θ τ from rfl,
      columnWronskian_rotMatrix3DZ_mul θ _ 1 4 s (hθ s)
        (hB_diff s 1 (by decide)) (hB_diff s 4 (by decide)),
      columnWronskian_rotMatrix3DZ_mul θ _ 0 3 s (hθ s)
        (hB_diff s 0 (by decide)) (hB_diff s 3 (by decide))]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D5Parabolic_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const]; ring
  have hQ02 : columnWronskian (matrix3D5Parabolic θ) 0 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Parabolic_def, rotMatrix3DZ_def, upperMatrix3D5Parabolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ12 : columnWronskian (matrix3D5Parabolic θ) 1 2 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Parabolic_def, rotMatrix3DZ_def, upperMatrix3D5Parabolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ23 : columnWronskian (matrix3D5Parabolic θ) 2 3 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Parabolic_def, rotMatrix3DZ_def, upperMatrix3D5Parabolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hQ24 : columnWronskian (matrix3D5Parabolic θ) 2 4 = fun _ ↦ 0 := by
    ext s; simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D5Parabolic_def, rotMatrix3DZ_def, upperMatrix3D5Parabolic_def, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hp_v3 : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ f₁ (w 0) + w 1 * deriv f₂ (w 0)) z =
        (if (0 : Fin 3) = i then deriv f₁ (z 0) else 0) +
          ((if (1 : Fin 3) = i then 1 else 0) * deriv f₂ (z 0) +
            z 1 * if (0 : Fin 3) = i then deriv (deriv f₂) (z 0) else 0) := fun i ↦ by
    rw [partialDeriv_add i hf1z hmul, partialDeriv_comp_coord i 0 hf₁,
      partialDeriv_mul i hz1 hf2'z, partialDeriv_id_apply, partialDeriv_comp_coord i 0 hf₂']
  rw [vorticityLHS3D_separatedFlow_wronskian _ _ _ z t hA hA' hv_diff]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, ↓reduceIte,
    Fin.lt_one_iff, Nat.reduceAdd, zero_add, Fin.reduceLT, add_zero, one_ne_zero,
    Fin.reduceEq, lt_self_iff_false, hQ01, hQ34, hQ13, hQ14, hQ02, hQ12, hQ23, hQ24,
    deriv_const, zero_smul]
  rw [spatialGrad_comp_coord 2 hr]; ext c
  fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, matrix3D5Parabolic_def, rotMatrix3DZ_def,
        upperMatrix3D5Parabolic_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, spatialCrossGrad_def,
        crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
        spatialGrad_apply, spatialVec3D5ColumnarParabolic_def, partialDeriv_id_apply,
        hp_v3, partialDeriv_comp_coord _ 0 hf₂, stdBasisVec_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring

/-- **Eq. (5.5) (`\label{par-m=5}`, `main.tex:875-890`)**: the columnar parabolic flow with
$\rho(z) = r(z_3)$ solves the 3D Euler--Boussinesq equations. -/
theorem isEulerBoussinesqSolution3D_matrix3D5Parabolic (D : Set (Fin 3 → ℝ))
    (θ r f₁ f₂ : ℝ → ℝ)
    (hdet_ne : ∀ z ∈ D, deriv f₁ (z 0) + z 1 * deriv (deriv f₂) (z 0) ≠ 0)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ matrix3D5Parabolic θ τ i j) s)
    (hA' : ∀ t i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (matrix3D5Parabolic θ) s i j) t)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 0)) (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ f₂ (z 0))
    (hf₂' : ∀ z ∈ D, DifferentiableAt ℝ (deriv f₂) (z 0))
    (hr : ∀ z ∈ D, DifferentiableAt ℝ r (z 2)) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (matrix3D5Parabolic θ) (spatialVec3D5ColumnarParabolic f₁ f₂))
      (fun z _ ↦ r (z 2)) :=
  isEulerBoussinesqSolution3D_of_separated_fin_five D (matrix3D5Parabolic θ)
    (spatialVec3D5ColumnarParabolic f₁ f₂) (fun w ↦ r (w 2))
    (fun z ↦ deriv f₁ (z 0) + z 1 * deriv (deriv f₂) (z 0))
    (fun z hz ↦ diff_spatialVec3D5ColumnarParabolic (hf₁ z hz) (hf₂ z hz) (hf₂' z hz))
    (fun z hz t ↦ separatedDet3D_matrix3D5Parabolic θ f₁ f₂ z t (hθ_pos t)
      (hf₁ z hz) (hf₂ z hz) (hf₂' z hz))
    hdet_ne fun z hz t ↦
      vorticityLHS3D_matrix3D5Parabolic_eq_zero θ r f₁ f₂ z t hθ hθ' hθ_pos hA (hA' t)
        (hf₁ z hz) (hf₂ z hz) (hf₂' z hz) (hr z hz)

/-! #### Columnar $3\times 7$ extensions (`main.tex:895-906`) -/

/-- Extended $3\times 7$ matrix appending columns $(0, 0, a_1(t))^T$ and $(0, 0, a_2(t))^T$ to a
columnar $3\times 5$ matrix $A_0(t)$ (`main.tex:896-906`). -/
def extendMatrix3D7 (A₀ : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 7) ℝ :=
  Matrix.of fun r : Fin 3 ↦
    ![A₀ t r 0, A₀ t r 1, A₀ t r 2, A₀ t r 3, A₀ t r 4,
      if r = 2 then a₁ t else 0, if r = 2 then a₂ t else 0]

lemma extendMatrix3D7_def (A₀ : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    extendMatrix3D7 A₀ a₁ a₂ t =
      Matrix.of fun r : Fin 3 ↦
        ![A₀ t r 0, A₀ t r 1, A₀ t r 2, A₀ t r 3, A₀ t r 4,
          if r = 2 then a₁ t else 0, if r = 2 then a₂ t else 0] := by rfl

/-- Extended $7$-component spatial vector $v(z) = (v_0(z), f^3(z), f^4(z))$ (`main.tex:903`). -/
def extendSpatialVec3D7 (v₀ : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (f₃ f₄ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) : Fin 7 → ℝ :=
  ![v₀ z 0, v₀ z 1, v₀ z 2, v₀ z 3, v₀ z 4, f₃ z, f₄ z]

lemma extendSpatialVec3D7_def (v₀ : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (f₃ f₄ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) :
    extendSpatialVec3D7 v₀ f₃ f₄ z =
      ![v₀ z 0, v₀ z 1, v₀ z 2, v₀ z 3, v₀ z 4, f₃ z, f₄ z] := by rfl

/-- Explicit $3\times 7$ elliptic columnar matrix extending Eq. (5.3) (`main.tex:897-902`). -/
noncomputable def matrix3D7Elliptic (k₁ k₂ : ℝ) (θ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 7) ℝ :=
  extendMatrix3D7 (matrix3D5Elliptic k₁ k₂ θ) a₁ a₂ t

lemma matrix3D7Elliptic_def (k₁ k₂ : ℝ) (θ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    matrix3D7Elliptic k₁ k₂ θ a₁ a₂ t =
      extendMatrix3D7 (matrix3D5Elliptic k₁ k₂ θ) a₁ a₂ t := by rfl

/-- Componentwise expansion of the $3\times 7$ separated flow in terms of the base $3\times 5$
separated flow (`main.tex:895-906`). -/
theorem separatedFlow_extendMatrix3D7_apply (A₀ : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (a₁ a₂ : ℝ → ℝ)
    (v₀ : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (f₃ f₄ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (r : Fin 3) :
    separatedFlow (extendMatrix3D7 A₀ a₁ a₂) (extendSpatialVec3D7 v₀ f₃ f₄) z t r =
      separatedFlow A₀ v₀ z t r + if r = 2 then a₁ t * f₃ z + a₂ t * f₄ z else 0 := by
  rw [separatedFlow_apply, separatedFlow_apply, Fin.sum_univ_seven, Fin.sum_univ_five]
  simp only [extendMatrix3D7_def, extendSpatialVec3D7_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  split_ifs <;> ring

/-- The $3\times 7$ columnar extension preserves the spatial Jacobian determinant of any columnar
$3\times 5$ flow (`main.tex:895-906`). -/
theorem det_jacobianMatrix_extendMatrix3D7 (A₀ : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (a₁ a₂ : ℝ → ℝ)
    (v₀ : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (f₃ f₄ : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ)
    (hφ0 : DifferentiableAt ℝ (fun w ↦ separatedFlow A₀ v₀ w t 2) z)
    (hf₃ : DifferentiableAt ℝ f₃ z) (hf₄ : DifferentiableAt ℝ f₄ z)
    (hcol0 : partialDeriv 2 (fun w ↦ separatedFlow A₀ v₀ w t 0) z = 0)
    (hcol1 : partialDeriv 2 (fun w ↦ separatedFlow A₀ v₀ w t 1) z = 0)
    (hf₃_z3 : partialDeriv 2 f₃ z = 0) (hf₄_z3 : partialDeriv 2 f₄ z = 0) :
    (jacobianMatrix (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
        (extendSpatialVec3D7 v₀ f₃ f₄) w t) z).det =
      (jacobianMatrix (fun w ↦ separatedFlow A₀ v₀ w t) z).det := by
  have hr0 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 0) = fun w ↦ separatedFlow A₀ v₀ w t 0 := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply]; simp
  have hr1 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 1) = fun w ↦ separatedFlow A₀ v₀ w t 1 := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply]; simp
  have hr2 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 2) =
      fun w ↦ separatedFlow A₀ v₀ w t 2 + (a₁ t * f₃ w + a₂ t * f₄ w) := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply]; simp
  have ha1f3 : DifferentiableAt ℝ (fun w ↦ a₁ t * f₃ w) z := hf₃.const_mul (a₁ t)
  have ha2f4 : DifferentiableAt ℝ (fun w ↦ a₂ t * f₄ w) z := hf₄.const_mul (a₂ t)
  have ha34 : DifferentiableAt ℝ (fun w ↦ a₁ t * f₃ w + a₂ t * f₄ w) z := ha1f3.add ha2f4
  have hp2 : partialDeriv 2 (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 2) z =
      partialDeriv 2 (fun w ↦ separatedFlow A₀ v₀ w t 2) z := by
    rw [hr2, partialDeriv_add 2 hφ0 ha34, partialDeriv_add 2 ha1f3 ha2f4,
      partialDeriv_const_mul 2 (a₁ t) hf₃, partialDeriv_const_mul 2 (a₂ t) hf₄,
      hf₃_z3, hf₄_z3]; ring
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [jacobianMatrix_apply, hr0, hr1, hp2, hcol0, hcol1]; ring

/-- When a columnar $3\times 5$ flow $\varphi_0 = \mathrm{separatedFlow}\;A_0\;v_0$ with
$A_{0, 2, k}(t) = \delta_{k, 2} \theta'(t)$ and $v_0(z)_2 = z_3$ solves the 3D Euler--Boussinesq
equations with $\rho(z) = c_0 z_3$, and $a_1, a_2$ solve Eq. (3.4) with
$a(t) = \theta'(t) \ne 0$, the $3\times 7$ columnar extension also solves the 3D Euler--Boussinesq
equations (`main.tex:895-906`). -/
theorem isEulerBoussinesqSolution3D_extendMatrix3D7 (D : Set (Fin 3 → ℝ))
    (A₀ : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (v₀ : (Fin 3 → ℝ) → (Fin 5 → ℝ))
    (θ a₁ a₂ : ℝ → ℝ) (f₃ f₄ : (Fin 3 → ℝ) → ℝ) (c₀ : ℝ)
    (hsol₀ : IsEulerBoussinesqSolution3D D (separatedFlow A₀ v₀) (fun z _ ↦ c₀ * z 2))
    (hθ'_ne : ∀ t, deriv θ t ≠ 0)
    (hA₀_row2 : ∀ t, A₀ t 2 = ![0, 0, deriv θ t, 0, 0])
    (hv₀_2 : ∀ z, v₀ z 2 = z 2)
    (hA₀ : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ A₀ τ i j) s)
    (hA₀' : ∀ t i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A₀ s i j) t)
    (ha₁ : ∀ s, DifferentiableAt ℝ a₁ s) (ha₁' : ∀ t, DifferentiableAt ℝ (deriv a₁) t)
    (ha₂ : ∀ s, DifferentiableAt ℝ a₂ s) (ha₂' : ∀ t, DifferentiableAt ℝ (deriv a₂) t)
    (hf₃_diff : ∀ z ∈ D, DifferentiableAt ℝ f₃ z) (hf₄_diff : ∀ z ∈ D, DifferentiableAt ℝ f₄ z)
    (hcol0 : ∀ z ∈ D, ∀ t, partialDeriv 2 (fun w ↦ separatedFlow A₀ v₀ w t 0) z = 0)
    (hcol1 : ∀ z ∈ D, ∀ t, partialDeriv 2 (fun w ↦ separatedFlow A₀ v₀ w t 1) z = 0)
    (hf₃_z3 : ∀ z ∈ D, partialDeriv 2 f₃ z = 0) (hf₄_z3 : ∀ z ∈ D, partialDeriv 2 f₄ z = 0)
    (ha₁_ode : ∀ t, deriv θ t * deriv (deriv a₁) t -
      (deriv (deriv (deriv θ)) t + c₀) * a₁ t = 0)
    (ha₂_ode : ∀ t, deriv θ t * deriv (deriv a₂) t -
      (deriv (deriv (deriv θ)) t + c₀) * a₂ t = 0) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (extendMatrix3D7 A₀ a₁ a₂) (extendSpatialVec3D7 v₀ f₃ f₄))
      (fun z _ ↦ c₀ * z 2) := by
  rcases (isEulerBoussinesqSolution3D_iff D (separatedFlow A₀ v₀) (fun z _ ↦ c₀ * z 2)).mp
    hsol₀ with ⟨hdet_ne, hdet_t, hρ_t, hvort₀⟩
  have hφ0_2_eq : ∀ w t, separatedFlow A₀ v₀ w t 2 = deriv θ t * w 2 := fun w t ↦ by
    rw [separatedFlow_apply, Fin.sum_univ_five, hA₀_row2 t, hv₀_2 w]; simp
  have hdet_eq : ∀ z ∈ D, ∀ t,
      (jacobianMatrix (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
        (extendSpatialVec3D7 v₀ f₃ f₄) w t) z).det =
      (jacobianMatrix (fun w ↦ separatedFlow A₀ v₀ w t) z).det := fun z hz t ↦ by
    refine det_jacobianMatrix_extendMatrix3D7 A₀ a₁ a₂ v₀ f₃ f₄ z t ?_
      (hf₃_diff z hz) (hf₄_diff z hz) (hcol0 z hz t) (hcol1 z hz t) (hf₃_z3 z hz) (hf₄_z3 z hz)
    have h2 : (fun w ↦ separatedFlow A₀ v₀ w t 2) = fun w : Fin 3 → ℝ ↦ deriv θ t * w 2 :=
      funext fun w ↦ hφ0_2_eq w t
    rw [h2]; exact (differentiableAt_pi.mp differentiableAt_id 2).const_mul (deriv θ t)
  rw [isEulerBoussinesqSolution3D_iff]
  refine ⟨fun z hz t ↦ by rw [hdet_eq z hz t]; exact hdet_ne z hz t,
    fun z hz t ↦ by
      have hfun : (fun s ↦ (jacobianMatrix (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
          (extendSpatialVec3D7 v₀ f₃ f₄) w s) z).det) =
          fun s ↦ (jacobianMatrix (fun w ↦ separatedFlow A₀ v₀ w s) z).det :=
        funext fun s ↦ hdet_eq z hz s
      rw [hfun]; exact hdet_t z hz t,
    hρ_t, fun z hz t ↦ ?_⟩
  have hA7 : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ extendMatrix3D7 A₀ a₁ a₂ τ i j) s := by
    intro s i j
    fin_cases j
    · exact hA₀ s i 0
    · exact hA₀ s i 1
    · exact hA₀ s i 2
    · exact hA₀ s i 3
    · exact hA₀ s i 4
    · change DifferentiableAt ℝ (fun τ ↦ if i = 2 then a₁ τ else 0) s
      split_ifs; exacts [ha₁ s, differentiableAt_const 0]
    · change DifferentiableAt ℝ (fun τ ↦ if i = 2 then a₂ τ else 0) s
      split_ifs; exacts [ha₂ s, differentiableAt_const 0]
  have hA7' : ∀ i j,
      DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (extendMatrix3D7 A₀ a₁ a₂) s i j) t := by
    intro i j
    fin_cases j
    · simpa [matrixTimeDeriv_apply, extendMatrix3D7] using hA₀' t i 0
    · simpa [matrixTimeDeriv_apply, extendMatrix3D7] using hA₀' t i 1
    · simpa [matrixTimeDeriv_apply, extendMatrix3D7] using hA₀' t i 2
    · simpa [matrixTimeDeriv_apply, extendMatrix3D7] using hA₀' t i 3
    · simpa [matrixTimeDeriv_apply, extendMatrix3D7] using hA₀' t i 4
    · fin_cases i <;>
        simp [matrixTimeDeriv_apply, extendMatrix3D7, deriv_const, differentiableAt_const, ha₁' t]
    · fin_cases i <;>
        simp [matrixTimeDeriv_apply, extendMatrix3D7, deriv_const, differentiableAt_const, ha₂' t]
  have hr0 : (fun w ↦ timeDeriv2Vec (separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄)) w t 0) =
      fun w ↦ timeDeriv2Vec (separatedFlow A₀ v₀) w t 0 := by
    ext w; rw [timeDeriv2Vec_separatedFlow _ _ w t hA7 hA7',
      timeDeriv2Vec_separatedFlow _ _ w t hA₀ (hA₀' t)]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Fin.sum_univ_five,
      matrixTimeDeriv_apply, extendMatrix3D7_def, extendSpatialVec3D7_def]
  have hr1 : (fun w ↦ timeDeriv2Vec (separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄)) w t 1) =
      fun w ↦ timeDeriv2Vec (separatedFlow A₀ v₀) w t 1 := by
    ext w; rw [timeDeriv2Vec_separatedFlow _ _ w t hA7 hA7',
      timeDeriv2Vec_separatedFlow _ _ w t hA₀ (hA₀' t)]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, Fin.sum_univ_five,
      matrixTimeDeriv_apply, extendMatrix3D7_def, extendSpatialVec3D7_def]
  have h20 : ∀ k : Fin 5, k ≠ 2 → ∀ s, A₀ s 2 k = 0 := by
    intro k hk s; have h := congr_fun (hA₀_row2 s) k
    fin_cases k <;> try (exfalso; exact hk rfl)
    all_goals simpa using h
  have h22 : ∀ s, A₀ s 2 2 = deriv θ s := fun s ↦ by simpa using congr_fun (hA₀_row2 s) 2
  have hd20 : ∀ k : Fin 5, k ≠ 2 →
      matrixTimeDeriv (matrixTimeDeriv A₀) t 2 k = 0 := fun k hk ↦ by
    have h1 : (fun s ↦ A₀ s 2 k) = fun _ ↦ 0 := funext (h20 k hk)
    simp [matrixTimeDeriv_apply, h1]
  have hd22 : matrixTimeDeriv (matrixTimeDeriv A₀) t 2 2 = deriv (deriv (deriv θ)) t := by
    have h1 : (fun s ↦ A₀ s 2 2) = deriv θ := funext h22
    simp [matrixTimeDeriv_apply, h1]
  have hr2_0 : (fun w ↦ timeDeriv2Vec (separatedFlow A₀ v₀) w t 2) =
      fun w : Fin 3 → ℝ ↦ deriv (deriv (deriv θ)) t * w 2 := by
    ext w; rw [timeDeriv2Vec_separatedFlow _ _ w t hA₀ (hA₀' t), Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, hd20 0 (by decide), hd20 1 (by decide), hd20 3 (by decide),
      hd20 4 (by decide), hd22, hv₀_2 w]; ring
  have hr2_7 : (fun w ↦ timeDeriv2Vec (separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄)) w t 2) =
      fun w : Fin 3 → ℝ ↦ deriv (deriv (deriv θ)) t * w 2 +
        (deriv (deriv a₁) t * f₃ w + deriv (deriv a₂) t * f₄ w) := by
    ext w; rw [timeDeriv2Vec_separatedFlow _ _ w t hA7 hA7', Matrix.mulVec, dotProduct,
      Fin.sum_univ_seven]
    simp only [matrixTimeDeriv_apply, extendMatrix3D7_def, extendSpatialVec3D7_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte]
    have h0 := hd20 0 (by decide); have h1 := hd20 1 (by decide)
    have h3 := hd20 3 (by decide); have h4 := hd20 4 (by decide)
    simp only [matrixTimeDeriv_apply] at h0 h1 h3 h4 hd22
    rw [h0, h1, h3, h4, hd22, hv₀_2 w]; ring
  have hφ7_0 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 0) = fun w ↦ separatedFlow A₀ v₀ w t 0 := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply]; simp
  have hφ7_1 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 1) = fun w ↦ separatedFlow A₀ v₀ w t 1 := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply]; simp
  have hφ0_2 : (fun w ↦ separatedFlow A₀ v₀ w t 2) = fun w : Fin 3 → ℝ ↦ deriv θ t * w 2 :=
    funext fun w ↦ hφ0_2_eq w t
  have hφ7_2 : (fun w ↦ separatedFlow (extendMatrix3D7 A₀ a₁ a₂)
      (extendSpatialVec3D7 v₀ f₃ f₄) w t 2) =
      fun w : Fin 3 → ℝ ↦ deriv θ t * w 2 + (a₁ t * f₃ w + a₂ t * f₄ w) := by
    ext w; rw [separatedFlow_extendMatrix3D7_apply, hφ0_2_eq]; simp
  have hv0 := hvort₀ z hz t
  rw [vorticityLHS3D_def, Fin.sum_univ_three, hr2_0, hφ0_2] at hv0
  rw [vorticityLHS3D_def, Fin.sum_univ_three, hr0, hr1, hr2_7, hφ7_0, hφ7_1, hφ7_2]
  have hz2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 2) z :=
    differentiableAt_pi.mp differentiableAt_id 2
  have hgrad_c : ∀ α : ℝ,
      spatialGrad (fun w : Fin 3 → ℝ ↦ α * w 2) z = α • stdBasisVec 3 2 := fun α ↦ by
    rw [spatialGrad_const_mul α hz2, spatialGrad_coord]
  have hgrad_comb : ∀ α β γ : ℝ,
      spatialGrad (fun w : Fin 3 → ℝ ↦ α * w 2 + (β * f₃ w + γ * f₄ w)) z =
        α • stdBasisVec 3 2 + (β • spatialGrad f₃ z + γ • spatialGrad f₄ z) := fun α β γ ↦ by
    have h1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ α * w 2) z := hz2.const_mul α
    have h2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ β * f₃ w) z := (hf₃_diff z hz).const_mul β
    have h3 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ γ * f₄ w) z := (hf₄_diff z hz).const_mul γ
    have h23 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ β * f₃ w + γ * f₄ w) z := h2.add h3
    rw [spatialGrad_add h1 h23, hgrad_c α, spatialGrad_add h2 h3,
      spatialGrad_const_mul β (hf₃_diff z hz), spatialGrad_const_mul γ (hf₄_diff z hz)]
  rw [hgrad_c (deriv (deriv (deriv θ)) t), hgrad_c (deriv θ t), hgrad_c c₀] at hv0
  rw [hgrad_comb (deriv (deriv (deriv θ)) t) (deriv (deriv a₁) t) (deriv (deriv a₂) t),
    hgrad_comb (deriv θ t) (a₁ t) (a₂ t), hgrad_c c₀]
  have ha₁_t := ha₁_ode t; have ha₂_t := ha₂_ode t
  have h34_t : deriv (deriv a₁) t * a₂ t - deriv (deriv a₂) t * a₁ t = 0 := by
    apply mul_left_cancel₀ (hθ'_ne t); linear_combination a₂ t * ha₁_t - a₁ t * ha₂_t
  ext c
  have hv0c := congr_fun hv0 c
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, crossProduct_apply_zero, crossProduct_apply_one,
      crossProduct_apply_two, stdBasisVec_apply, spatialGrad_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, hf₃_z3 z hz, hf₄_z3 z hz] at hv0c ⊢
  · linear_combination hv0c + partialDeriv 1 f₃ z * ha₁_t + partialDeriv 1 f₄ z * ha₂_t
  · linear_combination hv0c - partialDeriv 0 f₃ z * ha₁_t - partialDeriv 0 f₄ z * ha₂_t
  · linear_combination hv0c +
      (partialDeriv 0 f₃ z * partialDeriv 1 f₄ z -
        partialDeriv 1 f₃ z * partialDeriv 0 f₄ z) * h34_t


end Papers.arxiv_2309_09692
