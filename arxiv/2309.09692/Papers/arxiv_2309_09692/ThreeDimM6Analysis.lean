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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2309_09692.Defs
public import Papers.arxiv_2309_09692.ThreeDimM3
public import Papers.arxiv_2309_09692.ThreeDimM6

/-!
# Three-Dimensional $m = 6$ Analysis: General Periodic Family, Sign Erratum, and Global Solutions

This module complements `Papers.arxiv_2309_09692.ThreeDimM6` for Sections 5.3 and 5.4 of
Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact Solutions to the 2D and 3D
Euler--Boussinesq Equations in Lagrangian Coordinates* (`arXiv:2309.09692v1`):

* Section 5.3: explicit component formulas for the Cauchy invariant $h = (h^1, h^2, h^3)$ of
  `matrix3D6Case1`, and the general multi-parameter $k_1 = 0$ periodic family
  `generalPeriodicMatrix3D6Case1` together with its Jacobian determinant, column Wronskians,
  time-independent Cauchy invariant, and full 3D Euler--Boussinesq solution theorem.
* Section 5.4 (Eq. `\label{a3ratk}`): concrete counterexample showing the sign error in the
  absolute-value formula when $\ell_3'(t) < 0$, together with the sharp sign-corrected
  equivalences for $\ell_3'(t) < 0$ and all $\ell_3'(t) \ne 0$.
* Section 5.4 (Eqs. `\label{muut-ratk}` and `\label{l3ratk}`): full reconstruction of
  $(\ell_1, \ell_2, a_1^2, a_2^2)$, algebraic and differential verification of
  `SatisfiesSystem3D6Case2`, and global 3D Euler--Boussinesq solutions from `globalL3Solution`.

All results are proved under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators Filter
open scoped Topology

/-! ### Local Calculus and Fin 6 Separated-Flow Helpers -/

private lemma crossProduct_apply_zero (u v : Fin 3 → ℝ) :
    crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private lemma crossProduct_apply_one (u v : Fin 3 → ℝ) :
    crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private lemma crossProduct_apply_two (u v : Fin 3 → ℝ) :
    crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma det_jacobianMatrix_eq_separatedDet3D_fin_six
    (A : ℝ → Matrix (Fin 3) (Fin 6) ℝ) (v : (Fin 3 → ℝ) → (Fin 6 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin 6, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet3D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_three, separatedDet3D_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff,
    Nat.reduceAdd, Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, and_false,
    and_true, ↓reduceIte, add_zero, zero_add, jacobianMatrix_apply, matrixMinor3D_def,
    spatialMinor3D_def, det3Vec_eq, matrixCol_apply, spatialGrad_apply]
  ring

private lemma isEulerBoussinesqSolution3D_of_separated_fin_six
    (D : Set (Fin 3 → ℝ)) (A : ℝ → Matrix (Fin 3) (Fin 6) ℝ)
    (v : (Fin 3 → ℝ) → (Fin 6 → ℝ)) (ρ d : (Fin 3 → ℝ) → ℝ)
    (hv : ∀ z ∈ D, ∀ k : Fin 6, DifferentiableAt ℝ (fun w ↦ v w k) z)
    (hdet : ∀ z ∈ D, ∀ t : ℝ, separatedDet3D A v z t = d z) (hd_ne : ∀ z ∈ D, d z ≠ 0)
    (hvort : ∀ z ∈ D, ∀ t : ℝ, vorticityLHS3D (separatedFlow A v) ρ z t = 0) :
    IsEulerBoussinesqSolution3D D (separatedFlow A v) (fun z _ ↦ ρ z) := by
  rw [isEulerBoussinesqSolution3D_iff]; refine ⟨?_, ?_, fun z _ t ↦ deriv_const t (ρ z), hvort⟩
  · intro z hz t
    rw [det_jacobianMatrix_eq_separatedDet3D_fin_six A v z t (hv z hz), hdet z hz t]
    exact hd_ne z hz
  · intro z hz t
    have hconst : (fun s ↦ (jacobianMatrix (fun w ↦ separatedFlow A v w s) z).det) =
        fun _ ↦ d z := by
      ext s; rw [det_jacobianMatrix_eq_separatedDet3D_fin_six A v z s (hv z hz), hdet z hz s]
    rw [hconst, deriv_const]

private lemma partialDeriv_comp_proj2D (g : (Fin 2 → ℝ) → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    partialDeriv i (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z =
      if i = 0 then partialDeriv 0 g ![z 0, z 1]
      else if i = 1 then partialDeriv 1 g ![z 0, z 1] else 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![w 0, w 1]
      map_add' := fun u v ↦ by ext j; fin_cases j <;> rfl
      map_smul' := fun c u ↦ by ext j; fin_cases j <;> rfl
      cont := by fun_prop }
  by_cases hg : DifferentiableAt ℝ g ![z 0, z 1]
  · have hfd : fderiv ℝ (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z =
        (fderiv ℝ g ![z 0, z 1]).comp L := (hg.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [partialDeriv_def, hfd, ContinuousLinearMap.comp_apply]
    fin_cases i
    · simp [partialDeriv_def, show L (stdBasisVec 3 0) = stdBasisVec 2 0 from by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]]
    · simp [partialDeriv_def, show L (stdBasisVec 3 1) = stdBasisVec 2 1 from by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]]
    · simp [show L (stdBasisVec 3 2) = 0 from by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]]
  · have hnd : ¬DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z := fun hd ↦ by
      let incl : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 0, u 1, z 2]
      have hincl : DifferentiableAt ℝ incl ![z 0, z 1] := differentiableAt_pi.mpr fun j ↦ by
        fin_cases j
        · exact differentiableAt_apply 0 ![z 0, z 1]
        · exact differentiableAt_apply 1 ![z 0, z 1]
        · exact differentiableAt_const (z 2)
      have hiz : incl ![z 0, z 1] = z := by ext j; fin_cases j <;> rfl
      have heq : (fun u : Fin 2 → ℝ ↦ g ![incl u 0, incl u 1]) = g := by
        ext u; congr 1; ext j; fin_cases j <;> rfl
      exact hg (heq ▸ (hiz ▸ hd).comp ![z 0, z 1] hincl)
    simp only [partialDeriv_def, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hnd, zero_apply, ite_self]

private lemma columnWronskian_rotMatrix3DZ_mul {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j : Fin m) (t : ℝ)
    (hθ : DifferentiableAt ℝ θ t)
    (hBi : ∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r i) t)
    (hBj : ∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r j) t) :
    columnWronskian (fun s ↦ rotMatrix3DZ (θ s) * B s) i j t =
      2 * deriv θ t * (B t 0 i * B t 1 j - B t 1 i * B t 0 j) +
        columnWronskian B i j t := by
  have hd_col : ∀ k : Fin m, (∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r k) t) →
      deriv (fun s ↦ (rotMatrix3DZ (θ s) * B s) 0 k) t =
        (-Real.sin (θ t) * deriv θ t * B t 0 k + Real.cos (θ t) * deriv (fun s ↦ B s 0 k) t) -
        (Real.cos (θ t) * deriv θ t * B t 1 k + Real.sin (θ t) * deriv (fun s ↦ B s 1 k) t) ∧
      deriv (fun s ↦ (rotMatrix3DZ (θ s) * B s) 1 k) t =
        (Real.cos (θ t) * deriv θ t * B t 0 k + Real.sin (θ t) * deriv (fun s ↦ B s 0 k) t) +
        (-Real.sin (θ t) * deriv θ t * B t 1 k + Real.cos (θ t) * deriv (fun s ↦ B s 1 k) t) ∧
      deriv (fun s ↦ (rotMatrix3DZ (θ s) * B s) 2 k) t = deriv (fun s ↦ B s 2 k) t := by
    intro k hBk
    have h0 : (fun s ↦ (rotMatrix3DZ (θ s) * B s) 0 k) =
        fun s ↦ Real.cos (θ s) * B s 0 k - Real.sin (θ s) * B s 1 k := by
      ext s; simp only [rotMatrix3DZ_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]; ring
    have h1 : (fun s ↦ (rotMatrix3DZ (θ s) * B s) 1 k) =
        fun s ↦ Real.sin (θ s) * B s 0 k + Real.cos (θ s) * B s 1 k := by
      ext s; simp only [rotMatrix3DZ_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    have h2 : (fun s ↦ (rotMatrix3DZ (θ s) * B s) 2 k) = fun s ↦ B s 2 k := by
      ext s; simp only [rotMatrix3DZ_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add, one_mul]
    refine ⟨?_, ?_, by rw [h2]⟩
    · rw [h0, ((hθ.hasDerivAt.cos.fun_mul (hBk 0).hasDerivAt).fun_sub
        (hθ.hasDerivAt.sin.fun_mul (hBk 1).hasDerivAt)).deriv]
    · rw [h1, ((hθ.hasDerivAt.sin.fun_mul (hBk 0).hasDerivAt).fun_add
        (hθ.hasDerivAt.cos.fun_mul (hBk 1).hasDerivAt)).deriv]
  rcases hd_col i hBi with ⟨hi0, hi1, hi2⟩
  rcases hd_col j hBj with ⟨hj0, hj1, hj2⟩
  simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
    Fin.sum_univ_three, hi0, hi1, hi2, hj0, hj1, hj2]
  simp only [rotMatrix3DZ_def, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add,
    one_mul]
  linear_combination
    (2 * deriv θ t * (B t 0 i * B t 1 j - B t 1 i * B t 0 j) +
      deriv (fun s ↦ B s 0 i) t * B t 0 j + deriv (fun s ↦ B s 1 i) t * B t 1 j -
      deriv (fun s ↦ B s 0 j) t * B t 0 i - deriv (fun s ↦ B s 1 j) t * B t 1 i) *
      Real.cos_sq_add_sin_sq (θ t)

/-! ### Section 5.3: General Cauchy-Invariant Components and Multi-Parameter Periodic Family -/

/-- General component formulas for the 3D Cauchy invariant $h = (h^1, h^2, h^3)$ of
`matrix3D6Case1` with density $\rho(z) = c_1 z_1 + c_2 z_2 + c_3 z_3 + c_4 f^1(z_3) +
c_5 f^2(z_1, z_2) + c_6 f^3(z_1, z_2)$ when $(f^2, f^3)$ is an anti-CR pair and
$y_1 = y_2 = y_3 = y_4 = 0$. -/
theorem separatedCauchy3D_matrix3D6Case1_components (D₂ : Set (Fin 2 → ℝ))
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) (θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ f₁ : ℝ → ℝ)
    (f₂ f₃ : (Fin 2 → ℝ) → ℝ) (y : Fin 6 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hf₁ : DifferentiableAt ℝ f₁ (z 2))
    (hf₂ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z)
    (hf₃ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₂ : y 2 t = 0) (hy₃ : y 3 t = 0) :
    let A := matrix3D6Case1 θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂
    let Q := fun i j ↦ columnWronskian A i j t
    separatedCauchy3D A (spatialVec3D6Case1 f₁ f₂ f₃)
        (fun w ↦ c₁ * w 0 + c₂ * w 1 + c₃ * w 2 + c₄ * f₁ (w 2) +
          c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) y z t =
      ![Q 1 2 + Q 1 3 * deriv f₁ (z 2) -
          (Q 2 4 + c₃ * y 4 t) * partialDeriv 1 f₂ ![z 0, z 1] -
          (Q 3 4 + c₄ * y 4 t) * deriv f₁ (z 2) * partialDeriv 1 f₂ ![z 0, z 1] +
          (Q 2 5 + c₃ * y 5 t) * partialDeriv 0 f₂ ![z 0, z 1] +
          (Q 3 5 + c₄ * y 5 t) * deriv f₁ (z 2) * partialDeriv 0 f₂ ![z 0, z 1],
        -Q 0 2 - Q 0 3 * deriv f₁ (z 2) +
          (Q 2 4 + c₃ * y 4 t) * partialDeriv 0 f₂ ![z 0, z 1] +
          (Q 3 4 + c₄ * y 4 t) * deriv f₁ (z 2) * partialDeriv 0 f₂ ![z 0, z 1] +
          (Q 2 5 + c₃ * y 5 t) * partialDeriv 1 f₂ ![z 0, z 1] +
          (Q 3 5 + c₄ * y 5 t) * deriv f₁ (z 2) * partialDeriv 1 f₂ ![z 0, z 1],
        Q 0 1 +
          (Q 0 4 - Q 1 5 + c₁ * y 4 t - c₂ * y 5 t) * partialDeriv 1 f₂ ![z 0, z 1] -
          (Q 0 5 + Q 1 4 + c₁ * y 5 t + c₂ * y 4 t) * partialDeriv 0 f₂ ![z 0, z 1] -
          (Q 4 5 + c₅ * y 5 t - c₆ * y 4 t) *
            ((partialDeriv 0 f₂ ![z 0, z 1]) ^ 2 + (partialDeriv 1 f₂ ![z 0, z 1]) ^ 2)] := by
  intro A Q
  rcases (isAntiCRPair_iff D₂ f₂ f₃).mp hcr ![z 0, z 1] hz with ⟨hcr1, hcr2⟩
  have hf31 : partialDeriv 1 f₃ ![z 0, z 1] = -partialDeriv 0 f₂ ![z 0, z 1] := by linarith
  have hf30 : partialDeriv 0 f₃ ![z 0, z 1] = partialDeriv 1 f₂ ![z 0, z 1] := by linarith
  have hz0 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 0) z :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hz1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 1) z :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hz2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 2) z :=
    differentiableAt_pi.mp differentiableAt_id 2
  have hf1z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₁ (w 2)) z := hf₁.comp z hz2
  have hp_ρ : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₁ * w 0 + c₂ * w 1 + c₃ * w 2 + c₄ * f₁ (w 2) +
        c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) z =
      c₁ * (if (0 : Fin 3) = i then 1 else 0) +
      c₂ * (if (1 : Fin 3) = i then 1 else 0) +
      c₃ * (if (2 : Fin 3) = i then 1 else 0) +
      c₄ * (if (2 : Fin 3) = i then deriv f₁ (z 2) else 0) +
      c₅ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z +
      c₆ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z := fun i ↦ by
    have d1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₁ * w 0) z := hz0.const_mul c₁
    have d2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₂ * w 1) z := hz1.const_mul c₂
    have d3 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₃ * w 2) z := hz2.const_mul c₃
    have d4 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₄ * f₁ (w 2)) z := hf1z.const_mul c₄
    have d5 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₅ * f₂ ![w 0, w 1]) z := hf₂.const_mul c₅
    have d6 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₆ * f₃ ![w 0, w 1]) z := hf₃.const_mul c₆
    rw [partialDeriv_add i ((((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5) d6,
      partialDeriv_add i (((d1.fun_add d2).fun_add d3).fun_add d4) d5,
      partialDeriv_add i ((d1.fun_add d2).fun_add d3) d4,
      partialDeriv_add i (d1.fun_add d2) d3, partialDeriv_add i d1 d2,
      partialDeriv_const_mul i c₁ hz0, partialDeriv_const_mul i c₂ hz1,
      partialDeriv_const_mul i c₃ hz2, partialDeriv_const_mul i c₄ hf1z,
      partialDeriv_const_mul i c₅ hf₂, partialDeriv_const_mul i c₆ hf₃,
      partialDeriv_id_apply, partialDeriv_id_apply, partialDeriv_id_apply,
      partialDeriv_comp_coord i 2 hf₁]
  rw [separatedCauchy3D_def]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    hy₀, hy₁, hy₂, hy₃, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, spatialCrossGrad_def, crossProduct_apply_zero, crossProduct_apply_one,
        crossProduct_apply_two, spatialGrad_apply, spatialVec3D6Case1_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, partialDeriv_id_apply,
        partialDeriv_comp_coord _ 2 hf₁, hp_ρ, partialDeriv_comp_proj2D,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, hf31, hf30, Q]
      ring

/-- General multi-parameter $k_1 = 0$ periodic $3 \times 6$ matrix family in Section 5.3,
parameterized by $(c_{12}, c_{13}, c_{23}, k_2)$ and $(\theta, \mu)$. -/
noncomputable def generalPeriodicMatrix3D6Case1 (c₁₂ c₁₃ c₂₃ k₂ : ℝ) (θ μ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 6) ℝ :=
  let b₁₁ : ℝ → ℝ :=
    fun s ↦ Real.sqrt ((c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂) / deriv μ s)
  let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
  let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * (c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)) * b₂₂ s
  let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
  matrix3D6Case1 θ b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
    (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s)) t

lemma generalPeriodicMatrix3D6Case1_def (c₁₂ c₁₃ c₂₃ k₂ : ℝ) (θ μ : ℝ → ℝ) (t : ℝ) :
    generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ t =
      let b₁₁ : ℝ → ℝ :=
        fun s ↦ Real.sqrt ((c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂) / deriv μ s)
      let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
      let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * (c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)) * b₂₂ s
      let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
      matrix3D6Case1 θ b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
        (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s)) t := by
  rfl

/-- Exact Jacobian determinant expansion for the general $k_1 = 0$ periodic family
`generalPeriodicMatrix3D6Case1`: the volume constraint holds identically and the determinant
equals $f^2_{100} + f^2_{010} (f^1)'(z_3)$. -/
theorem separatedDet3D_generalPeriodicMatrix3D6Case1 (D₂ : Set (Fin 2 → ℝ))
    (c₁₂ c₁₃ c₂₃ k₂ : ℝ) (θ μ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hk₂ : k₂ ≠ 0) (hμ_pos : 0 < deriv μ t)
    (hdenom_pos : 0 < c₂₃ * Real.cos (μ t) + c₁₃ * Real.sin (μ t) - c₁₂)
    (hf₁ : DifferentiableAt ℝ f₁ (z 2)) :
    separatedDet3D (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ)
        (spatialVec3D6Case1 f₁ f₂ f₃) z t =
      partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2) := by
  let b₁₁ : ℝ → ℝ :=
    fun s ↦ Real.sqrt ((c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂) / deriv μ s)
  let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
  let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * (c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)) * b₂₂ s
  let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
  have hb₁₁_ne : b₁₁ t ≠ 0 := Real.sqrt_ne_zero'.mpr (div_pos hdenom_pos hμ_pos)
  have hμ_ne : deriv μ t ≠ 0 := ne_of_gt hμ_pos
  have hvol :
      b₁₁ t * b₂₂ t * b₃₅ t * ((Real.cos (μ t)) ^ 2 + (Real.sin (μ t)) ^ 2) + 1 = 0 := by
    rw [Real.cos_sq_add_sin_sq]; dsimp [b₂₂, b₃₅]; field_simp [hk₂, hμ_ne, hb₁₁_ne]; ring
  have hA : generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ =
      matrix3D6Case1 θ b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
        (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s)) :=
    funext (generalPeriodicMatrix3D6Case1_def c₁₂ c₁₃ c₂₃ k₂ θ μ)
  rw [hA]
  exact separatedDet3D_matrix3D6Case1 D₂ θ b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
    (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s)) f₁ f₂ f₃ z t hz hcr hf₁ hvol

/-- Exact evaluation of all 15 column Wronskians $Q_{ij}$ for `generalPeriodicMatrix3D6Case1`. -/
theorem columnWronskian_generalPeriodicMatrix3D6Case1 (c₁₂ c₁₃ c₂₃ k₂ : ℝ) (θ μ : ℝ → ℝ) (t : ℝ)
    (hk₂ : k₂ ≠ 0) (hparam : k₂ ^ 2 * (c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2) = 1)
    (hθ : DifferentiableAt ℝ θ t) (hμ : DifferentiableAt ℝ μ t)
    (hμ' : DifferentiableAt ℝ (deriv μ) t) (hμ_pos : ∀ s, 0 < deriv μ s)
    (hdenom_pos : ∀ s, 0 < c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂)
    (hθ_ode : 2 * k₂ * deriv θ t =
      -deriv μ t / (c₂₃ * Real.cos (μ t) + c₁₃ * Real.sin (μ t) - c₁₂)) :
    let A := generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ
    columnWronskian A 0 1 t = c₁₂ ∧
      columnWronskian A 0 2 t = c₁₃ ∧
      columnWronskian A 0 3 t = c₂₃ ∧
      columnWronskian A 1 2 t = c₂₃ ∧
      columnWronskian A 1 3 t = -c₁₃ ∧
      columnWronskian A 2 3 t = -c₁₂ ∧
      (∀ i : Fin 6, i < 4 → columnWronskian A i 4 t = 0 ∧ columnWronskian A i 5 t = 0) ∧
      columnWronskian A 4 5 t = k₂ ^ 2 * (deriv μ t) ^ 3 := by
  intro A
  let D : ℝ → ℝ := fun s ↦ c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂
  let N : ℝ → ℝ := fun s ↦ c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)
  let b₁₁ : ℝ → ℝ := fun s ↦ Real.sqrt (D s / deriv μ s)
  let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
  let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * N s * b₂₂ s
  let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
  let B : ℝ → Matrix (Fin 3) (Fin 6) ℝ :=
    upperMatrix3D6Case1 b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
      (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s))
  have hA_eq : A = fun s ↦ rotMatrix3DZ (θ s) * B s := by
    ext s i j; dsimp only [A]; rw [generalPeriodicMatrix3D6Case1_def, matrix3D6Case1_def]
  have hD_pos : ∀ s, 0 < D s := hdenom_pos
  have hD_ne : ∀ s, D s ≠ 0 := fun s ↦ ne_of_gt (hD_pos s)
  have hμ_ne : ∀ s, deriv μ s ≠ 0 := fun s ↦ ne_of_gt (hμ_pos s)
  have hb₁₁_ne : ∀ s, b₁₁ s ≠ 0 := fun s ↦ Real.sqrt_ne_zero'.mpr (div_pos (hD_pos s) (hμ_pos s))
  have hb₁₁_sq : ∀ s, (b₁₁ s) ^ 2 = D s / deriv μ s :=
    fun s ↦ Real.sq_sqrt (le_of_lt (div_pos (hD_pos s) (hμ_pos s)))
  have hD_has : HasDerivAt D (-N t * deriv μ t) t := by
    have h1 := ((hμ.hasDerivAt.cos.const_mul c₂₃).fun_add
      (hμ.hasDerivAt.sin.const_mul c₁₃)).fun_sub (hasDerivAt_const t c₁₂)
    convert h1 using 1; dsimp [N]; ring
  have hN_has : HasDerivAt N ((D t + c₁₂) * deriv μ t) t := by
    have h1 := (hμ.hasDerivAt.sin.const_mul c₂₃).fun_sub (hμ.hasDerivAt.cos.const_mul c₁₃)
    convert h1 using 1; dsimp [D]; ring
  have hb₁₁_diff : DifferentiableAt ℝ b₁₁ t :=
    (hD_has.differentiableAt.div hμ' (hμ_ne t)).sqrt (ne_of_gt (div_pos (hD_pos t) (hμ_pos t)))
  have hb₂₂_diff : DifferentiableAt ℝ b₂₂ t :=
    (differentiableAt_const (1 : ℝ)).div ((hμ'.const_mul k₂).mul hb₁₁_diff)
      (mul_ne_zero (mul_ne_zero hk₂ (hμ_ne t)) (hb₁₁_ne t))
  have hb₁₂_diff : DifferentiableAt ℝ b₁₂ t :=
    (hN_has.differentiableAt.const_mul k₂).mul hb₂₂_diff
  have hb₃₅_diff : DifferentiableAt ℝ b₃₅ t := hμ'.const_mul (-k₂)
  have hcμ_diff : DifferentiableAt ℝ (fun s ↦ Real.cos (μ s)) t :=
    hμ.hasDerivAt.cos.differentiableAt
  have hsμ_diff : DifferentiableAt ℝ (fun s ↦ Real.sin (μ s)) t :=
    hμ.hasDerivAt.sin.differentiableAt
  have hB_diff : ∀ k : Fin 6, ∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r k) t := by
    intro k r
    fin_cases k <;> fin_cases r <;>
      simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, mul_zero] <;>
      first | exact differentiableAt_const 0 | exact hb₁₁_diff | exact hb₁₂_diff | exact hb₂₂_diff
            | exact (hcμ_diff.mul hb₁₁_diff).add (hsμ_diff.mul hb₁₂_diff)
            | exact (hsμ_diff.neg.mul hb₁₁_diff).add (hcμ_diff.mul hb₁₂_diff)
            | exact hsμ_diff.mul hb₂₂_diff | exact hcμ_diff.mul hb₂₂_diff
            | exact hcμ_diff.mul hb₃₅_diff | exact hsμ_diff.neg.mul hb₃₅_diff
  have hpyth : (D t + c₁₂) ^ 2 + (N t) ^ 2 = c₂₃ ^ 2 + c₁₃ ^ 2 := by
    dsimp [D, N]; linear_combination (c₂₃ ^ 2 + c₁₃ ^ 2) * Real.cos_sq_add_sin_sq (μ t)
  have hratio : (fun s ↦ b₁₂ s / b₁₁ s) = fun s ↦ N s / D s := by
    ext s; dsimp [b₁₂, b₂₂]; field_simp [hk₂, hμ_ne s, hb₁₁_ne s, hD_ne s]
    rw [hb₁₁_sq s]; field_simp [hμ_ne s]
  have hratio_deriv :
      deriv (fun s ↦ b₁₂ s / b₁₁ s) t = deriv μ t * (-1 / k₂ ^ 2 - c₁₂ * D t) / (D t) ^ 2 := by
    rw [hratio, (hN_has.fun_div hD_has (hD_ne t)).deriv]
    field_simp [hk₂, hD_ne t]
    linear_combination deriv μ t * (k₂ ^ 2 * hpyth - hparam)
  have hW_b11_b12 :
      deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t = 1 / (k₂ ^ 2 * D t) + c₁₂ := by
    have hdiv : deriv (fun s ↦ b₁₂ s / b₁₁ s) t =
        (deriv b₁₂ t * b₁₁ t - b₁₂ t * deriv b₁₁ t) / (b₁₁ t) ^ 2 :=
      deriv_div hb₁₂_diff hb₁₁_diff (hb₁₁_ne t)
    have h1 : deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t =
        -(b₁₁ t) ^ 2 * deriv (fun s ↦ b₁₂ s / b₁₁ s) t := by
      rw [hdiv]; field_simp [hb₁₁_ne t]; ring
    rw [h1, hb₁₁_sq t, hratio_deriv]; field_simp [hk₂, hμ_ne t, hD_ne t]; ring
  have hQ01 : columnWronskian A 0 1 t = c₁₂ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 0 1 t hθ (hB_diff 0) (hB_diff 1)]
    have hQB : columnWronskian B 0 1 t = deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t := by
      simp [B, columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
        upperMatrix3D6Case1_def, Fin.sum_univ_three]
    have hB01 : B t 0 0 * B t 1 1 - B t 1 0 * B t 0 1 = 1 / (k₂ * deriv μ t) := by
      simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, b₂₂]
      field_simp [hk₂, hμ_ne t, hb₁₁_ne t]; ring
    rw [hQB, hB01, hW_b11_b12]
    have hth : deriv θ t = -deriv μ t / (2 * k₂ * D t) := by
      change 2 * k₂ * deriv θ t = -deriv μ t / D t at hθ_ode
      field_simp [hk₂, hD_ne t] at hθ_ode ⊢; linarith
    rw [hth]; field_simp [hk₂, hμ_ne t, hD_ne t]; ring
  have hd_B20 : deriv (fun s ↦ B s 0 2) t =
      (-Real.sin (μ t) * deriv μ t * b₁₁ t + Real.cos (μ t) * deriv b₁₁ t) +
      (Real.cos (μ t) * deriv μ t * b₁₂ t + Real.sin (μ t) * deriv b₁₂ t) := by
    have h : (fun s ↦ B s 0 2) = fun s ↦ Real.cos (μ s) * b₁₁ s + Real.sin (μ s) * b₁₂ s := by
      ext s; simp [B, upperMatrix3D6Case1_def]
    rw [h, ((hμ.hasDerivAt.cos.fun_mul hb₁₁_diff.hasDerivAt).fun_add
      (hμ.hasDerivAt.sin.fun_mul hb₁₂_diff.hasDerivAt)).deriv]
  have hd_B21 : deriv (fun s ↦ B s 1 2) t =
      Real.cos (μ t) * deriv μ t * b₂₂ t + Real.sin (μ t) * deriv b₂₂ t := by
    have h : (fun s ↦ B s 1 2) = fun s ↦ Real.sin (μ s) * b₂₂ s := by
      ext s; simp [B, upperMatrix3D6Case1_def]
    rw [h, (hμ.hasDerivAt.sin.fun_mul hb₂₂_diff.hasDerivAt).deriv]
  have hd_B30 : deriv (fun s ↦ B s 0 3) t =
      (-Real.cos (μ t) * deriv μ t * b₁₁ t - Real.sin (μ t) * deriv b₁₁ t) +
      (-Real.sin (μ t) * deriv μ t * b₁₂ t + Real.cos (μ t) * deriv b₁₂ t) := by
    have h : (fun s ↦ B s 0 3) = fun s ↦ -Real.sin (μ s) * b₁₁ s + Real.cos (μ s) * b₁₂ s := by
      ext s; simp [B, upperMatrix3D6Case1_def]
    rw [h, ((hμ.hasDerivAt.sin.fun_neg.fun_mul hb₁₁_diff.hasDerivAt).fun_add
      (hμ.hasDerivAt.cos.fun_mul hb₁₂_diff.hasDerivAt)).deriv]; ring
  have hd_B31 : deriv (fun s ↦ B s 1 3) t =
      -Real.sin (μ t) * deriv μ t * b₂₂ t + Real.cos (μ t) * deriv b₂₂ t := by
    have h : (fun s ↦ B s 1 3) = fun s ↦ Real.cos (μ s) * b₂₂ s := by
      ext s; simp [B, upperMatrix3D6Case1_def]
    rw [h, (hμ.hasDerivAt.cos.fun_mul hb₂₂_diff.hasDerivAt).deriv]
  have hG00 : deriv μ t * (b₁₁ t) ^ 2 = D t := by rw [hb₁₁_sq t]; field_simp [hμ_ne t]
  have hG01 : deriv μ t * (b₁₁ t * b₁₂ t) = N t := by
    dsimp [b₁₂, b₂₂]; field_simp [hk₂, hμ_ne t, hb₁₁_ne t]
  have hG11 : deriv μ t * ((b₁₂ t) ^ 2 + (b₂₂ t) ^ 2) = -D t - 2 * c₁₂ := by
    dsimp [b₁₂, b₂₂]; field_simp [hk₂, hμ_ne t, hb₁₁_ne t]
    rw [hb₁₁_sq t]; field_simp [hμ_ne t, hD_ne t]
    linear_combination k₂ ^ 2 * hpyth - hparam
  have hQ01_exp :
      2 * deriv θ t * (b₁₁ t * b₂₂ t) + (deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t) = c₁₂ := by
    have h1 := hQ01
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 0 1 t hθ (hB_diff 0) (hB_diff 1)] at h1
    simp only [B, columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.sum_univ_three, deriv_const, zero_mul, mul_zero, add_zero, sub_zero]
      at h1
    linarith
  have hQ02 : columnWronskian A 0 2 t = c₁₃ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 0 2 t hθ (hB_diff 0) (hB_diff 2)]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd_B20, hd_B21]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero]
    have hlin : Real.sin (μ t) * c₁₂ + Real.sin (μ t) * D t - Real.cos (μ t) * N t = c₁₃ := by
      dsimp [D, N]; linear_combination c₁₃ * Real.cos_sq_add_sin_sq (μ t)
    linear_combination Real.sin (μ t) * hQ01_exp + Real.sin (μ t) * hG00 -
      Real.cos (μ t) * hG01 + hlin
  have hQ03 : columnWronskian A 0 3 t = c₂₃ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 0 3 t hθ (hB_diff 0) (hB_diff 3)]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd_B30, hd_B31]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero]
    have hlin : Real.cos (μ t) * c₁₂ + Real.cos (μ t) * D t + Real.sin (μ t) * N t = c₂₃ := by
      dsimp [D, N]; linear_combination c₂₃ * Real.cos_sq_add_sin_sq (μ t)
    linear_combination Real.cos (μ t) * hQ01_exp + Real.cos (μ t) * hG00 +
      Real.sin (μ t) * hG01 + hlin
  have hQ12 : columnWronskian A 1 2 t = c₂₃ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 1 2 t hθ (hB_diff 1) (hB_diff 2)]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd_B20, hd_B21]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    have hlin : -Real.cos (μ t) * c₁₂ + Real.sin (μ t) * N t -
        Real.cos (μ t) * (-D t - 2 * c₁₂) = c₂₃ := by
      dsimp [D, N]; linear_combination c₂₃ * Real.cos_sq_add_sin_sq (μ t)
    linear_combination -Real.cos (μ t) * hQ01_exp + Real.sin (μ t) * hG01 -
      Real.cos (μ t) * hG11 + hlin
  have hQ13 : columnWronskian A 1 3 t = -c₁₃ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 1 3 t hθ (hB_diff 1) (hB_diff 3)]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd_B30, hd_B31]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    have hlin : Real.sin (μ t) * c₁₂ + Real.cos (μ t) * N t +
        Real.sin (μ t) * (-D t - 2 * c₁₂) = -c₁₃ := by
      dsimp [D, N]; linear_combination -c₁₃ * Real.cos_sq_add_sin_sq (μ t)
    linear_combination Real.sin (μ t) * hQ01_exp + Real.cos (μ t) * hG01 +
      Real.sin (μ t) * hG11 + hlin
  have hQ23 : columnWronskian A 2 3 t = -c₁₂ := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 2 3 t hθ (hB_diff 2) (hB_diff 3)]
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd_B20, hd_B21, hd_B30, hd_B31]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero]
    linear_combination
      (2 * deriv θ t * (b₁₁ t * b₂₂ t) + deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t +
        deriv μ t * ((b₁₁ t) ^ 2 + (b₁₂ t) ^ 2 + (b₂₂ t) ^ 2)) *
        Real.cos_sq_add_sin_sq (μ t) + hQ01_exp + hG00 + hG11
  have hQ_mixed : ∀ i : Fin 6, i < 4 →
      columnWronskian A i 4 t = 0 ∧ columnWronskian A i 5 t = 0 := by
    intro i hi; rw [hA_eq]
    fin_cases i <;> try (exfalso; revert hi; decide)
    all_goals
      constructor <;>
        (rw [columnWronskian_rotMatrix3DZ_mul θ B _ _ t hθ (hB_diff _) (hB_diff _)];
         simp [B, columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
           upperMatrix3D6Case1_def, Fin.sum_univ_three])
  have hQ45 : columnWronskian A 4 5 t = k₂ ^ 2 * (deriv μ t) ^ 3 := by
    rw [hA_eq, columnWronskian_rotMatrix3DZ_mul θ B 4 5 t hθ (hB_diff 4) (hB_diff 5)]
    have hd4 : deriv (fun s ↦ B s 2 4) t =
        -Real.sin (μ t) * deriv μ t * b₃₅ t + Real.cos (μ t) * deriv b₃₅ t := by
      have h : (fun s ↦ B s 2 4) = fun s ↦ Real.cos (μ s) * b₃₅ s := by
        ext s; simp [B, upperMatrix3D6Case1_def]
      rw [h, (hμ.hasDerivAt.cos.fun_mul hb₃₅_diff.hasDerivAt).deriv]
    have hd5 : deriv (fun s ↦ B s 2 5) t =
        -Real.cos (μ t) * deriv μ t * b₃₅ t - Real.sin (μ t) * deriv b₃₅ t := by
      have h : (fun s ↦ B s 2 5) = fun s ↦ -Real.sin (μ s) * b₃₅ s := by
        ext s; simp [B, upperMatrix3D6Case1_def]
      rw [h, (hμ.hasDerivAt.sin.fun_neg.fun_mul hb₃₅_diff.hasDerivAt).deriv]; ring
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      Fin.sum_univ_three, hd4, hd5]
    simp only [B, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, add_zero, zero_add, b₃₅]
    linear_combination k₂ ^ 2 * (deriv μ t) ^ 3 * Real.cos_sq_add_sin_sq (μ t)
  exact ⟨hQ01, hQ02, hQ03, hQ12, hQ13, hQ23, hQ_mixed, hQ45⟩

/-- Explicit time-independent Cauchy invariant for the general $k_1 = 0$ multi-parameter periodic
family `generalPeriodicMatrix3D6Case1` with $\rho(z) = c_5 f^2(z_1, z_2) + c_6 f^3(z_1, z_2)$,
$y_5(t) = -k_2 \sin(\mu(t))$, and $y_6(t) = -k_2 \cos(\mu(t))$. -/
theorem separatedCauchy3D_generalPeriodicMatrix3D6Case1 (D₂ : Set (Fin 2 → ℝ))
    (c₁₂ c₁₃ c₂₃ k₂ c₅ c₆ c₅₆ : ℝ) (θ μ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 6 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hk₂ : k₂ ≠ 0) (hparam : k₂ ^ 2 * (c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2) = 1)
    (hθ : DifferentiableAt ℝ θ t) (hμ : DifferentiableAt ℝ μ t)
    (hμ' : DifferentiableAt ℝ (deriv μ) t) (hμ_pos : ∀ s, 0 < deriv μ s)
    (hdenom_pos : ∀ s, 0 < c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂)
    (hθ_ode : 2 * k₂ * deriv θ t =
      -deriv μ t / (c₂₃ * Real.cos (μ t) + c₁₃ * Real.sin (μ t) - c₁₂))
    (hμ_ode : k₂ ^ 2 * (deriv μ t) ^ 3 =
      k₂ * c₅ * Real.cos (μ t) - k₂ * c₆ * Real.sin (μ t) + c₅₆)
    (hf₁ : DifferentiableAt ℝ f₁ (z 2))
    (hf₂ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z)
    (hf₃ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₂ : y 2 t = 0) (hy₃ : y 3 t = 0)
    (hy₄ : y 4 t = -k₂ * Real.sin (μ t)) (hy₅ : y 5 t = -k₂ * Real.cos (μ t)) :
    separatedCauchy3D (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ)
        (spatialVec3D6Case1 f₁ f₂ f₃)
        (fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) y z t =
      ![c₂₃ - c₁₃ * deriv f₁ (z 2),
        -c₁₃ - c₂₃ * deriv f₁ (z 2),
        c₁₂ - c₅₆ * ((partialDeriv 0 f₂ ![z 0, z 1]) ^ 2 +
          (partialDeriv 1 f₂ ![z 0, z 1]) ^ 2)] := by
  let b₁₁ : ℝ → ℝ :=
    fun s ↦ Real.sqrt ((c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂) / deriv μ s)
  let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
  let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * (c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)) * b₂₂ s
  let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
  have hcomp := separatedCauchy3D_matrix3D6Case1_components D₂ 0 0 0 0 c₅ c₆ θ
    b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅ (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s))
    f₁ f₂ f₃ y z t hz hcr hf₁ hf₂ hf₃ hy₀ hy₁ hy₂ hy₃
  have hρ : (fun w : Fin 3 → ℝ ↦ (0 : ℝ) * w 0 + 0 * w 1 + 0 * w 2 + 0 * f₁ (w 2) +
      c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) =
      fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1] := by ext w; ring
  have hA : matrix3D6Case1 θ b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
      (fun s ↦ Real.cos (μ s)) (fun s ↦ Real.sin (μ s)) =
      generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ :=
    (funext (generalPeriodicMatrix3D6Case1_def c₁₂ c₁₃ c₂₃ k₂ θ μ)).symm
  rw [hρ, hA] at hcomp
  rcases columnWronskian_generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ t
      hk₂ hparam hθ hμ hμ' hμ_pos hdenom_pos hθ_ode with
    ⟨h01, h02, h03, h12, h13, _, hmix, h45⟩
  rw [hcomp]
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h01, h02, h03, h12, h13, h45,
      (hmix 0 (by decide)).1, (hmix 0 (by decide)).2,
      (hmix 1 (by decide)).1, (hmix 1 (by decide)).2,
      (hmix 2 (by decide)).1, (hmix 2 (by decide)).2,
      (hmix 3 (by decide)).1, (hmix 3 (by decide)).2, hy₄, hy₅]
  · ring
  · ring
  · linear_combination -((partialDeriv 0 f₂ ![z 0, z 1]) ^ 2 +
      (partialDeriv 1 f₂ ![z 0, z 1]) ^ 2) * hμ_ode

private lemma contDiff_generalPeriodic_boot (c₁₂ c₁₃ c₂₃ k₂ c₅ c₆ c₅₆ : ℝ) (θ μ : ℝ → ℝ)
    (hk₂ : k₂ ≠ 0) (hθ : ∀ s, DifferentiableAt ℝ θ s) (hμ : ∀ s, DifferentiableAt ℝ μ s)
    (hμ_pos : ∀ s, 0 < deriv μ s)
    (hdenom_pos : ∀ s, 0 < c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂)
    (hθ_ode : ∀ s, 2 * k₂ * deriv θ s =
      -deriv μ s / (c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂))
    (hμ_ode : ∀ s, k₂ ^ 2 * (deriv μ s) ^ 3 =
      k₂ * c₅ * Real.cos (μ s) - k₂ * c₆ * Real.sin (μ s) + c₅₆) :
    ContDiff ℝ 2 θ ∧ ContDiff ℝ 3 μ := by
  let g : ℝ → ℝ := fun s ↦ (k₂ * c₅ * Real.cos (μ s) - k₂ * c₆ * Real.sin (μ s) + c₅₆) / k₂ ^ 2
  have hg_eq : ∀ s, g s = (deriv μ s) ^ 3 := fun s ↦ by
    dsimp [g]; rw [← hμ_ode s]; field_simp [hk₂]
  have hg_pos : ∀ s, 0 < g s := fun s ↦ by rw [hg_eq s]; exact pow_pos (hμ_pos s) 3
  have hdμ_eq : deriv μ = fun s ↦ (g s) ^ ((1 : ℝ) / 3) := by
    ext s; rw [hg_eq s, ← Real.rpow_natCast (deriv μ s) 3, ← Real.rpow_mul (le_of_lt (hμ_pos s))]
    norm_num
  have hμ_diff : Differentiable ℝ μ := hμ
  have hstep : ∀ n : ℕ, ContDiff ℝ n μ → ContDiff ℝ (n + 1 : ℕ) μ := fun n hn ↦ by
    have hg_cd : ContDiff ℝ n g :=
      ((((hn.cos.const_smul (k₂ * c₅)).sub (hn.sin.const_smul (k₂ * c₆))).add
        contDiff_const).div_const (k₂ ^ 2))
    have hdμ_cd : ContDiff ℝ n (deriv μ) := by
      rw [hdμ_eq]; exact hg_cd.rpow_const_of_ne fun s ↦ ne_of_gt (hg_pos s)
    exact contDiff_succ_iff_deriv.mpr ⟨hμ_diff, by simp, hdμ_cd⟩
  have hμ_c3 : ContDiff ℝ 3 μ := hstep 2 (hstep 1 (hstep 0 (contDiff_zero.mpr hμ_diff.continuous)))
  have hD_c1 : ContDiff ℝ 1 (fun s ↦ c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂) :=
    let hμ_c1 : ContDiff ℝ 1 μ := hμ_c3.of_le (by norm_num)
    ((hμ_c1.cos.const_smul c₂₃).add (hμ_c1.sin.const_smul c₁₃)).sub contDiff_const
  have hdθ_eq : deriv θ = fun s ↦
      -deriv μ s / (2 * k₂ * (c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂)) := by
    ext s
    have hD_ne : c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂ ≠ 0 := ne_of_gt (hdenom_pos s)
    have h := hθ_ode s; field_simp [hk₂, hD_ne] at h ⊢; linarith
  have hdθ_c1 : ContDiff ℝ 1 (deriv θ) := by
    rw [hdθ_eq]
    have hdμ_c2 : ContDiff ℝ 2 (deriv μ) := hμ_c3.deriv'
    exact (hdμ_c2.of_le (by norm_num)).neg.div (contDiff_const.mul hD_c1) fun s ↦
      mul_ne_zero (mul_ne_zero two_ne_zero hk₂) (ne_of_gt (hdenom_pos s))
  exact ⟨contDiff_succ_iff_deriv.mpr ⟨hθ, by simp, hdθ_c1⟩, hμ_c3⟩

/-- Full 3D Euler--Boussinesq solution theorem for the general $k_1 = 0$ multi-parameter periodic
family `generalPeriodicMatrix3D6Case1` with $\rho(z) = c_5 f^2(z_1, z_2) + c_6 f^3(z_1, z_2)$. -/
theorem isEulerBoussinesqSolution3D_generalPeriodicMatrix3D6Case1
    (D : Set (Fin 3 → ℝ)) (D₂ : Set (Fin 2 → ℝ)) (c₁₂ c₁₃ c₂₃ k₂ c₅ c₆ c₅₆ : ℝ)
    (θ μ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (hD : ∀ z ∈ D, ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hdet_ne : ∀ z ∈ D,
      partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2) ≠ 0)
    (hk₂ : k₂ ≠ 0) (hparam : k₂ ^ 2 * (c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2) = 1)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hμ : ∀ s, DifferentiableAt ℝ μ s)
    (hμ_pos : ∀ s, 0 < deriv μ s)
    (hdenom_pos : ∀ s, 0 < c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂)
    (hθ_ode : ∀ s, 2 * k₂ * deriv θ s =
      -deriv μ s / (c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂))
    (hμ_ode : ∀ s, k₂ ^ 2 * (deriv μ s) ^ 3 =
      k₂ * c₅ * Real.cos (μ s) - k₂ * c₆ * Real.sin (μ s) + c₅₆)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 2))
    (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z)
    (hf₃ : ∀ z ∈ D, DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ)
        (spatialVec3D6Case1 f₁ f₂ f₃))
      (fun z _ ↦ c₅ * f₂ ![z 0, z 1] + c₆ * f₃ ![z 0, z 1]) := by
  rcases contDiff_generalPeriodic_boot c₁₂ c₁₃ c₂₃ k₂ c₅ c₆ c₅₆ θ μ hk₂ hθ hμ hμ_pos hdenom_pos
      hθ_ode hμ_ode with ⟨hθ_c2, hμ_c3⟩
  have hμ_c2 : ContDiff ℝ 2 μ := hμ_c3.of_le (by norm_num)
  have hdμ_c2 : ContDiff ℝ 2 (deriv μ) := hμ_c3.deriv'
  have hμ' : ∀ s, DifferentiableAt ℝ (deriv μ) s :=
    fun s ↦ (hdμ_c2.differentiable (by norm_num)) s
  have hA_c2 : ∀ i j,
      ContDiff ℝ 2 (fun s ↦ generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ s i j) := by
    let Dfun : ℝ → ℝ := fun s ↦ c₂₃ * Real.cos (μ s) + c₁₃ * Real.sin (μ s) - c₁₂
    let Nfun : ℝ → ℝ := fun s ↦ c₂₃ * Real.sin (μ s) - c₁₃ * Real.cos (μ s)
    let b₁₁ : ℝ → ℝ := fun s ↦ Real.sqrt (Dfun s / deriv μ s)
    let b₂₂ : ℝ → ℝ := fun s ↦ 1 / (k₂ * deriv μ s * b₁₁ s)
    let b₁₂ : ℝ → ℝ := fun s ↦ k₂ * Nfun s * b₂₂ s
    let b₃₅ : ℝ → ℝ := fun s ↦ -k₂ * deriv μ s
    have hD_c2 : ContDiff ℝ 2 Dfun :=
      ((contDiff_const.mul hμ_c2.cos).add (contDiff_const.mul hμ_c2.sin)).sub contDiff_const
    have hN_c2 : ContDiff ℝ 2 Nfun :=
      (contDiff_const.mul hμ_c2.sin).sub (contDiff_const.mul hμ_c2.cos)
    have hb₁₁_c2 : ContDiff ℝ 2 b₁₁ :=
      (hD_c2.div hdμ_c2 fun s ↦ ne_of_gt (hμ_pos s)).sqrt
        fun s ↦ ne_of_gt (div_pos (hdenom_pos s) (hμ_pos s))
    have hb₂₂_c2 : ContDiff ℝ 2 b₂₂ :=
      contDiff_const.div ((contDiff_const.mul hdμ_c2).mul hb₁₁_c2) fun s ↦
        mul_ne_zero (mul_ne_zero hk₂ (ne_of_gt (hμ_pos s)))
          (Real.sqrt_ne_zero'.mpr (div_pos (hdenom_pos s) (hμ_pos s)))
    have hb₁₂_c2 : ContDiff ℝ 2 b₁₂ := (contDiff_const.mul hN_c2).mul hb₂₂_c2
    have hb₃₅_c2 : ContDiff ℝ 2 b₃₅ := contDiff_const.mul hdμ_c2
    have hcθ : ContDiff ℝ 2 (fun s ↦ Real.cos (θ s)) := hθ_c2.cos
    have hsθ : ContDiff ℝ 2 (fun s ↦ Real.sin (θ s)) := hθ_c2.sin
    have hcμ : ContDiff ℝ 2 (fun s ↦ Real.cos (μ s)) := hμ_c2.cos
    have hsμ : ContDiff ℝ 2 (fun s ↦ Real.sin (μ s)) := hμ_c2.sin
    intro i j
    have hent : (fun s ↦ generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ s i j) =
        fun s ↦ ∑ r : Fin 3, rotMatrix3DZ (θ s) i r *
          upperMatrix3D6Case1 b₁₁ b₁₂ (fun _ ↦ 0) b₂₂ (fun _ ↦ 0) b₃₅
            (fun τ ↦ Real.cos (μ τ)) (fun τ ↦ Real.sin (μ τ)) s r j := by
      ext s; rw [generalPeriodicMatrix3D6Case1_def, matrix3D6Case1_def, Matrix.mul_apply]
    rw [hent]
    refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ ?_
    · fin_cases i <;> fin_cases r <;>
        simp only [rotMatrix3DZ_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        first | exact hcθ | exact hsθ | exact hsθ.neg | exact contDiff_const
    · fin_cases r <;> fin_cases j <;>
        simp only [upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.isValue, mul_zero] <;>
        first | exact contDiff_const | exact hb₁₁_c2 | exact hb₁₂_c2 | exact hb₂₂_c2
              | exact (hcμ.mul hb₁₁_c2).add (hsμ.mul hb₁₂_c2)
              | exact (hsμ.neg.mul hb₁₁_c2).add (hcμ.mul hb₁₂_c2)
              | exact hsμ.mul hb₂₂_c2 | exact hcμ.mul hb₂₂_c2
              | exact hcμ.mul hb₃₅_c2 | exact hsμ.neg.mul hb₃₅_c2
  have hA : ∀ s i j,
      DifferentiableAt ℝ (fun τ ↦ generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ τ i j) s :=
    fun s i j ↦ ((hA_c2 i j).differentiable (by norm_num)) s
  have hA' : ∀ t i j, DifferentiableAt ℝ
      (fun s ↦ matrixTimeDeriv (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ) s i j) t := by
    intro t i j
    have heq : (fun s ↦ matrixTimeDeriv (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ) s i j) =
        deriv (fun τ ↦ generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ τ i j) := by
      ext s; exact matrixTimeDeriv_apply _ s i j
    rw [heq]; exact (hA_c2 i j).differentiable_deriv_two t
  have hv_diff : ∀ z ∈ D, ∀ k : Fin 6,
      DifferentiableAt ℝ (fun w ↦ spatialVec3D6Case1 f₁ f₂ f₃ w k) z := by
    intro z hz k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialVec3D6Case1_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    · exact differentiableAt_pi.mp differentiableAt_id 0
    · exact differentiableAt_pi.mp differentiableAt_id 1
    · exact differentiableAt_pi.mp differentiableAt_id 2
    · exact (hf₁ z hz).comp z (differentiableAt_pi.mp differentiableAt_id 2)
    · exact hf₂ z hz
    · exact hf₃ z hz
  refine isEulerBoussinesqSolution3D_of_separated_fin_six D
    (generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ) (spatialVec3D6Case1 f₁ f₂ f₃)
    (fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1])
    (fun z ↦ partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2))
    hv_diff
    (fun z hz t ↦ separatedDet3D_generalPeriodicMatrix3D6Case1 D₂ c₁₂ c₁₃ c₂₃ k₂ θ μ f₁ f₂ f₃ z t
      (hD z hz) hcr hk₂ (hμ_pos t) (hdenom_pos t) (hf₁ z hz))
    hdet_ne fun z hz t ↦ ?_
  rcases (isAntiCRPair_iff D₂ f₂ f₃).mp hcr ![z 0, z 1] (hD z hz) with ⟨hcr1, hcr2⟩
  have hf31 : partialDeriv 1 f₃ ![z 0, z 1] = -partialDeriv 0 f₂ ![z 0, z 1] := by linarith
  have hf30 : partialDeriv 0 f₃ ![z 0, z 1] = partialDeriv 1 f₂ ![z 0, z 1] := by linarith
  let A := generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ
  have hQall := fun s ↦ columnWronskian_generalPeriodicMatrix3D6Case1 c₁₂ c₁₃ c₂₃ k₂ θ μ s
    hk₂ hparam (hθ s) (hμ s) (hμ' s) hμ_pos hdenom_pos (hθ_ode s)
  have hQ01 : columnWronskian A 0 1 = fun _ ↦ c₁₂ := funext fun s ↦ (hQall s).1
  have hQ02 : columnWronskian A 0 2 = fun _ ↦ c₁₃ := funext fun s ↦ (hQall s).2.1
  have hQ03 : columnWronskian A 0 3 = fun _ ↦ c₂₃ := funext fun s ↦ (hQall s).2.2.1
  have hQ12 : columnWronskian A 1 2 = fun _ ↦ c₂₃ := funext fun s ↦ (hQall s).2.2.2.1
  have hQ13 : columnWronskian A 1 3 = fun _ ↦ -c₁₃ := funext fun s ↦ (hQall s).2.2.2.2.1
  have hQ23 : columnWronskian A 2 3 = fun _ ↦ -c₁₂ := funext fun s ↦ (hQall s).2.2.2.2.2.1
  have hQi4 : ∀ i : Fin 6, i < 4 → columnWronskian A i 4 = fun _ ↦ 0 :=
    fun i hi ↦ funext fun s ↦ ((hQall s).2.2.2.2.2.2.1 i hi).1
  have hQi5 : ∀ i : Fin 6, i < 4 → columnWronskian A i 5 = fun _ ↦ 0 :=
    fun i hi ↦ funext fun s ↦ ((hQall s).2.2.2.2.2.2.1 i hi).2
  have hQ45_eq : columnWronskian A 4 5 =
      fun s ↦ k₂ * c₅ * Real.cos (μ s) - k₂ * c₆ * Real.sin (μ s) + c₅₆ := by
    ext s; rw [(hQall s).2.2.2.2.2.2.2, hμ_ode s]
  have hdQ45 : deriv (columnWronskian A 4 5) t =
      -k₂ * c₅ * deriv μ t * Real.sin (μ t) - k₂ * c₆ * deriv μ t * Real.cos (μ t) := by
    have hd : HasDerivAt (fun s ↦ k₂ * c₅ * Real.cos (μ s) - k₂ * c₆ * Real.sin (μ s) + c₅₆)
        (k₂ * c₅ * (-Real.sin (μ t) * deriv μ t) -
          k₂ * c₆ * (Real.cos (μ t) * deriv μ t) + 0) t :=
      (((hμ t).hasDerivAt.cos.const_mul (k₂ * c₅)).fun_sub
        ((hμ t).hasDerivAt.sin.const_mul (k₂ * c₆))).fun_add (hasDerivAt_const t c₅₆)
    rw [hQ45_eq, hd.deriv]; ring
  have hp_ρ : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) z =
        c₅ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z +
          c₆ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z := fun i ↦ by
    rw [partialDeriv_add i ((hf₂ z hz).const_mul c₅) ((hf₃ z hz).const_mul c₆),
      partialDeriv_const_mul i c₅ (hf₂ z hz), partialDeriv_const_mul i c₆ (hf₃ z hz)]
  change vorticityLHS3D (separatedFlow A (spatialVec3D6Case1 f₁ f₂ f₃))
      (fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) z t = 0
  rw [vorticityLHS3D_separatedFlow_wronskian A _ _ z t hA (hA' t) (hv_diff z hz)]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    hQ01, hQ02, hQ03, hQ12, hQ13, hQ23,
    hQi4 0 (by decide), hQi5 0 (by decide), hQi4 1 (by decide), hQi5 1 (by decide),
    hQi4 2 (by decide), hQi5 2 (by decide), hQi4 3 (by decide), hQi5 3 (by decide),
    hdQ45, deriv_const, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, A, generalPeriodicMatrix3D6Case1_def, matrix3D6Case1_def,
        rotMatrix3DZ_def, upperMatrix3D6Case1_def, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        spatialCrossGrad_def, crossProduct_apply_zero, crossProduct_apply_one,
        crossProduct_apply_two, spatialGrad_apply, spatialVec3D6Case1_def, partialDeriv_id_apply,
        partialDeriv_comp_coord _ 2 (hf₁ z hz), hp_ρ, partialDeriv_comp_proj2D,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, hf31, hf30]
      ring

/-! ### Section 5.4: Case-1 Sign Erratum Counterexample and Repair for Eq. `\label{a3ratk}` -/

/-- Counterexample showing that the literal absolute-value form of the $a_3$ quadrature formula
in Section 5.4 fails to solve the fifth equation of `SatisfiesSystem3D6Case2` when
$\ell_3'(t) < 0$: taking $\ell_3(s) = -s$, $a_3(s) = -s$, $c_1 = 0$, $c_2 = 2$ satisfies
$\frac{d}{dt}(\sqrt{|\ell_3'|} a_3) = (c_1 \ell_3 - c_2) / (2\sqrt{|\ell_3'|})$ everywhere, yet
$\ell_3'' a_3 + 2\ell_3' a_3' + c_2 - c_1 \ell_3 = 4 \ne 0$. -/
theorem eq_5_9_neg_deriv_counterexample (t : ℝ) :
    let ℓ₃ : ℝ → ℝ := fun s ↦ -s
    let a₃ : ℝ → ℝ := fun s ↦ -s
    let c₁ : ℝ := 0
    let c₂ : ℝ := 2
    deriv ℓ₃ t = -1 ∧
      deriv (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) t =
        (c₁ * ℓ₃ t - c₂) / (2 * Real.sqrt |deriv ℓ₃ t|) ∧
      deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 4 ∧
      deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t ≠ 0 := by
  intro ℓ₃ a₃ c₁ c₂
  have hd : deriv ℓ₃ = fun _ ↦ (-1 : ℝ) := by
    ext s; exact (hasDerivAt_id s).neg.deriv
  have hd2 : deriv (deriv ℓ₃) t = 0 := by rw [hd, deriv_const]
  have hdt : deriv ℓ₃ t = -1 := congr_fun hd t
  have hprod : (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) = ℓ₃ := by
    ext s; rw [congr_fun hd s]; norm_num [ℓ₃, a₃]
  refine ⟨hdt, ?_, ?_, ?_⟩
  · rw [hprod, hdt]; norm_num [c₁, c₂]
  · rw [hd2, hdt]; norm_num [c₁, c₂]
  · rw [hd2, hdt]; norm_num [c₁, c₂]

/-- Sharp sign-corrected equivalence for the fifth equation of `SatisfiesSystem3D6Case2` when
$\ell_3'(t) < 0$: the right-hand side carries a minus sign relative to the $\ell_3'(t) > 0$ case. -/
theorem ode_a3_iff_deriv_sqrt_abs_of_neg (c₁ c₂ : ℝ) (ℓ₃ a₃ : ℝ → ℝ) (t : ℝ)
    (hneg : deriv ℓ₃ t < 0) (hℓ₃' : DifferentiableAt ℝ (deriv ℓ₃) t)
    (ha₃ : DifferentiableAt ℝ a₃ t) :
    deriv (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) t =
        -(c₁ * ℓ₃ t - c₂) / (2 * Real.sqrt |deriv ℓ₃ t|) ↔
      deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0 := by
  have hev : ∀ᶠ s in 𝓝 t, deriv ℓ₃ s < 0 :=
    hℓ₃'.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)
  have heq : (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) =ᶠ[𝓝 t]
      fun s ↦ Real.sqrt (-deriv ℓ₃ s) * a₃ s :=
    hev.mono fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
  have hpos : 0 < -deriv ℓ₃ t := neg_pos.mpr hneg
  have hs : HasDerivAt (fun s ↦ Real.sqrt (-deriv ℓ₃ s))
      (-deriv (deriv ℓ₃) t / (2 * Real.sqrt (-deriv ℓ₃ t))) t :=
    hℓ₃'.hasDerivAt.neg.sqrt (ne_of_gt hpos)
  have hs_ne : Real.sqrt (-deriv ℓ₃ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hd : deriv (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) t =
      -(deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t) /
        (2 * Real.sqrt |deriv ℓ₃ t|) := by
    rw [heq.deriv_eq, (hs.fun_mul ha₃.hasDerivAt).deriv, abs_of_neg hneg]
    field_simp [hs_ne]; rw [Real.sq_sqrt (le_of_lt hpos)]; ring
  have hdenom : 2 * Real.sqrt |deriv ℓ₃ t| ≠ 0 := by
    rw [abs_of_neg hneg]; exact mul_ne_zero two_ne_zero hs_ne
  rw [hd, div_left_inj₀ hdenom]
  constructor <;> intro h <;> linarith

/-- Complete sign-corrected equivalence for the fifth equation of `SatisfiesSystem3D6Case2`
valid for all $\ell_3'(t) \ne 0$ (both signs). -/
theorem ode_a3_iff_deriv_sqrt_abs_ne_zero (c₁ c₂ : ℝ) (ℓ₃ a₃ : ℝ → ℝ) (t : ℝ)
    (hne : deriv ℓ₃ t ≠ 0) (hℓ₃' : DifferentiableAt ℝ (deriv ℓ₃) t)
    (ha₃ : DifferentiableAt ℝ a₃ t) :
    deriv (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) t =
        (if 0 < deriv ℓ₃ t then 1 else -1) * (c₁ * ℓ₃ t - c₂) / (2 * Real.sqrt |deriv ℓ₃ t|) ↔
      deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0 := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hnot : ¬(0 < deriv ℓ₃ t) := not_lt.mpr (le_of_lt hneg)
    simp only [hnot, ↓reduceIte, neg_one_mul]
    exact ode_a3_iff_deriv_sqrt_abs_of_neg c₁ c₂ ℓ₃ a₃ t hneg hℓ₃' ha₃
  · simp only [hpos, ↓reduceIte, one_mul, abs_of_pos hpos]
    have hev : ∀ᶠ s in 𝓝 t, 0 < deriv ℓ₃ s :=
      hℓ₃'.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
    have heq : (fun s ↦ Real.sqrt |deriv ℓ₃ s| * a₃ s) =ᶠ[𝓝 t]
        fun s ↦ Real.sqrt (deriv ℓ₃ s) * a₃ s :=
      hev.mono fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    rw [heq.deriv_eq, (ode_a3_iff_deriv_sqrt c₁ c₂ ℓ₃ a₃ t hpos hℓ₃' ha₃).symm]

/-! ### Section 5.4: Reconstruction Formulas and Global Stably Stratified Solutions -/

/-- Reconstructed $\ell_1(t) = \frac{k_1}{\sqrt{|\ell_3(t)|}} \exp(S(t))$ where $S'(t) = s(t)$. -/
noncomputable def reconstructedL1 (k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) : ℝ :=
  (k₁ / Real.sqrt |ℓ₃ t|) * Real.exp (S t)

lemma reconstructedL1_def (k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) :
    reconstructedL1 k₁ ℓ₃ S t = (k₁ / Real.sqrt |ℓ₃ t|) * Real.exp (S t) := by rfl

/-- Reconstructed $\ell_2(t) = 1 / (\ell_1(t) \ell_3(t))$. -/
noncomputable def reconstructedL2 (k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / (reconstructedL1 k₁ ℓ₃ S t * ℓ₃ t)

lemma reconstructedL2_def (k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) :
    reconstructedL2 k₁ ℓ₃ S t = 1 / (reconstructedL1 k₁ ℓ₃ S t * ℓ₃ t) := by rfl

/-- Reconstructed $a_1(t)^2 = -c_{16} / \ell_1'(t)$. -/
noncomputable def reconstructedA1Sq (c₁₆ k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) : ℝ :=
  -c₁₆ / deriv (reconstructedL1 k₁ ℓ₃ S) t

lemma reconstructedA1Sq_def (c₁₆ k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) :
    reconstructedA1Sq c₁₆ k₁ ℓ₃ S t = -c₁₆ / deriv (reconstructedL1 k₁ ℓ₃ S) t := by rfl

/-- Reconstructed $a_2(t)^2 = -c_{24} / \ell_2'(t)$. -/
noncomputable def reconstructedA2Sq (c₂₄ k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) : ℝ :=
  -c₂₄ / deriv (reconstructedL2 k₁ ℓ₃ S) t

lemma reconstructedA2Sq_def (c₂₄ k₁ : ℝ) (ℓ₃ S : ℝ → ℝ) (t : ℝ) :
    reconstructedA2Sq c₂₄ k₁ ℓ₃ S t = -c₂₄ / deriv (reconstructedL2 k₁ ℓ₃ S) t := by rfl

private lemma hasDerivAt_sqrt_abs (f : ℝ → ℝ) (t : ℝ) (hf : f t ≠ 0)
    (hf_diff : DifferentiableAt ℝ f t) :
    HasDerivAt (fun u ↦ Real.sqrt |f u|)
      (Real.sqrt |f t| * (deriv f t / (2 * f t))) t := by
  have hsq_ne : Real.sqrt |f t| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hf)
  rcases lt_or_gt_of_ne hf with hneg | hpos
  · have hev : ∀ᶠ u in 𝓝 t, f u < 0 :=
      hf_diff.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)
    have heq : (fun u ↦ Real.sqrt |f u|) =ᶠ[𝓝 t] fun u ↦ Real.sqrt (-f u) :=
      hev.mono fun u hu ↦ by dsimp only; rw [abs_of_neg hu]
    have hd : HasDerivAt (fun u ↦ Real.sqrt (-f u))
        (-deriv f t / (2 * Real.sqrt (-f t))) t :=
      hf_diff.hasDerivAt.neg.sqrt (ne_of_gt (neg_pos.mpr hneg))
    refine (heq.hasDerivAt_iff.mpr hd).congr_deriv ?_
    rw [abs_of_neg hneg] at hsq_ne ⊢
    field_simp [hf, hsq_ne]
    rw [Real.sq_sqrt (le_of_lt (neg_pos.mpr hneg))]; ring
  · have hev : ∀ᶠ u in 𝓝 t, 0 < f u :=
      hf_diff.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos)
    have heq : (fun u ↦ Real.sqrt |f u|) =ᶠ[𝓝 t] fun u ↦ Real.sqrt (f u) :=
      hev.mono fun u hu ↦ by dsimp only; rw [abs_of_pos hu]
    have hd : HasDerivAt (fun u ↦ Real.sqrt (f u))
        (deriv f t / (2 * Real.sqrt (f t))) t :=
      hf_diff.hasDerivAt.sqrt (ne_of_gt hpos)
    refine (heq.hasDerivAt_iff.mpr hd).congr_deriv ?_
    rw [abs_of_pos hpos] at hsq_ne ⊢
    field_simp [hf, hsq_ne]
    rw [Real.sq_sqrt (le_of_lt hpos)]

private lemma hasDerivAt_reconstructedL1 (k₁ : ℝ) (ℓ₃ S s : ℝ → ℝ) (t : ℝ)
    (hℓ₃ : ℓ₃ t ≠ 0) (hℓ₃_diff : DifferentiableAt ℝ ℓ₃ t) (hS : HasDerivAt S (s t) t) :
    HasDerivAt (reconstructedL1 k₁ ℓ₃ S)
      (reconstructedL1 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) + s t)) t := by
  have hsq : HasDerivAt (fun u ↦ Real.sqrt |ℓ₃ u|)
      (Real.sqrt |ℓ₃ t| * (deriv ℓ₃ t / (2 * ℓ₃ t))) t :=
    hasDerivAt_sqrt_abs ℓ₃ t hℓ₃ hℓ₃_diff
  have hsq_ne : Real.sqrt |ℓ₃ t| ≠ 0 := Real.sqrt_ne_zero'.mpr (abs_pos.mpr hℓ₃)
  have hquot := (hasDerivAt_const t k₁).fun_div hsq hsq_ne
  have hprod := hquot.fun_mul hS.exp
  have heq : reconstructedL1 k₁ ℓ₃ S = fun u ↦ (k₁ / Real.sqrt |ℓ₃ u|) * Real.exp (S u) :=
    funext (reconstructedL1_def k₁ ℓ₃ S)
  rw [heq]
  refine hprod.congr_deriv ?_
  dsimp only; field_simp [hℓ₃, hsq_ne]; ring

/-- Exact derivative formula for `reconstructedL1` valid for both signs of $\ell_3(t) \ne 0$. -/
theorem deriv_reconstructedL1 (k₁ : ℝ) (ℓ₃ S s : ℝ → ℝ) (t : ℝ)
    (hℓ₃ : ℓ₃ t ≠ 0) (hℓ₃_diff : DifferentiableAt ℝ ℓ₃ t) (hS : HasDerivAt S (s t) t) :
    deriv (reconstructedL1 k₁ ℓ₃ S) t =
      reconstructedL1 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) + s t) :=
  (hasDerivAt_reconstructedL1 k₁ ℓ₃ S s t hℓ₃ hℓ₃_diff hS).deriv

private lemma hasDerivAt_reconstructedL2 (k₁ : ℝ) (ℓ₃ S s : ℝ → ℝ) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hℓ₃ : ℓ₃ t ≠ 0) (hℓ₃_diff : DifferentiableAt ℝ ℓ₃ t)
    (hS : HasDerivAt S (s t) t) :
    HasDerivAt (reconstructedL2 k₁ ℓ₃ S)
      (reconstructedL2 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) - s t)) t := by
  have hℓ₁_ne : reconstructedL1 k₁ ℓ₃ S t ≠ 0 := by
    rw [reconstructedL1_def]
    exact mul_ne_zero (div_ne_zero hk₁ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hℓ₃)))
      (Real.exp_ne_zero (S t))
  have hprod := (hasDerivAt_reconstructedL1 k₁ ℓ₃ S s t hℓ₃ hℓ₃_diff hS).fun_mul
    hℓ₃_diff.hasDerivAt
  have hdiv := (hasDerivAt_const t (1 : ℝ)).fun_div hprod (mul_ne_zero hℓ₁_ne hℓ₃)
  have heq : reconstructedL2 k₁ ℓ₃ S = fun u ↦ 1 / (reconstructedL1 k₁ ℓ₃ S u * ℓ₃ u) :=
    funext (reconstructedL2_def k₁ ℓ₃ S)
  rw [heq]
  refine hdiv.congr_deriv ?_
  dsimp only; field_simp [hℓ₁_ne, hℓ₃]; ring

/-- Exact derivative formula for `reconstructedL2` valid for both signs of $\ell_3(t) \ne 0$. -/
theorem deriv_reconstructedL2 (k₁ : ℝ) (ℓ₃ S s : ℝ → ℝ) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hℓ₃ : ℓ₃ t ≠ 0) (hℓ₃_diff : DifferentiableAt ℝ ℓ₃ t)
    (hS : HasDerivAt S (s t) t) :
    deriv (reconstructedL2 k₁ ℓ₃ S) t =
      reconstructedL2 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) - s t) :=
  (hasDerivAt_reconstructedL2 k₁ ℓ₃ S s t hk₁ hℓ₃ hℓ₃_diff hS).deriv

/-- Algebraic compatibility relations for the reconstruction formulas in Section 5.4:
$\ell_1 \ell_2 \ell_3 = 1$, $\ell_1' \ell_2' = c_{16} c_{24} a_3^2$, and
$a_1^2 a_2^2 a_3^2 = 1$. -/
theorem eq_5_10_algebraic_relations (c₁₆ c₂₄ k₁ : ℝ) (a₃ ℓ₃ S s : ℝ → ℝ) (t : ℝ)
    (hk₁ : k₁ ≠ 0) (hℓ₃ : ℓ₃ t ≠ 0) (hℓ₃_diff : DifferentiableAt ℝ ℓ₃ t)
    (hS : HasDerivAt S (s t) t)
    (hs_sq : (s t) ^ 2 = ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3 * (a₃ t) ^ 2) /
      (4 * (ℓ₃ t) ^ 2))
    (hdℓ₁ : deriv (reconstructedL1 k₁ ℓ₃ S) t ≠ 0)
    (hdℓ₂ : deriv (reconstructedL2 k₁ ℓ₃ S) t ≠ 0) :
    reconstructedL1 k₁ ℓ₃ S t * reconstructedL2 k₁ ℓ₃ S t * ℓ₃ t = 1 ∧
      deriv (reconstructedL1 k₁ ℓ₃ S) t * deriv (reconstructedL2 k₁ ℓ₃ S) t =
        c₁₆ * c₂₄ * (a₃ t) ^ 2 ∧
      reconstructedA1Sq c₁₆ k₁ ℓ₃ S t * reconstructedA2Sq c₂₄ k₁ ℓ₃ S t * (a₃ t) ^ 2 = 1 := by
  have hℓ₁_ne : reconstructedL1 k₁ ℓ₃ S t ≠ 0 := by
    rw [reconstructedL1_def]
    exact mul_ne_zero (div_ne_zero hk₁ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hℓ₃)))
      (Real.exp_ne_zero (S t))
  have hprod : reconstructedL1 k₁ ℓ₃ S t * reconstructedL2 k₁ ℓ₃ S t * ℓ₃ t = 1 := by
    rw [reconstructedL2_def]; field_simp [hℓ₁_ne, hℓ₃]
  have hdprod : deriv (reconstructedL1 k₁ ℓ₃ S) t * deriv (reconstructedL2 k₁ ℓ₃ S) t =
      c₁₆ * c₂₄ * (a₃ t) ^ 2 := by
    rw [deriv_reconstructedL1 k₁ ℓ₃ S s t hℓ₃ hℓ₃_diff hS,
      deriv_reconstructedL2 k₁ ℓ₃ S s t hk₁ hℓ₃ hℓ₃_diff hS]
    have h12 : reconstructedL1 k₁ ℓ₃ S t * reconstructedL2 k₁ ℓ₃ S t = 1 / ℓ₃ t := by
      field_simp [hℓ₃]; linarith [hprod]
    calc
      reconstructedL1 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) + s t) *
          (reconstructedL2 k₁ ℓ₃ S t * (-deriv ℓ₃ t / (2 * ℓ₃ t) - s t))
        = (reconstructedL1 k₁ ℓ₃ S t * reconstructedL2 k₁ ℓ₃ S t) *
            ((deriv ℓ₃ t / (2 * ℓ₃ t)) ^ 2 - (s t) ^ 2) := by ring
      _ = (1 / ℓ₃ t) * ((deriv ℓ₃ t / (2 * ℓ₃ t)) ^ 2 -
            ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3 * (a₃ t) ^ 2) / (4 * (ℓ₃ t) ^ 2)) := by
          rw [h12, hs_sq]
      _ = c₁₆ * c₂₄ * (a₃ t) ^ 2 := by field_simp [hℓ₃]; ring
  have ha_sq : reconstructedA1Sq c₁₆ k₁ ℓ₃ S t * reconstructedA2Sq c₂₄ k₁ ℓ₃ S t * (a₃ t) ^ 2 =
      1 := by
    rw [reconstructedA1Sq_def, reconstructedA2Sq_def]
    field_simp [hdℓ₁, hdℓ₂]; linarith [hdprod]
  exact ⟨hprod, hdprod, ha_sq⟩

/-- Full verification that the reconstructed functions $(a_1, a_2, a_3, \ell_1, \ell_2, \ell_3)$
with $a_1 = \sqrt{a_1^2}$ and $a_2 = \sqrt{a_2^2}$ satisfy `SatisfiesSystem3D6Case2`. -/
theorem eq_5_10_satisfiesSystem3D6Case2 (c₁ c₂ c₁₆ c₂₄ k₁ : ℝ) (a₃ ℓ₃ S s : ℝ → ℝ)
    (hk₁ : k₁ ≠ 0) (hℓ₃ : ∀ t, ℓ₃ t ≠ 0) (hℓ₃_diff : ∀ t, DifferentiableAt ℝ ℓ₃ t)
    (hS : ∀ t, HasDerivAt S (s t) t)
    (hs_sq : ∀ t, (s t) ^ 2 = ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3 * (a₃ t) ^ 2) /
      (4 * (ℓ₃ t) ^ 2))
    (ha₁_pos : ∀ t, 0 < reconstructedA1Sq c₁₆ k₁ ℓ₃ S t)
    (ha₂_pos : ∀ t, 0 < reconstructedA2Sq c₂₄ k₁ ℓ₃ S t)
    (ha₃_pos : ∀ t, 0 < a₃ t)
    (hode : ∀ t, deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0) :
    SatisfiesSystem3D6Case2 c₁ c₂ c₁₆ c₂₄
      (fun u ↦ Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S u))
      (fun u ↦ Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S u))
      a₃ (reconstructedL1 k₁ ℓ₃ S) (reconstructedL2 k₁ ℓ₃ S) ℓ₃ := by
  rw [satisfiesSystem3D6Case2_iff]
  intro t
  have hdℓ₁ : deriv (reconstructedL1 k₁ ℓ₃ S) t ≠ 0 := fun h0 ↦ by
    have hp := ha₁_pos t; rw [reconstructedA1Sq_def, h0, div_zero] at hp; exact lt_irrefl 0 hp
  have hdℓ₂ : deriv (reconstructedL2 k₁ ℓ₃ S) t ≠ 0 := fun h0 ↦ by
    have hp := ha₂_pos t; rw [reconstructedA2Sq_def, h0, div_zero] at hp; exact lt_irrefl 0 hp
  rcases eq_5_10_algebraic_relations c₁₆ c₂₄ k₁ a₃ ℓ₃ S s t hk₁ (hℓ₃ t) (hℓ₃_diff t) (hS t)
      (hs_sq t) hdℓ₁ hdℓ₂ with ⟨hℓ, _, ha_sq⟩
  have hsq1 : (Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t)) ^ 2 =
      reconstructedA1Sq c₁₆ k₁ ℓ₃ S t := Real.sq_sqrt (le_of_lt (ha₁_pos t))
  have hsq2 : (Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t)) ^ 2 =
      reconstructedA2Sq c₂₄ k₁ ℓ₃ S t := Real.sq_sqrt (le_of_lt (ha₂_pos t))
  have ha_pos : 0 < Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) *
      Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) * a₃ t :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (ha₁_pos t)) (Real.sqrt_pos.mpr (ha₂_pos t))) (ha₃_pos t)
  have ha_prod : Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) *
      Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) * a₃ t = 1 := by
    have hsq : (Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) *
        Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) * a₃ t) ^ 2 = 1 ^ 2 := by
      calc
        (Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) *
            Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) * a₃ t) ^ 2
          = (Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t)) ^ 2 *
              (Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t)) ^ 2 * (a₃ t) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hsq1, hsq2, ha_sq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · linarith
  have h16 : deriv (reconstructedL1 k₁ ℓ₃ S) t *
      (Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S t)) ^ 2 = -c₁₆ := by
    rw [hsq1, reconstructedA1Sq_def]; field_simp [hdℓ₁]
  have h24 : deriv (reconstructedL2 k₁ ℓ₃ S) t *
      (Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S t)) ^ 2 = -c₂₄ := by
    rw [hsq2, reconstructedA2Sq_def]; field_simp [hdℓ₂]
  exact ⟨ha_prod, hℓ, h16, h24, hode t⟩

/-- Existence of a global antiderivative $S : \mathbb{R} \to \mathbb{R}$ for the signed square-root
rate function $s(t)$ associated with `globalL3Solution` when $\ell_3 > 0$ globally. -/
theorem exists_antideriv_globalL3Solution_s (c₂ N k₂ k₃ c₁₆ c₂₄ : ℝ)
    (hpos : ∀ t, 0 < globalL3Solution c₂ N k₂ k₃ t) :
    let ℓ₃ := globalL3Solution c₂ N k₂ k₃
    let s : ℝ → ℝ := fun t ↦
      (if c₁₆ < 0 then 1 else -1) *
        Real.sqrt ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3) / (2 * ℓ₃ t)
    ∃ S : ℝ → ℝ, ∀ t, HasDerivAt S (s t) t := by
  intro ℓ₃ s
  have hℓ₃_cont : Continuous ℓ₃ := by
    have heq : ℓ₃ = fun t ↦ -c₂ / N ^ 2 + k₂ * Real.cos (N * t) + k₃ * Real.sin (N * t) :=
      funext (globalL3Solution_def c₂ N k₂ k₃)
    rw [heq]; fun_prop
  have hdℓ₃_cont : Continuous (deriv ℓ₃) := by
    have heq : deriv ℓ₃ = fun t ↦ -k₂ * N * Real.sin (N * t) + k₃ * N * Real.cos (N * t) :=
      funext (deriv_globalL3Solution c₂ N k₂ k₃)
    rw [heq]; fun_prop
  have hs_cont : Continuous s := by
    refine Continuous.div ?_ (continuous_const.mul hℓ₃_cont)
      fun t ↦ mul_ne_zero two_ne_zero (ne_of_gt (hpos t))
    exact continuous_const.mul
      (((hdℓ₃_cont.pow 2).sub (continuous_const.mul (hℓ₃_cont.pow 3))).sqrt)
  refine ⟨fun t ↦ ∫ u in (0 : ℝ)..t, s u, fun t ↦ ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right
    (hs_cont.intervalIntegrable 0 t)
    (hs_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
    hs_cont.continuousAt

/-- Global solution theorem combining Eq. `\label{l3ratk}` (`globalL3Solution`) with the
reconstruction formulas `\label{muut-ratk}`: for a stably stratified fluid ($c_1 = -N^2$, $N \ne 0$,
$a_3 \equiv 1$, $c_{16} c_{24} < 0$, $k_1 > 0$, and $\ell_3 > 0$ globally), the reconstructed
$a_1^2, a_2^2$ stay strictly positive for all $t \in \mathbb{R}$, satisfy
`SatisfiesSystem3D6Case2`, and yield a global 3D Euler--Boussinesq solution on $D$. -/
theorem globalL3Solution_eq_5_10_global_solution (D : Set (Fin 3 → ℝ))
    (c₂ N k₁ k₂ k₃ c₁₆ c₂₄ : ℝ) (S f₁ f₂ f₃ : ℝ → ℝ)
    (hN : N ≠ 0) (hprod : c₁₆ * c₂₄ < 0) (hk₁ : 0 < k₁)
    (hpos : ∀ t, 0 < globalL3Solution c₂ N k₂ k₃ t)
    (hS : ∀ t, HasDerivAt S
      ((if c₁₆ < 0 then 1 else -1) *
        Real.sqrt ((deriv (globalL3Solution c₂ N k₂ k₃) t) ^ 2 -
          4 * c₁₆ * c₂₄ * (globalL3Solution c₂ N k₂ k₃ t) ^ 3) /
        (2 * globalL3Solution c₂ N k₂ k₃ t)) t)
    (hdet_ne : ∀ z ∈ D, 1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) ≠ 0)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ f₂ (z 1))
    (hf₃ : ∀ z ∈ D, DifferentiableAt ℝ f₃ (z 2)) :
    let ℓ₃ := globalL3Solution c₂ N k₂ k₃
    let ℓ₁ := reconstructedL1 k₁ ℓ₃ S
    let ℓ₂ := reconstructedL2 k₁ ℓ₃ S
    let a₁ := fun u ↦ Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S u)
    let a₂ := fun u ↦ Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S u)
    (∀ t, 0 < reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) ∧
      (∀ t, 0 < reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) ∧
      SatisfiesSystem3D6Case2 (-N ^ 2) c₂ c₁₆ c₂₄ a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ ∧
      IsEulerBoussinesqSolution3D D
        (separatedFlow (matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃)
          (spatialVec3D6Case2 f₁ f₂ f₃))
        (fun z _ ↦ (-N ^ 2) * z 2 + c₂ * f₂ (z 1)) := by
  intro ℓ₃ ℓ₁ ℓ₂ a₁ a₂
  let σ : ℝ := if c₁₆ < 0 then 1 else -1
  let δ : ℝ → ℝ := fun t ↦ (deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3
  let s : ℝ → ℝ := fun t ↦ σ * Real.sqrt (δ t) / (2 * ℓ₃ t)
  have hℓ₃_c3 : ContDiff ℝ 3 ℓ₃ := by
    have heq : ℓ₃ = fun t ↦ -c₂ / N ^ 2 + k₂ * Real.cos (N * t) + k₃ * Real.sin (N * t) :=
      funext (globalL3Solution_def c₂ N k₂ k₃)
    rw [heq]
    have hNt : ContDiff ℝ 3 (fun t : ℝ ↦ N * t) := contDiff_const.mul contDiff_id
    exact (contDiff_const.add (contDiff_const.mul hNt.cos)).add (contDiff_const.mul hNt.sin)
  have hdℓ₃_c2 : ContDiff ℝ 2 (deriv ℓ₃) := hℓ₃_c3.deriv'
  have hℓ₃_c2 : ContDiff ℝ 2 ℓ₃ := hℓ₃_c3.of_le (by norm_num)
  have hℓ₃_diff : ∀ t, DifferentiableAt ℝ ℓ₃ t := fun t ↦ (hℓ₃_c2.differentiable (by norm_num)) t
  have hℓ₃'_diff : ∀ t, DifferentiableAt ℝ (deriv ℓ₃) t :=
    fun t ↦ (hdℓ₃_c2.differentiable (by norm_num)) t
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ by
    have h := globalL3Solution_discriminant_pos c₂ N k₂ k₃ c₁₆ c₂₄ t (hpos t) hprod
    dsimp [δ, ℓ₃]; linarith
  have hsqrt_gt_abs : ∀ t, |deriv ℓ₃ t| < Real.sqrt (δ t) := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs (deriv ℓ₃ t)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    have h1 : 0 < -(4 * c₁₆ * c₂₄) * (ℓ₃ t) ^ 3 :=
      mul_pos (by linarith) (pow_pos (hpos t) 3)
    dsimp [δ]; linarith
  have hℓ₁_pos : ∀ t, 0 < ℓ₁ t := fun t ↦ by
    dsimp [ℓ₁]; rw [reconstructedL1_def]
    exact mul_pos (div_pos hk₁ (Real.sqrt_pos.mpr (abs_pos.mpr (ne_of_gt (hpos t)))))
      (Real.exp_pos (S t))
  have hℓ₂_pos : ∀ t, 0 < ℓ₂ t := fun t ↦ by
    dsimp [ℓ₂]; rw [reconstructedL2_def]
    exact div_pos one_pos (mul_pos (hℓ₁_pos t) (hpos t))
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hs_sq : ∀ t, (s t) ^ 2 =
      ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3 * (1 : ℝ) ^ 2) / (4 * (ℓ₃ t) ^ 2) := fun t ↦ by
    dsimp [s]; rw [div_pow, mul_pow, hσ_sq, one_mul, Real.sq_sqrt (le_of_lt (hδ_pos t))]
    dsimp [δ]; ring
  have hdℓ₁_eq : ∀ t, deriv ℓ₁ t = ℓ₁ t * (-deriv ℓ₃ t / (2 * ℓ₃ t) + s t) := fun t ↦
    deriv_reconstructedL1 k₁ ℓ₃ S s t (ne_of_gt (hpos t)) (hℓ₃_diff t) (hS t)
  have hdℓ₂_eq : ∀ t, deriv ℓ₂ t = ℓ₂ t * (-deriv ℓ₃ t / (2 * ℓ₃ t) - s t) := fun t ↦
    deriv_reconstructedL2 k₁ ℓ₃ S s t (ne_of_gt hk₁) (ne_of_gt (hpos t)) (hℓ₃_diff t) (hS t)
  have ha₁_pos : ∀ t, 0 < reconstructedA1Sq c₁₆ k₁ ℓ₃ S t := fun t ↦ by
    rw [reconstructedA1Sq_def, hdℓ₁_eq t]
    have hgt := hsqrt_gt_abs t
    have hle1 : deriv ℓ₃ t ≤ |deriv ℓ₃ t| := le_abs_self _
    have hle2 : -deriv ℓ₃ t ≤ |deriv ℓ₃ t| := neg_le_abs _
    by_cases hc : c₁₆ < 0
    · have hs_val : s t = Real.sqrt (δ t) / (2 * ℓ₃ t) := by simp [s, σ, hc]
      have hfac : 0 < -deriv ℓ₃ t / (2 * ℓ₃ t) + s t := by
        rw [hs_val, ← add_div]; exact div_pos (by linarith) (mul_pos two_pos (hpos t))
      exact div_pos (neg_pos.mpr hc) (mul_pos (hℓ₁_pos t) hfac)
    · have hc_pos : 0 < c₁₆ :=
        lt_of_le_of_ne (not_lt.mp hc) (fun h0 ↦ by simp [h0.symm] at hprod)
      have hs_val : s t = -Real.sqrt (δ t) / (2 * ℓ₃ t) := by simp [s, σ, hc]
      have hfac : -deriv ℓ₃ t / (2 * ℓ₃ t) + s t < 0 := by
        rw [hs_val, ← add_div]; exact div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos (hpos t))
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hc_pos) (mul_neg_of_pos_of_neg (hℓ₁_pos t) hfac)
  have ha₂_pos : ∀ t, 0 < reconstructedA2Sq c₂₄ k₁ ℓ₃ S t := fun t ↦ by
    rw [reconstructedA2Sq_def, hdℓ₂_eq t]
    have hgt := hsqrt_gt_abs t
    have hle1 : deriv ℓ₃ t ≤ |deriv ℓ₃ t| := le_abs_self _
    have hle2 : -deriv ℓ₃ t ≤ |deriv ℓ₃ t| := neg_le_abs _
    by_cases hc : c₁₆ < 0
    · have hc₂₄_pos : 0 < c₂₄ := by nlinarith
      have hs_val : s t = Real.sqrt (δ t) / (2 * ℓ₃ t) := by simp [s, σ, hc]
      have hfac : -deriv ℓ₃ t / (2 * ℓ₃ t) - s t < 0 := by
        rw [hs_val, ← sub_div]; exact div_neg_of_neg_of_pos (by linarith) (mul_pos two_pos (hpos t))
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hc₂₄_pos)
        (mul_neg_of_pos_of_neg (hℓ₂_pos t) hfac)
    · have hc_pos : 0 < c₁₆ :=
        lt_of_le_of_ne (not_lt.mp hc) (fun h0 ↦ by simp [h0.symm] at hprod)
      have hc₂₄_neg : c₂₄ < 0 := by nlinarith
      have hs_val : s t = -Real.sqrt (δ t) / (2 * ℓ₃ t) := by simp [s, σ, hc]
      have hfac : 0 < -deriv ℓ₃ t / (2 * ℓ₃ t) - s t := by
        rw [hs_val, ← sub_div]; exact div_pos (by linarith) (mul_pos two_pos (hpos t))
      exact div_pos (neg_pos.mpr hc₂₄_neg) (mul_pos (hℓ₂_pos t) hfac)
  have hsys : SatisfiesSystem3D6Case2 (-N ^ 2) c₂ c₁₆ c₂₄ a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ :=
    eq_5_10_satisfiesSystem3D6Case2 (-N ^ 2) c₂ c₁₆ c₂₄ k₁ (fun _ ↦ 1) ℓ₃ S s
      (ne_of_gt hk₁) (fun t ↦ ne_of_gt (hpos t)) hℓ₃_diff hS hs_sq ha₁_pos ha₂_pos
      (fun _ ↦ one_pos) (fun t ↦ globalL3Solution_ode c₂ N k₂ k₃ t hN)
  have hs_c2 : ContDiff ℝ 2 s := by
    have hδ_c2 : ContDiff ℝ 2 δ :=
      (hdℓ₃_c2.pow 2).sub (contDiff_const.mul (hℓ₃_c2.pow 3))
    exact (contDiff_const.mul (hδ_c2.sqrt fun t ↦ ne_of_gt (hδ_pos t))).div
      (contDiff_const.mul hℓ₃_c2) fun t ↦ mul_ne_zero two_ne_zero (ne_of_gt (hpos t))
  have hS_c2 : ContDiff ℝ 2 S := by
    have hdS : deriv S = s := funext fun t ↦ (hS t).deriv
    have hS_c3 : ContDiff ℝ 3 S :=
      contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hS t).differentiableAt, by simp, hdS ▸ hs_c2⟩
    exact hS_c3.of_le (by norm_num)
  have hℓ₁_c2 : ContDiff ℝ 2 ℓ₁ := by
    have heq : ℓ₁ = fun t ↦ (k₁ / Real.sqrt (ℓ₃ t)) * Real.exp (S t) := by
      ext t; dsimp [ℓ₁]; rw [reconstructedL1_def, abs_of_pos (hpos t)]
    rw [heq]
    exact (contDiff_const.div (hℓ₃_c2.sqrt fun t ↦ ne_of_gt (hpos t))
      fun t ↦ Real.sqrt_ne_zero'.mpr (hpos t)).mul hS_c2.exp
  have hℓ₂_c2 : ContDiff ℝ 2 ℓ₂ := by
    have heq : ℓ₂ = fun t ↦ 1 / (ℓ₁ t * ℓ₃ t) := funext (reconstructedL2_def k₁ ℓ₃ S)
    rw [heq]
    exact contDiff_const.div (hℓ₁_c2.mul hℓ₃_c2)
      fun t ↦ mul_ne_zero (ne_of_gt (hℓ₁_pos t)) (ne_of_gt (hpos t))
  have hq_c2 : ContDiff ℝ 2 (fun t ↦ -deriv ℓ₃ t / (2 * ℓ₃ t)) :=
    hdℓ₃_c2.neg.div (contDiff_const.mul hℓ₃_c2) fun t ↦ mul_ne_zero two_ne_zero (ne_of_gt (hpos t))
  have hdℓ₁_c2 : ContDiff ℝ 2 (deriv ℓ₁) := by
    rw [show deriv ℓ₁ = fun t ↦ ℓ₁ t * (-deriv ℓ₃ t / (2 * ℓ₃ t) + s t) from funext hdℓ₁_eq]
    exact hℓ₁_c2.mul (hq_c2.add hs_c2)
  have hdℓ₂_c2 : ContDiff ℝ 2 (deriv ℓ₂) := by
    rw [show deriv ℓ₂ = fun t ↦ ℓ₂ t * (-deriv ℓ₃ t / (2 * ℓ₃ t) - s t) from funext hdℓ₂_eq]
    exact hℓ₂_c2.mul (hq_c2.sub hs_c2)
  have hdℓ₁_ne : ∀ t, deriv ℓ₁ t ≠ 0 := fun t h0 ↦ by
    have hp := ha₁_pos t; rw [reconstructedA1Sq_def, h0, div_zero] at hp; exact lt_irrefl 0 hp
  have hdℓ₂_ne : ∀ t, deriv ℓ₂ t ≠ 0 := fun t h0 ↦ by
    have hp := ha₂_pos t; rw [reconstructedA2Sq_def, h0, div_zero] at hp; exact lt_irrefl 0 hp
  have ha₁_c2 : ContDiff ℝ 2 a₁ :=
    (show ContDiff ℝ 2 (reconstructedA1Sq c₁₆ k₁ ℓ₃ S) from by
      rw [show reconstructedA1Sq c₁₆ k₁ ℓ₃ S = fun t ↦ -c₁₆ / deriv ℓ₁ t from
        funext (reconstructedA1Sq_def c₁₆ k₁ ℓ₃ S)]
      exact contDiff_const.div hdℓ₁_c2 hdℓ₁_ne).sqrt fun t ↦ ne_of_gt (ha₁_pos t)
  have ha₂_c2 : ContDiff ℝ 2 a₂ :=
    (show ContDiff ℝ 2 (reconstructedA2Sq c₂₄ k₁ ℓ₃ S) from by
      rw [show reconstructedA2Sq c₂₄ k₁ ℓ₃ S = fun t ↦ -c₂₄ / deriv ℓ₂ t from
        funext (reconstructedA2Sq_def c₂₄ k₁ ℓ₃ S)]
      exact contDiff_const.div hdℓ₂_c2 hdℓ₂_ne).sqrt fun t ↦ ne_of_gt (ha₂_pos t)
  have hA_c2 : ∀ i j,
      ContDiff ℝ 2 (fun τ ↦ matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ τ i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [matrix3D6Case2_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mul_one] <;>
      first | exact contDiff_const | exact ha₁_c2 | exact ha₂_c2 | exact hℓ₃_c2
            | exact hℓ₁_c2.mul ha₁_c2 | exact hℓ₂_c2.mul ha₂_c2
  have hA : ∀ s i j,
      DifferentiableAt ℝ (fun τ ↦ matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ τ i j) s :=
    fun s i j ↦ ((hA_c2 i j).differentiable (by norm_num)) s
  have hA' : ∀ t i j, DifferentiableAt ℝ
      (fun s ↦ matrixTimeDeriv (matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃) s i j) t := by
    intro t i j
    have heq : (fun s ↦ matrixTimeDeriv (matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃) s i j) =
        deriv (fun τ ↦ matrix3D6Case2 a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ τ i j) := by
      ext s; exact matrixTimeDeriv_apply _ s i j
    rw [heq]; exact (hA_c2 i j).differentiable_deriv_two t
  have hsol := isEulerBoussinesqSolution3D_matrix3D6Case2 D (-N ^ 2) c₂ c₁₆ c₂₄
    a₁ a₂ (fun _ ↦ 1) ℓ₁ ℓ₂ ℓ₃ f₁ f₂ f₃ hsys hdet_ne
    (fun s ↦ (ha₁_c2.differentiable (by norm_num)) s)
    (fun s ↦ (ha₂_c2.differentiable (by norm_num)) s)
    (fun s ↦ differentiableAt_const (1 : ℝ))
    (fun s ↦ (hℓ₁_c2.differentiable (by norm_num)) s)
    (fun s ↦ (hℓ₂_c2.differentiable (by norm_num)) s)
    hℓ₃_diff hℓ₃'_diff hA hA' hf₁ hf₂ hf₃
  exact ⟨ha₁_pos, ha₂_pos, hsys, hsol⟩

/-- Unconditional existence corollary combining `exists_antideriv_globalL3Solution_s` and
`globalL3Solution_eq_5_10_global_solution`: given a positive trigonometric solution
`globalL3Solution` with $N \ne 0$, $c_{16} c_{24} < 0$, and $k_1 > 0$, there exists a global
antiderivative $S$ yielding a global 3D Euler--Boussinesq solution on $D$. -/
theorem exists_global_solution_3D6Case2 (D : Set (Fin 3 → ℝ))
    (c₂ N k₁ k₂ k₃ c₁₆ c₂₄ : ℝ) (f₁ f₂ f₃ : ℝ → ℝ)
    (hN : N ≠ 0) (hprod : c₁₆ * c₂₄ < 0) (hk₁ : 0 < k₁)
    (hpos : ∀ t, 0 < globalL3Solution c₂ N k₂ k₃ t)
    (hdet_ne : ∀ z ∈ D, 1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) ≠ 0)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ f₂ (z 1))
    (hf₃ : ∀ z ∈ D, DifferentiableAt ℝ f₃ (z 2)) :
    let ℓ₃ := globalL3Solution c₂ N k₂ k₃
    ∃ S : ℝ → ℝ,
      (∀ t, 0 < reconstructedA1Sq c₁₆ k₁ ℓ₃ S t) ∧
      (∀ t, 0 < reconstructedA2Sq c₂₄ k₁ ℓ₃ S t) ∧
      SatisfiesSystem3D6Case2 (-N ^ 2) c₂ c₁₆ c₂₄
        (fun u ↦ Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S u))
        (fun u ↦ Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S u))
        (fun _ ↦ 1) (reconstructedL1 k₁ ℓ₃ S) (reconstructedL2 k₁ ℓ₃ S) ℓ₃ ∧
      IsEulerBoussinesqSolution3D D
        (separatedFlow
          (matrix3D6Case2
            (fun u ↦ Real.sqrt (reconstructedA1Sq c₁₆ k₁ ℓ₃ S u))
            (fun u ↦ Real.sqrt (reconstructedA2Sq c₂₄ k₁ ℓ₃ S u))
            (fun _ ↦ 1) (reconstructedL1 k₁ ℓ₃ S) (reconstructedL2 k₁ ℓ₃ S) ℓ₃)
          (spatialVec3D6Case2 f₁ f₂ f₃))
        (fun z _ ↦ (-N ^ 2) * z 2 + c₂ * f₂ (z 1)) := by
  intro ℓ₃
  rcases exists_antideriv_globalL3Solution_s c₂ N k₂ k₃ c₁₆ c₂₄ hpos with ⟨S, hS⟩
  exact ⟨S, globalL3Solution_eq_5_10_global_solution D c₂ N k₁ k₂ k₃ c₁₆ c₂₄ S f₁ f₂ f₃
    hN hprod hk₁ hpos hS hdet_ne hf₁ hf₂ hf₃⟩

end Papers.arxiv_2309_09692
