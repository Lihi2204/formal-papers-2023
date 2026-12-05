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
# Three-Dimensional Exact Solutions: Case $m = 6$, Cases 1 and 2 (Sections 5.3--5.4)

This module formalizes Sections 5.3 ($m = 6$, Case 1, Eqs. (5.6)--(5.7)) and 5.4 ($m = 6$,
Case 2, Eqs. (5.8)--(5.11)) of Tomi Saleva and Jukka Tuomela, *A Method for Finding Exact
Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian Coordinates*
(`arXiv:2309.09692v1`).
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

/-! ### Section 5.3: Case $n = 3, m = 6$, Case 1 (`main.tex:916-979`) -/

private lemma separatedDet3D_fin_six_eq (A : ℝ → Matrix (Fin 3) (Fin 6) ℝ)
    (v : (Fin 3 → ℝ) → (Fin 6 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedDet3D A v z t =
      matrixMinor3D A 0 1 2 t * spatialMinor3D v 0 1 2 z +
        matrixMinor3D A 0 1 3 t * spatialMinor3D v 0 1 3 z +
        matrixMinor3D A 0 1 4 t * spatialMinor3D v 0 1 4 z +
        matrixMinor3D A 0 1 5 t * spatialMinor3D v 0 1 5 z +
        matrixMinor3D A 0 2 3 t * spatialMinor3D v 0 2 3 z +
        matrixMinor3D A 0 2 4 t * spatialMinor3D v 0 2 4 z +
        matrixMinor3D A 0 2 5 t * spatialMinor3D v 0 2 5 z +
        matrixMinor3D A 0 3 4 t * spatialMinor3D v 0 3 4 z +
        matrixMinor3D A 0 3 5 t * spatialMinor3D v 0 3 5 z +
        matrixMinor3D A 0 4 5 t * spatialMinor3D v 0 4 5 z +
        matrixMinor3D A 1 2 3 t * spatialMinor3D v 1 2 3 z +
        matrixMinor3D A 1 2 4 t * spatialMinor3D v 1 2 4 z +
        matrixMinor3D A 1 2 5 t * spatialMinor3D v 1 2 5 z +
        matrixMinor3D A 1 3 4 t * spatialMinor3D v 1 3 4 z +
        matrixMinor3D A 1 3 5 t * spatialMinor3D v 1 3 5 z +
        matrixMinor3D A 1 4 5 t * spatialMinor3D v 1 4 5 z +
        matrixMinor3D A 2 3 4 t * spatialMinor3D v 2 3 4 z +
        matrixMinor3D A 2 3 5 t * spatialMinor3D v 2 3 5 z +
        matrixMinor3D A 2 4 5 t * spatialMinor3D v 2 4 5 z +
        matrixMinor3D A 3 4 5 t * spatialMinor3D v 3 4 5 z := by
  rw [separatedDet3D_def]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, and_false,
    and_true, ↓reduceIte, add_zero, zero_add]; ring

private lemma det_jacobianMatrix_eq_separatedDet3D_fin_six
    (A : ℝ → Matrix (Fin 3) (Fin 6) ℝ) (v : (Fin 3 → ℝ) → (Fin 6 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin 6, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet3D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_three, separatedDet3D_fin_six_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_six, jacobianMatrix_apply, matrixMinor3D_def,
    spatialMinor3D_def, det3Vec_eq, matrixCol_apply, spatialGrad_apply]; ring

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

private lemma matrixMinor3D_rotMatrix3DZ_mul {m : ℕ} (θ : ℝ → ℝ)
    (B : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j k : Fin m) (t : ℝ) :
    matrixMinor3D (fun s ↦ rotMatrix3DZ (θ s) * B s) i j k t = matrixMinor3D B i j k t := by
  rw [matrixMinor3D_def, matrixMinor3D_def, det3Vec_eq, det3Vec_eq]
  simp only [matrixCol_apply, rotMatrix3DZ_def, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    ((B t 1 i * B t 2 j - B t 2 i * B t 1 j) * B t 0 k +
      (B t 2 i * B t 0 j - B t 0 i * B t 2 j) * B t 1 k +
      (B t 0 i * B t 1 j - B t 1 i * B t 0 j) * B t 2 k) * Real.cos_sq_add_sin_sq (θ t)

private lemma partialDeriv_comp_proj2D (g : (Fin 2 → ℝ) → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) :
    partialDeriv i (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z =
      if i = 0 then partialDeriv 0 g ![z 0, z 1]
      else if i = 1 then partialDeriv 1 g ![z 0, z 1] else 0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w ↦ ![w 0, w 1]
      map_add' := fun u v ↦ by ext j; fin_cases j <;> rfl
      map_smul' := fun c u ↦ by ext j; fin_cases j <;> rfl
      cont := by fun_prop }
  have hfun : (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) = g ∘ L := rfl
  by_cases hg : DifferentiableAt ℝ g ![z 0, z 1]
  · have hfd : fderiv ℝ (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z =
        (fderiv ℝ g ![z 0, z 1]).comp L := (hg.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [partialDeriv_def, hfd, ContinuousLinearMap.comp_apply]
    fin_cases i
    · have hL0 : L (stdBasisVec 3 0) = stdBasisVec 2 0 := by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]
      simp [partialDeriv_def, hL0]
    · have hL1 : L (stdBasisVec 3 1) = stdBasisVec 2 1 := by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]
      simp [partialDeriv_def, hL1]
    · have hL2 : L (stdBasisVec 3 2) = 0 := by
        ext j; fin_cases j <;> simp [L, stdBasisVec_apply]
      simp [hL2]
  · have hnd : ¬DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) z := by
      intro hd
      let incl : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun u ↦ ![u 0, u 1, z 2]
      have hincl : DifferentiableAt ℝ incl ![z 0, z 1] := by
        apply differentiableAt_pi.mpr; intro j; fin_cases j
        · exact differentiableAt_apply 0 ![z 0, z 1]
        · exact differentiableAt_apply 1 ![z 0, z 1]
        · exact differentiableAt_const (z 2)
      have hcomp : DifferentiableAt ℝ (fun u ↦ g ![incl u 0, incl u 1]) ![z 0, z 1] := by
        have hiz : incl ![z 0, z 1] = z := by ext j; fin_cases j <;> rfl
        exact (hiz ▸ hd).comp ![z 0, z 1] hincl
      have heq : (fun u : Fin 2 → ℝ ↦ g ![incl u 0, incl u 1]) = g := by
        ext u; congr 1; ext j; fin_cases j <;> rfl
      exact hg (heq ▸ hcomp)
    simp only [partialDeriv_def, fderiv_zero_of_not_differentiableAt hg,
      fderiv_zero_of_not_differentiableAt hnd, zero_apply, ite_self]

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z_3), f^2(z_1, z_2), f^3(z_1, z_2)) \in
\mathbb{R}^6$ for Section 5.3 (`main.tex:917`). -/
def spatialVec3D6Case1 (f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![z 0, z 1, z 2, f₁ (z 2), f₂ ![z 0, z 1], f₃ ![z 0, z 1]]

lemma spatialVec3D6Case1_def (f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D6Case1 f₁ f₂ f₃ z =
      ![z 0, z 1, z 2, f₁ (z 2), f₂ ![z 0, z 1], f₃ ![z 0, z 1]] := by rfl

/-- Upper $3\times 6$ factor of $A(t)$ in Section 5.3 (`main.tex:923-927`). -/
def upperMatrix3D6Case1 (b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![![b₁₁ t, b₁₂ t, ℓ₁ t * b₁₁ t + ℓ₂ t * b₁₂ t, -ℓ₂ t * b₁₁ t + ℓ₁ t * b₁₂ t,
      ℓ₁ t * b₁₅ t, -ℓ₂ t * b₁₅ t],
    ![0, b₂₂ t, ℓ₂ t * b₂₂ t, ℓ₁ t * b₂₂ t, ℓ₁ t * b₂₅ t, -ℓ₂ t * b₂₅ t],
    ![0, 0, 0, 0, ℓ₁ t * b₃₅ t, -ℓ₂ t * b₃₅ t]]

lemma upperMatrix3D6Case1_def (b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ : ℝ → ℝ) (t : ℝ) :
    upperMatrix3D6Case1 b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ t =
      Matrix.of ![![b₁₁ t, b₁₂ t, ℓ₁ t * b₁₁ t + ℓ₂ t * b₁₂ t, -ℓ₂ t * b₁₁ t + ℓ₁ t * b₁₂ t,
          ℓ₁ t * b₁₅ t, -ℓ₂ t * b₁₅ t],
        ![0, b₂₂ t, ℓ₂ t * b₂₂ t, ℓ₁ t * b₂₂ t, ℓ₁ t * b₂₅ t, -ℓ₂ t * b₂₅ t],
        ![0, 0, 0, 0, ℓ₁ t * b₃₅ t, -ℓ₂ t * b₃₅ t]] := by rfl

/-- General $3\times 6$ matrix $A(t) = R(\theta(t)) B(t)$ for Section 5.3 ($m = 6$, Case 1,
`main.tex:919-927`). -/
noncomputable def matrix3D6Case1 (θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 6) ℝ :=
  rotMatrix3DZ (θ t) * upperMatrix3D6Case1 b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ t

lemma matrix3D6Case1_def (θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ : ℝ → ℝ) (t : ℝ) :
    matrix3D6Case1 θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ t =
      rotMatrix3DZ (θ t) * upperMatrix3D6Case1 b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ t := by rfl

/-- General Jacobian determinant expansion for `matrix3D6Case1` when $(f^2, f^3)$ is an anti-CR
pair (`main.tex:930-936`). -/
theorem separatedDet3D_matrix3D6Case1_eq (D₂ : Set (Fin 2 → ℝ))
    (θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hf₁ : DifferentiableAt ℝ f₁ (z 2)) :
    separatedDet3D (matrix3D6Case1 θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂)
        (spatialVec3D6Case1 f₁ f₂ f₃) z t =
      -b₁₁ t * b₂₂ t * b₃₅ t * ((ℓ₁ t) ^ 2 + (ℓ₂ t) ^ 2) *
        (partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2)) := by
  rcases (isAntiCRPair_iff D₂ f₂ f₃).mp hcr ![z 0, z 1] hz with ⟨hcr1, hcr2⟩
  have hf31 : partialDeriv 1 f₃ ![z 0, z 1] = -partialDeriv 0 f₂ ![z 0, z 1] := by linarith
  have hf30 : partialDeriv 0 f₃ ![z 0, z 1] = partialDeriv 1 f₂ ![z 0, z 1] := by linarith
  have hA : matrix3D6Case1 θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ =
      fun s ↦ rotMatrix3DZ (θ s) * upperMatrix3D6Case1 b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ s := rfl
  rw [separatedDet3D_fin_six_eq, hA]
  simp only [matrixMinor3D_rotMatrix3DZ_mul]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq,
    matrixCol_apply, upperMatrix3D6Case1_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, spatialVec3D6Case1_def, spatialGrad_apply,
    partialDeriv_id_apply, partialDeriv_comp_coord _ 2 hf₁, partialDeriv_comp_proj2D,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, hf31, hf30]; ring

/-- Under the volume constraint **Eq. (5.6) (`\label{36det}`, `main.tex:931`)**
$b_{11} b_{22} b_{35} (\ell_1^2 + \ell_2^2) + 1 = 0$ and `IsAntiCRPair D₂ f₂ f₃`, the Jacobian
determinant expansion for `matrix3D6Case1` equals $f^2_{100} + f^2_{010} (f^1)'(z_3)$
(`main.tex:936`). -/
theorem separatedDet3D_matrix3D6Case1 (D₂ : Set (Fin 2 → ℝ))
    (θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hf₁ : DifferentiableAt ℝ f₁ (z 2))
    (hvol : b₁₁ t * b₂₂ t * b₃₅ t * ((ℓ₁ t) ^ 2 + (ℓ₂ t) ^ 2) + 1 = 0) :
    separatedDet3D (matrix3D6Case1 θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂)
        (spatialVec3D6Case1 f₁ f₂ f₃) z t =
      partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2) := by
  rw [separatedDet3D_matrix3D6Case1_eq D₂ θ b₁₁ b₁₂ b₁₅ b₂₂ b₂₅ b₃₅ ℓ₁ ℓ₂ f₁ f₂ f₃ z t hz hcr hf₁]
  linear_combination
    -(partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2)) * hvol

/-- **Eq. (5.7) (`\label{36ex}`, `main.tex:960-967`)**: concrete periodic $3\times 6$ matrix
obtained for $c_{13} = c_{23} = 0$ and $c_{12} = -1$. -/
noncomputable def periodicMatrix3D6Case1 (θ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  let s := Real.sqrt (deriv θ t)
  Matrix.of ![![Real.cos (θ t) / s, -Real.sin (θ t) / s,
      Real.cos (θ t) / s, Real.sin (θ t) / s, 0, 0],
    ![Real.sin (θ t) / s, Real.cos (θ t) / s,
      -Real.sin (θ t) / s, Real.cos (θ t) / s, 0, 0],
    ![0, 0, 0, 0, 2 * deriv θ t * Real.cos (2 * θ t), 2 * deriv θ t * Real.sin (2 * θ t)]]

lemma periodicMatrix3D6Case1_def (θ : ℝ → ℝ) (t : ℝ) :
    periodicMatrix3D6Case1 θ t =
      let s := Real.sqrt (deriv θ t)
      Matrix.of ![![Real.cos (θ t) / s, -Real.sin (θ t) / s,
          Real.cos (θ t) / s, Real.sin (θ t) / s, 0, 0],
        ![Real.sin (θ t) / s, Real.cos (θ t) / s,
          -Real.sin (θ t) / s, Real.cos (θ t) / s, 0, 0],
        ![0, 0, 0, 0, 2 * deriv θ t * Real.cos (2 * θ t),
          2 * deriv θ t * Real.sin (2 * θ t)]] := by rfl

/-- `periodicMatrix3D6Case1` (Eq. (5.7) `\label{36ex}`) is the specialization of `matrix3D6Case1`
with $b_{11} = b_{22} = 1/\sqrt{\theta'}$, $b_{12} = b_{15} = b_{25} = 0$, $b_{35} = 2\theta'$,
$\ell_1 = \cos(2\theta)$, and $\ell_2 = -\sin(2\theta)$ (`main.tex:954-967`). -/
theorem periodicMatrix3D6Case1_eq_matrix3D6Case1 (θ : ℝ → ℝ) (t : ℝ) :
    periodicMatrix3D6Case1 θ t =
      matrix3D6Case1 θ (fun s ↦ 1 / Real.sqrt (deriv θ s)) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun s ↦ 1 / Real.sqrt (deriv θ s)) (fun _ ↦ 0) (fun s ↦ 2 * deriv θ s)
        (fun s ↦ Real.cos (2 * θ s)) (fun s ↦ -Real.sin (2 * θ s)) t := by
  have hc2 : Real.cos (2 * θ t) = Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2 :=
    Real.cos_two_mul' (θ t)
  have hs2 : Real.sin (2 * θ t) = 2 * Real.sin (θ t) * Real.cos (θ t) :=
    Real.sin_two_mul (θ t)
  have hsin2 : Real.sin (θ t) ^ 2 = 1 - Real.cos (θ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ t)]
  have hcos2 : Real.cos (θ t) ^ 2 = 1 - Real.sin (θ t) ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ t)]
  ext r k; fin_cases r <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, periodicMatrix3D6Case1_def,
      matrix3D6Case1_def, rotMatrix3DZ_def, upperMatrix3D6Case1_def, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, hc2, hs2] <;>
    (ring_nf; first | done | (rw [hsin2]; ring) | (rw [hcos2]; ring))

/-- Jacobian determinant expansion for the periodic example Eq. (5.7) (`\label{36ex}`,
`main.tex:936, 960-967`). -/
theorem separatedDet3D_periodicMatrix3D6Case1 (D₂ : Set (Fin 2 → ℝ)) (θ f₁ : ℝ → ℝ)
    (f₂ f₃ : (Fin 2 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hθ' : 0 < deriv θ t) (hf₁ : DifferentiableAt ℝ f₁ (z 2)) :
    separatedDet3D (periodicMatrix3D6Case1 θ) (spatialVec3D6Case1 f₁ f₂ f₃) z t =
      -2 * (partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2)) := by
  have hs_ne : Real.sqrt (deriv θ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ'
  have hsq : Real.sqrt (deriv θ t) ^ 2 = deriv θ t := Real.sq_sqrt (le_of_lt hθ')
  rw [funext (periodicMatrix3D6Case1_eq_matrix3D6Case1 θ),
    separatedDet3D_matrix3D6Case1_eq D₂ θ _ _ _ _ _ _ _ _ f₁ f₂ f₃ z t hz hcr hf₁,
    neg_sq, Real.cos_sq_add_sin_sq]
  field_simp [hs_ne]; rw [hsq]

private lemma columnWronskian_periodicMatrix3D6Case1 (θ : ℝ → ℝ) (s : ℝ)
    (hθ : DifferentiableAt ℝ θ s) (hθ' : DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : 0 < deriv θ s) :
    columnWronskian (periodicMatrix3D6Case1 θ) 0 1 s = 2 ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 2 3 s = -2 ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 0 2 s = 0 ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 0 3 s = 0 ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 1 2 s = 0 ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 1 3 s = 0 ∧
      (∀ i : Fin 6, i < 4 → columnWronskian (periodicMatrix3D6Case1 θ) i 4 s = 0 ∧
        columnWronskian (periodicMatrix3D6Case1 θ) i 5 s = 0) ∧
      columnWronskian (periodicMatrix3D6Case1 θ) 4 5 s = -8 * (deriv θ s) ^ 3 := by
  have hneg_d : deriv (fun τ ↦ -Real.sin (θ τ) / Real.sqrt (deriv θ τ)) s =
      -deriv (fun τ ↦ Real.sin (θ τ) / Real.sqrt (deriv θ τ)) s := by
    have h : (fun τ ↦ -Real.sin (θ τ) / Real.sqrt (deriv θ τ)) =
        -(fun τ ↦ Real.sin (θ τ) / Real.sqrt (deriv θ τ)) := by ext τ; simp [neg_div]
    rw [h, deriv.neg]
  have hg : DifferentiableAt ℝ (fun τ ↦ Real.sqrt (deriv θ τ)) s :=
    hθ'.sqrt (ne_of_gt hθ_pos)
  have hg_ne : Real.sqrt (deriv θ s) ≠ 0 := Real.sqrt_ne_zero'.mpr hθ_pos
  have hsq : Real.sqrt (deriv θ s) ^ 2 = deriv θ s := Real.sq_sqrt (le_of_lt hθ_pos)
  have hw := wronskian_div_scale (fun τ ↦ Real.sqrt (deriv θ τ))
    (fun τ ↦ Real.cos (θ τ)) (fun τ ↦ Real.sin (θ τ)) s
    hg hθ.hasDerivAt.cos.differentiableAt hθ.hasDerivAt.sin.differentiableAt hg_ne
  have hnum : deriv (fun τ ↦ Real.cos (θ τ)) s * Real.sin (θ s) -
      deriv (fun τ ↦ Real.sin (θ τ)) s * Real.cos (θ s) = -deriv θ s := by
    rw [hθ.hasDerivAt.cos.deriv, hθ.hasDerivAt.sin.deriv]
    linear_combination -deriv θ s * Real.cos_sq_add_sin_sq (θ s)
  rw [hnum, hsq, neg_div, div_self (ne_of_gt hθ_pos)] at hw
  have h2θ : HasDerivAt (fun τ ↦ 2 * θ τ) (2 * deriv θ s) s := hθ.hasDerivAt.const_mul 2
  have hd2θ : DifferentiableAt ℝ (fun τ ↦ 2 * deriv θ τ) s := hθ'.const_mul 2
  have hd2θ_val : deriv (fun τ ↦ 2 * deriv θ τ) s = 2 * deriv (deriv θ) s :=
    deriv_const_mul 2 hθ'
  have hd4 : deriv (fun τ ↦ 2 * deriv θ τ * Real.cos (2 * θ τ)) s =
      2 * deriv (deriv θ) s * Real.cos (2 * θ s) -
        4 * (deriv θ s) ^ 2 * Real.sin (2 * θ s) := by
    have h : deriv (fun τ ↦ 2 * deriv θ τ * Real.cos (2 * θ τ)) s =
        deriv (fun τ ↦ 2 * deriv θ τ) s * Real.cos (2 * θ s) +
          2 * deriv θ s * deriv (fun τ ↦ Real.cos (2 * θ τ)) s :=
      deriv_mul hd2θ h2θ.cos.differentiableAt
    rw [h, hd2θ_val, h2θ.cos.deriv]; ring
  have hd5 : deriv (fun τ ↦ 2 * deriv θ τ * Real.sin (2 * θ τ)) s =
      2 * deriv (deriv θ) s * Real.sin (2 * θ s) +
        4 * (deriv θ s) ^ 2 * Real.cos (2 * θ s) := by
    have h : deriv (fun τ ↦ 2 * deriv θ τ * Real.sin (2 * θ τ)) s =
        deriv (fun τ ↦ 2 * deriv θ τ) s * Real.sin (2 * θ s) +
          2 * deriv θ s * deriv (fun τ ↦ Real.sin (2 * θ τ)) s :=
      deriv_mul hd2θ h2θ.sin.differentiableAt
    rw [h, hd2θ_val, h2θ.sin.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d, deriv_const, mul_zero]
    simp only [neg_div, mul_neg]; linarith [hw]
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d, deriv_const, mul_zero]
    simp only [neg_div, mul_neg]; linarith [hw]
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d]; ring
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d]; ring
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hneg_d]; ring
  · intro i hi; fin_cases i <;> try (exfalso; revert hi; decide)
    all_goals
      constructor <;>
        simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
          periodicMatrix3D6Case1_def, Fin.sum_univ_three]
  · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      periodicMatrix3D6Case1_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_add, hd4, hd5]
    linear_combination -8 * (deriv θ s) ^ 3 * Real.cos_sq_add_sin_sq (2 * θ s)

/-- Cauchy invariant evaluation and time-independence for the periodic solution **Eq. (5.7)**
(`\label{36ex}`, `main.tex:940-943, 960-971`) when $\rho = c_5 f^2 + c_6 f^3$ and
$8(\theta')^3 + c_5 \cos(2\theta) + c_6 \sin(2\theta) + c_{56} = 0$. -/
theorem separatedCauchy3D_periodicMatrix3D6Case1 (D₂ : Set (Fin 2 → ℝ))
    (c₅ c₆ c₅₆ : ℝ) (θ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 6 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hz : ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hθ : DifferentiableAt ℝ θ t) (hθ' : DifferentiableAt ℝ (deriv θ) t)
    (hθ_pos : 0 < deriv θ t) (hf₁ : DifferentiableAt ℝ f₁ (z 2))
    (hf₂ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z)
    (hf₃ : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₂ : y 2 t = 0) (hy₃ : y 3 t = 0)
    (hy₄ : y 4 t = Real.sin (2 * θ t)) (hy₅ : y 5 t = -Real.cos (2 * θ t))
    (hode : 8 * (deriv θ t) ^ 3 + c₅ * Real.cos (2 * θ t) + c₆ * Real.sin (2 * θ t) + c₅₆ = 0) :
    separatedCauchy3D (periodicMatrix3D6Case1 θ) (spatialVec3D6Case1 f₁ f₂ f₃)
        (fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) y z t =
      ![0, 0, 2 - c₅₆ * ((partialDeriv 0 f₂ ![z 0, z 1]) ^ 2 +
        (partialDeriv 1 f₂ ![z 0, z 1]) ^ 2)] := by
  rcases (isAntiCRPair_iff D₂ f₂ f₃).mp hcr ![z 0, z 1] hz with ⟨hcr1, hcr2⟩
  have hf31 : partialDeriv 1 f₃ ![z 0, z 1] = -partialDeriv 0 f₂ ![z 0, z 1] := by linarith
  have hf30 : partialDeriv 0 f₃ ![z 0, z 1] = partialDeriv 1 f₂ ![z 0, z 1] := by linarith
  rcases columnWronskian_periodicMatrix3D6Case1 θ t hθ hθ' hθ_pos with
    ⟨h01, h23, h02, h03, h12, h13, hi45, h45⟩
  have hp_ρ : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) z =
        c₅ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z +
          c₆ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z := fun i ↦ by
    rw [partialDeriv_add i (hf₂.const_mul c₅) (hf₃.const_mul c₆),
      partialDeriv_const_mul i c₅ hf₂, partialDeriv_const_mul i c₆ hf₃]
  rw [separatedCauchy3D_def]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    h01, h23, h02, h03, h12, h13, (hi45 0 (by decide)).1, (hi45 0 (by decide)).2,
    (hi45 1 (by decide)).1, (hi45 1 (by decide)).2, (hi45 2 (by decide)).1,
    (hi45 2 (by decide)).2, (hi45 3 (by decide)).1, (hi45 3 (by decide)).2, h45,
    hy₀, hy₁, hy₂, hy₃, hy₄, hy₅, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, spatialCrossGrad_def, crossProduct_apply_zero, crossProduct_apply_one,
      crossProduct_apply_two, spatialGrad_apply, spatialVec3D6Case1_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, partialDeriv_id_apply, partialDeriv_comp_coord _ 2 hf₁,
      hp_ρ, partialDeriv_comp_proj2D, Fin.isValue, ↓reduceIte, Fin.reduceEq, hf31, hf30]
  · ring
  · ring
  · linear_combination
      ((partialDeriv 0 f₂ ![z 0, z 1]) ^ 2 + (partialDeriv 1 f₂ ![z 0, z 1]) ^ 2) * hode

/-- **Eq. (5.7) (`\label{36ex}`, `main.tex:960-971`)**: the periodic $3\times 6$ flow with
$\rho(z) = c_5 f^2(z_1, z_2) + c_6 f^3(z_1, z_2)$ and $8(\theta')^3 + c_5 \cos(2\theta) +
c_6 \sin(2\theta) + c_{56} = 0$ solves the 3D Euler--Boussinesq equations. -/
theorem isEulerBoussinesqSolution3D_periodicMatrix3D6Case1
    (D : Set (Fin 3 → ℝ)) (D₂ : Set (Fin 2 → ℝ)) (c₅ c₆ c₅₆ : ℝ)
    (θ f₁ : ℝ → ℝ) (f₂ f₃ : (Fin 2 → ℝ) → ℝ)
    (hD : ∀ z ∈ D, ![z 0, z 1] ∈ D₂) (hcr : IsAntiCRPair D₂ f₂ f₃)
    (hdet_ne : ∀ z ∈ D,
      partialDeriv 0 f₂ ![z 0, z 1] + partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2) ≠ 0)
    (hθ : ∀ s, DifferentiableAt ℝ θ s) (hθ' : ∀ s, DifferentiableAt ℝ (deriv θ) s)
    (hθ_pos : ∀ s, 0 < deriv θ s)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ periodicMatrix3D6Case1 θ τ i j) s)
    (hA' : ∀ t i j,
      DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv (periodicMatrix3D6Case1 θ) s i j) t)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 2))
    (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z)
    (hf₃ : ∀ z ∈ D, DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z)
    (hode : ∀ s, 8 * (deriv θ s) ^ 3 + c₅ * Real.cos (2 * θ s) +
      c₆ * Real.sin (2 * θ s) + c₅₆ = 0) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (periodicMatrix3D6Case1 θ) (spatialVec3D6Case1 f₁ f₂ f₃))
      (fun z _ ↦ c₅ * f₂ ![z 0, z 1] + c₆ * f₃ ![z 0, z 1]) := by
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
  refine isEulerBoussinesqSolution3D_of_separated_fin_six D (periodicMatrix3D6Case1 θ)
    (spatialVec3D6Case1 f₁ f₂ f₃) (fun w ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1])
    (fun z ↦ -2 * (partialDeriv 0 f₂ ![z 0, z 1] +
      partialDeriv 1 f₂ ![z 0, z 1] * deriv f₁ (z 2)))
    hv_diff
    (fun z hz t ↦ separatedDet3D_periodicMatrix3D6Case1 D₂ θ f₁ f₂ f₃ z t
      (hD z hz) hcr (hθ_pos t) (hf₁ z hz))
    (fun z hz ↦ mul_ne_zero (by norm_num) (hdet_ne z hz))
    fun z hz t ↦ ?_
  rcases (isAntiCRPair_iff D₂ f₂ f₃).mp hcr ![z 0, z 1] (hD z hz) with ⟨hcr1, hcr2⟩
  have hf31 : partialDeriv 1 f₃ ![z 0, z 1] = -partialDeriv 0 f₂ ![z 0, z 1] := by linarith
  have hf30 : partialDeriv 0 f₃ ![z 0, z 1] = partialDeriv 1 f₂ ![z 0, z 1] := by linarith
  have hQ01 : columnWronskian (periodicMatrix3D6Case1 θ) 0 1 = fun _ ↦ 2 :=
    funext fun s ↦ (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).1
  have hQ23 : columnWronskian (periodicMatrix3D6Case1 θ) 2 3 = fun _ ↦ -2 :=
    funext fun s ↦ (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.1
  have hQ02 : columnWronskian (periodicMatrix3D6Case1 θ) 0 2 = fun _ ↦ 0 :=
    funext fun s ↦ (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.1
  have hQ03 : columnWronskian (periodicMatrix3D6Case1 θ) 0 3 = fun _ ↦ 0 :=
    funext fun s ↦ (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.1
  have hQ12 : columnWronskian (periodicMatrix3D6Case1 θ) 1 2 = fun _ ↦ 0 :=
    funext fun s ↦ (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.2.1
  have hQ13 : columnWronskian (periodicMatrix3D6Case1 θ) 1 3 = fun _ ↦ 0 :=
    funext fun s ↦
      (columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.2.2.1
  have hQi4 : ∀ i : Fin 6, i < 4 → columnWronskian (periodicMatrix3D6Case1 θ) i 4 = fun _ ↦ 0 :=
    fun i hi ↦ funext fun s ↦
      ((columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.2.2.2.1 i hi).1
  have hQi5 : ∀ i : Fin 6, i < 4 → columnWronskian (periodicMatrix3D6Case1 θ) i 5 = fun _ ↦ 0 :=
    fun i hi ↦ funext fun s ↦
      ((columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.2.2.2.1 i hi).2
  have hQ45_eq : columnWronskian (periodicMatrix3D6Case1 θ) 4 5 =
      fun s ↦ c₅ * Real.cos (2 * θ s) + c₆ * Real.sin (2 * θ s) + c₅₆ := by
    ext s
    rw [(columnWronskian_periodicMatrix3D6Case1 θ s (hθ s) (hθ' s) (hθ_pos s)).2.2.2.2.2.2.2]
    linarith [hode s]
  have hdQ45 : deriv (columnWronskian (periodicMatrix3D6Case1 θ) 4 5) t =
      -2 * c₅ * deriv θ t * Real.sin (2 * θ t) + 2 * c₆ * deriv θ t * Real.cos (2 * θ t) := by
    have h2θ : HasDerivAt (fun s ↦ 2 * θ s) (2 * deriv θ t) t := (hθ t).hasDerivAt.const_mul 2
    have hd : HasDerivAt (fun s ↦ c₅ * Real.cos (2 * θ s) + c₆ * Real.sin (2 * θ s) + c₅₆)
        (c₅ * (-Real.sin (2 * θ t) * (2 * deriv θ t)) +
          c₆ * (Real.cos (2 * θ t) * (2 * deriv θ t)) + 0) t :=
      ((h2θ.cos.const_mul c₅).add (h2θ.sin.const_mul c₆)).add (hasDerivAt_const t c₅₆)
    rw [hQ45_eq, hd.deriv]; ring
  have hp_ρ : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₅ * f₂ ![w 0, w 1] + c₆ * f₃ ![w 0, w 1]) z =
        c₅ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₂ ![w 0, w 1]) z +
          c₆ * partialDeriv i (fun w : Fin 3 → ℝ ↦ f₃ ![w 0, w 1]) z := fun i ↦ by
    rw [partialDeriv_add i ((hf₂ z hz).const_mul c₅) ((hf₃ z hz).const_mul c₆),
      partialDeriv_const_mul i c₅ (hf₂ z hz), partialDeriv_const_mul i c₆ (hf₃ z hz)]
  rw [vorticityLHS3D_separatedFlow_wronskian _ _ _ z t hA (hA' t) (hv_diff z hz)]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    hQ01, hQ23, hQ02, hQ03, hQ12, hQ13, hQi4 0 (by decide), hQi5 0 (by decide),
    hQi4 1 (by decide), hQi5 1 (by decide), hQi4 2 (by decide), hQi5 2 (by decide),
    hQi4 3 (by decide), hQi5 3 (by decide), hdQ45, deriv_const, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, periodicMatrix3D6Case1_def, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, spatialCrossGrad_def,
        crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
        spatialGrad_apply, spatialVec3D6Case1_def, partialDeriv_id_apply,
        partialDeriv_comp_coord _ 2 (hf₁ z hz), hp_ρ, partialDeriv_comp_proj2D,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, hf31, hf30]; ring

/-! ### Section 5.4: Case $n = 3, m = 6$, Case 2 (`main.tex:982-1041`) -/

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z_1), f^2(z_2), f^3(z_3)) \in \mathbb{R}^6$ for
Section 5.4 (`main.tex:983`). -/
def spatialVec3D6Case2 (f₁ f₂ f₃ : ℝ → ℝ) (z : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![z 0, z 1, z 2, f₁ (z 0), f₂ (z 1), f₃ (z 2)]

lemma spatialVec3D6Case2_def (f₁ f₂ f₃ : ℝ → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D6Case2 f₁ f₂ f₃ z = ![z 0, z 1, z 2, f₁ (z 0), f₂ (z 1), f₃ (z 2)] := by rfl

/-- Sparse $3\times 6$ matrix $A(t)$ for Section 5.4 (`main.tex:985-989`). -/
def matrix3D6Case2 (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![![a₁ t, 0, 0, 0, 0, ℓ₁ t * a₁ t],
    ![0, a₂ t, 0, ℓ₂ t * a₂ t, 0, 0],
    ![0, 0, a₃ t, 0, ℓ₃ t * a₃ t, 0]]

lemma matrix3D6Case2_def (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ : ℝ → ℝ) (t : ℝ) :
    matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ t =
      Matrix.of ![![a₁ t, 0, 0, 0, 0, ℓ₁ t * a₁ t],
        ![0, a₂ t, 0, ℓ₂ t * a₂ t, 0, 0],
        ![0, 0, a₃ t, 0, ℓ₃ t * a₃ t, 0]] := by rfl

/-- When $a_1 a_2 a_3 = 1$ and $\ell_1 \ell_2 \ell_3 = 1$, the Jacobian determinant expansion for
`matrix3D6Case2` equals $1 + (f^1)'(z_1) (f^2)'(z_2) (f^3)'(z_3)$ (`main.tex:991-993`). -/
theorem separatedDet3D_matrix3D6Case2 (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ f₁ f₂ f₃ : ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (ha : a₁ t * a₂ t * a₃ t = 1) (hℓ : ℓ₁ t * ℓ₂ t * ℓ₃ t = 1)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hf₃ : DifferentiableAt ℝ f₃ (z 2)) :
    separatedDet3D (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) (spatialVec3D6Case2 f₁ f₂ f₃) z t =
      1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) := by
  rw [separatedDet3D_fin_six_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    matrix3D6Case2_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D6Case2_def, spatialGrad_apply, partialDeriv_id_apply,
    partialDeriv_comp_coord _ 0 hf₁, partialDeriv_comp_coord _ 1 hf₂,
    partialDeriv_comp_coord _ 2 hf₃, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  linear_combination
    (1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) * (ℓ₁ t * ℓ₂ t * ℓ₃ t)) * ha +
      deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) * hℓ

/-- Cauchy invariant expansion for `matrix3D6Case2` (`main.tex:997-1001`). -/
theorem separatedCauchy3D_matrix3D6Case2 (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ f₁ f₂ f₃ : ℝ → ℝ)
    (ρ : (Fin 3 → ℝ) → ℝ) (y : Fin 6 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (ha₁ : DifferentiableAt ℝ a₁ t) (ha₂ : DifferentiableAt ℝ a₂ t) (ha₃ : DifferentiableAt ℝ a₃ t)
    (hℓ₁ : DifferentiableAt ℝ ℓ₁ t) (hℓ₂ : DifferentiableAt ℝ ℓ₂ t) (hℓ₃ : DifferentiableAt ℝ ℓ₃ t)
    (hf₁ : DifferentiableAt ℝ f₁ (z 0)) (hf₂ : DifferentiableAt ℝ f₂ (z 1))
    (hf₃ : DifferentiableAt ℝ f₃ (z 2))
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) (hy₃ : y 3 t = 0) (hy₅ : y 5 t = 0) :
    separatedCauchy3D (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) (spatialVec3D6Case2 f₁ f₂ f₃) ρ y z t =
      ![deriv ℓ₃ t * (a₃ t) ^ 2 * deriv f₂ (z 1) +
          y 2 t * partialDeriv 1 ρ z - y 4 t * deriv f₂ (z 1) * partialDeriv 2 ρ z,
        deriv ℓ₁ t * (a₁ t) ^ 2 * deriv f₃ (z 2) - y 2 t * partialDeriv 0 ρ z,
        deriv ℓ₂ t * (a₂ t) ^ 2 * deriv f₁ (z 0) +
          y 4 t * deriv f₂ (z 1) * partialDeriv 0 ρ z] := by
  have hd1 : deriv (fun s ↦ ℓ₁ s * a₁ s) t = deriv ℓ₁ t * a₁ t + ℓ₁ t * deriv a₁ t :=
    deriv_mul hℓ₁ ha₁
  have hd2 : deriv (fun s ↦ ℓ₂ s * a₂ s) t = deriv ℓ₂ t * a₂ t + ℓ₂ t * deriv a₂ t :=
    deriv_mul hℓ₂ ha₂
  have hd3 : deriv (fun s ↦ ℓ₃ s * a₃ s) t = deriv ℓ₃ t * a₃ t + ℓ₃ t * deriv a₃ t :=
    deriv_mul hℓ₃ ha₃
  rw [separatedCauchy3D_def]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
    matrix3D6Case2_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd1, hd2, hd3,
    hy₀, hy₁, hy₃, hy₅, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, spatialCrossGrad_def, crossProduct_apply_zero, crossProduct_apply_one,
        crossProduct_apply_two, spatialGrad_apply, spatialVec3D6Case2_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, partialDeriv_id_apply,
        partialDeriv_comp_coord _ 0 hf₁, partialDeriv_comp_coord _ 1 hf₂,
        partialDeriv_comp_coord _ 2 hf₃, Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring

/-- **Eq. (5.8) (`\label{al-sys}`, `main.tex:1005-1012`)**: differential-algebraic system for
$(a_1, a_2, a_3, \ell_1, \ell_2, \ell_3)$ in Section 5.4 ($m = 6$, Case 2) with
$\rho(z) = c_1 z_3 + c_2 f^2(z_2)$. -/
def SatisfiesSystem3D6Case2 (c₁ c₂ c₁₆ c₂₄ : ℝ) (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    a₁ t * a₂ t * a₃ t = 1 ∧
    ℓ₁ t * ℓ₂ t * ℓ₃ t = 1 ∧
    deriv ℓ₁ t * (a₁ t) ^ 2 = -c₁₆ ∧
    deriv ℓ₂ t * (a₂ t) ^ 2 = -c₂₄ ∧
    deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0

lemma satisfiesSystem3D6Case2_iff (c₁ c₂ c₁₆ c₂₄ : ℝ) (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ : ℝ → ℝ) :
    SatisfiesSystem3D6Case2 c₁ c₂ c₁₆ c₂₄ a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ ↔
      ∀ t : ℝ,
        a₁ t * a₂ t * a₃ t = 1 ∧
        ℓ₁ t * ℓ₂ t * ℓ₃ t = 1 ∧
        deriv ℓ₁ t * (a₁ t) ^ 2 = -c₁₆ ∧
        deriv ℓ₂ t * (a₂ t) ^ 2 = -c₂₄ ∧
        deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0 := by rfl

/-- When `SatisfiesSystem3D6Case2` (Eq. (5.8) `\label{al-sys}`) holds and
$1 + (f^1)'(z_1)(f^2)'(z_2)(f^3)'(z_3) \ne 0$ on $D$, `matrix3D6Case2` with
$\rho(z) = c_1 z_3 + c_2 f^2(z_2)$ solves the 3D Euler--Boussinesq equations (`main.tex:1003-1013`).
-/
theorem isEulerBoussinesqSolution3D_matrix3D6Case2 (D : Set (Fin 3 → ℝ))
    (c₁ c₂ c₁₆ c₂₄ : ℝ) (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ f₁ f₂ f₃ : ℝ → ℝ)
    (hsys : SatisfiesSystem3D6Case2 c₁ c₂ c₁₆ c₂₄ a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃)
    (hdet_ne : ∀ z ∈ D, 1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2) ≠ 0)
    (ha₁ : ∀ s, DifferentiableAt ℝ a₁ s) (ha₂ : ∀ s, DifferentiableAt ℝ a₂ s)
    (ha₃ : ∀ s, DifferentiableAt ℝ a₃ s) (hℓ₁ : ∀ s, DifferentiableAt ℝ ℓ₁ s)
    (hℓ₂ : ∀ s, DifferentiableAt ℝ ℓ₂ s) (hℓ₃ : ∀ s, DifferentiableAt ℝ ℓ₃ s)
    (hℓ₃' : ∀ s, DifferentiableAt ℝ (deriv ℓ₃) s)
    (hA : ∀ s i j,
      DifferentiableAt ℝ (fun τ ↦ matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ τ i j) s)
    (hA' : ∀ t i j,
      DifferentiableAt ℝ
        (fun s ↦ matrixTimeDeriv (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) s i j) t)
    (hf₁ : ∀ z ∈ D, DifferentiableAt ℝ f₁ (z 0))
    (hf₂ : ∀ z ∈ D, DifferentiableAt ℝ f₂ (z 1))
    (hf₃ : ∀ z ∈ D, DifferentiableAt ℝ f₃ (z 2)) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) (spatialVec3D6Case2 f₁ f₂ f₃))
      (fun z _ ↦ c₁ * z 2 + c₂ * f₂ (z 1)) := by
  have hv_diff : ∀ z ∈ D, ∀ k : Fin 6,
      DifferentiableAt ℝ (fun w ↦ spatialVec3D6Case2 f₁ f₂ f₃ w k) z := by
    intro z hz k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialVec3D6Case2_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    · exact differentiableAt_pi.mp differentiableAt_id 0
    · exact differentiableAt_pi.mp differentiableAt_id 1
    · exact differentiableAt_pi.mp differentiableAt_id 2
    · exact (hf₁ z hz).comp z (differentiableAt_pi.mp differentiableAt_id 0)
    · exact (hf₂ z hz).comp z (differentiableAt_pi.mp differentiableAt_id 1)
    · exact (hf₃ z hz).comp z (differentiableAt_pi.mp differentiableAt_id 2)
  refine isEulerBoussinesqSolution3D_of_separated_fin_six D
    (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) (spatialVec3D6Case2 f₁ f₂ f₃)
    (fun w ↦ c₁ * w 2 + c₂ * f₂ (w 1))
    (fun z ↦ 1 + deriv f₁ (z 0) * deriv f₂ (z 1) * deriv f₃ (z 2))
    hv_diff
    (fun z hz t ↦ separatedDet3D_matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ f₁ f₂ f₃ z t
      ((satisfiesSystem3D6Case2_iff _ _ _ _ _ _ _ _ _ _).mp hsys t).1
      ((satisfiesSystem3D6Case2_iff _ _ _ _ _ _ _ _ _ _).mp hsys t).2.1
      (hf₁ z hz) (hf₂ z hz) (hf₃ z hz))
    hdet_ne fun z hz t ↦ ?_
  have hQ05 : columnWronskian (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) 0 5 = fun _ ↦ c₁₆ := by
    ext s
    have hd1 : deriv (fun τ ↦ ℓ₁ τ * a₁ τ) s = deriv ℓ₁ s * a₁ s + ℓ₁ s * deriv a₁ s :=
      deriv_mul (hℓ₁ s) (ha₁ s)
    have h16 := ((satisfiesSystem3D6Case2_iff _ _ _ _ _ _ _ _ _ _).mp hsys s).2.2.1
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D6Case2_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd1]
    linear_combination -h16
  have hQ13 : columnWronskian (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) 1 3 = fun _ ↦ c₂₄ := by
    ext s
    have hd2 : deriv (fun τ ↦ ℓ₂ τ * a₂ τ) s = deriv ℓ₂ s * a₂ s + ℓ₂ s * deriv a₂ s :=
      deriv_mul (hℓ₂ s) (ha₂ s)
    have h24 := ((satisfiesSystem3D6Case2_iff _ _ _ _ _ _ _ _ _ _).mp hsys s).2.2.2.1
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D6Case2_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd2]
    linear_combination -h24
  have hQ24 : columnWronskian (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) 2 4 =
      fun s ↦ -deriv ℓ₃ s * (a₃ s) ^ 2 := by
    ext s
    have hd3 : deriv (fun τ ↦ ℓ₃ τ * a₃ τ) s = deriv ℓ₃ s * a₃ s + ℓ₃ s * deriv a₃ s :=
      deriv_mul (hℓ₃ s) (ha₃ s)
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      matrix3D6Case2_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const, hd3]; ring
  have hdQ24 : deriv (columnWronskian (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) 2 4) t =
      -(deriv (deriv ℓ₃) t * (a₃ t) ^ 2 + 2 * deriv ℓ₃ t * a₃ t * deriv a₃ t) := by
    have ha3_sq : DifferentiableAt ℝ (fun s ↦ (a₃ s) ^ 2) t := (ha₃ t).pow 2
    have hd1 : deriv (fun s ↦ -deriv ℓ₃ s * (a₃ s) ^ 2) t =
        deriv (fun s ↦ -deriv ℓ₃ s) t * (a₃ t) ^ 2 +
          -deriv ℓ₃ t * deriv (fun s ↦ (a₃ s) ^ 2) t :=
      deriv_mul (hℓ₃' t).neg ha3_sq
    have hd2 : deriv (fun s ↦ -deriv ℓ₃ s) t = -deriv (deriv ℓ₃) t := deriv.neg
    have hd3 : deriv (fun s ↦ (a₃ s) ^ 2) t = 2 * a₃ t * deriv a₃ t := by
      have hsq : (fun s ↦ (a₃ s) ^ 2) = fun s ↦ a₃ s * a₃ s := by ext s; ring
      rw [hsq, deriv_fun_mul (ha₃ t) (ha₃ t)]; ring
    rw [hQ24, hd1, hd2, hd3]; ring
  have hQ_zero : ∀ i j : Fin 6, i < j → (i, j) ≠ (0, 5) → (i, j) ≠ (1, 3) → (i, j) ≠ (2, 4) →
      columnWronskian (matrix3D6Case2 a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃) i j = fun _ ↦ 0 := by
    intro i j hij h05 h13 h24; ext s
    fin_cases i <;> fin_cases j <;>
      try (exfalso; first | exact h05 rfl | exact h13 rfl | exact h24 rfl | (revert hij; decide))
    all_goals
      simp [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
        matrix3D6Case2_def, Fin.sum_univ_three]
  have hp_ρ : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₁ * w 2 + c₂ * f₂ (w 1)) z =
        c₁ * (if (2 : Fin 3) = i then 1 else 0) +
          c₂ * (if (1 : Fin 3) = i then deriv f₂ (z 1) else 0) := fun i ↦ by
    have hz2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ w 2) z :=
      differentiableAt_pi.mp differentiableAt_id 2
    have hf2z : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f₂ (w 1)) z :=
      (hf₂ z hz).comp z (differentiableAt_pi.mp differentiableAt_id 1)
    have h1 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₁ * w 2) z := hz2.const_mul c₁
    have h2 : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₂ * f₂ (w 1)) z := hf2z.const_mul c₂
    rw [partialDeriv_add i h1 h2, partialDeriv_const_mul i c₁ hz2, partialDeriv_id_apply,
      partialDeriv_const_mul i c₂ hf2z, partialDeriv_comp_coord i 1 (hf₂ z hz)]
  have hode3 := ((satisfiesSystem3D6Case2_iff _ _ _ _ _ _ _ _ _ _).mp hsys t).2.2.2.2
  rw [vorticityLHS3D_separatedFlow_wronskian _ _ _ z t hA (hA' t) (hv_diff z hz)]
  simp only [Fin.sum_univ_six, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte,
    hQ05, hQ13, hdQ24,
    hQ_zero 0 1 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 0 2 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 0 3 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 0 4 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 1 2 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 1 4 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 1 5 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 2 3 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 2 5 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 3 4 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 3 5 (by decide) (by decide) (by decide) (by decide),
    hQ_zero 4 5 (by decide) (by decide) (by decide) (by decide),
    deriv_const, zero_smul, add_zero, zero_add]
  ext c; fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, matrix3D6Case2_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, spatialCrossGrad_def,
      crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
      spatialGrad_apply, spatialVec3D6Case2_def, partialDeriv_id_apply,
      partialDeriv_comp_coord _ 0 (hf₁ z hz), partialDeriv_comp_coord _ 1 (hf₂ z hz),
      partialDeriv_comp_coord _ 2 (hf₃ z hz), hp_ρ, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · linear_combination a₃ t * deriv f₂ (z 1) * hode3
  · ring
  · ring

/-- **Eq. (5.9) (`\label{a3ratk}`, `main.tex:1018`)**: product-rule identity
$\frac{d}{dt}(\sqrt{\ell_3'(t)}\, a_3(t)) = \frac{\ell_3''(t) a_3(t) + 2 \ell_3'(t) a_3'(t)}
{2 \sqrt{\ell_3'(t)}}$ when $\ell_3'(t) > 0$. -/
theorem deriv_sqrt_deriv_mul_a3 (ℓ₃ a₃ : ℝ → ℝ) (t : ℝ)
    (hpos : 0 < deriv ℓ₃ t) (hℓ₃' : DifferentiableAt ℝ (deriv ℓ₃) t)
    (ha₃ : DifferentiableAt ℝ a₃ t) :
    deriv (fun s ↦ Real.sqrt (deriv ℓ₃ s) * a₃ s) t =
      (deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t) /
        (2 * Real.sqrt (deriv ℓ₃ t)) := by
  have hs : HasDerivAt (fun s ↦ Real.sqrt (deriv ℓ₃ s))
      (deriv (deriv ℓ₃) t / (2 * Real.sqrt (deriv ℓ₃ t))) t :=
    hℓ₃'.hasDerivAt.sqrt (ne_of_gt hpos)
  have hs_ne : Real.sqrt (deriv ℓ₃ t) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hd : deriv (fun s ↦ Real.sqrt (deriv ℓ₃ s) * a₃ s) t =
      deriv (fun s ↦ Real.sqrt (deriv ℓ₃ s)) t * a₃ t + Real.sqrt (deriv ℓ₃ t) * deriv a₃ t :=
    deriv_mul hs.differentiableAt ha₃
  rw [hd, hs.deriv]; field_simp [hs_ne]; rw [Real.sq_sqrt (le_of_lt hpos)]; ring

/-- Equivalence between the fifth equation of **Eq. (5.8)** and the exact
derivative form of **Eq. (5.9) (`\label{a3ratk}`, `main.tex:1018`)** when $\ell_3'(t) > 0$. -/
theorem ode_a3_iff_deriv_sqrt (c₁ c₂ : ℝ) (ℓ₃ a₃ : ℝ → ℝ) (t : ℝ)
    (hpos : 0 < deriv ℓ₃ t) (hℓ₃' : DifferentiableAt ℝ (deriv ℓ₃) t)
    (ha₃ : DifferentiableAt ℝ a₃ t) :
    deriv (deriv ℓ₃) t * a₃ t + 2 * deriv ℓ₃ t * deriv a₃ t + c₂ - c₁ * ℓ₃ t = 0 ↔
      deriv (fun s ↦ Real.sqrt (deriv ℓ₃ s) * a₃ s) t =
        (c₁ * ℓ₃ t - c₂) / (2 * Real.sqrt (deriv ℓ₃ t)) := by
  have hdenom : 2 * Real.sqrt (deriv ℓ₃ t) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  rw [deriv_sqrt_deriv_mul_a3 ℓ₃ a₃ t hpos hℓ₃' ha₃, div_left_inj₀ hdenom]
  constructor <;> intro h <;> linarith

/-- Elimination of $a_1, a_2, \ell_2$ from **Eq. (5.8)** yields the quadratic
equation $\ell_3 (\ell_1'/\ell_1)^2 + \ell_3' (\ell_1'/\ell_1) + c_{16} c_{24} \ell_3^2 a_3^2 = 0$
for $\ell_1'/\ell_1$ (`main.tex:1021-1024`). -/
theorem quadratic_l1_logDeriv_of_system3D6Case2 (c₁ c₂ c₁₆ c₂₄ : ℝ)
    (a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃ : ℝ → ℝ) (t : ℝ)
    (hsys : SatisfiesSystem3D6Case2 c₁ c₂ c₁₆ c₂₄ a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃)
    (hℓ₁ : DifferentiableAt ℝ ℓ₁ t) (hℓ₂ : DifferentiableAt ℝ ℓ₂ t)
    (hℓ₃ : DifferentiableAt ℝ ℓ₃ t) :
    ℓ₃ t * (deriv ℓ₁ t / ℓ₁ t) ^ 2 + deriv ℓ₃ t * (deriv ℓ₁ t / ℓ₁ t) +
      c₁₆ * c₂₄ * (ℓ₃ t) ^ 2 * (a₃ t) ^ 2 = 0 := by
  rcases (satisfiesSystem3D6Case2_iff c₁ c₂ c₁₆ c₂₄ a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃).mp hsys t with
    ⟨ha, hℓ, h16, h24, _⟩
  have hℓ_all : (fun s ↦ ℓ₁ s * ℓ₂ s * ℓ₃ s) = fun _ ↦ 1 :=
    funext fun s ↦ ((satisfiesSystem3D6Case2_iff c₁ c₂ c₁₆ c₂₄ a₁ a₂ a₃ ℓ₁ ℓ₂ ℓ₃).mp hsys s).2.1
  have hd_prod : HasDerivAt (fun s ↦ ℓ₁ s * ℓ₂ s * ℓ₃ s)
      ((deriv ℓ₁ t * ℓ₂ t + ℓ₁ t * deriv ℓ₂ t) * ℓ₃ t + ℓ₁ t * ℓ₂ t * deriv ℓ₃ t) t :=
    (hℓ₁.hasDerivAt.mul hℓ₂.hasDerivAt).mul hℓ₃.hasDerivAt
  have hd0 : (deriv ℓ₁ t * ℓ₂ t + ℓ₁ t * deriv ℓ₂ t) * ℓ₃ t + ℓ₁ t * ℓ₂ t * deriv ℓ₃ t = 0 := by
    have h := hd_prod.deriv; rw [hℓ_all, deriv_const] at h; linarith
  have ha₁_ne : a₁ t ≠ 0 := fun h ↦ by simp [h] at ha
  have ha₂_ne : a₂ t ≠ 0 := fun h ↦ by simp [h] at ha
  have hℓ₁_ne : ℓ₁ t ≠ 0 := fun h ↦ by simp [h] at hℓ
  have hℓ₂_ne : ℓ₂ t ≠ 0 := fun h ↦ by simp [h] at hℓ
  have hfac_ne : (ℓ₁ t) ^ 2 * ℓ₂ t * (a₁ t) ^ 2 * (a₂ t) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hℓ₁_ne) hℓ₂_ne)
      (pow_ne_zero 2 ha₁_ne)) (pow_ne_zero 2 ha₂_ne)
  apply mul_right_cancel₀ hfac_ne
  have hdiv : (ℓ₃ t * (deriv ℓ₁ t / ℓ₁ t) ^ 2 + deriv ℓ₃ t * (deriv ℓ₁ t / ℓ₁ t) +
      c₁₆ * c₂₄ * (ℓ₃ t) ^ 2 * (a₃ t) ^ 2) * ((ℓ₁ t) ^ 2 * ℓ₂ t * (a₁ t) ^ 2 * (a₂ t) ^ 2) =
    (ℓ₃ t * (deriv ℓ₁ t) ^ 2 + deriv ℓ₃ t * deriv ℓ₁ t * ℓ₁ t +
      c₁₆ * c₂₄ * (ℓ₃ t) ^ 2 * (a₃ t) ^ 2 * (ℓ₁ t) ^ 2) * (ℓ₂ t * (a₁ t) ^ 2 * (a₂ t) ^ 2) := by
    field_simp [hℓ₁_ne]
  rw [hdiv, zero_mul]
  linear_combination
    deriv ℓ₁ t * (a₁ t) ^ 2 * (a₂ t) ^ 2 * hd0 -
      ℓ₁ t * ℓ₃ t * deriv ℓ₂ t * (a₂ t) ^ 2 * h16 +
      c₁₆ * ℓ₁ t * ℓ₃ t * h24 +
      c₁₆ * c₂₄ * ℓ₁ t * ℓ₃ t * hℓ +
      c₁₆ * c₂₄ * (ℓ₁ t) ^ 2 * ℓ₂ t * (ℓ₃ t) ^ 2 * (a₁ t * a₂ t * a₃ t + 1) * ha

/-- **Eq. (5.10) (`\label{muut-ratk}`, `main.tex:1025-1033`)**: any root
$q = -\ell_3'(t) / (2 \ell_3(t)) + s$ with $s^2 = \delta / (4 \ell_3(t)^2)$ and discriminant
$\delta = (\ell_3'(t))^2 - 4 c_{16} c_{24} \ell_3(t)^3 a_3(t)^2$ satisfies the quadratic equation
for $\ell_1'/\ell_1$. -/
theorem satisfies_quadratic_l1_logDeriv (c₁₆ c₂₄ : ℝ) (a₃ ℓ₃ : ℝ → ℝ) (t s : ℝ)
    (hℓ₃_ne : ℓ₃ t ≠ 0)
    (hs : s ^ 2 = ((deriv ℓ₃ t) ^ 2 - 4 * c₁₆ * c₂₄ * (ℓ₃ t) ^ 3 * (a₃ t) ^ 2) /
      (4 * (ℓ₃ t) ^ 2)) :
    let q := -deriv ℓ₃ t / (2 * ℓ₃ t) + s
    ℓ₃ t * q ^ 2 + deriv ℓ₃ t * q + c₁₆ * c₂₄ * (ℓ₃ t) ^ 2 * (a₃ t) ^ 2 = 0 := by
  intro q
  have hq2 : q ^ 2 = (deriv ℓ₃ t) ^ 2 / (4 * (ℓ₃ t) ^ 2) - deriv ℓ₃ t * s / ℓ₃ t + s ^ 2 := by
    dsimp [q]; field_simp [hℓ₃_ne]; ring
  rw [hq2, hs]; dsimp [q]; field_simp [hℓ₃_ne]; ring

/-- **Eq. (5.11) (`\label{l3ratk}`, `main.tex:1035-1040`)**: global trigonometric solution
$\ell_3(t) = -c_2 / N^2 + k_2 \cos(N t) + k_3 \sin(N t)$ for a stably stratified fluid with
$a_3(t) = 1$ and $c_1 = -N^2$. -/
noncomputable def globalL3Solution (c₂ N k₂ k₃ : ℝ) (t : ℝ) : ℝ :=
  -c₂ / N ^ 2 + k₂ * Real.cos (N * t) + k₃ * Real.sin (N * t)

lemma globalL3Solution_def (c₂ N k₂ k₃ : ℝ) (t : ℝ) :
    globalL3Solution c₂ N k₂ k₃ t =
      -c₂ / N ^ 2 + k₂ * Real.cos (N * t) + k₃ * Real.sin (N * t) := by rfl

/-- First derivative of `globalL3Solution` (`main.tex:1037`). -/
theorem deriv_globalL3Solution (c₂ N k₂ k₃ : ℝ) (t : ℝ) :
    deriv (globalL3Solution c₂ N k₂ k₃) t =
      -k₂ * N * Real.sin (N * t) + k₃ * N * Real.cos (N * t) := by
  have hNt : HasDerivAt (fun s ↦ N * s) N t := by
    simpa using (hasDerivAt_id t).const_mul N
  have hd : HasDerivAt (globalL3Solution c₂ N k₂ k₃)
      (0 + k₂ * (-Real.sin (N * t) * N) + k₃ * (Real.cos (N * t) * N)) t :=
    ((hasDerivAt_const t (-c₂ / N ^ 2)).add (hNt.cos.const_mul k₂)).add (hNt.sin.const_mul k₃)
  rw [hd.deriv]; ring

/-- Second derivative of `globalL3Solution` (`main.tex:1037`). -/
theorem deriv2_globalL3Solution (c₂ N k₂ k₃ : ℝ) (t : ℝ) :
    deriv (deriv (globalL3Solution c₂ N k₂ k₃)) t =
      -k₂ * N ^ 2 * Real.cos (N * t) - k₃ * N ^ 2 * Real.sin (N * t) := by
  have h1 : deriv (globalL3Solution c₂ N k₂ k₃) =
      fun s ↦ -k₂ * N * Real.sin (N * s) + k₃ * N * Real.cos (N * s) :=
    funext (deriv_globalL3Solution c₂ N k₂ k₃)
  have hNt : HasDerivAt (fun s ↦ N * s) N t := by
    simpa using (hasDerivAt_id t).const_mul N
  have hd : HasDerivAt (fun s ↦ -k₂ * N * Real.sin (N * s) + k₃ * N * Real.cos (N * s))
      (-k₂ * N * (Real.cos (N * t) * N) + k₃ * N * (-Real.sin (N * t) * N)) t :=
    (hNt.sin.const_mul (-k₂ * N)).add (hNt.cos.const_mul (k₃ * N))
  rw [h1, hd.deriv]; ring

/-- **Eq. (5.11) (`\label{l3ratk}`, `main.tex:1035-1040`)**: `globalL3Solution c₂ N k₂ k₃` satisfies
the fifth equation $\ell_3'' a_3 + 2\ell_3' a_3' + c_2 - c_1 \ell_3 = 0$ of Eq. (5.8) for all $t
\in \mathbb{R}$ when $a_3(t) = 1$, $c_1 = -N^2$, and $N \ne 0$. -/
theorem globalL3Solution_ode (c₂ N k₂ k₃ : ℝ) (t : ℝ) (hN : N ≠ 0) :
    deriv (deriv (globalL3Solution c₂ N k₂ k₃)) t * 1 +
      2 * deriv (globalL3Solution c₂ N k₂ k₃) t * deriv (fun _ : ℝ ↦ (1 : ℝ)) t +
      c₂ - (-N ^ 2) * globalL3Solution c₂ N k₂ k₃ t = 0 := by
  rw [deriv2_globalL3Solution, deriv_const, globalL3Solution_def]
  field_simp [hN]; ring

/-- When $\ell_3(t) = \mathrm{globalL3Solution}\;c_2\;N\;k_2\;k_3\;t > 0$ and $c_{16} c_{24} < 0$,
the discriminant $\delta(t) = (\ell_3'(t))^2 - 4 c_{16} c_{24} (\ell_3(t))^3 a_3(t)^2$ with
$a_3(t) = 1$ is strictly positive (`main.tex:1035-1041`). -/
theorem globalL3Solution_discriminant_pos (c₂ N k₂ k₃ c₁₆ c₂₄ : ℝ) (t : ℝ)
    (hpos : 0 < globalL3Solution c₂ N k₂ k₃ t) (hc : c₁₆ * c₂₄ < 0) :
    0 < (deriv (globalL3Solution c₂ N k₂ k₃) t) ^ 2 -
      4 * c₁₆ * c₂₄ * (globalL3Solution c₂ N k₂ k₃ t) ^ 3 * (1 : ℝ) ^ 2 := by
  have h1 : 0 ≤ (deriv (globalL3Solution c₂ N k₂ k₃) t) ^ 2 := sq_nonneg _
  have h2 : 0 < (globalL3Solution c₂ N k₂ k₃ t) ^ 3 := pow_pos hpos 3
  have h3 : 0 < -(4 * c₁₆ * c₂₄) * (globalL3Solution c₂ N k₂ k₃ t) ^ 3 :=
    mul_pos (by linarith) h2
  linarith

end Papers.arxiv_2309_09692
