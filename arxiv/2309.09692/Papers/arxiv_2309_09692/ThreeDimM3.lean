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

/-!
# Three-Dimensional Exact Solutions: Case $m = 3$ (Section 5.1)

This module formalizes shared 3D separated-flow calculus identities and Section 5.1 ($m = 3$,
QR decomposition, Subcases 5.1a--5.1c) of Tomi Saleva and Jukka Tuomela, *A Method for
Finding Exact Solutions to the 2D and 3D Euler--Boussinesq Equations in Lagrangian
Coordinates* (`arXiv:2309.09692v1`).
-/

public section

namespace Papers.arxiv_2309_09692

open Matrix BigOperators

/-! ### General 3D Cross-Product, Minor, and Separated-Flow Helpers -/

private lemma crossProduct_apply_zero (u v : Fin 3 → ℝ) :
    crossProduct u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

private lemma crossProduct_apply_one (u v : Fin 3 → ℝ) :
    crossProduct u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

private lemma crossProduct_apply_two (u v : Fin 3 → ℝ) :
    crossProduct u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Expanded scalar formula for the 3D determinant `det3Vec`. -/
lemma det3Vec_eq (u v w : Fin 3 → ℝ) :
    det3Vec u v w = (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
      (u 0 * v 1 - u 1 * v 0) * w 2 := by
  rw [det3Vec_def, dotProduct, Fin.sum_univ_three]; rfl

private lemma spatialMinor3D_id_zero_one_two (z : Fin 3 → ℝ) :
    spatialMinor3D id 0 1 2 z = 1 := by
  rw [spatialMinor3D_def, det3Vec_eq]; simp [id]

private lemma matrixMinor3D_fin_three_eq_det (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    matrixMinor3D A 0 1 2 t = (A t).det := by
  rw [matrixMinor3D_def, det3Vec_eq, Matrix.det_fin_three]; simp only [matrixCol_apply]; ring

private lemma spatialGrad_separatedFlow {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (v : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) (t : ℝ) (r : Fin n)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    spatialGrad (fun w ↦ separatedFlow A v w t r) z =
      ∑ k : Fin m, A t r k • spatialGrad (fun w ↦ v w k) z := by
  ext i
  rw [spatialGrad_apply, Finset.sum_apply]
  have hdiff : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      DifferentiableAt ℝ (fun w ↦ A t r k * v w k) z :=
    fun k _ ↦ (hv k).const_mul (A t r k)
  simp only [separatedFlow_apply]
  rw [partialDeriv_sum Finset.univ i hdiff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_const_mul i (A t r k) (hv k), Pi.smul_apply, spatialGrad_apply, smul_eq_mul]

private lemma vorticityLHS3D_separatedFlow_eq {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s i j) t)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    vorticityLHS3D (separatedFlow A v) ρ z t =
      (∑ i : Fin m, ∑ j : Fin m,
        (matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) i ⬝ᵥ matrixCol (A t) j) •
          spatialCrossGrad v i j z) +
      ∑ i : Fin m, A t 2 i • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z) := by
  rw [vorticityLHS3D_def]
  have h2 : (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t) =
      (fun w ↦ separatedFlow (matrixTimeDeriv (matrixTimeDeriv A)) v w t) := by
    ext w r; rw [timeDeriv2Vec_separatedFlow A v w t hA hA', separatedFlow_def]
  congr 1
  · ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ r : Fin 3,
        crossProduct (spatialGrad (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t r) z)
          (spatialGrad (fun w ↦ separatedFlow A v w t r) z) c =
        ∑ i : Fin m, ∑ j : Fin m,
          matrixTimeDeriv (matrixTimeDeriv A) t r i * A t r j * spatialCrossGrad v i j z c := by
      intro r
      have hr : (fun w ↦ timeDeriv2Vec (separatedFlow A v) w t r) =
          (fun w ↦ separatedFlow (matrixTimeDeriv (matrixTimeDeriv A)) v w t r) := by
        ext w; exact congr_fun (congr_fun h2 w) r
      rw [hr, spatialGrad_separatedFlow _ v z t r hv, spatialGrad_separatedFlow A v z t r hv]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, spatialCrossGrad_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dotProduct, matrixCol_apply, Finset.sum_mul]
  · rw [spatialGrad_separatedFlow A v z t 2 hv, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _

private lemma deriv_columnWronskian {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (i j : Fin m) (t : ℝ)
    (hA : ∀ s r k, DifferentiableAt ℝ (fun τ ↦ A τ r k) s)
    (hA' : ∀ r k, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s r k) t) :
    deriv (columnWronskian A i j) t =
      matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) i ⬝ᵥ matrixCol (A t) j -
        matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) j ⬝ᵥ matrixCol (A t) i := by
  have hdot : ∀ a b : Fin m,
      HasDerivAt (fun s ↦ matrixCol (matrixTimeDeriv A s) a ⬝ᵥ matrixCol (A s) b)
        (∑ r : Fin 3, (matrixTimeDeriv (matrixTimeDeriv A) t r a * A t r b +
          matrixTimeDeriv A t r a * matrixTimeDeriv A t r b)) t := by
    intro a b
    have hsum : HasDerivAt (∑ r : Fin 3, fun s ↦ matrixTimeDeriv A s r a * A s r b)
        (∑ r : Fin 3, (deriv (fun s ↦ matrixTimeDeriv A s r a) t * A t r b +
          matrixTimeDeriv A t r a * deriv (fun s ↦ A s r b) t)) t :=
      HasDerivAt.sum fun r _ ↦ (hA' r a).hasDerivAt.mul (hA t r b).hasDerivAt
    convert hsum using 1
    · ext s; simp [dotProduct, matrixCol_apply]
    · exact Finset.sum_congr rfl fun r _ ↦ by simp [matrixTimeDeriv_apply]
  have heq : columnWronskian A i j =
      (fun s ↦ matrixCol (matrixTimeDeriv A s) i ⬝ᵥ matrixCol (A s) j) -
        (fun s ↦ matrixCol (matrixTimeDeriv A s) j ⬝ᵥ matrixCol (A s) i) := by
    ext s; exact columnWronskian_def A i j s
  rw [heq, ((hdot i j).sub (hdot j i)).deriv]
  simp only [dotProduct, matrixCol_apply, Fin.sum_univ_three]; ring

private lemma sum_antisymm_eq_sum_lt {m : ℕ} (M F : Fin m → Fin m → ℝ)
    (hF : ∀ i j, F j i = -F i j) :
    (∑ i : Fin m, ∑ j : Fin m, M i j * F i j) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then (M i j - M j i) * F i j else 0 := by
  have hF_diag : ∀ i : Fin m, F i i = 0 := fun i ↦ by linarith [hF i i]
  have hsplit : ∀ i j : Fin m, M i j * F i j =
      (if i < j then M i j * F i j else 0) + (if j < i then M i j * F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hF_diag i]
    · simp [hji, not_lt_of_gt hji]
  have hsum_eq : (∑ i : Fin m, ∑ j : Fin m, M i j * F i j) =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then M i j * F i j else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if j < i then M i j * F i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  have hswap : (∑ x : Fin m, ∑ y : Fin m, if y < x then M x y * F x y else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then -(M j i * F i j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hF i j]; split_ifs <;> ring
  rw [hsum_eq, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

private lemma vorticityLHS3D_separatedFlow_lt {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s i j) t)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    vorticityLHS3D (separatedFlow A v) ρ z t =
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          (matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) i ⬝ᵥ matrixCol (A t) j -
            matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) j ⬝ᵥ matrixCol (A t) i) •
            spatialCrossGrad v i j z
        else 0) +
      ∑ i : Fin m, A t 2 i • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z) := by
  rw [vorticityLHS3D_separatedFlow_eq A v ρ z t hA hA' hv]
  congr 1; ext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hanti : ∀ i j : Fin m, spatialCrossGrad v j i z c = -spatialCrossGrad v i j z c := by
    intro i j; fin_cases c <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialCrossGrad_def,
          crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two]; ring
  rw [sum_antisymm_eq_sum_lt
    (fun i j ↦ matrixCol (matrixTimeDeriv (matrixTimeDeriv A) t) i ⬝ᵥ matrixCol (A t) j)
    (fun i j ↦ spatialCrossGrad v i j z c) hanti]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_eq_mul]

/-- Wronskian expansion of `vorticityLHS3D` for a 3D separated flow. -/
lemma vorticityLHS3D_separatedFlow_wronskian {m : ℕ} (A : ℝ → Matrix (Fin 3) (Fin m) ℝ)
    (v : (Fin 3 → ℝ) → (Fin m → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hA : ∀ s i j, DifferentiableAt ℝ (fun τ ↦ A τ i j) s)
    (hA' : ∀ i j, DifferentiableAt ℝ (fun s ↦ matrixTimeDeriv A s i j) t)
    (hv : ∀ k : Fin m, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    vorticityLHS3D (separatedFlow A v) ρ z t =
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then deriv (columnWronskian A i j) t • spatialCrossGrad v i j z else 0) +
      ∑ i : Fin m, A t 2 i • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w i) z) := by
  rw [vorticityLHS3D_separatedFlow_lt A v ρ z t hA hA' hv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [deriv_columnWronskian A i j t hA hA']

private lemma separatedCauchy3D_id_eq (A : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (ρ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedCauchy3D A id ρ y z t =
      ![columnWronskian A 1 2 t + y 2 t * partialDeriv 1 ρ z - y 1 t * partialDeriv 2 ρ z,
        -columnWronskian A 0 2 t + y 0 t * partialDeriv 2 ρ z - y 2 t * partialDeriv 0 ρ z,
        columnWronskian A 0 1 t + y 1 t * partialDeriv 0 ρ z - y 0 t * partialDeriv 1 ρ z] := by
  ext r; rw [separatedCauchy3D_def]
  simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.isValue, not_lt_zero, Fin.lt_one_iff, Fin.reduceEq, lt_self_iff_false, Fin.reduceLT,
    ↓reduceIte, spatialCrossGrad_def]
  fin_cases r <;>
    · simp [id, crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two]; ring


/-- Quotient-scaling identity for the 1D Wronskian $u' v - v' u$. -/
lemma wronskian_div_scale (g u v : ℝ → ℝ) (s : ℝ)
    (hg : DifferentiableAt ℝ g s) (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s)
    (hg_ne : g s ≠ 0) :
    deriv (fun τ ↦ u τ / g τ) s * (v s / g s) - deriv (fun τ ↦ v τ / g τ) s * (u s / g s) =
      (deriv u s * v s - deriv v s * u s) / (g s) ^ 2 := by
  have hdu : deriv (fun τ ↦ u τ / g τ) s = (deriv u s * g s - u s * deriv g s) / (g s) ^ 2 :=
    deriv_div hu hg hg_ne
  have hdv : deriv (fun τ ↦ v τ / g τ) s = (deriv v s * g s - v s * deriv g s) / (g s) ^ 2 :=
    deriv_div hv hg hg_ne
  rw [hdu, hdv]; field_simp [hg_ne]; ring


/-! ### Section 5.1: Case $n = 3, m = 3$ (`main.tex:737-805`) -/

/-- Upper triangular factor $B(t) \in \mathbb{R}^{3\times 3}$ with $\det(B(t)) = 1$ via
$b_{33}(t) = 1 / (b_{11}(t) b_{22}(t))$ (`main.tex:738-742`). -/
noncomputable def upperTriMatrix3D (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![b₁₁ t, b₁₂ t, b₁₃ t], ![0, b₂₂ t, b₂₃ t], ![0, 0, 1 / (b₁₁ t * b₂₂ t)]]

lemma upperTriMatrix3D_def (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ) :
    upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t =
      Matrix.of ![![b₁₁ t, b₁₂ t, b₁₃ t], ![0, b₂₂ t, b₂₃ t], ![0, 0, 1 / (b₁₁ t * b₂₂ t)]] := by
  rfl

/-- QR product $A(t) = R(t) B(t) \in \mathbb{R}^{3\times 3}$ for the $n = 3, m = 3$ case
(`main.tex:738`). -/
noncomputable def qrMatrix3D (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  R t * upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t

lemma qrMatrix3D_def (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ) :
    qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t =
      R t * upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t := by rfl

/-- Angular velocity vector $w(t) = 2(\langle R_2', R_3\rangle, -\langle R_1', R_3\rangle,
\langle R_1', R_2\rangle)$ associated with a time-dependent rotation matrix $R(t) \in
\mathrm{SO}(3)$ (`main.tex:753`). -/
noncomputable def rotationAngularVec (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![2 * (matrixCol (matrixTimeDeriv R t) 1 ⬝ᵥ matrixCol (R t) 2),
    -2 * (matrixCol (matrixTimeDeriv R t) 0 ⬝ᵥ matrixCol (R t) 2),
    2 * (matrixCol (matrixTimeDeriv R t) 0 ⬝ᵥ matrixCol (R t) 1)]

lemma rotationAngularVec_def (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    rotationAngularVec R t =
      ![2 * (matrixCol (matrixTimeDeriv R t) 1 ⬝ᵥ matrixCol (R t) 2),
        -2 * (matrixCol (matrixTimeDeriv R t) 0 ⬝ᵥ matrixCol (R t) 2),
        2 * (matrixCol (matrixTimeDeriv R t) 0 ⬝ᵥ matrixCol (R t) 1)] := by rfl

/-- Volume preservation for `upperTriMatrix3D` (`main.tex:740`): $\det(B(t)) = 1$ whenever
$b_{11}(t) \ne 0$ and $b_{22}(t) \ne 0$. -/
theorem det_upperTriMatrix3D (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ)
    (hb₁₁ : b₁₁ t ≠ 0) (hb₂₂ : b₂₂ t ≠ 0) :
    (upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t).det = 1 := by
  rw [upperTriMatrix3D_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hprod : b₁₁ t * b₂₂ t ≠ 0 := mul_ne_zero hb₁₁ hb₂₂
  field_simp [hprod]; ring

/-- Volume preservation for `qrMatrix3D` (`main.tex:740`): $\det(A(t)) = \det(R(t) B(t)) = 1$
whenever $\det(R(t)) = 1$, $b_{11}(t) \ne 0$, and $b_{22}(t) \ne 0$. -/
theorem det_qrMatrix3D (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ)
    (hR : (R t).det = 1) (hb₁₁ : b₁₁ t ≠ 0) (hb₂₂ : b₂₂ t ≠ 0) :
    (qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t).det = 1 := by
  rw [qrMatrix3D_def, Matrix.det_mul, hR, det_upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t hb₁₁ hb₂₂,
    mul_one]

/-- For $v = \mathrm{id}$ on $\mathbb{R}^3$, `separatedDet3D` of `qrMatrix3D` equals $1$
(`main.tex:740`). -/
theorem separatedDet3D_qrMatrix3D (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hR : (R t).det = 1) (hb₁₁ : b₁₁ t ≠ 0) (hb₂₂ : b₂₂ t ≠ 0) :
    separatedDet3D (qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id z t = 1 := by
  rw [separatedDet3D_def]
  simp only [Fin.sum_univ_three, Fin.isValue, not_lt_zero, and_false, ↓reduceIte,
    Fin.lt_one_iff, Nat.reduceAdd, zero_add, and_true, Fin.reduceLT, add_zero, one_ne_zero,
    Fin.reduceEq, lt_self_iff_false, matrixMinor3D_fin_three_eq_det,
    spatialMinor3D_id_zero_one_two, mul_one]
  exact det_qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t hR hb₁₁ hb₂₂

/-- Column Wronskian of $R(t) B(t)$ for an orthogonal factor $R(t)$. -/
lemma columnWronskian_mul_orthogonal {m : ℕ} (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (B : ℝ → Matrix (Fin 3) (Fin m) ℝ) (i j : Fin m) (t : ℝ)
    (hR_orth : (R t)ᵀ * R t = 1)
    (hR_skew : ∀ a b : Fin 3,
      matrixCol (matrixTimeDeriv R t) a ⬝ᵥ matrixCol (R t) b +
        matrixCol (matrixTimeDeriv R t) b ⬝ᵥ matrixCol (R t) a = 0)
    (hR_diff : ∀ r c : Fin 3, DifferentiableAt ℝ (fun s ↦ R s r c) t)
    (hBi : ∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r i) t)
    (hBj : ∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r j) t) :
    columnWronskian (fun s ↦ R s * B s) i j t =
      columnWronskian B i j t +
        rotationAngularVec R t 0 * (B t 1 i * B t 2 j - B t 2 i * B t 1 j) +
        rotationAngularVec R t 1 * (B t 2 i * B t 0 j - B t 0 i * B t 2 j) +
        rotationAngularVec R t 2 * (B t 0 i * B t 1 j - B t 1 i * B t 0 j) := by
  have hderiv : ∀ (k : Fin m), (∀ r : Fin 3, DifferentiableAt ℝ (fun s ↦ B s r k) t) →
      ∀ r : Fin 3, matrixTimeDeriv (fun s ↦ R s * B s) t r k =
        ∑ a : Fin 3, (matrixTimeDeriv R t r a * B t a k + R t r a * matrixTimeDeriv B t a k) := by
    intro k hBk r; rw [matrixTimeDeriv_apply]
    have hsum : HasDerivAt (∑ a : Fin 3, fun s ↦ R s r a * B s a k)
        (∑ a : Fin 3, (deriv (fun s ↦ R s r a) t * B t a k +
          R t r a * deriv (fun s ↦ B s a k) t)) t :=
      HasDerivAt.sum fun a _ ↦ (hR_diff r a).hasDerivAt.mul (hBk a).hasDerivAt
    have heq : (fun s ↦ (R s * B s) r k) = ∑ a : Fin 3, fun s ↦ R s r a * B s a k := by
      ext s; simp [Matrix.mul_apply]
    rw [heq, hsum.deriv]; simp only [matrixTimeDeriv_apply]
  have horth : ∀ a b : Fin 3,
      matrixCol (R t) a ⬝ᵥ matrixCol (R t) b = if a = b then 1 else 0 := fun a b ↦ by
    simpa [Matrix.mul_apply, dotProduct, matrixCol_apply, Matrix.one_apply] using
      congr_fun (congr_fun hR_orth a) b
  have h00 := horth 0 0; have h01 := horth 0 1; have h02 := horth 0 2
  have h11 := horth 1 1; have h12 := horth 1 2; have h22 := horth 2 2
  have hs01 := hR_skew 0 1; have hs02 := hR_skew 0 2; have hs12 := hR_skew 1 2
  rw [columnWronskian_def, columnWronskian_def, rotationAngularVec_def]
  simp only [dotProduct, matrixCol_apply, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    Fin.reduceEq] at h00 h01 h02 h11 h12 h22 hs01 hs02 hs12
  simp only [dotProduct, matrixCol_apply, hderiv i hBi, hderiv j hBj, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    -(B t 0 i * B t 1 j - B t 1 i * B t 0 j) * hs01 -
      (B t 0 i * B t 2 j - B t 2 i * B t 0 j) * hs02 -
      (B t 1 i * B t 2 j - B t 2 i * B t 1 j) * hs12 +
      (matrixTimeDeriv B t 0 i * B t 0 j - matrixTimeDeriv B t 0 j * B t 0 i) * h00 +
      (matrixTimeDeriv B t 1 i * B t 1 j - matrixTimeDeriv B t 1 j * B t 1 i) * h11 +
      (matrixTimeDeriv B t 2 i * B t 2 j - matrixTimeDeriv B t 2 j * B t 2 i) * h22 +
      (matrixTimeDeriv B t 0 i * B t 1 j - matrixTimeDeriv B t 0 j * B t 1 i +
        matrixTimeDeriv B t 1 i * B t 0 j - matrixTimeDeriv B t 1 j * B t 0 i) * h01 +
      (matrixTimeDeriv B t 0 i * B t 2 j - matrixTimeDeriv B t 0 j * B t 2 i +
        matrixTimeDeriv B t 2 i * B t 0 j - matrixTimeDeriv B t 2 j * B t 0 i) * h02 +
      (matrixTimeDeriv B t 1 i * B t 2 j - matrixTimeDeriv B t 1 j * B t 2 i +
        matrixTimeDeriv B t 2 i * B t 1 j - matrixTimeDeriv B t 2 j * B t 1 i) * h12

private lemma diff_upperTriMatrix3D (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (t : ℝ)
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hb₁₃ : DifferentiableAt ℝ b₁₃ t) (hb₂₂ : DifferentiableAt ℝ b₂₂ t)
    (hb₂₃ : DifferentiableAt ℝ b₂₃ t) (hb₁₁_ne : b₁₁ t ≠ 0) (hb₂₂_ne : b₂₂ t ≠ 0) :
    ∀ j r : Fin 3, DifferentiableAt ℝ (fun s ↦ upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ s r j) t := by
  intro j r; fin_cases j <;> fin_cases r <;> simp only [upperTriMatrix3D_def, Matrix.of_apply] <;>
    first | assumption | exact differentiableAt_const 0 |
      exact (differentiableAt_const 1).div (hb₁₁.mul hb₂₂) (mul_ne_zero hb₁₁_ne hb₂₂_ne)

/-- **Eq. (5.1) (`\label{3x3}`, `main.tex:743-750`)**: expansion of the 3D Cauchy invariant
`separatedCauchy3D (qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id ρ y z t` in terms of the upper-triangular
entries $b_{ij}(t)$, the angular velocity vector $w(t) = \mathrm{rotationAngularVec}\ R\ t$, and
the spatial partial derivatives of $\rho$. -/
theorem separatedCauchy3D_qrMatrix3D_eq (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (ρ : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ → ℝ)
    (z : Fin 3 → ℝ) (t : ℝ) (hR_orth : (R t)ᵀ * R t = 1)
    (hR_skew : ∀ a b : Fin 3, matrixCol (matrixTimeDeriv R t) a ⬝ᵥ matrixCol (R t) b +
      matrixCol (matrixTimeDeriv R t) b ⬝ᵥ matrixCol (R t) a = 0)
    (hR_diff : ∀ r c : Fin 3, DifferentiableAt ℝ (fun s ↦ R s r c) t)
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hb₁₃ : DifferentiableAt ℝ b₁₃ t) (hb₂₂ : DifferentiableAt ℝ b₂₂ t)
    (hb₂₃ : DifferentiableAt ℝ b₂₃ t) (hb₁₁_ne : b₁₁ t ≠ 0) (hb₂₂_ne : b₂₂ t ≠ 0) :
    separatedCauchy3D (qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id ρ y z t =
      ![deriv b₁₂ t * b₁₃ t - deriv b₁₃ t * b₁₂ t + deriv b₂₂ t * b₂₃ t - deriv b₂₃ t * b₂₂ t +
          rotationAngularVec R t 0 / b₁₁ t -
          rotationAngularVec R t 1 * b₁₂ t / (b₁₁ t * b₂₂ t) +
          rotationAngularVec R t 2 * (b₁₂ t * b₂₃ t - b₁₃ t * b₂₂ t) +
          y 2 t * partialDeriv 1 ρ z - y 1 t * partialDeriv 2 ρ z,
        -deriv b₁₁ t * b₁₃ t + deriv b₁₃ t * b₁₁ t + rotationAngularVec R t 1 / b₂₂ t -
          rotationAngularVec R t 2 * b₁₁ t * b₂₃ t +
          y 0 t * partialDeriv 2 ρ z - y 2 t * partialDeriv 0 ρ z,
        deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t + rotationAngularVec R t 2 * b₁₁ t * b₂₂ t +
          y 1 t * partialDeriv 0 ρ z - y 0 t * partialDeriv 1 ρ z] := by
  have hB := diff_upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ t hb₁₁ hb₁₂ hb₁₃ hb₂₂ hb₂₃ hb₁₁_ne hb₂₂_ne
  rw [separatedCauchy3D_id_eq]
  have hqr : qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ =
      fun s ↦ R s * upperTriMatrix3D b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ s := rfl
  rw [hqr, columnWronskian_mul_orthogonal R _ 1 2 t hR_orth hR_skew hR_diff (hB 1) (hB 2),
    columnWronskian_mul_orthogonal R _ 0 2 t hR_orth hR_skew hR_diff (hB 0) (hB 2),
    columnWronskian_mul_orthogonal R _ 0 1 t hR_orth hR_skew hR_diff (hB 0) (hB 1)]
  ext r; fin_cases r <;>
    · simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
        upperTriMatrix3D_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, deriv_const, mul_zero, zero_mul, add_zero]
      field_simp [hb₁₁_ne, hb₂₂_ne]; ring

/-! #### Subcase 5.1a: $\rho(z) = f(z_3) + c_0 z_2$ and $R(t) = \mathrm{rotMatrix3DZ}(\theta(t))$ -/

/-- Orthogonality $R(\theta)^T R(\theta) = I$ of `rotMatrix3DZ` (Eq. (5.2),
`main.tex:758-765`). -/
theorem rotMatrix3DZ_transpose_mul_self (θ : ℝ) : (rotMatrix3DZ θ)ᵀ * rotMatrix3DZ θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rotMatrix3DZ_def, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq]
      linarith [Real.cos_sq_add_sin_sq θ]

/-- Entrywise differentiability of `rotMatrix3DZ (θ t)`. -/
lemma diff_rotMatrix3DZ (θ : ℝ → ℝ) (t : ℝ) (hθ : DifferentiableAt ℝ θ t) :
    ∀ r c : Fin 3, DifferentiableAt ℝ (fun s ↦ rotMatrix3DZ (θ s) r c) t := by
  intro r c; fin_cases r <;> fin_cases c <;> simp only [rotMatrix3DZ_def, Matrix.of_apply] <;>
    first | exact Real.differentiableAt_cos.comp t hθ |
      exact (Real.differentiableAt_sin.comp t hθ).neg |
      exact Real.differentiableAt_sin.comp t hθ | exact differentiableAt_const _

private lemma matrixTimeDeriv_rotMatrix3DZ (θ : ℝ → ℝ) (t : ℝ) (hθ : DifferentiableAt ℝ θ t) :
    matrixTimeDeriv (fun s ↦ rotMatrix3DZ (θ s)) t =
      Matrix.of ![![-Real.sin (θ t) * deriv θ t, -Real.cos (θ t) * deriv θ t, 0],
        ![Real.cos (θ t) * deriv θ t, -Real.sin (θ t) * deriv θ t, 0], ![0, 0, 0]] := by
  ext r c; rw [matrixTimeDeriv_apply]
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rotMatrix3DZ_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deriv_const]
  · exact hθ.hasDerivAt.cos.deriv
  · simpa [neg_mul] using hθ.hasDerivAt.sin.neg.deriv
  · exact hθ.hasDerivAt.sin.deriv
  · exact hθ.hasDerivAt.cos.deriv

/-- Skew-symmetry identity for the vertical-axis rotation matrix `rotMatrix3DZ`. -/
lemma rotMatrix3DZ_skew (θ : ℝ → ℝ) (t : ℝ) (hθ : DifferentiableAt ℝ θ t) :
    ∀ a b : Fin 3,
      matrixCol (matrixTimeDeriv (fun s ↦ rotMatrix3DZ (θ s)) t) a ⬝ᵥ
        matrixCol (rotMatrix3DZ (θ t)) b +
      matrixCol (matrixTimeDeriv (fun s ↦ rotMatrix3DZ (θ s)) t) b ⬝ᵥ
        matrixCol (rotMatrix3DZ (θ t)) a = 0 := by
  intro a b; rw [matrixTimeDeriv_rotMatrix3DZ θ t hθ]
  fin_cases a <;> fin_cases b <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dotProduct, matrixCol_apply,
        rotMatrix3DZ_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Angular velocity vector $w(t) = (0, 0, 2\theta'(t))$ for the vertical-axis rotation matrix
$R(t) = \mathrm{rotMatrix3DZ}(\theta(t))$ (Eq. (5.2), `main.tex:766`). -/
theorem rotationAngularVec_rotMatrix3DZ (θ : ℝ → ℝ) (t : ℝ) (hθ : DifferentiableAt ℝ θ t) :
    rotationAngularVec (fun s ↦ rotMatrix3DZ (θ s)) t = ![0, 0, 2 * deriv θ t] := by
  rw [rotationAngularVec_def, matrixTimeDeriv_rotMatrix3DZ θ t hθ]; ext r; fin_cases r <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dotProduct, matrixCol_apply,
        rotMatrix3DZ_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith [congr_arg (· * (2 * deriv θ t)) (Real.cos_sq_add_sin_sq (θ t))]

/-- Cauchy invariant formula for Subcase 5.1a (`main.tex:768-771`), where $\rho(z) = f(z_3) +
c_0 z_2$ and $R(t) = \mathrm{rotMatrix3DZ}(\theta(t))$ with $y_1(t) = y_2(t) = 0$. -/
theorem separatedCauchy3D_subcase51a_eq (θ b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ f : ℝ → ℝ) (c₀ : ℝ)
    (y : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ : DifferentiableAt ℝ θ t) (hf : DifferentiableAt ℝ f (z 2))
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hb₁₃ : DifferentiableAt ℝ b₁₃ t) (hb₂₂ : DifferentiableAt ℝ b₂₂ t)
    (hb₂₃ : DifferentiableAt ℝ b₂₃ t) (hb₁₁_ne : b₁₁ t ≠ 0) (hb₂₂_ne : b₂₂ t ≠ 0)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0) :
    separatedCauchy3D (qrMatrix3D (fun s ↦ rotMatrix3DZ (θ s)) b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id
        (fun w ↦ f (w 2) + c₀ * w 1) y z t =
      ![deriv b₁₂ t * b₁₃ t - deriv b₁₃ t * b₁₂ t + deriv b₂₂ t * b₂₃ t - deriv b₂₃ t * b₂₂ t +
          2 * deriv θ t * (b₁₂ t * b₂₃ t - b₁₃ t * b₂₂ t) + c₀ * y 2 t,
        -deriv b₁₁ t * b₁₃ t + deriv b₁₃ t * b₁₁ t - 2 * deriv θ t * b₁₁ t * b₂₃ t,
        deriv b₁₁ t * b₁₂ t - deriv b₁₂ t * b₁₁ t + 2 * deriv θ t * b₁₁ t * b₂₂ t] := by
  have hfz : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ f (w 2)) z :=
    hf.comp z (differentiableAt_pi.mp differentiableAt_id 2)
  have hcz : DifferentiableAt ℝ (fun w : Fin 3 → ℝ ↦ c₀ * w 1) z :=
    (differentiableAt_pi.mp differentiableAt_id 1).const_mul c₀
  have hp0 : partialDeriv 0 (fun w : Fin 3 → ℝ ↦ f (w 2) + c₀ * w 1) z = 0 := by
    rw [partialDeriv_add 0 hfz hcz, partialDeriv_comp_coord 0 2 hf,
      partialDeriv_const_mul 0 c₀ (differentiableAt_pi.mp differentiableAt_id 1),
      partialDeriv_id_apply]; simp
  have hp1 : partialDeriv 1 (fun w : Fin 3 → ℝ ↦ f (w 2) + c₀ * w 1) z = c₀ := by
    rw [partialDeriv_add 1 hfz hcz, partialDeriv_comp_coord 1 2 hf,
      partialDeriv_const_mul 1 c₀ (differentiableAt_pi.mp differentiableAt_id 1),
      partialDeriv_id_apply]; simp
  rw [separatedCauchy3D_qrMatrix3D_eq (fun s ↦ rotMatrix3DZ (θ s)) b₁₁ b₁₂ b₁₃ b₂₂ b₂₃
      (fun w ↦ f (w 2) + c₀ * w 1) y z t (rotMatrix3DZ_transpose_mul_self (θ t))
      (rotMatrix3DZ_skew θ t hθ) (diff_rotMatrix3DZ θ t hθ) hb₁₁ hb₁₂ hb₁₃ hb₂₂ hb₂₃
      hb₁₁_ne hb₂₂_ne, rotationAngularVec_rotMatrix3DZ θ t hθ, hp0, hp1, hy₀, hy₁]
  ext r; fin_cases r <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring

/-- First-order ODE reduction for Subcase 5.1a (`main.tex:772-777`): when $b_{12}, b_{23}, b_{13}$
satisfy the quotient derivative equations with $c_{12} = 0$, the Cauchy invariant equals the
constant vector $(c_{23}, c_{13}, 0)$. -/
theorem separatedCauchy3D_subcase51a_const (θ b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ f : ℝ → ℝ)
    (c₀ c₁₃ c₂₃ : ℝ) (y : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hθ : DifferentiableAt ℝ θ t) (hf : DifferentiableAt ℝ f (z 2))
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hb₁₃ : DifferentiableAt ℝ b₁₃ t) (hb₂₂ : DifferentiableAt ℝ b₂₂ t)
    (hb₂₃ : DifferentiableAt ℝ b₂₃ t) (hb₁₁_ne : b₁₁ t ≠ 0) (hb₂₂_ne : b₂₂ t ≠ 0)
    (hy₀ : y 0 t = 0) (hy₁ : y 1 t = 0)
    (hode₁₂ : deriv (fun s ↦ b₁₂ s / b₁₁ s) t = 2 * deriv θ t * b₂₂ t / b₁₁ t)
    (hode₂₃ : deriv (fun s ↦ b₂₃ s / b₂₂ s) t =
      (-c₁₃ * b₁₂ t / b₁₁ t + c₀ * y 2 t - c₂₃) / (b₂₂ t) ^ 2)
    (hode₁₃ : deriv (fun s ↦ b₁₃ s / b₁₁ s) t =
      (2 * deriv θ t * b₁₁ t * b₂₃ t + c₁₃) / (b₁₁ t) ^ 2) :
    separatedCauchy3D (qrMatrix3D (fun s ↦ rotMatrix3DZ (θ s)) b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id
        (fun w ↦ f (w 2) + c₀ * w 1) y z t = ![c₂₃, c₁₃, 0] := by
  rw [separatedCauchy3D_subcase51a_eq θ b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ f c₀ y z t hθ hf
      hb₁₁ hb₁₂ hb₁₃ hb₂₂ hb₂₃ hb₁₁_ne hb₂₂_ne hy₀ hy₁]
  have hd₁₂ : deriv (fun s ↦ b₁₂ s / b₁₁ s) t =
      (deriv b₁₂ t * b₁₁ t - b₁₂ t * deriv b₁₁ t) / (b₁₁ t) ^ 2 := deriv_div hb₁₂ hb₁₁ hb₁₁_ne
  have hd₂₃ : deriv (fun s ↦ b₂₃ s / b₂₂ s) t =
      (deriv b₂₃ t * b₂₂ t - b₂₃ t * deriv b₂₂ t) / (b₂₂ t) ^ 2 := deriv_div hb₂₃ hb₂₂ hb₂₂_ne
  have hd₁₃ : deriv (fun s ↦ b₁₃ s / b₁₁ s) t =
      (deriv b₁₃ t * b₁₁ t - b₁₃ t * deriv b₁₁ t) / (b₁₁ t) ^ 2 := deriv_div hb₁₃ hb₁₁ hb₁₁_ne
  rw [hd₁₂] at hode₁₂; rw [hd₂₃] at hode₂₃; rw [hd₁₃] at hode₁₃
  have h12 : deriv b₁₂ t * b₁₁ t - b₁₂ t * deriv b₁₁ t = 2 * deriv θ t * b₂₂ t * b₁₁ t := by
    have h := congr_arg (· * (b₁₁ t) ^ 2) hode₁₂; field_simp [hb₁₁_ne] at h; linarith
  have h23 : (deriv b₂₃ t * b₂₂ t - b₂₃ t * deriv b₂₂ t) * b₁₁ t =
      -c₁₃ * b₁₂ t + (c₀ * y 2 t - c₂₃) * b₁₁ t := by
    have h := congr_arg (· * ((b₂₂ t) ^ 2 * b₁₁ t)) hode₂₃
    field_simp [hb₁₁_ne, hb₂₂_ne] at h; linarith
  have h13 : deriv b₁₃ t * b₁₁ t - b₁₃ t * deriv b₁₁ t =
      2 * deriv θ t * b₁₁ t * b₂₃ t + c₁₃ := by
    have h := congr_arg (· * (b₁₁ t) ^ 2) hode₁₃; field_simp [hb₁₁_ne] at h; linarith
  ext r; fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · apply mul_right_cancel₀ hb₁₁_ne; linear_combination b₁₃ t * h12 - b₁₂ t * h13 - h23
  · linear_combination h13
  · linear_combination -h12

/-! #### Subcase 5.1b: $\rho(z) = c_0 z_3$ and arbitrary $R(t) \in \mathrm{SO}(3)$ -/

/-- First-order ODE reduction for Subcase 5.1b (`main.tex:779-785`): when $\rho(z) = c_0 z_3$,
$R(t) \in \mathrm{SO}(3)$ is arbitrary, and $b_{12}, b_{23}, b_{13}$ satisfy the quotient derivative
equations of `main.tex:782-784`, the Cauchy invariant equals the constant vector
$(c_{23}, c_{13}, 0)$. -/
theorem separatedCauchy3D_subcase51b_const (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ : ℝ → ℝ) (c₀ c₁₃ c₂₃ : ℝ)
    (y : Fin 3 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ) (hR_orth : (R t)ᵀ * R t = 1)
    (hR_skew : ∀ a b : Fin 3, matrixCol (matrixTimeDeriv R t) a ⬝ᵥ matrixCol (R t) b +
      matrixCol (matrixTimeDeriv R t) b ⬝ᵥ matrixCol (R t) a = 0)
    (hR_diff : ∀ r c : Fin 3, DifferentiableAt ℝ (fun s ↦ R s r c) t)
    (hb₁₁ : DifferentiableAt ℝ b₁₁ t) (hb₁₂ : DifferentiableAt ℝ b₁₂ t)
    (hb₁₃ : DifferentiableAt ℝ b₁₃ t) (hb₂₂ : DifferentiableAt ℝ b₂₂ t)
    (hb₂₃ : DifferentiableAt ℝ b₂₃ t) (hb₁₁_ne : b₁₁ t ≠ 0) (hb₂₂_ne : b₂₂ t ≠ 0)
    (hode₁₂ : deriv (fun s ↦ b₁₂ s / b₁₁ s) t = rotationAngularVec R t 2 * b₂₂ t / b₁₁ t)
    (hode₂₃ : deriv (fun s ↦ b₂₃ s / b₂₂ s) t =
      ((rotationAngularVec R t 0 + b₁₂ t * (c₀ * y 0 t - c₁₃)) / b₁₁ t -
        c₀ * y 1 t - c₂₃) / (b₂₂ t) ^ 2)
    (hode₁₃ : deriv (fun s ↦ b₁₃ s / b₁₁ s) t =
      (-rotationAngularVec R t 1 / b₂₂ t + rotationAngularVec R t 2 * b₁₁ t * b₂₃ t -
        c₀ * y 0 t + c₁₃) / (b₁₁ t) ^ 2) :
    separatedCauchy3D (qrMatrix3D R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃) id
        (fun w ↦ c₀ * w 2) y z t = ![c₂₃, c₁₃, 0] := by
  have hp : ∀ i : Fin 3,
      partialDeriv i (fun w : Fin 3 → ℝ ↦ c₀ * w 2) z = if (2 : Fin 3) = i then c₀ else 0 := by
    intro i; rw [partialDeriv_const_mul i c₀ (differentiableAt_pi.mp differentiableAt_id 2),
      partialDeriv_id_apply]; split_ifs <;> ring
  rw [separatedCauchy3D_qrMatrix3D_eq R b₁₁ b₁₂ b₁₃ b₂₂ b₂₃ (fun w ↦ c₀ * w 2) y z t
      hR_orth hR_skew hR_diff hb₁₁ hb₁₂ hb₁₃ hb₂₂ hb₂₃ hb₁₁_ne hb₂₂_ne, hp 0, hp 1, hp 2]
  have hd₁₂ : deriv (fun s ↦ b₁₂ s / b₁₁ s) t =
      (deriv b₁₂ t * b₁₁ t - b₁₂ t * deriv b₁₁ t) / (b₁₁ t) ^ 2 := deriv_div hb₁₂ hb₁₁ hb₁₁_ne
  have hd₂₃ : deriv (fun s ↦ b₂₃ s / b₂₂ s) t =
      (deriv b₂₃ t * b₂₂ t - b₂₃ t * deriv b₂₂ t) / (b₂₂ t) ^ 2 := deriv_div hb₂₃ hb₂₂ hb₂₂_ne
  have hd₁₃ : deriv (fun s ↦ b₁₃ s / b₁₁ s) t =
      (deriv b₁₃ t * b₁₁ t - b₁₃ t * deriv b₁₁ t) / (b₁₁ t) ^ 2 := deriv_div hb₁₃ hb₁₁ hb₁₁_ne
  rw [hd₁₂] at hode₁₂; rw [hd₂₃] at hode₂₃; rw [hd₁₃] at hode₁₃
  have h12 : deriv b₁₂ t * b₁₁ t - b₁₂ t * deriv b₁₁ t =
      rotationAngularVec R t 2 * b₂₂ t * b₁₁ t := by
    have h := congr_arg (· * (b₁₁ t) ^ 2) hode₁₂; field_simp [hb₁₁_ne] at h; linarith
  have h23 : (deriv b₂₃ t * b₂₂ t - b₂₃ t * deriv b₂₂ t) * b₁₁ t =
      rotationAngularVec R t 0 + b₁₂ t * (c₀ * y 0 t - c₁₃) -
        (c₀ * y 1 t + c₂₃) * b₁₁ t := by
    have h := congr_arg (· * ((b₂₂ t) ^ 2 * b₁₁ t)) hode₂₃
    field_simp [hb₁₁_ne, hb₂₂_ne] at h; linarith
  have h13 : (deriv b₁₃ t * b₁₁ t - b₁₃ t * deriv b₁₁ t) * b₂₂ t =
      -rotationAngularVec R t 1 +
        (rotationAngularVec R t 2 * b₁₁ t * b₂₃ t - c₀ * y 0 t + c₁₃) * b₂₂ t := by
    have h := congr_arg (· * ((b₁₁ t) ^ 2 * b₂₂ t)) hode₁₃
    field_simp [hb₁₁_ne, hb₂₂_ne] at h; linarith
  ext r; fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  · apply mul_right_cancel₀ (mul_ne_zero hb₁₁_ne hb₂₂_ne)
    field_simp [hb₁₁_ne, hb₂₂_ne]
    linear_combination b₁₃ t * b₂₂ t * h12 - b₁₂ t * h13 - b₂₂ t * h23
  · apply mul_right_cancel₀ hb₂₂_ne; field_simp [hb₂₂_ne]; linear_combination h13
  · linear_combination -h12

/-! #### Subcase 5.1c: Columnar $3\times 5$ extension (`main.tex:787-804`) -/

/-- Explicit 10-term expansion of `separatedDet3D` for $m = 5$. -/
lemma separatedDet3D_fin_five_eq (A : ℝ → Matrix (Fin 3) (Fin 5) ℝ)
    (v : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedDet3D A v z t =
      matrixMinor3D A 0 1 2 t * spatialMinor3D v 0 1 2 z +
        matrixMinor3D A 0 1 3 t * spatialMinor3D v 0 1 3 z +
        matrixMinor3D A 0 1 4 t * spatialMinor3D v 0 1 4 z +
        matrixMinor3D A 0 2 3 t * spatialMinor3D v 0 2 3 z +
        matrixMinor3D A 0 2 4 t * spatialMinor3D v 0 2 4 z +
        matrixMinor3D A 0 3 4 t * spatialMinor3D v 0 3 4 z +
        matrixMinor3D A 1 2 3 t * spatialMinor3D v 1 2 3 z +
        matrixMinor3D A 1 2 4 t * spatialMinor3D v 1 2 4 z +
        matrixMinor3D A 1 3 4 t * spatialMinor3D v 1 3 4 z +
        matrixMinor3D A 2 3 4 t * spatialMinor3D v 2 3 4 z := by
  rw [separatedDet3D_def]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, and_false,
    and_true, ↓reduceIte, add_zero, zero_add]; ring

/-- Explicit expansion of `separatedCauchy3D` for $m = 5$. -/
lemma separatedCauchy3D_fin_five_eq (A : ℝ → Matrix (Fin 3) (Fin 5) ℝ)
    (v : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (ρ : (Fin 3 → ℝ) → ℝ)
    (y : Fin 5 → ℝ → ℝ) (z : Fin 3 → ℝ) (t : ℝ) :
    separatedCauchy3D A v ρ y z t =
      (columnWronskian A 0 1 t • spatialCrossGrad v 0 1 z +
        columnWronskian A 0 2 t • spatialCrossGrad v 0 2 z +
        columnWronskian A 0 3 t • spatialCrossGrad v 0 3 z +
        columnWronskian A 0 4 t • spatialCrossGrad v 0 4 z +
        columnWronskian A 1 2 t • spatialCrossGrad v 1 2 z +
        columnWronskian A 1 3 t • spatialCrossGrad v 1 3 z +
        columnWronskian A 1 4 t • spatialCrossGrad v 1 4 z +
        columnWronskian A 2 3 t • spatialCrossGrad v 2 3 z +
        columnWronskian A 2 4 t • spatialCrossGrad v 2 4 z +
        columnWronskian A 3 4 t • spatialCrossGrad v 3 4 z) +
      (y 0 t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 0) z) +
        y 1 t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 1) z) +
        y 2 t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 2) z) +
        y 3 t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 3) z) +
        y 4 t • crossProduct (spatialGrad ρ z) (spatialGrad (fun w ↦ v w 4) z)) := by
  rw [separatedCauchy3D_def]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, Fin.lt_one_iff, Nat.reduceAdd,
    Fin.reduceLT, Fin.reduceEq, lt_self_iff_false, one_ne_zero, ↓reduceIte, add_zero, zero_add]
  abel

private lemma det_jacobianMatrix_eq_separatedDet3D_fin_five
    (A : ℝ → Matrix (Fin 3) (Fin 5) ℝ) (v : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (z : Fin 3 → ℝ) (t : ℝ)
    (hv : ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ v w k) z) :
    (jacobianMatrix (fun w ↦ separatedFlow A v w t) z).det = separatedDet3D A v z t := by
  rw [jacobianMatrix_separatedFlow A v z t hv, Matrix.det_fin_three, separatedDet3D_fin_five_eq]
  simp only [Matrix.mul_apply, Fin.sum_univ_five, jacobianMatrix_apply, matrixMinor3D_def,
    spatialMinor3D_def, det3Vec_eq, matrixCol_apply, spatialGrad_apply]; ring

/-- Criterion for a $3\times 5$ separated flow to solve the 3D Euler--Boussinesq equations. -/
lemma isEulerBoussinesqSolution3D_of_separated_fin_five
    (D : Set (Fin 3 → ℝ)) (A : ℝ → Matrix (Fin 3) (Fin 5) ℝ)
    (v : (Fin 3 → ℝ) → (Fin 5 → ℝ)) (ρ d : (Fin 3 → ℝ) → ℝ)
    (hv : ∀ z ∈ D, ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ v w k) z)
    (hdet : ∀ z ∈ D, ∀ t : ℝ, separatedDet3D A v z t = d z) (hd_ne : ∀ z ∈ D, d z ≠ 0)
    (hvort : ∀ z ∈ D, ∀ t : ℝ, vorticityLHS3D (separatedFlow A v) ρ z t = 0) :
    IsEulerBoussinesqSolution3D D (separatedFlow A v) (fun z _ ↦ ρ z) := by
  rw [isEulerBoussinesqSolution3D_iff]; refine ⟨?_, ?_, fun z _ t ↦ deriv_const t (ρ z), hvort⟩
  · intro z hz t
    rw [det_jacobianMatrix_eq_separatedDet3D_fin_five A v z t (hv z hz), hdet z hz t]
    exact hd_ne z hz
  · intro z hz t
    have hconst : (fun s ↦ (jacobianMatrix (fun w ↦ separatedFlow A v w s) z).det) =
        fun _ ↦ d z := by
      ext s; rw [det_jacobianMatrix_eq_separatedDet3D_fin_five A v z s (hv z hz), hdet z hz s]
    rw [hconst, deriv_const]

/-- Upper $3\times 5$ factor $\begin{pmatrix} b_{11} & b_{12} & 0 & 0 & 0\\
0 & b_{22} & 0 & 0 & 0\\ 0 & 0 & 1/(b_{11} b_{22}) & a_1 & a_2\end{pmatrix}$ of `main.tex:793-797`.
-/
noncomputable def columnarUpperMatrix3D5 (b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of ![![b₁₁ t, b₁₂ t, 0, 0, 0], ![0, b₂₂ t, 0, 0, 0],
    ![0, 0, 1 / (b₁₁ t * b₂₂ t), a₁ t, a₂ t]]

lemma columnarUpperMatrix3D5_def (b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ t =
      Matrix.of ![![b₁₁ t, b₁₂ t, 0, 0, 0], ![0, b₂₂ t, 0, 0, 0],
        ![0, 0, 1 / (b₁₁ t * b₂₂ t), a₁ t, a₂ t]] := by rfl

/-- Columnar $3\times 5$ QR matrix $A(t) = R(\theta(t)) B(t)$ of `main.tex:789-797`. -/
noncomputable def columnarQRMatrix3D5 (θ b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 3) (Fin 5) ℝ :=
  rotMatrix3DZ (θ t) * columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ t

lemma columnarQRMatrix3D5_def (θ b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ) (t : ℝ) :
    columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ t =
      rotMatrix3DZ (θ t) * columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ t := by rfl

/-- Spatial vector $v(z) = (z_1, z_2, z_3, f^1(z), f^2(z)) \in \mathbb{R}^5$ for five-term 3D
separated flows (`main.tex:798, 816`). -/
def spatialVec3D5 (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![z 0, z 1, z 2, f₁ z, f₂ z]

lemma spatialVec3D5_def (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) :
    spatialVec3D5 f₁ f₂ z = ![z 0, z 1, z 2, f₁ z, f₂ z] := by rfl

/-- Componentwise differentiability of `spatialVec3D5`. -/
lemma diff_spatialVec3D5 {f₁ f₂ : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) :
    ∀ k : Fin 5, DifferentiableAt ℝ (fun w ↦ spatialVec3D5 f₁ f₂ w k) z := by
  intro k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, spatialVec3D5_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    first | exact differentiableAt_pi.mp differentiableAt_id _ | assumption

/-- Volume preservation $\det(d\varphi) = 1$ via `separatedDet3D` for the columnar $3\times 5$
extension when $f^1, f^2$ are independent of $z_3$ (`main.tex:787-804`). -/
theorem separatedDet3D_columnarQRMatrix3D5 (θ b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hb₁₁ : b₁₁ t ≠ 0) (hb₂₂ : b₂₂ t ≠ 0)
    (hf₁ : partialDeriv 2 f₁ z = 0) (hf₂ : partialDeriv 2 f₂ z = 0) :
    separatedDet3D (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂)
        (spatialVec3D5 f₁ f₂) z t = 1 := by
  have hprod : b₁₁ t * b₂₂ t ≠ 0 := mul_ne_zero hb₁₁ hb₂₂
  rw [separatedDet3D_fin_five_eq]
  simp only [matrixMinor3D_def, spatialMinor3D_def, det3Vec_eq, matrixCol_apply,
    columnarQRMatrix3D5_def, rotMatrix3DZ_def, columnarUpperMatrix3D5_def, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, spatialVec3D5_def, spatialGrad_apply, partialDeriv_id_apply,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, hf₁, hf₂]
  field_simp [hprod]; linear_combination (b₁₁ t * b₂₂ t) * Real.cos_sq_add_sin_sq (θ t)

/-- Jacobian determinant $\det(d\varphi) = 1$ for the columnar $3\times 5$ extension
(`main.tex:787-804`). -/
theorem det_jacobianMatrix_columnarQRMatrix3D5 (θ b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ)
    (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) (t : ℝ)
    (hb₁₁ : b₁₁ t ≠ 0) (hb₂₂ : b₂₂ t ≠ 0)
    (hf₁_diff : DifferentiableAt ℝ f₁ z) (hf₂_diff : DifferentiableAt ℝ f₂ z)
    (hf₁ : partialDeriv 2 f₁ z = 0) (hf₂ : partialDeriv 2 f₂ z = 0) :
    (jacobianMatrix (fun w ↦ separatedFlow (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂)
        (spatialVec3D5 f₁ f₂) w t) z).det = 1 := by
  rw [det_jacobianMatrix_eq_separatedDet3D_fin_five _ _ z t (diff_spatialVec3D5 hf₁_diff hf₂_diff)]
  exact separatedDet3D_columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ f₁ f₂ z t hb₁₁ hb₂₂ hf₁ hf₂

/-- Subcase 5.1c (`main.tex:787-804`): when $(b_{12}/b_{11})' = 2\theta' b_{22}/b_{11}$ and
$a_1, a_2$ satisfy the columnar vertical ODE Eq. (3.4) with
$a(t) = 1 / (b_{11}(t) b_{22}(t))$, the columnar $3\times 5$ flow with linear stratification
$\rho(z) = c_0 z_3$ solves the 3D Euler--Boussinesq equations. -/
theorem isEulerBoussinesqSolution3D_columnarQRMatrix3D5 (D : Set (Fin 3 → ℝ))
    (θ b₁₁ b₁₂ b₂₂ a₁ a₂ : ℝ → ℝ) (f₁ f₂ : (Fin 3 → ℝ) → ℝ) (c₀ : ℝ)
    (hb₁₁_ne : ∀ t, b₁₁ t ≠ 0) (hb₂₂_ne : ∀ t, b₂₂ t ≠ 0)
    (hθ : ∀ t, DifferentiableAt ℝ θ t) (hb₁₁ : ∀ t, DifferentiableAt ℝ b₁₁ t)
    (hb₁₂ : ∀ t, DifferentiableAt ℝ b₁₂ t) (hb₂₂ : ∀ t, DifferentiableAt ℝ b₂₂ t)
    (hA : ∀ s i j,
      DifferentiableAt ℝ (fun τ ↦ columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ τ i j) s)
    (hA' : ∀ t i j,
      DifferentiableAt ℝ
        (fun s ↦ matrixTimeDeriv (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂) s i j) t)
    (hf₁_diff : ∀ z ∈ D, DifferentiableAt ℝ f₁ z) (hf₂_diff : ∀ z ∈ D, DifferentiableAt ℝ f₂ z)
    (hf₁_z3 : ∀ z ∈ D, partialDeriv 2 f₁ z = 0) (hf₂_z3 : ∀ z ∈ D, partialDeriv 2 f₂ z = 0)
    (hode₁₂ : ∀ t, deriv (fun s ↦ b₁₂ s / b₁₁ s) t = 2 * deriv θ t * b₂₂ t / b₁₁ t)
    (ha₁_ode : ∀ t, (1 / (b₁₁ t * b₂₂ t)) * deriv (deriv a₁) t -
      (deriv (deriv (fun s ↦ 1 / (b₁₁ s * b₂₂ s))) t + c₀) * a₁ t = 0)
    (ha₂_ode : ∀ t, (1 / (b₁₁ t * b₂₂ t)) * deriv (deriv a₂) t -
      (deriv (deriv (fun s ↦ 1 / (b₁₁ s * b₂₂ s))) t + c₀) * a₂ t = 0) :
    IsEulerBoussinesqSolution3D D
      (separatedFlow (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂) (spatialVec3D5 f₁ f₂))
      (fun z _ ↦ c₀ * z 2) := by
  refine isEulerBoussinesqSolution3D_of_separated_fin_five D
    (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂) (spatialVec3D5 f₁ f₂) (fun w ↦ c₀ * w 2)
    (fun _ ↦ 1) (fun z hz ↦ diff_spatialVec3D5 (hf₁_diff z hz) (hf₂_diff z hz))
    (fun z hz t ↦ separatedDet3D_columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ f₁ f₂ z t
      (hb₁₁_ne t) (hb₂₂_ne t) (hf₁_z3 z hz) (hf₂_z3 z hz))
    (fun _ _ ↦ one_ne_zero) ?_
  intro z hz t
  have hQ01 : columnWronskian (columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂) 0 1 = fun _ ↦ 0 := by
    ext s
    have hB0 : ∀ r : Fin 3,
        DifferentiableAt ℝ (fun τ ↦ columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ τ r 0) s := by
      intro r; fin_cases r <;> simp only [columnarUpperMatrix3D5_def, Matrix.of_apply] <;>
        first | exact hb₁₁ s | exact differentiableAt_const 0
    have hB1 : ∀ r : Fin 3,
        DifferentiableAt ℝ (fun τ ↦ columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ τ r 1) s := by
      intro r; fin_cases r <;> simp only [columnarUpperMatrix3D5_def, Matrix.of_apply] <;>
        first | exact hb₁₂ s | exact hb₂₂ s | exact differentiableAt_const 0
    have hcol : columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ =
        fun τ ↦ rotMatrix3DZ (θ τ) * columnarUpperMatrix3D5 b₁₁ b₁₂ b₂₂ a₁ a₂ τ := rfl
    rw [hcol, columnWronskian_mul_orthogonal (fun τ ↦ rotMatrix3DZ (θ τ)) _ 0 1 s
      (rotMatrix3DZ_transpose_mul_self (θ s)) (rotMatrix3DZ_skew θ s (hθ s))
      (diff_rotMatrix3DZ θ s (hθ s)) hB0 hB1, rotationAngularVec_rotMatrix3DZ θ s (hθ s)]
    have hd := hode₁₂ s
    have hd₁₂ : deriv (fun τ ↦ b₁₂ τ / b₁₁ τ) s =
        (deriv b₁₂ s * b₁₁ s - b₁₂ s * deriv b₁₁ s) / (b₁₁ s) ^ 2 :=
      deriv_div (hb₁₂ s) (hb₁₁ s) (hb₁₁_ne s)
    rw [hd₁₂] at hd
    have h12 : deriv b₁₂ s * b₁₁ s - b₁₂ s * deriv b₁₁ s = 2 * deriv θ s * b₂₂ s * b₁₁ s := by
      have h := congr_arg (· * (b₁₁ s) ^ 2) hd; field_simp [hb₁₁_ne s] at h; linarith
    simp only [columnWronskian_def, dotProduct, matrixCol_apply, matrixTimeDeriv_apply,
      columnarUpperMatrix3D5_def, Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, deriv_const]
    linear_combination -h12
  rw [vorticityLHS3D_separatedFlow_lt _ _ _ z t hA (hA' t)
    (diff_spatialVec3D5 (hf₁_diff z hz) (hf₂_diff z hz))]
  simp only [Fin.sum_univ_five, Fin.isValue, not_lt_zero, ↓reduceIte, Fin.lt_one_iff,
    Nat.reduceAdd, zero_add, Fin.reduceLT, add_zero, one_ne_zero, Fin.reduceEq, lt_self_iff_false,
    ← deriv_columnWronskian _ 0 1 t hA (hA' t), hQ01, deriv_const, zero_smul]
  have hentry : ∀ s, columnarQRMatrix3D5 θ b₁₁ b₁₂ b₂₂ a₁ a₂ s =
      Matrix.of ![![Real.cos (θ s) * b₁₁ s,
          Real.cos (θ s) * b₁₂ s - Real.sin (θ s) * b₂₂ s, 0, 0, 0],
        ![Real.sin (θ s) * b₁₁ s,
          Real.sin (θ s) * b₁₂ s + Real.cos (θ s) * b₂₂ s, 0, 0, 0],
        ![0, 0, 1 / (b₁₁ s * b₂₂ s), a₁ s, a₂ s]] := by
    intro s; ext r k; fin_cases r <;> fin_cases k <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, columnarQRMatrix3D5_def,
          rotMatrix3DZ_def, columnarUpperMatrix3D5_def, Matrix.mul_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hgrad_ρ : spatialGrad (fun w : Fin 3 → ℝ ↦ c₀ * w 2) z = c₀ • stdBasisVec 3 2 := by
    rw [spatialGrad_const_mul c₀ (differentiableAt_pi.mp differentiableAt_id 2), spatialGrad_coord]
  have ha_ne : 1 / (b₁₁ t * b₂₂ t) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (hb₁₁_ne t) (hb₂₂_ne t))
  have ha₁_t := ha₁_ode t; have ha₂_t := ha₂_ode t
  have h34_t : deriv (fun s ↦ deriv a₁ s) t * a₂ t - deriv (fun s ↦ deriv a₂ s) t * a₁ t = 0 := by
    apply mul_left_cancel₀ ha_ne; linear_combination a₂ t * ha₁_t - a₁ t * ha₂_t
  rw [hgrad_ρ]; ext c
  simp only [dotProduct, matrixCol_apply, matrixTimeDeriv_apply, Fin.sum_univ_three, hentry,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, deriv_const,
    mul_zero, zero_mul, add_zero, zero_add]
  fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul, spatialCrossGrad_def, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two, spatialGrad_apply, spatialVec3D5_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, partialDeriv_id_apply,
      stdBasisVec_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, hf₁_z3 z hz, hf₂_z3 z hz]
  · linear_combination
      partialDeriv 1 (fun w ↦ f₁ w) z * ha₁_t + partialDeriv 1 (fun w ↦ f₂ w) z * ha₂_t
  · linear_combination
      -partialDeriv 0 (fun w ↦ f₁ w) z * ha₁_t - partialDeriv 0 (fun w ↦ f₂ w) z * ha₂_t
  · linear_combination
      (partialDeriv 0 (fun w ↦ f₁ w) z * partialDeriv 1 (fun w ↦ f₂ w) z -
        partialDeriv 1 (fun w ↦ f₁ w) z * partialDeriv 0 (fun w ↦ f₂ w) z) * h34_t


end Papers.arxiv_2309_09692
