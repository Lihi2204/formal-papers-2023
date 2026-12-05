module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Porumbel, "Semidefinite Programming
   by Projective Cutting Planes", arXiv:2311.09365 (v1), https://arxiv.org/abs/2311.09365.
   Original paper copyright (c) 2023 Daniel Porumbel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import Papers.arxiv_2311_09365.SpectralProjection

/-!
# Singular Positive-Semidefinite Core `LDLT` Ray Projection (Case B)

This module formalizes Case B of the semidefinite ray projection algorithm from Daniel Porumbel,
*Semidefinite Programming by Projective Cutting Planes* (`arXiv:2311.09365v1`, Section 3,
`\eqref{eqmaxtb}`), strictly inside `namespace Papers.arxiv_2311_09365`: extracting the
`n × c` core factor `K_nc` from a canonical semidefinite `LDLT` factorization `X = L diag(p) Lᵀ`,
reducing `D_cc = K_cc D' K_ccᵀ` on the invertible `c × c` core submatrix `K_cc`, characterizing
`InColumnImage X D` via `D = K_nc D' K_ncᵀ`, solving the reduced `c × c` ray problem `I_c + t D'`,
and lifting core first-hit vectors by zero-padding non-core positions.

## Main declarations

* `Papers.arxiv_2311_09365.LdltCoreIdx`, `Papers.arxiv_2311_09365.ldltCoreFactor`,
  `Papers.arxiv_2311_09365.ldltCoreSubmatrix`, `Papers.arxiv_2311_09365.ldltCoreReducedDir`,
  `Papers.arxiv_2311_09365.zeroPadCoreVec`: core index subtype, rectangular/square core factors,
  reduced core direction matrix, and zero-padding lift.
* `Papers.arxiv_2311_09365.eq_ldltCoreFactor_mul_transpose`,
  `Papers.arxiv_2311_09365.mulVec_injective_ldltCoreFactor`,
  `Papers.arxiv_2311_09365.range_ldltCoreFactor_eq`,
  `Papers.arxiv_2311_09365.inColumnImage_iff_eq_ldltCoreReducedDir`: rank-revealing core
  factorization and exact column-image equivalence.
* `Papers.arxiv_2311_09365.isUnboundedSdpRay_of_isEmpty_core`,
  `Papers.arxiv_2311_09365.isUnboundedSdpRay_of_rank_eq_zero`,
  `Papers.arxiv_2311_09365.isUnboundedSdpRay_of_ldlt_smallestEigenvalue_nonneg`,
  `Papers.arxiv_2311_09365.isMaxSdpStep_of_ldlt_smallestEigenvalue_neg`,
  `Papers.arxiv_2311_09365.isFirstHitVec_zeroPadCoreVec`,
  `Papers.arxiv_2311_09365.exists_firstHitVec_ldlt_of_smallestEigenvalue_neg`: Case B ray
  projection and zero-padded first-hit cut construction.

## Source correspondence

* Section 3, Case B (`\eqref{eqmaxtb}`): `LdltCoreIdx`, `ldltCoreFactor`, `ldltCoreSubmatrix`,
  `ldltCoreReducedDir`, `zeroPadCoreVec`, `card_ldltCoreIdx_eq_rank`,
  `eq_ldltCoreFactor_mul_transpose`, `mulVec_injective_ldltCoreFactor`,
  `range_ldltCoreFactor_eq`, `inColumnImage_iff_eq_ldltCoreReducedDir`,
  `inColumnImage_iff_exists_ldltCoreFactor_congruent`, `sdpRaySet_eq_ldltCoreReducedDir`,
  `isUnboundedSdpRay_of_isEmpty_core`, `isUnboundedSdpRay_of_rank_eq_zero`,
  `isUnboundedSdpRay_of_ldlt_smallestEigenvalue_nonneg`,
  `isMaxSdpStep_of_ldlt_smallestEigenvalue_neg`, `isFirstHitVec_zeroPadCoreVec`,
  `exists_firstHitVec_ldlt_of_smallestEigenvalue_neg`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_09365

open Matrix

section CaseBCoreLDLT

variable {n : ℕ}

/-- Core index subtype `{i : Fin n // p i ≠ 0}` of nonzero `LDLT` pivots. -/
abbrev LdltCoreIdx (p : Fin n → ℝ) : Type := {i : Fin n // p i ≠ 0}

theorem ldltCoreIdx_def (p : Fin n → ℝ) : LdltCoreIdx p = {i : Fin n // p i ≠ 0} := rfl

/-- Rectangular `n × c` core `LDLT` factor `K_nc` with entries `L r j.1 * √(p j.1)`. -/
noncomputable def ldltCoreFactor (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Matrix (Fin n) (LdltCoreIdx p) ℝ := Matrix.of fun r j ↦ L r j.1 * Real.sqrt (p j.1)

theorem ldltCoreFactor_def (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    ldltCoreFactor L p = Matrix.of fun r j ↦ L r j.1 * Real.sqrt (p j.1) := rfl

@[simp, grind =] theorem ldltCoreFactor_apply (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (r : Fin n) (j : LdltCoreIdx p) : ldltCoreFactor L p r j = L r j.1 * Real.sqrt (p j.1) := rfl

/-- Square `c × c` core submatrix `K_cc` restricting `ldltCoreFactor L p` to core rows. -/
noncomputable def ldltCoreSubmatrix (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ := (ldltCoreFactor L p).submatrix Subtype.val id

theorem ldltCoreSubmatrix_def (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    ldltCoreSubmatrix L p = (ldltCoreFactor L p).submatrix Subtype.val id := rfl

@[simp, grind =] theorem ldltCoreSubmatrix_apply (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (i j : LdltCoreIdx p) : ldltCoreSubmatrix L p i j = L i.1 j.1 * Real.sqrt (p j.1) := rfl

/-- Reduced `c × c` core direction matrix `K_cc⁻¹ * D_cc * (K_ccᵀ)⁻¹` on core indices. -/
noncomputable def ldltCoreReducedDir (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ :=
  (ldltCoreSubmatrix L p)⁻¹ * D.submatrix Subtype.val Subtype.val * ((ldltCoreSubmatrix L p)ᵀ)⁻¹

theorem ldltCoreReducedDir_def (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    ldltCoreReducedDir L p D =
      (ldltCoreSubmatrix L p)⁻¹ * D.submatrix Subtype.val Subtype.val *
        ((ldltCoreSubmatrix L p)ᵀ)⁻¹ := rfl

/-- Zero-padding lift extending `v_c : LdltCoreIdx p → ℝ` by `0` on non-core positions `p i = 0`. -/
noncomputable def zeroPadCoreVec {p : Fin n → ℝ} (v_c : LdltCoreIdx p → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : p i ≠ 0 then v_c ⟨i, hi⟩ else 0

theorem zeroPadCoreVec_def {p : Fin n → ℝ} (v_c : LdltCoreIdx p → ℝ) :
    zeroPadCoreVec v_c = fun i ↦ if hi : p i ≠ 0 then v_c ⟨i, hi⟩ else 0 := rfl

@[simp, grind =] theorem zeroPadCoreVec_apply_coe {p : Fin n → ℝ} (v_c : LdltCoreIdx p → ℝ)
    (j : LdltCoreIdx p) : zeroPadCoreVec v_c j.1 = v_c j := by simp [zeroPadCoreVec, j.2]

theorem zeroPadCoreVec_apply_of_eq_zero {p : Fin n → ℝ} (v_c : LdltCoreIdx p → ℝ) {i : Fin n}
    (hi : p i = 0) : zeroPadCoreVec v_c i = 0 := by simp [zeroPadCoreVec, hi]

/-- Action of `(ldltCoreFactor L p)ᵀ` on `zeroPadCoreVec v_c` equals
`(ldltCoreSubmatrix L p)ᵀ *ᵥ v_c`. -/
@[simp] theorem transpose_ldltCoreFactor_mulVec_zeroPadCoreVec (L : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (v_c : LdltCoreIdx p → ℝ) :
    (ldltCoreFactor L p)ᵀ *ᵥ zeroPadCoreVec v_c = (ldltCoreSubmatrix L p)ᵀ *ᵥ v_c := by
  ext j; simp only [mulVec, dotProduct, transpose_apply, ldltCoreFactor_apply,
    ldltCoreSubmatrix_apply]; symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ by simp)
  intro i hi; have hp0 : p i = 0 := by by_contra hne; exact hi ⟨⟨i, hne⟩, rfl⟩
  rw [zeroPadCoreVec_apply_of_eq_zero v_c hp0, mul_zero]

section SemidefLDLTProps

variable {X L : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}

/-- The cardinality of `LdltCoreIdx p` equals `X.rank`. -/
theorem card_ldltCoreIdx_eq_rank (hLDL : X.IsSemidefLDLT L p) :
    Fintype.card (LdltCoreIdx p) = X.rank := hLDL.rank_eq_card_ne_zero.symm

/-- Exact rank-revealing Gram factorization `X = ldltCoreFactor L p * (ldltCoreFactor L p)ᵀ`. -/
theorem eq_ldltCoreFactor_mul_transpose (hLDL : X.IsSemidefLDLT L p) :
    X = ldltCoreFactor L p * (ldltCoreFactor L p)ᵀ := by
  rw [hLDL.eq_mul_diagonal_mul_transpose]; ext i k
  rw [Matrix.mul_apply]; simp only [mul_diagonal, transpose_apply]
  rw [Matrix.mul_apply]; simp only [transpose_apply, ldltCoreFactor_apply]; symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun j ↦ ?_)
  · intro m hm; have hp0 : p m = 0 := by by_contra hne; exact hm ⟨⟨m, hne⟩, rfl⟩
    rw [hp0, mul_zero, zero_mul]
  · calc L i j.1 * Real.sqrt (p j.1) * (L k j.1 * Real.sqrt (p j.1))
        = L i j.1 * (Real.sqrt (p j.1) * Real.sqrt (p j.1)) * L k j.1 := by ring
      _ = L i j.1 * p j.1 * L k j.1 := by rw [Real.mul_self_sqrt (hLDL.diag_nonneg j.1)]

/-- `ldltCoreSubmatrix L p` is lower triangular whenever `X.IsSemidefLDLT L p`. -/
theorem isLowerTriangular_ldltCoreSubmatrix (hLDL : X.IsSemidefLDLT L p) :
    (ldltCoreSubmatrix L p).IsLowerTriangular := fun i j hij ↦ by
  have hij' : i.1 < j.1 := hij
  simp only [ldltCoreSubmatrix_apply, hLDL.isUnitLowerTriangular.apply_of_lt hij', zero_mul]

/-- Every diagonal entry of `ldltCoreSubmatrix L p` is strictly positive. -/
theorem ldltCoreSubmatrix_diag_pos (hLDL : X.IsSemidefLDLT L p)
    (j : LdltCoreIdx p) : 0 < ldltCoreSubmatrix L p j j := by
  simp only [ldltCoreSubmatrix_apply, hLDL.isUnitLowerTriangular.apply_diag, one_mul]
  exact Real.sqrt_pos.mpr (lt_of_le_of_ne' (hLDL.diag_nonneg j.1) j.2)

/-- The determinant of `ldltCoreSubmatrix L p` is a unit. -/
theorem isUnit_det_ldltCoreSubmatrix (hLDL : X.IsSemidefLDLT L p) :
    IsUnit (ldltCoreSubmatrix L p).det := by
  rw [isUnit_iff_ne_zero, det_of_isLowerTriangular _ (isLowerTriangular_ldltCoreSubmatrix hLDL)]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ldltCoreSubmatrix_diag_pos hLDL j).ne'

/-- Column multiplication by `ldltCoreFactor L p` is injective. -/
theorem mulVec_injective_ldltCoreFactor (hLDL : X.IsSemidefLDLT L p) :
    Function.Injective (ldltCoreFactor L p).mulVec := by
  have hsub_inj : Function.Injective (ldltCoreSubmatrix L p).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_det_ldltCoreSubmatrix hLDL))
  intro u w huw; apply hsub_inj; ext i; simpa [mulVec, dotProduct] using congrFun huw i.1

/-- The column space of `ldltCoreFactor L p` equals the column space of `X`. -/
theorem range_ldltCoreFactor_eq (hLDL : X.IsSemidefLDLT L p) :
    LinearMap.range (ldltCoreFactor L p).mulVecLin = LinearMap.range X.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ :=
      surjective_transpose_mulVec_of_injective_mulVec (mulVec_injective_ldltCoreFactor hLDL) u
    exact ⟨v, by rw [mulVecLin_apply, mulVecLin_apply, eq_ldltCoreFactor_mul_transpose hLDL,
      ← mulVec_mulVec, hv]⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨(ldltCoreFactor L p)ᵀ *ᵥ v, by rw [mulVecLin_apply, mulVecLin_apply,
      eq_ldltCoreFactor_mul_transpose hLDL, ← mulVec_mulVec]⟩

/-- Core submatrix reconstruction `D_cc = K_cc * ldltCoreReducedDir L p D * K_ccᵀ`. -/
theorem submatrix_eq_ldltCoreSubmatrix_mul_reducedDir (hLDL : X.IsSemidefLDLT L p)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    D.submatrix Subtype.val Subtype.val =
      ldltCoreSubmatrix L p * ldltCoreReducedDir L p D * (ldltCoreSubmatrix L p)ᵀ := by
  have hK : IsUnit (ldltCoreSubmatrix L p).det := isUnit_det_ldltCoreSubmatrix hLDL
  have hKt : IsUnit (ldltCoreSubmatrix L p)ᵀ.det := by rwa [det_transpose]
  calc D.submatrix Subtype.val Subtype.val
      = (ldltCoreSubmatrix L p * (ldltCoreSubmatrix L p)⁻¹) *
          D.submatrix Subtype.val Subtype.val *
          (((ldltCoreSubmatrix L p)ᵀ)⁻¹ * (ldltCoreSubmatrix L p)ᵀ) := by
        rw [mul_nonsing_inv _ hK, nonsing_inv_mul _ hKt, Matrix.one_mul, Matrix.mul_one]
    _ = ldltCoreSubmatrix L p * ldltCoreReducedDir L p D * (ldltCoreSubmatrix L p)ᵀ := by
        rw [ldltCoreReducedDir_def]; simp only [Matrix.mul_assoc]

/-- `ldltCoreReducedDir L p D` is the unique `c × c` matrix solving `D_cc = K_cc * D' * K_ccᵀ`. -/
theorem submatrix_eq_ldltCoreSubmatrix_mul_iff (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} {D' : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ} :
    D.submatrix Subtype.val Subtype.val =
        ldltCoreSubmatrix L p * D' * (ldltCoreSubmatrix L p)ᵀ ↔
      D' = ldltCoreReducedDir L p D := by
  have hinj : Function.Injective (ldltCoreSubmatrix L p).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_det_ldltCoreSubmatrix hLDL))
  refine ⟨fun h ↦ mul_mul_transpose_inj_of_injective_mulVec hinj ?_,
    fun h ↦ h ▸ submatrix_eq_ldltCoreSubmatrix_mul_reducedDir hLDL D⟩
  rw [← h, ← submatrix_eq_ldltCoreSubmatrix_mul_reducedDir hLDL D]

/-- If `D` is symmetric, then `ldltCoreReducedDir L p D` is symmetric. -/
theorem isSymm_ldltCoreReducedDir (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) : (ldltCoreReducedDir L p D).IsSymm := by
  have hinj : Function.Injective (ldltCoreSubmatrix L p).mulVec :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_det_ldltCoreSubmatrix hLDL))
  rw [← isSymm_mul_mul_transpose_iff hinj, ← submatrix_eq_ldltCoreSubmatrix_mul_reducedDir hLDL D]
  exact hD.submatrix Subtype.val

/-- If `D` is symmetric, then `ldltCoreReducedDir L p D` is Hermitian. -/
theorem isHermitian_ldltCoreReducedDir (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) : (ldltCoreReducedDir L p D).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_ldltCoreReducedDir hLDL hD)

private lemma submatrix_ldltCoreFactor_mul_transpose (L : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (D' : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ) :
    (ldltCoreFactor L p * D' * (ldltCoreFactor L p)ᵀ).submatrix Subtype.val Subtype.val =
      ldltCoreSubmatrix L p * D' * (ldltCoreSubmatrix L p)ᵀ := by ext i j; simp [Matrix.mul_apply]

/-- A matrix `D` factors as `K_nc * D' * K_ncᵀ` iff it factors with
`D' = ldltCoreReducedDir L p D`. -/
theorem exists_ldltCoreFactor_congruent_iff (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} :
    (∃ D' : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ,
        D = ldltCoreFactor L p * D' * (ldltCoreFactor L p)ᵀ) ↔
      D = ldltCoreFactor L p * ldltCoreReducedDir L p D * (ldltCoreFactor L p)ᵀ := by
  refine ⟨fun ⟨D', hD'⟩ ↦ ?_, fun h ↦ ⟨ldltCoreReducedDir L p D, h⟩⟩
  have hsub : D.submatrix Subtype.val Subtype.val =
      ldltCoreSubmatrix L p * D' * (ldltCoreSubmatrix L p)ᵀ := by
    rw [hD', submatrix_ldltCoreFactor_mul_transpose]
  rwa [(submatrix_eq_ldltCoreSubmatrix_mul_iff hLDL).mp hsub] at hD'

/-- For symmetric `D`, `InColumnImage X D` holds if and only if
`D = ldltCoreFactor L p * ldltCoreReducedDir L p D * (ldltCoreFactor L p)ᵀ`. -/
theorem inColumnImage_iff_eq_ldltCoreReducedDir (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    InColumnImage X D ↔
      D = ldltCoreFactor L p * ldltCoreReducedDir L p D * (ldltCoreFactor L p)ᵀ := by
  refine ⟨fun hIm ↦ ?_, fun hEq ↦ ?_⟩
  · have hK : IsUnit (ldltCoreSubmatrix L p).det := isUnit_det_ldltCoreSubmatrix hLDL
    let ι : LdltCoreIdx p → Fin n := Subtype.val
    let K_nc := ldltCoreFactor L p; let K_cc := ldltCoreSubmatrix L p
    let B : Matrix (LdltCoreIdx p) (Fin n) ℝ := K_cc⁻¹ * D.submatrix ι id
    have hrange : LinearMap.range D.mulVecLin ≤ LinearMap.range K_nc.mulVecLin := by
      rw [range_ldltCoreFactor_eq hLDL]; exact hIm
    have hKB : K_nc * B = D := by
      refine ext_of_mulVec_eq fun v ↦ ?_
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp (hrange (LinearMap.mem_range_self D.mulVecLin v))
      rw [mulVecLin_apply, mulVecLin_apply] at hu
      have hu_sub : K_cc *ᵥ u = D.submatrix ι id *ᵥ v := by
        ext i; simpa [K_cc, K_nc, ι, mulVec, dotProduct] using congrFun hu i.1
      have hu_eq : u = B *ᵥ v := by
        rw [← one_mulVec u, ← nonsing_inv_mul _ hK, ← mulVec_mulVec, hu_sub, mulVec_mulVec]
      rw [← mulVec_mulVec, ← hu_eq, hu]
    have hDc : D.submatrix id ι = K_nc * (K_cc⁻¹ * D.submatrix ι ι) := by
      ext r j
      simpa [B, ι, Matrix.mul_apply, Matrix.mul_assoc] using (congrFun (congrFun hKB r) j.1).symm
    have hDr : D.submatrix ι id = (D.submatrix id ι)ᵀ := by
      ext i r; simpa [ι, submatrix_apply, transpose_apply] using congrFun (congrFun hD.eq r) i.1
    have hBeq : B = ldltCoreReducedDir L p D * K_ncᵀ := by
      calc B = K_cc⁻¹ * (K_nc * (K_cc⁻¹ * D.submatrix ι ι))ᵀ := by rw [← hDc, ← hDr]
        _ = K_cc⁻¹ * (D.submatrix ι ι)ᵀ * (K_cc⁻¹)ᵀ * K_ncᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ldltCoreReducedDir L p D * K_ncᵀ := by
              rw [(hD.submatrix ι).eq, transpose_nonsing_inv, ldltCoreReducedDir_def]
    exact hKB.symm.trans ((congrArg (K_nc * ·) hBeq).trans (Matrix.mul_assoc _ _ _).symm)
  · rw [inColumnImage_def, ← range_ldltCoreFactor_eq hLDL]; rintro _ ⟨v, rfl⟩
    refine ⟨ldltCoreReducedDir L p D *ᵥ ((ldltCoreFactor L p)ᵀ *ᵥ v), ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply]; conv_rhs => rw [hEq]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

/-- For symmetric `D`, `InColumnImage X D` holds iff `D = K_nc * D' * K_ncᵀ` for some `D'`. -/
theorem inColumnImage_iff_exists_ldltCoreFactor_congruent
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) :
    InColumnImage X D ↔ ∃ D' : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ,
      D = ldltCoreFactor L p * D' * (ldltCoreFactor L p)ᵀ :=
  (inColumnImage_iff_eq_ldltCoreReducedDir hLDL hD).trans
    (exists_ldltCoreFactor_congruent_iff hLDL).symm

private lemma congruent_ldltCoreReducedDir (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (hIm : InColumnImage X D) :
    X = ldltCoreFactor L p * (1 : Matrix (LdltCoreIdx p) (LdltCoreIdx p) ℝ) *
        (ldltCoreFactor L p)ᵀ ∧
      D = ldltCoreFactor L p * ldltCoreReducedDir L p D * (ldltCoreFactor L p)ᵀ := by
  refine ⟨?_, (inColumnImage_iff_eq_ldltCoreReducedDir hLDL hD).mp hIm⟩
  rw [Matrix.mul_one]; exact eq_ldltCoreFactor_mul_transpose hLDL

/-- Whenever `InColumnImage X D` holds for symmetric `D`, `sdpRaySet X D` reduces to
`sdpRaySet 1 (ldltCoreReducedDir L p D)`. -/
theorem sdpRaySet_eq_ldltCoreReducedDir (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm) (hIm : InColumnImage X D) :
    sdpRaySet X D = sdpRaySet 1 (ldltCoreReducedDir L p D) := by
  obtain ⟨hXeq, hDeq⟩ := congruent_ldltCoreReducedDir hLDL hD hIm
  exact sdpRaySet_eq_of_congruent (mulVec_injective_ldltCoreFactor hLDL) hXeq hDeq

/-- Empty-core branch (`IsEmpty (LdltCoreIdx p)`): `X = 0`, `D = 0`, and `IsUnboundedSdpRay X D`. -/
theorem isUnboundedSdpRay_of_isEmpty_core [IsEmpty (LdltCoreIdx p)]
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hIm : InColumnImage X D) :
    X = 0 ∧ D = 0 ∧ IsUnboundedSdpRay X D := by
  have hX0 : X = 0 := by rw [eq_ldltCoreFactor_mul_transpose hLDL]; ext i j; simp [Matrix.mul_apply]
  have hD0 : D = 0 := inColumnImage_zero_left_iff.mp (hX0 ▸ hIm)
  refine ⟨hX0, hD0, ?_⟩
  rw [isUnboundedSdpRay_iff, hX0, hD0]; exact fun _ _ ↦ by simpa using PosSemidef.zero

/-- Rank-zero branch (`X.rank = 0`): `X = 0`, `D = 0`, and `IsUnboundedSdpRay X D`. -/
theorem isUnboundedSdpRay_of_rank_eq_zero (hLDL : X.IsSemidefLDLT L p)
    {D : Matrix (Fin n) (Fin n) ℝ} (hIm : InColumnImage X D) (hrank : X.rank = 0) :
    X = 0 ∧ D = 0 ∧ IsUnboundedSdpRay X D := by
  have _ : IsEmpty (LdltCoreIdx p) :=
    Fintype.card_eq_zero_iff.mp ((card_ldltCoreIdx_eq_rank hLDL).trans hrank)
  exact isUnboundedSdpRay_of_isEmpty_core hLDL hIm

section NonemptyCore

variable [Nonempty (LdltCoreIdx p)]

/-- Nonempty-core unbounded branch when `0 ≤ smallestEigenvalue (ldltCoreReducedDir L p D)`. -/
theorem isUnboundedSdpRay_of_ldlt_smallestEigenvalue_nonneg
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hIm : InColumnImage X D)
    (h0 : 0 ≤ smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD)) :
    IsUnboundedSdpRay X D := by
  obtain ⟨hXeq, hDeq⟩ := congruent_ldltCoreReducedDir hLDL hD hIm
  rw [isUnboundedSdpRay_iff_of_congruent (mulVec_injective_ldltCoreFactor hLDL) hXeq hDeq]
  exact isUnboundedSdpRay_one_of_smallestEigenvalue_nonneg (isHermitian_ldltCoreReducedDir hLDL hD)
    h0

/-- Nonempty-core bounded branch when `smallestEigenvalue (ldltCoreReducedDir L p D) < 0`. -/
theorem isMaxSdpStep_of_ldlt_smallestEigenvalue_neg
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hIm : InColumnImage X D)
    (hneg : smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD) < 0) :
    0 < -(smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD))⁻¹ ∧
      IsMaxSdpStep X D (-(smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD))⁻¹) := by
  obtain ⟨hXeq, hDeq⟩ := congruent_ldltCoreReducedDir hLDL hD hIm
  refine ⟨neg_inv_smallestEigenvalue_pos hneg, ?_⟩
  rw [isMaxSdpStep_iff_of_congruent (mulVec_injective_ldltCoreFactor hLDL) hXeq hDeq]
  exact isMaxSdpStep_one_of_smallestEigenvalue_neg hneg

/-- Zero-padding first-hit lift `v = zeroPadCoreVec (((ldltCoreSubmatrix L p)ᵀ)⁻¹ *ᵥ u_c)`. -/
theorem isFirstHitVec_zeroPadCoreVec
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hIm : InColumnImage X D)
    (hneg : smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD) < 0)
    {u_c : LdltCoreIdx p → ℝ} (hu_norm : u_c ⬝ᵥ u_c = 1)
    (hu_eig : ldltCoreReducedDir L p D *ᵥ u_c =
      smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD) • u_c) :
    let tStar := -(smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD))⁻¹
    let v_c := ((ldltCoreSubmatrix L p)ᵀ)⁻¹ *ᵥ u_c
    let v := zeroPadCoreVec v_c
    (ldltCoreFactor L p)ᵀ *ᵥ v = u_c ∧ (X + tStar • D) *ᵥ v = 0 ∧ IsFirstHitVec X D tStar v ∧
      ∀ ε : ℝ, 0 < ε → frobInner (X + (tStar + ε) • D) (vecMulVec v v) < 0 := by
  dsimp only
  have hKct := (det_transpose (ldltCoreSubmatrix L p)).symm ▸ isUnit_det_ldltCoreSubmatrix hLDL
  have hKnct :
      (ldltCoreFactor L p)ᵀ *ᵥ zeroPadCoreVec (((ldltCoreSubmatrix L p)ᵀ)⁻¹ *ᵥ u_c) = u_c := by
    rw [transpose_ldltCoreFactor_mulVec_zeroPadCoreVec, mulVec_mulVec, mul_nonsing_inv _ hKct,
      one_mulVec]
  obtain ⟨hXeq, hDeq⟩ := congruent_ldltCoreReducedDir hLDL hD hIm
  exact ⟨hKnct, firstHit_congruent_one_of_transpose_mulVec_eq hXeq hDeq hneg hu_norm hu_eig hKnct⟩

/-- Existential summary of core `LDLT` ray projection when
`smallestEigenvalue (ldltCoreReducedDir L p D) < 0`. -/
theorem exists_firstHitVec_ldlt_of_smallestEigenvalue_neg
    (hLDL : X.IsSemidefLDLT L p) {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (hIm : InColumnImage X D)
    (hneg : smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD) < 0) :
    let tStar := -(smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD))⁻¹
    0 < tStar ∧ IsMaxSdpStep X D tStar ∧
      ∃ (u_c v_c : LdltCoreIdx p → ℝ) (v : Fin n → ℝ), u_c ⬝ᵥ u_c = 1 ∧
        ldltCoreReducedDir L p D *ᵥ u_c =
          smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD) • u_c ∧
        v_c = ((ldltCoreSubmatrix L p)ᵀ)⁻¹ *ᵥ u_c ∧ v = zeroPadCoreVec v_c ∧
        (ldltCoreFactor L p)ᵀ *ᵥ v = u_c ∧ (X + tStar • D) *ᵥ v = 0 ∧ IsFirstHitVec X D tStar v ∧
        ∀ ε : ℝ, 0 < ε → frobInner (X + (tStar + ε) • D) (vecMulVec v v) < 0 := by
  dsimp only; obtain ⟨ht_pos, hmax⟩ := isMaxSdpStep_of_ldlt_smallestEigenvalue_neg hLDL hD hIm hneg
  obtain ⟨u_c, hu_norm, hu_eig, _⟩ :=
    exists_unit_eigenvector_smallestEigenvalue (isHermitian_ldltCoreReducedDir hLDL hD)
  obtain ⟨hKnct, hker, hhit, hstrict⟩ :=
    isFirstHitVec_zeroPadCoreVec hLDL hD hIm hneg hu_norm hu_eig
  let v_c := ((ldltCoreSubmatrix L p)ᵀ)⁻¹ *ᵥ u_c
  exact ⟨ht_pos, hmax, u_c, v_c, zeroPadCoreVec v_c, hu_norm, hu_eig, rfl, rfl, hKnct, hker,
    hhit, hstrict⟩

end NonemptyCore

end SemidefLDLTProps

end CaseBCoreLDLT

end Papers.arxiv_2311_09365
