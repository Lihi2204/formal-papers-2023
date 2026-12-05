module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.CFTCodeMap

/-!
# Generalized Pauli Group from Defects

Formalization of Section 4.1 and Section 4.2 (`Qudit_codes_and_CFTs_arXiv.tex`, lines
1073–1148) of Matthew Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and
Topological Surfaces* (`arXiv:2311.13680v1`), proved from standard Lean axioms.

## Main declarations

- `unnormalizedSMatrix`, `unitarySMatrix`, `unitarySMatrix_mem_unitaryGroup`: unnormalized and
  unitary modular $S$-matrices of a nondegenerate Abelian MTC.
- `modularInvariantMatrix`, `diagonal_topSpin_mul_modularInvariantMatrix_mul_conjTranspose`,
  `unnormalizedSMatrix_transpose_mul_modularInvariantMatrix_mul_conjTranspose`: $T$- and
  $S$-invariance of modular-invariant partition matrices.
- `permModularMatrix`, `verlindeLineCoeff`, `verlindeLineMatrix`, `verlindeLineMatrix_mul`,
  `shiftedModularMatrix`, `invertibleDefectPauliMap`, `invertibleDefectPauliMap_bijective`,
  `invertibleDefectPauliMap_mem_codeMapSubgroup_iff`: Verlinde line operators, twisted-sector
  partition functions, and the defect-to-Pauli map for invertible surfaces.
- `defectMatrix`, `sumDefectMatrices`, `sumDefectMatrices_apply`, `sTransformMatrix`,
  `unitarySTransformMatrix`, `sTransformMatrix_sumDefectMatrices`,
  `sTransformMatrix_defectMatrix_eq_ite`, `surjective_foldedCodeEquiv_twistedSectors`:
  0-form defect partition matrices, character orthogonality, $S$-transformed defect supports, and
  surjectivity onto the full abelianized generalized Pauli group.
-/

public section

open TauCeti
open scoped Matrix

universe u

namespace Papers.arxiv_2311_13680

/-! ### 1. Unnormalized and Unitary Modular $S$-Matrices -/

/-- Unnormalized modular $S$-matrix `(sMatrix A p q)` on `A`. -/
noncomputable def unnormalizedSMatrix (A : FiniteQuadraticModule.{u}) : Matrix A A ℂ :=
  Matrix.of fun p q ↦ sMatrix A p q
theorem unnormalizedSMatrix_def (A : FiniteQuadraticModule.{u}) :
    unnormalizedSMatrix A = Matrix.of fun p q ↦ sMatrix A p q := by rfl
@[simp] theorem unnormalizedSMatrix_apply (A : FiniteQuadraticModule.{u}) (p q : A) :
    unnormalizedSMatrix A p q = sMatrix A p q := by rfl
theorem unnormalizedSMatrix_transpose (A : FiniteQuadraticModule.{u}) :
    (unnormalizedSMatrix A)ᵀ = unnormalizedSMatrix A := by ext p q; exact sMatrix_comm A q p

/-- Unitary modular $S$-matrix $|A|^{-1/2} S$ on `A`. -/
noncomputable def unitarySMatrix (A : FiniteQuadraticModule.{u}) : Matrix A A ℂ :=
  (Real.sqrt (Nat.card A) : ℂ)⁻¹ • unnormalizedSMatrix A
theorem unitarySMatrix_def (A : FiniteQuadraticModule.{u}) :
    unitarySMatrix A = (Real.sqrt (Nat.card A) : ℂ)⁻¹ • unnormalizedSMatrix A := by rfl
theorem unitarySMatrix_apply (A : FiniteQuadraticModule.{u}) (p q : A) :
    unitarySMatrix A p q = (Real.sqrt (Nat.card A) : ℂ)⁻¹ * sMatrix A p q := by rfl
theorem unitarySMatrix_transpose (A : FiniteQuadraticModule.{u}) :
    (unitarySMatrix A)ᵀ = unitarySMatrix A := by
  rw [unitarySMatrix_def, Matrix.transpose_smul, unnormalizedSMatrix_transpose]

private theorem star_sMatrix (A : FiniteQuadraticModule.{u}) (p q : A) :
    star (sMatrix A p q) = expCircle (-A.pairing p q) := by
  rw [sMatrix_apply, RCLike.star_def, ← expCircle_neg]
private theorem sMatrix_mul_star_sMatrix (A : FiniteQuadraticModule.{u}) (p q r : A) :
    sMatrix A p r * star (sMatrix A q r) = expCircle (A.pairing (p - q) r) := by
  rw [sMatrix_apply, star_sMatrix, ← AddChar.map_add_eq_mul, sub_eq_add_neg,
    A.pairing_add_left, A.pairing_neg_left]
private theorem inv_sqrt_natCard_mul_star (A : FiniteQuadraticModule.{u}) :
    (Real.sqrt (Nat.card A) : ℂ)⁻¹ * star (Real.sqrt (Nat.card A) : ℂ)⁻¹ =
      (Nat.card A : ℂ)⁻¹ := by
  have hreal : star (Real.sqrt (Nat.card A) : ℂ) = (Real.sqrt (Nat.card A) : ℂ) := by simp
  rw [star_inv₀, hreal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast; rfl

theorem unnormalizedSMatrix_mul_conjTranspose_self (A : FiniteQuadraticModule.{u})
    [Fintype A] [DecidableEq A] (hA : A.IsNondegenerate) :
    unnormalizedSMatrix A * (unnormalizedSMatrix A)ᴴ = (Nat.card A : ℂ) • (1 : Matrix A A ℂ) := by
  classical
  ext p q; rw [Matrix.mul_apply]
  have hterm : ∀ r : A, unnormalizedSMatrix A p r * (unnormalizedSMatrix A)ᴴ r q =
      expCircle (A.pairing (p - q) r) := fun r ↦ by
    rw [Matrix.conjTranspose_apply, unnormalizedSMatrix_apply, unnormalizedSMatrix_apply,
      sMatrix_mul_star_sMatrix]
  simp_rw [hterm, CharacterModule.sum_expCircle]
  rw [Nat.card_eq_fintype_card (α := A), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hpq : A.pairing (p - q) = 0 ↔ p = q := by
    rw [← map_zero A.pairing, hA.injective.eq_iff, sub_eq_zero]
  by_cases h : p = q
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (hpq.mpr h) h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd h h0, mul_one]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (hpq.mp h0) h,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h, mul_zero]

theorem unnormalizedSMatrix_conjTranspose_mul_self (A : FiniteQuadraticModule.{u})
    [Fintype A] [DecidableEq A] (hA : A.IsNondegenerate) :
    (unnormalizedSMatrix A)ᴴ * unnormalizedSMatrix A = (Nat.card A : ℂ) • (1 : Matrix A A ℂ) := by
  ext p q
  have hcomm : ((unnormalizedSMatrix A)ᴴ * unnormalizedSMatrix A) p q =
      (unnormalizedSMatrix A * (unnormalizedSMatrix A)ᴴ) q p := by
    rw [Matrix.mul_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, unnormalizedSMatrix_apply]
    rw [sMatrix_comm A r p, sMatrix_comm A r q, mul_comm]
  rw [hcomm, unnormalizedSMatrix_mul_conjTranspose_self A hA]; simp [Matrix.one_apply, eq_comm]

theorem unitarySMatrix_mem_unitaryGroup (A : FiniteQuadraticModule.{u})
    [Fintype A] [DecidableEq A] (hA : A.IsNondegenerate) :
    unitarySMatrix A ∈ Matrix.unitaryGroup A ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, unitarySMatrix_def,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    unnormalizedSMatrix_mul_conjTranspose_self A hA, smul_smul, smul_smul,
    inv_sqrt_natCard_mul_star A, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    one_smul]

/-! ### 2. Modular-Invariant Matrices and $T$/$S$-Invariance -/

/-- Modular-invariant primary pairing matrix `M` associated to `L ≤ foldedBulk A`. -/
noncomputable def modularInvariantMatrix (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) : Matrix A A ℂ :=
  Matrix.of fun p q ↦ @ite ℂ ((p, q) ∈ L) (Classical.propDecidable _) 1 0
theorem modularInvariantMatrix_def (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) [DecidablePred (· ∈ L)] :
    modularInvariantMatrix A L = Matrix.of fun p q ↦ if (p, q) ∈ L then 1 else 0 := by
  ext p q
  change (@ite ℂ ((p, q) ∈ L) (Classical.propDecidable _) 1 0) = _
  dsimp only [Matrix.of_apply]
  split_ifs <;> rfl
@[simp] theorem modularInvariantMatrix_apply (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) [DecidablePred (· ∈ L)] (p q : A) :
    modularInvariantMatrix A L p q = if (p, q) ∈ L then 1 else 0 := by
  change (@ite ℂ ((p, q) ∈ L) (Classical.propDecidable _) 1 0) = _
  split_ifs <;> rfl
theorem modularInvariantMatrix_apply_eq_one_iff (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) (p q : A) :
    modularInvariantMatrix A L p q = 1 ↔ (p, q) ∈ L := by
  classical
  rw [modularInvariantMatrix_apply]
  split_ifs with h <;> simp [h]
theorem modularInvariantMatrix_apply_eq_zero_iff (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) (p q : A) :
    modularInvariantMatrix A L p q = 0 ↔ (p, q) ∉ L := by
  classical
  rw [modularInvariantMatrix_apply]
  split_ifs with h <;> simp [h]

/-- **$T$-invariance (entrywise)**: every nonzero entry of `modularInvariantMatrix A L` for an
isotropic subgroup `L` pairs primaries of equal topological spin. -/
theorem topSpin_eq_of_modularInvariantMatrix_ne_zero {A : FiniteQuadraticModule.{u}}
    {L : AddSubgroup (foldedBulk A)} (hL : (foldedBulk A).IsIsotropic L) {p q : A}
    (hpq : modularInvariantMatrix A L p q ≠ 0) : topSpin A p = topSpin A q := by
  classical
  have hmem : (p, q) ∈ L := not_not.mp fun hnot ↦
    hpq ((modularInvariantMatrix_apply_eq_zero_iff A L p q).mpr hnot)
  have hquad := ((foldedBulk A).isIsotropic_def).mp hL (p, q) hmem
  rw [foldedBulk_quadratic, sub_eq_zero] at hquad; rw [topSpin_apply, topSpin_apply, hquad]

/-- **$T$-invariance (matrix form)**: `diag(θ) * M * diag(θ)ᴴ = M` for isotropic `L`. -/
theorem diagonal_topSpin_mul_modularInvariantMatrix_mul_conjTranspose
    (A : FiniteQuadraticModule.{u}) [Fintype A] [DecidableEq A]
    {L : AddSubgroup (foldedBulk A)} (hL : (foldedBulk A).IsIsotropic L) :
    Matrix.diagonal (topSpin A) * modularInvariantMatrix A L *
        (Matrix.diagonal (topSpin A))ᴴ = modularInvariantMatrix A L := by
  classical
  ext p q
  have hconj : (Matrix.diagonal (topSpin A))ᴴ = Matrix.diagonal (fun x ↦ star (topSpin A x)) := by
    ext r s; by_cases hrs : r = s <;> simp [hrs, eq_comm]
  rw [hconj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hpq : (p, q) ∈ L
  · have hne : modularInvariantMatrix A L p q ≠ 0 := by simp [hpq]
    have hunit : topSpin A q * star (topSpin A q) = 1 := by
      rw [topSpin_apply, RCLike.star_def, ← expCircle_neg, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one]
    rw [topSpin_eq_of_modularInvariantMatrix_ne_zero hL hne,
      (modularInvariantMatrix_apply_eq_one_iff A L p q).mpr hpq, mul_one, hunit]
  · rw [(modularInvariantMatrix_apply_eq_zero_iff A L p q).mpr hpq, mul_zero, zero_mul]

theorem modularInvariantMatrix_orbifoldSubgroup_eq_one_iff {A : FiniteQuadraticModule.{u}}
    (D : HigherGauging A) (p q : A) :
    modularInvariantMatrix A (orbifoldSubgroup D) p q = 1 ↔
      ∃ h : q - p ∈ D.Q, p ∈ orbifoldSector D ⟨q - p, h⟩ := by
  rw [modularInvariantMatrix_apply_eq_one_iff, mem_orbifoldSubgroup_iff]

private theorem natCard_eq_of_isLagrangian_foldedBulk {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {L : AddSubgroup (foldedBulk A)}
    (hL : (foldedBulk A).IsLagrangian L) : Nat.card L = Nat.card A := by
  have hsq := FiniteBilinearModule.IsLagrangian.card_sq (foldedBulk A).toFiniteBilinearModule
    hL.toFiniteBilinearModule ((isNondegenerate_foldedBulk A).mpr hA)
  have hprod : Nat.card (foldedBulk A) = Nat.card A ^ 2 := by
    change Nat.card (A × A) = Nat.card A ^ 2; rw [Nat.card_prod, sq]
  rw [hprod] at hsq; exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq

private theorem sMatrix_mul_star_sMatrix_eq_foldedBulk {A : FiniteQuadraticModule.{u}}
    (p q i j : A) :
    sMatrix A p i * star (sMatrix A q j) = expCircle ((foldedBulk A).pairing (p, q) (i, j)) := by
  rw [sMatrix_apply, star_sMatrix, ← AddChar.map_add_eq_mul, foldedBulk_pairing, sub_eq_add_neg]

private theorem sum_foldedBulk_dite_expCircle (A : FiniteQuadraticModule.{u}) [Fintype A]
    (L : AddSubgroup (foldedBulk A)) [DecidablePred (· ∈ L)]
    [DecidablePred (· ∈ (foldedBulk A).orthogonalComplement L)]
    (ψ : CharacterModule L) {x₀ : foldedBulk A}
    (hx₀ : (foldedBulk A).pairingRestrict L x₀ = -ψ) (i j : A) :
    (∑ p : A, ∑ q : A, if h : (p, q) ∈ L then
        expCircle ((foldedBulk A).pairing (p, q) (i, j) + ψ ⟨(p, q), h⟩) else 0) =
      if (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L then (Nat.card L : ℂ) else 0 := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  have hsum : (∑ p : A, ∑ q : A, if h : (p, q) ∈ L then
        expCircle ((foldedBulk A).pairing (p, q) (i, j) + ψ ⟨(p, q), h⟩) else 0) =
      ∑ x : L, expCircle (((foldedBulk A).pairingRestrict L ((i, j) - x₀)) x) := by
    rw [← Fintype.sum_prod_type (f := fun x : A × A ↦
      if h : x ∈ L then expCircle ((foldedBulk A).pairing x (i, j) + ψ ⟨x, h⟩) else 0)]
    have hflt : (∑ x : A × A, if h : x ∈ L then
          expCircle ((foldedBulk A).pairing x (i, j) + ψ ⟨x, h⟩) else 0) =
        ∑ x ∈ Finset.univ.filter (· ∈ L),
          if h : x ∈ L then expCircle ((foldedBulk A).pairing x (i, j) + ψ ⟨x, h⟩) else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
    refine hflt.trans ((Finset.sum_subtype (Finset.univ.filter (· ∈ L))
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) _).trans
      (Finset.sum_congr rfl fun x _ ↦ ?_))
    split_ifs with h1
    · refine congrArg expCircle ?_
      have hxψ : ψ ⟨x.1, h1⟩ = -(foldedBulk A).pairing x.1 x₀ := by
        have h1' := DFunLike.congr_fun hx₀ x
        rw [(foldedBulk A).pairingRestrict_apply, (foldedBulk A).pairing_comm] at h1'
        exact (neg_neg _).symm.trans (congrArg Neg.neg h1'.symm)
      rw [hxψ, ← sub_eq_add_neg, (foldedBulk A).pairingRestrict_apply, map_sub]
      change _ = (foldedBulk A).pairing (i, j) x.1 - (foldedBulk A).pairing x₀ x.1
      rw [(foldedBulk A).pairing_comm x.1 (i, j), (foldedBulk A).pairing_comm x.1 x₀]
    · exact absurd x.2 h1
  rw [hsum, CharacterModule.sum_expCircle, ← Nat.card_eq_fintype_card (α := L)]
  have hker : (foldedBulk A).pairingRestrict L ((i, j) - x₀) = 0 ↔
      (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L := by
    rw [← AddMonoidHom.mem_ker, FiniteBilinearModule.pairingRestrict_ker]
  by_cases hmem : (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (hker.mpr hmem) h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd hmem h0]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (hker.mp h0) hmem,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hmem]

/-- **$S$-invariance (unnormalized)**: `Sᵀ * M * Sᴴ = |A| • M` for Lagrangian `L`. -/
theorem unnormalizedSMatrix_transpose_mul_modularInvariantMatrix_mul_conjTranspose
    (A : FiniteQuadraticModule.{u}) [Fintype A] (hA : A.IsNondegenerate)
    {L : AddSubgroup (foldedBulk A)} (hL : (foldedBulk A).IsLagrangian L) :
    (unnormalizedSMatrix A)ᵀ * modularInvariantMatrix A L * (unnormalizedSMatrix A)ᴴ =
      (Nat.card A : ℂ) • modularInvariantMatrix A L := by
  classical
  ext i j; rw [Matrix.mul_apply]
  have hrow : ∀ q : A, ((unnormalizedSMatrix A)ᵀ * modularInvariantMatrix A L) i q *
        (unnormalizedSMatrix A)ᴴ q j = ∑ p : A, if h : (p, q) ∈ L then
        expCircle ((foldedBulk A).pairing (p, q) (i, j) +
          (0 : CharacterModule L) ⟨(p, q), h⟩) else 0 := fun q ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, unnormalizedSMatrix_apply,
      modularInvariantMatrix_apply]; rw [sMatrix_comm A j q]
    split_ifs with hpq
    · rw [mul_one, show (0 : CharacterModule L) ⟨(p, q), hpq⟩ = 0 from rfl, add_zero,
        sMatrix_mul_star_sMatrix_eq_foldedBulk]
    · simp
  rw [Finset.sum_congr rfl fun q _ ↦ hrow q, Finset.sum_comm,
    sum_foldedBulk_dite_expCircle A L 0 (x₀ := 0) (by rw [map_zero, neg_zero]), sub_zero,
    ← hL.eq_orthogonalComplement, natCard_eq_of_isLagrangian_foldedBulk hA hL]; simp [smul_eq_mul]

/-- **$S$-invariance (unitary)**: `S_uᵀ * M * S_uᴴ = M` for Lagrangian `L`. -/
theorem unitarySMatrix_transpose_mul_modularInvariantMatrix_mul_conjTranspose
    (A : FiniteQuadraticModule.{u}) [Fintype A] (hA : A.IsNondegenerate)
    {L : AddSubgroup (foldedBulk A)} (hL : (foldedBulk A).IsLagrangian L) :
    (unitarySMatrix A)ᵀ * modularInvariantMatrix A L * (unitarySMatrix A)ᴴ =
      modularInvariantMatrix A L := by
  rw [unitarySMatrix_def, Matrix.transpose_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    unnormalizedSMatrix_transpose_mul_modularInvariantMatrix_mul_conjTranspose A hA hL,
    smul_smul, mul_comm (star _), inv_sqrt_natCard_mul_star A,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul]

/-! ### 3. Permutation Modular Invariants, Verlinde Lines, and Defect Endpoints (Sec 4.1) -/

/-- Permutation modular-invariant matrix `M_{p,q} = δ_{φ(p), q}` for an auto-isometry `φ`. -/
noncomputable def permModularMatrix (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) : Matrix A A ℂ :=
  Matrix.of fun p q ↦ if φ p = q then 1 else 0
theorem permModularMatrix_def (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) :
    permModularMatrix A φ = Matrix.of fun p q ↦ if φ p = q then 1 else 0 := by rfl
@[simp] theorem permModularMatrix_apply (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (p q : A) :
    permModularMatrix A φ p q = if φ p = q then 1 else 0 := by rfl
theorem permModularMatrix_eq_modularInvariantMatrix {A : FiniteQuadraticModule.{u}} [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (L : AddSubgroup (foldedBulk A))
    (hL : ∀ p q : A, (p, q) ∈ L ↔ φ p = q) :
    permModularMatrix A φ = modularInvariantMatrix A L := by
  classical
  ext p q; simp [hL p q]
theorem permModularMatrix_eq_modularInvariantMatrix_orbifoldSubgroup
    {A : FiniteQuadraticModule.{u}} [DecidableEq A] (φ : FiniteQuadraticModule.Isometry A A)
    (D : HigherGauging A) (hD : ∀ p q : A, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q) :
    permModularMatrix A φ = modularInvariantMatrix A (orbifoldSubgroup D) :=
  permModularMatrix_eq_modularInvariantMatrix φ (orbifoldSubgroup D) hD

/-- Verlinde line eigenvalue `star (S_{ℓ,p}) / star (S_{0,p})` on primary `p`. -/
noncomputable def verlindeLineCoeff (A : FiniteQuadraticModule.{u}) (ℓ p : A) : ℂ :=
  star (sMatrix A ℓ p) / star (sMatrix A 0 p)
theorem verlindeLineCoeff_def (A : FiniteQuadraticModule.{u}) :
    verlindeLineCoeff A = fun ℓ p ↦ star (sMatrix A ℓ p) / star (sMatrix A 0 p) := by rfl
theorem verlindeLineCoeff_apply (A : FiniteQuadraticModule.{u}) (ℓ p : A) :
    verlindeLineCoeff A ℓ p = star (sMatrix A ℓ p) / star (sMatrix A 0 p) := by rfl
theorem verlindeLineCoeff_eq_star (A : FiniteQuadraticModule.{u}) (ℓ p : A) :
    verlindeLineCoeff A ℓ p = star (sMatrix A ℓ p) := by
  rw [verlindeLineCoeff_apply, sMatrix_zero_left, star_one, div_one]
theorem verlindeLineCoeff_eq_sMatrix_neg (A : FiniteQuadraticModule.{u}) (ℓ p : A) :
    verlindeLineCoeff A ℓ p = sMatrix A (-ℓ) p := by
  rw [verlindeLineCoeff_eq_star, star_sMatrix, ← A.pairing_neg_left, ← sMatrix_apply]
theorem verlindeLineCoeff_eq (A : FiniteQuadraticModule.{u}) (ℓ p : A) :
    verlindeLineCoeff A ℓ p = star (sMatrix A ℓ p) ∧
      verlindeLineCoeff A ℓ p = sMatrix A (-ℓ) p :=
  ⟨verlindeLineCoeff_eq_star A ℓ p, verlindeLineCoeff_eq_sMatrix_neg A ℓ p⟩
@[simp] theorem verlindeLineCoeff_zero (A : FiniteQuadraticModule.{u}) (p : A) :
    verlindeLineCoeff A 0 p = 1 := by
  rw [verlindeLineCoeff_eq_sMatrix_neg, neg_zero, sMatrix_zero_left]

/-- Verlinde line operator $\mathcal{L}_\ell$ acting diagonally on the primary basis. -/
noncomputable def verlindeLineMatrix (A : FiniteQuadraticModule.{u}) [DecidableEq A] (ℓ : A) :
    Matrix A A ℂ := Matrix.diagonal (verlindeLineCoeff A ℓ)
theorem verlindeLineMatrix_def (A : FiniteQuadraticModule.{u}) [DecidableEq A] (ℓ : A) :
    verlindeLineMatrix A ℓ = Matrix.diagonal (verlindeLineCoeff A ℓ) := by rfl
@[simp] theorem verlindeLineMatrix_apply (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (ℓ p q : A) : verlindeLineMatrix A ℓ p q = if p = q then verlindeLineCoeff A ℓ p else 0 := by
  rw [verlindeLineMatrix_def, Matrix.diagonal_apply]

/-- Abelian fusion rule $\mathcal{L}_{\ell_1} \mathcal{L}_{\ell_2} = \mathcal{L}_{\ell_1 + \ell_2}$.
-/
theorem verlindeLineMatrix_mul (A : FiniteQuadraticModule.{u}) [Fintype A] [DecidableEq A]
    (ℓ₁ ℓ₂ : A) :
    verlindeLineMatrix A ℓ₁ * verlindeLineMatrix A ℓ₂ = verlindeLineMatrix A (ℓ₁ + ℓ₂) := by
  rw [verlindeLineMatrix_def, verlindeLineMatrix_def, verlindeLineMatrix_def,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext p
  rw [verlindeLineCoeff_eq_sMatrix_neg, verlindeLineCoeff_eq_sMatrix_neg,
    verlindeLineCoeff_eq_sMatrix_neg, ← sMatrix_add_left, neg_add]
theorem verlindeLineMatrix_comm (A : FiniteQuadraticModule.{u}) [Fintype A] [DecidableEq A]
    (ℓ₁ ℓ₂ : A) :
    verlindeLineMatrix A ℓ₁ * verlindeLineMatrix A ℓ₂ =
      verlindeLineMatrix A ℓ₂ * verlindeLineMatrix A ℓ₁ := by
  rw [verlindeLineMatrix_mul, verlindeLineMatrix_mul, add_comm]
@[simp] theorem verlindeLineMatrix_zero (A : FiniteQuadraticModule.{u}) [DecidableEq A] :
    verlindeLineMatrix A 0 = 1 := by
  rw [verlindeLineMatrix_def]; ext p q; rw [Matrix.diagonal_apply, Matrix.one_apply,
    verlindeLineCoeff_zero]

/-- Twisted-sector partition matrix $Z^{\ell}_{\mathcal{T}_{\mathcal{M}}}$ shifted by $\ell$. -/
noncomputable def shiftedModularMatrix (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ : A) : Matrix A A ℂ :=
  Matrix.of fun p q ↦ permModularMatrix A φ (p - ℓ) q
theorem shiftedModularMatrix_def (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ : A) :
    shiftedModularMatrix A φ ℓ = Matrix.of fun p q ↦ permModularMatrix A φ (p - ℓ) q := by rfl
theorem shiftedModularMatrix_apply (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ p q : A) :
    shiftedModularMatrix A φ ℓ p q = permModularMatrix A φ (p - ℓ) q := by rfl
theorem shiftedModularMatrix_apply_eq_one_iff (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ p q : A) :
    shiftedModularMatrix A φ ℓ p q = 1 ↔ q = φ (p - ℓ) := by
  rw [shiftedModularMatrix_apply, permModularMatrix_apply, eq_comm (a := q)]
  by_cases h : φ (p - ℓ) = q
  · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
    exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun h0 ↦ absurd h0 h⟩
theorem shiftedModularMatrix_apply_add_eq_one_iff (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ r q : A) :
    shiftedModularMatrix A φ ℓ (r + ℓ) q = 1 ↔ q = φ r := by
  rw [shiftedModularMatrix_apply_eq_one_iff, add_sub_cancel_right]
theorem shiftedModularMatrix_apply_add_self (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (φ : FiniteQuadraticModule.Isometry A A) (ℓ r : A) :
    shiftedModularMatrix A φ ℓ (r + ℓ) (φ r) = 1 :=
  (shiftedModularMatrix_apply_add_eq_one_iff A φ ℓ r (φ r)).mpr rfl

/-- Defect-to-Pauli map sending `(p, ℓ)` to `μ(p + ℓ, φ p)` in `AbelianPauli β.quditDims`. -/
noncomputable def invertibleDefectPauliMap (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) :
    β.toModule × β.toModule → AbelianPauli β.quditDims :=
  fun (p, ℓ) ↦ foldedCodeEquiv β (p + ℓ, φ p)
theorem invertibleDefectPauliMap_def (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) :
    invertibleDefectPauliMap β φ = fun (p, ℓ) ↦ foldedCodeEquiv β (p + ℓ, φ p) := by rfl
theorem invertibleDefectPauliMap_apply (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) (p ℓ : β.toModule) :
    invertibleDefectPauliMap β φ (p, ℓ) = foldedCodeEquiv β (p + ℓ, φ p) := by rfl

/-- Explicit generalized Pauli form `X^{g + (-ℓ)} ∘ Z^{L(p + ℓ)}` with `g = φ p - p`. -/
theorem invertibleDefectPauliMap_eq (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) (p ℓ : β.toModule) :
    invertibleDefectPauliMap β φ (p, ℓ) =
      (β.carrierEquiv ((φ p - p) + (-ℓ)), β.applyL (p + ℓ)) := by
  rw [invertibleDefectPauliMap_apply, foldedCodeEquiv_apply,
    show φ p - (p + ℓ) = (φ p - p) + (-ℓ) by abel]

theorem invertibleDefectPauliMap_bijective (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) :
    Function.Bijective (invertibleDefectPauliMap β φ) := by
  let e : (β.toModule × β.toModule) ≃ foldedBulk β.toModule :=
    { toFun := fun (p, ℓ) ↦ (p + ℓ, φ p), invFun := fun (a, b) ↦ (φ.symm b, a - φ.symm b)
      left_inv := fun (p, ℓ) ↦ Prod.ext (φ.symm_apply_apply p)
        (by dsimp; rw [φ.symm_apply_apply]; abel)
      right_inv := fun (a, b) ↦ Prod.ext (by dsimp; abel) (φ.apply_symm_apply b) }
  exact (foldedCodeEquiv β).bijective.comp e.bijective
theorem invertibleDefectPauliMap_surjective (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) :
    Function.Surjective (invertibleDefectPauliMap β φ) :=
  (invertibleDefectPauliMap_bijective β φ).surjective

theorem invertibleDefectPauliMap_mem_codeMapSubgroup_iff (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) (D : HigherGauging β.toModule)
    (hD : ∀ p q : β.toModule, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q) (p ℓ : β.toModule) :
    invertibleDefectPauliMap β φ (p, ℓ) ∈ codeMapSubgroup β (orbifoldSubgroup D) ↔ ℓ = 0 := by
  rw [invertibleDefectPauliMap_apply, foldedCodeEquiv_mem_codeMapSubgroup_iff, hD,
    EquivLike.apply_eq_iff_eq φ, add_eq_left]
theorem invertibleDefectPauliMap_notMem_codeMapSubgroup_of_ne_zero (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) (D : HigherGauging β.toModule)
    (hD : ∀ p q : β.toModule, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q) {p ℓ : β.toModule}
    (hℓ : ℓ ≠ 0) :
    invertibleDefectPauliMap β φ (p, ℓ) ∉ codeMapSubgroup β (orbifoldSubgroup D) :=
  mt (invertibleDefectPauliMap_mem_codeMapSubgroup_iff β φ D hD p ℓ).mp hℓ
theorem mem_codeMapSubgroup_iff_exists_invertibleDefectPauliMap_zero (β : MTCDecomposition)
    (φ : FiniteQuadraticModule.Isometry β.toModule β.toModule) (D : HigherGauging β.toModule)
    (hD : ∀ p q : β.toModule, (p, q) ∈ orbifoldSubgroup D ↔ φ p = q)
    (w : AbelianPauli β.quditDims) :
    w ∈ codeMapSubgroup β (orbifoldSubgroup D) ↔
      ∃ p : β.toModule, invertibleDefectPauliMap β φ (p, 0) = w := by
  refine ⟨fun hw ↦ ?_, fun ⟨p, hp⟩ ↦
    hp ▸ (invertibleDefectPauliMap_mem_codeMapSubgroup_iff β φ D hD p 0).mpr rfl⟩
  obtain ⟨⟨p, ℓ⟩, rfl⟩ := invertibleDefectPauliMap_surjective β φ w
  exact ⟨p, by rw [(invertibleDefectPauliMap_mem_codeMapSubgroup_iff β φ D hD p ℓ).mp hw]⟩

/-! ### 4. General Modular Invariants, Character Orthogonality, and Pauli Surjectivity (Sec 4.2)
-/

/-- 0-form defect modular matrix $\mathcal{M}_\chi$ twisted by `χ : CharacterModule L`. -/
noncomputable def defectMatrix (A : FiniteQuadraticModule.{u}) (L : AddSubgroup (foldedBulk A))
    (χ : CharacterModule L) : Matrix A A ℂ :=
  Matrix.of fun p q ↦
    @dite ℂ ((p, q) ∈ L) (Classical.propDecidable _) (fun h ↦ expCircle (χ ⟨(p, q), h⟩))
      (fun _ ↦ 0)
theorem defectMatrix_def (A : FiniteQuadraticModule.{u}) (L : AddSubgroup (foldedBulk A))
    [DecidablePred (· ∈ L)] (χ : CharacterModule L) : defectMatrix A L χ =
      Matrix.of fun p q ↦ if h : (p, q) ∈ L then expCircle (χ ⟨(p, q), h⟩) else 0 := by
  ext p q
  change (@dite ℂ ((p, q) ∈ L) (Classical.propDecidable _)
    (fun h ↦ expCircle (χ ⟨(p, q), h⟩)) (fun _ ↦ 0)) = _
  dsimp only [Matrix.of_apply]
  split_ifs <;> rfl
@[simp] theorem defectMatrix_apply (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) [DecidablePred (· ∈ L)] (χ : CharacterModule L) (p q : A) :
    defectMatrix A L χ p q = if h : (p, q) ∈ L then expCircle (χ ⟨(p, q), h⟩) else 0 := by
  change (@dite ℂ ((p, q) ∈ L) (Classical.propDecidable _)
    (fun h ↦ expCircle (χ ⟨(p, q), h⟩)) (fun _ ↦ 0)) = _
  split_ifs <;> rfl
@[simp] theorem defectMatrix_zero (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) : defectMatrix A L 0 = modularInvariantMatrix A L := by
  classical
  ext p q; rw [defectMatrix_apply, modularInvariantMatrix_apply]
  split_ifs with h
  · rw [show (0 : CharacterModule L) ⟨(p, q), h⟩ = 0 from rfl, AddChar.map_zero_eq_one]
  · rfl

/-- Sum $\sum_{\chi \in \widehat{L}} \mathcal{M}_\chi$ over all 0-form symmetry characters. -/
noncomputable def sumDefectMatrices (A : FiniteQuadraticModule.{u})
    (L : AddSubgroup (foldedBulk A)) : Matrix A A ℂ :=
  ∑ᶠ χ : CharacterModule L, defectMatrix A L χ
theorem sumDefectMatrices_def (A : FiniteQuadraticModule.{u}) (L : AddSubgroup (foldedBulk A)) :
    sumDefectMatrices A L = ∑ᶠ χ : CharacterModule L, defectMatrix A L χ := by rfl
theorem sumDefectMatrices_eq_sum (A : FiniteQuadraticModule.{u}) (L : AddSubgroup (foldedBulk A))
    [Fintype (CharacterModule L)] :
    sumDefectMatrices A L = ∑ χ : CharacterModule L, defectMatrix A L χ :=
  finsum_eq_sum_of_fintype _

/-- Character orthogonality for $\sum_\chi \mathcal{M}_\chi$: only `(0, 0)` survives with value
`|L|`. -/
@[simp] theorem sumDefectMatrices_apply (A : FiniteQuadraticModule.{u}) [DecidableEq A]
    (L : AddSubgroup (foldedBulk A)) (p q : A) :
    sumDefectMatrices A L p q = if p = 0 ∧ q = 0 then (Nat.card L : ℂ) else 0 := by
  classical
  let _ : Fintype (CharacterModule L) := Fintype.ofFinite (CharacterModule L)
  rw [sumDefectMatrices_eq_sum, Matrix.sum_apply]
  by_cases hmem : (p, q) ∈ L
  · let ev : CharacterModule (CharacterModule L) := AddMonoidHom.eval ⟨(p, q), hmem⟩
    have hterm : ∀ χ : CharacterModule L, defectMatrix A L χ p q = expCircle (ev χ) :=
      fun χ ↦ by rw [defectMatrix_apply]; split_ifs; rfl
    simp_rw [hterm]
    rw [CharacterModule.sum_expCircle ev, ← Nat.card_eq_fintype_card (α := CharacterModule L),
      TauCeti.natCard_characterModule]
    have hev : ev = 0 ↔ p = 0 ∧ q = 0 := by
      change (AddMonoidHom.eval (⟨(p, q), hmem⟩ : L) :
        CharacterModule (CharacterModule L)) = 0 ↔ _
      rw [← map_zero (AddMonoidHom.eval : L →+ CharacterModule (CharacterModule L)),
        (CharacterModule.eval_injective L).eq_iff, Subtype.ext_iff]
      exact Prod.ext_iff
    by_cases hpq : p = 0 ∧ q = 0
    · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (hev.mpr hpq) h0,
        ite_eq_left_iff.mpr fun h0 ↦ absurd hpq h0]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (hev.mp h0) hpq,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpq]
  · have hzero : ¬ (p = 0 ∧ q = 0) := by rintro ⟨rfl, rfl⟩; exact hmem L.zero_mem
    have hterm0 : ∀ χ : CharacterModule L, defectMatrix A L χ p q = 0 := fun χ ↦ by
      rw [defectMatrix_apply]; split_ifs; rfl
    simp_rw [hterm0, Finset.sum_const_zero]
    exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hzero).symm

/-- Unnormalized $S$-transformation $S^T N S^\dagger$ of a matrix `N : Matrix A A ℂ`. -/
noncomputable def sTransformMatrix (A : FiniteQuadraticModule.{u}) [Fintype A]
    (N : Matrix A A ℂ) : Matrix A A ℂ :=
  (unnormalizedSMatrix A)ᵀ * N * (unnormalizedSMatrix A)ᴴ
theorem sTransformMatrix_def (A : FiniteQuadraticModule.{u}) [Fintype A] (N : Matrix A A ℂ) :
    sTransformMatrix A N = (unnormalizedSMatrix A)ᵀ * N * (unnormalizedSMatrix A)ᴴ := by rfl
theorem sTransformMatrix_apply (A : FiniteQuadraticModule.{u}) [Fintype A] (N : Matrix A A ℂ)
    (i j : A) :
    sTransformMatrix A N i j =
      ∑ p : A, ∑ q : A, sMatrix A p i * N p q * star (sMatrix A q j) := by
  rw [sTransformMatrix_def, Matrix.mul_apply]
  have hrow : ∀ q : A, ((unnormalizedSMatrix A)ᵀ * N) i q * (unnormalizedSMatrix A)ᴴ q j =
      ∑ p : A, sMatrix A p i * N p q * star (sMatrix A q j) := fun q ↦ by
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [sMatrix_comm A j q]
  rw [Finset.sum_congr rfl fun q _ ↦ hrow q, Finset.sum_comm]

/-- Unitary $S$-transformation $S_u^T N S_u^\dagger$ of a matrix `N : Matrix A A ℂ`. -/
noncomputable def unitarySTransformMatrix (A : FiniteQuadraticModule.{u}) [Fintype A]
    (N : Matrix A A ℂ) : Matrix A A ℂ :=
  (unitarySMatrix A)ᵀ * N * (unitarySMatrix A)ᴴ
theorem unitarySTransformMatrix_def (A : FiniteQuadraticModule.{u}) [Fintype A]
    (N : Matrix A A ℂ) :
    unitarySTransformMatrix A N = (unitarySMatrix A)ᵀ * N * (unitarySMatrix A)ᴴ := by rfl
theorem unitarySTransformMatrix_eq_smul_sTransformMatrix (A : FiniteQuadraticModule.{u})
    [Fintype A] (N : Matrix A A ℂ) :
    unitarySTransformMatrix A N = (Nat.card A : ℂ)⁻¹ • sTransformMatrix A N := by
  rw [unitarySTransformMatrix_def, unitarySMatrix_def, Matrix.transpose_smul,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (star _), inv_sqrt_natCard_mul_star A, sTransformMatrix_def]
theorem unitarySTransformMatrix_apply (A : FiniteQuadraticModule.{u}) [Fintype A]
    (N : Matrix A A ℂ) (i j : A) :
    unitarySTransformMatrix A N i j = (Nat.card A : ℂ)⁻¹ * sTransformMatrix A N i j := by
  rw [unitarySTransformMatrix_eq_smul_sTransformMatrix, Matrix.smul_apply, smul_eq_mul]

theorem sTransformMatrix_sumDefectMatrices_eq_sum (A : FiniteQuadraticModule.{u}) [Fintype A]
    (L : AddSubgroup (foldedBulk A)) [Fintype (CharacterModule L)] :
    ∑ χ : CharacterModule L, sTransformMatrix A (defectMatrix A L χ) =
      sTransformMatrix A (sumDefectMatrices A L) := by
  simp only [sTransformMatrix_def, sumDefectMatrices_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
theorem unitarySTransformMatrix_sumDefectMatrices_eq_sum (A : FiniteQuadraticModule.{u})
    [Fintype A] (L : AddSubgroup (foldedBulk A)) [Fintype (CharacterModule L)] :
    ∑ χ : CharacterModule L, unitarySTransformMatrix A (defectMatrix A L χ) =
      unitarySTransformMatrix A (sumDefectMatrices A L) := by
  rw [Finset.sum_congr rfl fun χ _ ↦ unitarySTransformMatrix_eq_smul_sTransformMatrix A _,
    ← Finset.smul_sum, sTransformMatrix_sumDefectMatrices_eq_sum,
    unitarySTransformMatrix_eq_smul_sTransformMatrix]

theorem sTransformMatrix_sumDefectMatrices_eq_mul (A : FiniteQuadraticModule.{u}) [Fintype A]
    (L : AddSubgroup (foldedBulk A)) (i j : A) :
    sTransformMatrix A (sumDefectMatrices A L) i j =
      (Nat.card L : ℂ) * (sMatrix A 0 i * star (sMatrix A 0 j)) := by
  classical
  rw [sTransformMatrix_apply, Finset.sum_eq_single (0 : A)]
  · rw [Finset.sum_eq_single (0 : A)]
    · simp only [sumDefectMatrices_apply, and_self, ↓reduceIte]; ring
    · intro q _ hq0; simp [hq0]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  · intro p _ hp0; exact Finset.sum_eq_zero fun q _ ↦ by simp [hp0]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim
theorem sTransformMatrix_sumDefectMatrices (A : FiniteQuadraticModule.{u}) [Fintype A]
    (L : AddSubgroup (foldedBulk A)) (i j : A) :
    sTransformMatrix A (sumDefectMatrices A L) i j = (Nat.card L : ℂ) := by
  simp [sTransformMatrix_sumDefectMatrices_eq_mul]
theorem sTransformMatrix_sumDefectMatrices_of_isLagrangian (A : FiniteQuadraticModule.{u})
    [Fintype A] (hA : A.IsNondegenerate) {L : AddSubgroup (foldedBulk A)}
    (hL : (foldedBulk A).IsLagrangian L) (i j : A) :
    sTransformMatrix A (sumDefectMatrices A L) i j = (Nat.card A : ℂ) := by
  rw [sTransformMatrix_sumDefectMatrices, natCard_eq_of_isLagrangian_foldedBulk hA hL]
theorem unitarySTransformMatrix_sumDefectMatrices_of_card_eq (A : FiniteQuadraticModule.{u})
    [Fintype A] {L : AddSubgroup (foldedBulk A)} (hcard : Nat.card L = Nat.card A) (i j : A) :
    unitarySTransformMatrix A (sumDefectMatrices A L) i j = 1 := by
  rw [unitarySTransformMatrix_apply, sTransformMatrix_sumDefectMatrices, hcard,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
theorem unitarySTransformMatrix_sumDefectMatrices (A : FiniteQuadraticModule.{u}) [Fintype A]
    (hA : A.IsNondegenerate) {L : AddSubgroup (foldedBulk A)}
    (hL : (foldedBulk A).IsLagrangian L) (i j : A) :
    unitarySTransformMatrix A (sumDefectMatrices A L) i j = 1 :=
  unitarySTransformMatrix_sumDefectMatrices_of_card_eq A
    (natCard_eq_of_isLagrangian_foldedBulk hA hL) i j

theorem sTransformMatrix_defectMatrix_eq_ite_of_pairing (A : FiniteQuadraticModule.{u})
    [Fintype A] (L : AddSubgroup (foldedBulk A))
    [DecidablePred (· ∈ (foldedBulk A).orthogonalComplement L)] (χ : CharacterModule L)
    {x₀ : foldedBulk A} (hx₀ : (foldedBulk A).pairingRestrict L x₀ = -χ) (i j : A) :
    sTransformMatrix A (defectMatrix A L χ) i j =
      if (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L then (Nat.card L : ℂ) else 0 := by
  classical
  rw [sTransformMatrix_apply]
  have hpair : ∀ p q : A, sMatrix A p i * defectMatrix A L χ p q * star (sMatrix A q j) =
      if h : (p, q) ∈ L then
        expCircle ((foldedBulk A).pairing (p, q) (i, j) + χ ⟨(p, q), h⟩) else 0 := fun p q ↦ by
    rw [defectMatrix_apply]; split_ifs with hpq
    · rw [mul_comm (sMatrix A p i), mul_assoc, sMatrix_mul_star_sMatrix_eq_foldedBulk,
        ← AddChar.map_add_eq_mul, add_comm]
    · simp
  rw [Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hpair p q]
  exact sum_foldedBulk_dite_expCircle A L χ hx₀ i j
theorem sTransformMatrix_defectMatrix_eq_ite (A : FiniteQuadraticModule.{u}) [Fintype A]
    (hA : A.IsNondegenerate) (L : AddSubgroup (foldedBulk A))
    [DecidablePred (· ∈ (foldedBulk A).orthogonalComplement L)] (χ : CharacterModule L) :
    ∃ x₀ : foldedBulk A, ∀ i j : A, sTransformMatrix A (defectMatrix A L χ) i j =
      if (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L then (Nat.card L : ℂ) else 0 := by
  obtain ⟨x₀, hx₀⟩ := FiniteBilinearModule.IsNondegenerate.pairingRestrict_surjective
    (foldedBulk A).toFiniteBilinearModule ((isNondegenerate_foldedBulk A).mpr hA) L (-χ)
  exact ⟨x₀, fun i j ↦ sTransformMatrix_defectMatrix_eq_ite_of_pairing A L χ hx₀ i j⟩
theorem sTransformMatrix_defectMatrix_eq_ite_of_isLagrangian (A : FiniteQuadraticModule.{u})
    [Fintype A] (hA : A.IsNondegenerate) {L : AddSubgroup (foldedBulk A)}
    [DecidablePred (· ∈ L)] (hL : (foldedBulk A).IsLagrangian L) (χ : CharacterModule L) :
    ∃ x₀ : foldedBulk A, ∀ i j : A, sTransformMatrix A (defectMatrix A L χ) i j =
      if (i, j) - x₀ ∈ L then (Nat.card A : ℂ) else 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := sTransformMatrix_defectMatrix_eq_ite A hA L χ
  refine ⟨x₀, fun i j ↦ ?_⟩
  rw [hx₀ i j, natCard_eq_of_isLagrangian_foldedBulk hA hL]
  have heq : ((i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L) ↔ ((i, j) - x₀ ∈ L) := by
    rw [← hL.eq_orthogonalComplement]
  by_cases h1 : (i, j) - x₀ ∈ (foldedBulk A).orthogonalComplement L
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      ite_eq_left_iff.mpr fun h ↦ absurd (heq.mp h1) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd h (mt heq.mpr h1)]
theorem unitarySTransformMatrix_defectMatrix_eq_ite_of_isLagrangian (A : FiniteQuadraticModule.{u})
    [Fintype A] (hA : A.IsNondegenerate) {L : AddSubgroup (foldedBulk A)}
    [DecidablePred (· ∈ L)] (hL : (foldedBulk A).IsLagrangian L) (χ : CharacterModule L) :
    ∃ x₀ : foldedBulk A, ∀ i j : A, unitarySTransformMatrix A (defectMatrix A L χ) i j =
      if (i, j) - x₀ ∈ L then 1 else 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := sTransformMatrix_defectMatrix_eq_ite_of_isLagrangian A hA hL χ
  refine ⟨x₀, fun i j ↦ ?_⟩; rw [unitarySTransformMatrix_apply, hx₀ i j]
  split_ifs
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  · exact mul_zero _

/-- For every `(i, j) : A × A`, some 0-form defect partition matrix has nonzero `(i, j)`-entry
after $S$-transformation. -/
theorem exists_defect_sTransformMatrix_ne_zero (A : FiniteQuadraticModule.{u}) [Fintype A]
    (L : AddSubgroup (foldedBulk A)) (i j : A) :
    ∃ χ : CharacterModule L, sTransformMatrix A (defectMatrix A L χ) i j ≠ 0 := by
  let _ : Fintype (CharacterModule L) := Fintype.ofFinite (CharacterModule L)
  by_contra hall; push Not at hall
  have hzero : (∑ χ : CharacterModule L, sTransformMatrix A (defectMatrix A L χ)) i j = 0 := by
    rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun χ _ ↦ hall χ
  rw [sTransformMatrix_sumDefectMatrices_eq_sum, sTransformMatrix_sumDefectMatrices] at hzero
  exact Nat.cast_ne_zero.mpr Nat.card_pos.ne' hzero
theorem exists_defect_unitarySTransformMatrix_ne_zero (A : FiniteQuadraticModule.{u})
    [Fintype A] (L : AddSubgroup (foldedBulk A)) (i j : A) :
    ∃ χ : CharacterModule L, unitarySTransformMatrix A (defectMatrix A L χ) i j ≠ 0 := by
  obtain ⟨χ, hχ⟩ := exists_defect_sTransformMatrix_ne_zero A L i j
  refine ⟨χ, ?_⟩; rw [unitarySTransformMatrix_apply]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hχ

/-- Explicit formula $\mu(\mathcal{O}_{i, \overline{j}}) = X^{j - i} \circ Z^{L i}$ (Eq. 1145).
-/
theorem foldedCodeEquiv_pair (β : MTCDecomposition) (i j : β.toModule) :
    foldedCodeEquiv β (i, j) = (β.carrierEquiv (j - i), β.applyL i) :=
  foldedCodeEquiv_apply β (i, j)
theorem twistedSectorToPauli_bijective (β : MTCDecomposition) :
    Function.Bijective (fun ij : foldedBulk β.toModule ↦ foldedCodeEquiv β ij) :=
  (foldedCodeEquiv β).bijective

/-- **Full Abelianized Pauli Group Surjectivity (Sec 4.2)**: every element of
`AbelianPauli β.quditDims` arises from a twisted-sector operator `(i, j)` in a nonzero
$S$-transformed 0-form defect matrix `sTransformMatrix β.toModule (defectMatrix β.toModule L χ)`. -/
theorem surjective_foldedCodeEquiv_twistedSectors (β : MTCDecomposition) [Fintype β.toModule]
    (L : AddSubgroup (foldedBulk β.toModule)) (w : AbelianPauli β.quditDims) :
    ∃ (i j : β.toModule) (χ : CharacterModule L),
      sTransformMatrix β.toModule (defectMatrix β.toModule L χ) i j ≠ 0 ∧
        foldedCodeEquiv β (i, j) = w := by
  obtain ⟨⟨i, j⟩, hij⟩ := (twistedSectorToPauli_bijective β).surjective w
  obtain ⟨χ, hχ⟩ := exists_defect_sTransformMatrix_ne_zero β.toModule L i j
  exact ⟨i, j, χ, hχ, hij⟩
theorem surjective_foldedCodeEquiv_twistedSectors_of_isLagrangian (β : MTCDecomposition)
    [Fintype β.toModule] {L : AddSubgroup (foldedBulk β.toModule)}
    (hL : (foldedBulk β.toModule).IsLagrangian L) (w : AbelianPauli β.quditDims) :
    ∃ (i j : β.toModule) (χ : CharacterModule L),
      sTransformMatrix β.toModule (defectMatrix β.toModule L χ) i j = (Nat.card β.toModule : ℂ) ∧
        unitarySTransformMatrix β.toModule (defectMatrix β.toModule L χ) i j = 1 ∧
        foldedCodeEquiv β (i, j) = w := by
  classical
  obtain ⟨⟨i, j⟩, hij⟩ := (twistedSectorToPauli_bijective β).surjective w
  let χ : CharacterModule L := -((foldedBulk β.toModule).pairingRestrict L (i, j))
  have hx₀ : (foldedBulk β.toModule).pairingRestrict L (i, j) = -χ := by simp [χ]
  have hs := sTransformMatrix_defectMatrix_eq_ite_of_pairing β.toModule L χ hx₀ i j
  rw [sub_self, ← hL.eq_orthogonalComplement, natCard_eq_of_isLagrangian_foldedBulk
    β.isNondegenerate hL, ite_eq_left_iff.mpr fun h ↦ absurd L.zero_mem h] at hs
  refine ⟨i, j, χ, hs, ?_, hij⟩
  rw [unitarySTransformMatrix_apply, hs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
theorem surjective_foldedCodeEquiv_twistedSectors_orbifoldSubgroup (β : MTCDecomposition)
    [Fintype β.toModule] (D : HigherGauging β.toModule) (w : AbelianPauli β.quditDims) :
    ∃ (i j : β.toModule) (χ : CharacterModule (orbifoldSubgroup D)),
      sTransformMatrix β.toModule (defectMatrix β.toModule (orbifoldSubgroup D) χ) i j =
        (Nat.card β.toModule : ℂ) ∧
      unitarySTransformMatrix β.toModule (defectMatrix β.toModule (orbifoldSubgroup D) χ) i j = 1 ∧
      foldedCodeEquiv β (i, j) = w :=
  surjective_foldedCodeEquiv_twistedSectors_of_isLagrangian β
    (isLagrangian_orbifoldSubgroup β.isNondegenerate D) w

end Papers.arxiv_2311_13680
