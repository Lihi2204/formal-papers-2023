module

public import Papers.arxiv_2311_03109.EinsteinPCA

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Verification module for *Tensor Golub Kahan based on Einstein product* (`arXiv:2311.03109v1`,
`Tsvds-Einstein_V4.tex`) providing:

1. **Joint intended-domain non-vacuity witness (`Matrix.exists_joint_einsteinLanczos_witness`)**:
   an explicit non-diagonal, Einstein-invertible order-`(2, 2)` tensor
   `A : EinsteinTensor ![2, 2] ![2, 2] ℝ` and unit starting tensor `P₁ : MultiIdx ![2, 2] → ℝ`
   simultaneously satisfying:
   - `¬ IsEinsteinDiag A` and `IsEinsteinInvertible A`;
   - `IsElbNonBreakdown A P₁ 3` (`3`-step unreduced Golub–Kahan Lanczos bidiagonalization with
     `α_0 = 2`, `α_1 = 3`, `α_2 = 4`, `β_0 = β_1 = β_2 = 1`, and `elbBeta A P₁ 2 = 1 ≠ 0`);
   - `IsLanczosFactorization A (elbFactorization A P₁ 3)` and `0 < ritzAlphaInit ...` for Ritz
     compression dimension `k = 1 < 3`, together with the Ritz equations `\eqref{eq Ritz 1}` and
     `\eqref{eq Ritz 2}`, the repaired Ritz normal equation, and vanishing exact-arithmetic
     `globalResNorm` on the `AELB` triplets.
2. **Einstein-PCA color-image database witness (`Matrix.exists_einsteinPCA_database_witness`)**:
   an explicit two-image `2 × 2 × 2` database (`ℓ = 2, p = 2, n = 2, s = 2, k = 1`) with an
   orthonormal feature slice `U`, zero-sum centered training slices, exact nearest-neighbor match
   `pcaMinDist = 0` at `pcaClosestIndex`, and `identificationRate = 100`.
3. **Compiling counterexamples for `README.md#formalization-notes`**:
   - **Erratum 1a (`Matrix.not_exists_einsteinDiag_svd_of_mismatched_modes`)**: concrete tensors
     `C : EinsteinTensor ![2, 3] ![3, 2] ℝ` (`M = N = 2`, all mode sizes `≥ 2`) and
     `C' : EinsteinTensor ![2, 3] ![4] ℝ` (`M = 1 < 2 = N`, all mode sizes `≥ 2`) admitting no
     orthogonal factorization `U *_N S *_M Vᵀ` with `IsEinsteinDiag S`, refuting the unrestricted
     multi-index diagonal core and `∏_{k=1}^M min(I_k, J_k)` singular-value count in Theorem 1
     (lines 203–251 of `arXiv:2311.03109v1`).
   - **Erratum 1b (`Matrix.exists_einsteinSVD_not_all_pos`)**: a nonzero order-`(2, 2)` tensor
     `A : EinsteinTensor ![2, 2] ![2, 2] ℝ` (`M = N = 2`) of Einstein rank `2` whose unique
     singular values are `(50, 25, 0, 0)`, refuting the claim `μ > 0` for all singular values in
     Theorem 1 (line 225 of `arXiv:2311.03109v1`).
   - **Erratum 2 (`Matrix.not_unrepaired_ritz_normal_eq_line446`)**: an explicit order-`(2, 2)`
     example (`A = 2 • einsteinOne ![2, 2]`, unit `P₁`, `m = 1 ≤ 4`, `IsElbNonBreakdown A P₁ 1`)
     where `(Aᵀ *_2 A) *_2 Ṽ_{1,1} = 4 • Ṽ_{1,1}` while the un-squared formula printed on line
     446 of `arXiv:2311.03109v1` evaluates to `2 • Ṽ_{1,1} ≠ 4 • Ṽ_{1,1}`.

## Main declarations

* `Matrix.witnessBidiag4`, `Matrix.witnessTensor22`, `Matrix.witnessStart22`,
  `Matrix.exists_joint_einsteinLanczos_witness`.
* `Matrix.exists_einsteinPCA_database_witness`.
* `Matrix.not_exists_einsteinDiag_svd_of_mismatched_modes`,
  `Matrix.exists_einsteinSVD_not_all_pos`, `Matrix.not_unrepaired_ritz_normal_eq_line446`.

## Source correspondence

Supports the non-vacuity and source-errata verification of `Papers.arxiv_2311_03109` against
`Tsvds-Einstein_V4.tex` (`arXiv:2311.03109v1`).

## Formalization Notes

Provides compiling counterexamples on genuine `EinsteinTensor` carriers for the two mathematical
statement discrepancies documented in `README.md#formalization-notes` (Section 2 Theorem 1,
lines 203–251; Section 3.3 Ritz normal equation, line 446).
-/

@[expose] public section

namespace Papers.arxiv_2311_03109

open Matrix PaperLib.Matrix

/-! ### 1. Joint Intended-Domain Non-Vacuity Witness on Order-`(2, 2)` Einstein Tensors -/

section JointLanczosWitness

/-- Explicit `4 × 4` unreduced upper bidiagonal matrix with diagonal `(2, 3, 4, 5)` and
superdiagonal `(1, 1, 1)`, serving as the column-major flattening of `Matrix.witnessTensor22`. -/
def witnessBidiag4 :
    Matrix (Fin (∏ p, ![2, 2] p)) (Fin (∏ q, ![2, 2] q)) ℝ :=
  Matrix.of fun r c ↦
    if (r : ℕ) = 0 ∧ (c : ℕ) = 0 then 2
    else if (r : ℕ) = 0 ∧ (c : ℕ) = 1 then 1
    else if (r : ℕ) = 1 ∧ (c : ℕ) = 1 then 3
    else if (r : ℕ) = 1 ∧ (c : ℕ) = 2 then 1
    else if (r : ℕ) = 2 ∧ (c : ℕ) = 2 then 4
    else if (r : ℕ) = 2 ∧ (c : ℕ) = 3 then 1
    else if (r : ℕ) = 3 ∧ (c : ℕ) = 3 then 5
    else 0

/-- Definitional expansion of `Matrix.witnessBidiag4`. -/
theorem witnessBidiag4_def :
    witnessBidiag4 =
      Matrix.of fun (r : Fin (∏ p, ![2, 2] p)) (c : Fin (∏ q, ![2, 2] q)) ↦
        if (r : ℕ) = 0 ∧ (c : ℕ) = 0 then (2 : ℝ)
        else if (r : ℕ) = 0 ∧ (c : ℕ) = 1 then 1
        else if (r : ℕ) = 1 ∧ (c : ℕ) = 1 then 3
        else if (r : ℕ) = 1 ∧ (c : ℕ) = 2 then 1
        else if (r : ℕ) = 2 ∧ (c : ℕ) = 2 then 4
        else if (r : ℕ) = 2 ∧ (c : ℕ) = 3 then 1
        else if (r : ℕ) = 3 ∧ (c : ℕ) = 3 then 5
        else 0 := rfl

private noncomputable def witnessBasisVec (k : Fin (∏ q, ![2, 2] q)) : MultiIdx ![2, 2] → ℝ :=
  (colMajorVecEquiv ℝ ![2, 2]).symm (Pi.single k 1)

private lemma sum_fin_prod22 (f : Fin (∏ p, ![2, 2] p) → ℝ) :
    (∑ x, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have h4 : ∏ p, ![2, 2] p = 4 := by decide
  rw [← Equiv.sum_comp (finCongr h4).symm, Fin.sum_univ_four]
  rfl

private lemma frobeniusNorm_witnessBasisVec (k : Fin (∏ q, ![2, 2] q)) :
    frobeniusNorm (witnessBasisVec k) = 1 := by
  have hsq : frobeniusNorm (witnessBasisVec k) ^ 2 = 1 := by
    rw [sq_frobeniusNorm, frobeniusInner_def,
      ← (colMajorEquiv ![2, 2]).symm.sum_comp
        (fun x ↦ witnessBasisVec k x * witnessBasisVec k x)]
    have heval : ∀ r : Fin (∏ q, ![2, 2] q),
        witnessBasisVec k ((colMajorEquiv ![2, 2]).symm r) =
          (Pi.single k (1 : ℝ) : Fin (∏ q, ![2, 2] q) → ℝ) r := by
      intro r
      have hsymm := congrFun (LinearEquiv.apply_symm_apply (colMajorVecEquiv ℝ ![2, 2])
        (Pi.single k (1 : ℝ))) r
      rwa [colMajorVecEquiv_apply] at hsymm
    simp_rw [heval]
    rw [Finset.sum_eq_single k]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  have hnn := frobeniusNorm_nonneg (witnessBasisVec k)
  nlinarith

/-- Concrete non-diagonal invertible order-`(2, 2)` Einstein tensor whose column-major flattening
is `Matrix.witnessBidiag4`. -/
noncomputable def witnessTensor22 : EinsteinTensor ![2, 2] ![2, 2] ℝ :=
  (einsteinMatrixEquiv ℝ ![2, 2] ![2, 2]).symm witnessBidiag4

/-- Definitional expansion of `Matrix.witnessTensor22`. -/
theorem witnessTensor22_def :
    witnessTensor22 = (einsteinMatrixEquiv ℝ ![2, 2] ![2, 2]).symm witnessBidiag4 := rfl

/-- Unit starting tensor `P₁` corresponding to the first standard basis vector under
`colMajorVecEquiv ℝ ![2, 2]`. -/
noncomputable def witnessStart22 : MultiIdx ![2, 2] → ℝ :=
  (colMajorVecEquiv ℝ ![2, 2]).symm (Pi.single ⟨0, by decide⟩ 1)

/-- Definitional expansion of `Matrix.witnessStart22`. -/
theorem witnessStart22_def :
    witnessStart22 = (colMajorVecEquiv ℝ ![2, 2]).symm (Pi.single ⟨0, by decide⟩ 1) := rfl

private lemma witnessStart22_eq : witnessStart22 = witnessBasisVec ⟨0, by decide⟩ := rfl

private lemma einsteinMulVec_witnessTensor22 (k : Fin (∏ q, ![2, 2] q)) :
    einsteinMulVec witnessTensor22 (witnessBasisVec k) =
      (colMajorVecEquiv ℝ ![2, 2]).symm (witnessBidiag4 *ᵥ Pi.single k 1) := by
  apply (colMajorVecEquiv ℝ ![2, 2]).injective
  have hk : colMajorVecEquiv ℝ ![2, 2] (witnessBasisVec k) = Pi.single k 1 :=
    LinearEquiv.apply_symm_apply _ _
  rw [colMajorVecEquiv_einsteinMulVec, witnessTensor22_def, LinearEquiv.apply_symm_apply, hk,
    LinearEquiv.apply_symm_apply]

private lemma einsteinMulVec_transpose_witnessTensor22 (k : Fin (∏ p, ![2, 2] p)) :
    einsteinMulVec (einsteinTranspose witnessTensor22) (witnessBasisVec k) =
      (colMajorVecEquiv ℝ ![2, 2]).symm (witnessBidiag4ᵀ *ᵥ Pi.single k 1) := by
  apply (colMajorVecEquiv ℝ ![2, 2]).injective
  have hk : colMajorVecEquiv ℝ ![2, 2] (witnessBasisVec k) = Pi.single k 1 :=
    LinearEquiv.apply_symm_apply _ _
  rw [colMajorVecEquiv_einsteinMulVec, einsteinMatrixEquiv_einsteinTranspose,
    witnessTensor22_def, LinearEquiv.apply_symm_apply, hk, LinearEquiv.apply_symm_apply]

private lemma witnessBidiag4_mulVec_e0 :
    witnessBidiag4 *ᵥ Pi.single ⟨0, by decide⟩ (1 : ℝ) =
      (2 : ℝ) • Pi.single ⟨0, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witnessBidiag4_mulVec_e1 :
    witnessBidiag4 *ᵥ Pi.single ⟨1, by decide⟩ (1 : ℝ) =
      (1 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + (3 : ℝ) • Pi.single ⟨1, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witnessBidiag4_mulVec_e2 :
    witnessBidiag4 *ᵥ Pi.single ⟨2, by decide⟩ (1 : ℝ) =
      (1 : ℝ) • Pi.single ⟨1, by decide⟩ 1 + (4 : ℝ) • Pi.single ⟨2, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witnessBidiag4_transpose_mulVec_e0 :
    witnessBidiag4ᵀ *ᵥ Pi.single ⟨0, by decide⟩ (1 : ℝ) =
      (2 : ℝ) • Pi.single ⟨0, by decide⟩ 1 + (1 : ℝ) • Pi.single ⟨1, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witnessBidiag4_transpose_mulVec_e1 :
    witnessBidiag4ᵀ *ᵥ Pi.single ⟨1, by decide⟩ (1 : ℝ) =
      (3 : ℝ) • Pi.single ⟨1, by decide⟩ 1 + (1 : ℝ) • Pi.single ⟨2, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witnessBidiag4_transpose_mulVec_e2 :
    witnessBidiag4ᵀ *ᵥ Pi.single ⟨2, by decide⟩ (1 : ℝ) =
      (4 : ℝ) • Pi.single ⟨2, by decide⟩ 1 + (1 : ℝ) • Pi.single ⟨3, by decide⟩ 1 := by
  ext r; rw [Matrix.mulVec, dotProduct, sum_fin_prod22]
  fin_cases r <;> simp [witnessBidiag4, Fin.ext_iff]

private lemma witness_elb_iterates :
    elbAlpha witnessTensor22 witnessStart22 0 = 2 ∧
    elbQ witnessTensor22 witnessStart22 0 = witnessBasisVec ⟨0, by decide⟩ ∧
    elbR witnessTensor22 witnessStart22 0 = witnessBasisVec ⟨1, by decide⟩ ∧
    elbBeta witnessTensor22 witnessStart22 0 = 1 ∧
    elbP witnessTensor22 witnessStart22 1 = witnessBasisVec ⟨1, by decide⟩ ∧
    elbAlpha witnessTensor22 witnessStart22 1 = 3 ∧
    elbQ witnessTensor22 witnessStart22 1 = witnessBasisVec ⟨1, by decide⟩ ∧
    elbR witnessTensor22 witnessStart22 1 = witnessBasisVec ⟨2, by decide⟩ ∧
    elbBeta witnessTensor22 witnessStart22 1 = 1 ∧
    elbP witnessTensor22 witnessStart22 2 = witnessBasisVec ⟨2, by decide⟩ ∧
    elbAlpha witnessTensor22 witnessStart22 2 = 4 ∧
    elbQ witnessTensor22 witnessStart22 2 = witnessBasisVec ⟨2, by decide⟩ ∧
    elbR witnessTensor22 witnessStart22 2 = witnessBasisVec ⟨3, by decide⟩ ∧
    elbBeta witnessTensor22 witnessStart22 2 = 1 := by
  let e0 := witnessBasisVec ⟨0, by decide⟩
  let e1 := witnessBasisVec ⟨1, by decide⟩
  let e2 := witnessBasisVec ⟨2, by decide⟩
  let e3 := witnessBasisVec ⟨3, by decide⟩
  have hAe0 : einsteinMulVec witnessTensor22 e0 = (2 : ℝ) • e0 := by
    rw [einsteinMulVec_witnessTensor22, witnessBidiag4_mulVec_e0, map_smul]; rfl
  have hα0 : elbAlpha witnessTensor22 witnessStart22 0 = 2 := by
    rw [elbAlpha_zero, witnessStart22_eq, hAe0, frobeniusNorm_smul,
      frobeniusNorm_witnessBasisVec]
    norm_num
  have hQ0 : elbQ witnessTensor22 witnessStart22 0 = e0 := by
    rw [elbQ_zero, hα0, witnessStart22_eq, hAe0, smul_smul]
    norm_num
  have hAte0 : einsteinMulVec (einsteinTranspose witnessTensor22) e0 = (2 : ℝ) • e0 + e1 := by
    rw [einsteinMulVec_transpose_witnessTensor22, witnessBidiag4_transpose_mulVec_e0, map_add,
      map_smul, map_smul, one_smul]; rfl
  have hR0 : elbR witnessTensor22 witnessStart22 0 = e1 := by
    rw [elbR_eq, hQ0, hα0, elbP_zero, witnessStart22_eq, hAte0, add_sub_cancel_left]
  have hβ0 : elbBeta witnessTensor22 witnessStart22 0 = 1 := by
    rw [elbBeta_eq, hR0, frobeniusNorm_witnessBasisVec]
  have hP1 : elbP witnessTensor22 witnessStart22 1 = e1 := by
    rw [elbP_succ, hβ0, hR0, inv_one, one_smul]
  have hAe1 : einsteinMulVec witnessTensor22 e1 = e0 + (3 : ℝ) • e1 := by
    rw [einsteinMulVec_witnessTensor22, witnessBidiag4_mulVec_e1, map_add, map_smul, map_smul,
      one_smul]; rfl
  have hα1 : elbAlpha witnessTensor22 witnessStart22 1 = 3 := by
    rw [elbAlpha_succ, hP1, hβ0, hQ0, one_smul, hAe1, add_sub_cancel_left, frobeniusNorm_smul,
      frobeniusNorm_witnessBasisVec]
    norm_num
  have hQ1 : elbQ witnessTensor22 witnessStart22 1 = e1 := by
    rw [elbQ_succ, hα1, hP1, hβ0, hQ0, one_smul, hAe1, add_sub_cancel_left, smul_smul]
    norm_num
  have hAte1 : einsteinMulVec (einsteinTranspose witnessTensor22) e1 = (3 : ℝ) • e1 + e2 := by
    rw [einsteinMulVec_transpose_witnessTensor22, witnessBidiag4_transpose_mulVec_e1, map_add,
      map_smul, map_smul, one_smul]; rfl
  have hR1 : elbR witnessTensor22 witnessStart22 1 = e2 := by
    rw [elbR_eq, hQ1, hα1, hP1, hAte1, add_sub_cancel_left]
  have hβ1 : elbBeta witnessTensor22 witnessStart22 1 = 1 := by
    rw [elbBeta_eq, hR1, frobeniusNorm_witnessBasisVec]
  have hP2 : elbP witnessTensor22 witnessStart22 2 = e2 := by
    rw [elbP_succ, hβ1, hR1, inv_one, one_smul]
  have hAe2 : einsteinMulVec witnessTensor22 e2 = e1 + (4 : ℝ) • e2 := by
    rw [einsteinMulVec_witnessTensor22, witnessBidiag4_mulVec_e2, map_add, map_smul, map_smul,
      one_smul]; rfl
  have hα2 : elbAlpha witnessTensor22 witnessStart22 2 = 4 := by
    rw [elbAlpha_succ, hP2, hβ1, hQ1, one_smul, hAe2, add_sub_cancel_left, frobeniusNorm_smul,
      frobeniusNorm_witnessBasisVec]
    norm_num
  have hQ2 : elbQ witnessTensor22 witnessStart22 2 = e2 := by
    rw [elbQ_succ, hα2, hP2, hβ1, hQ1, one_smul, hAe2, add_sub_cancel_left, smul_smul]
    norm_num
  have hAte2 : einsteinMulVec (einsteinTranspose witnessTensor22) e2 = (4 : ℝ) • e2 + e3 := by
    rw [einsteinMulVec_transpose_witnessTensor22, witnessBidiag4_transpose_mulVec_e2, map_add,
      map_smul, map_smul, one_smul]; rfl
  have hR2 : elbR witnessTensor22 witnessStart22 2 = e3 := by
    rw [elbR_eq, hQ2, hα2, hP2, hAte2, add_sub_cancel_left]
  have hβ2 : elbBeta witnessTensor22 witnessStart22 2 = 1 := by
    rw [elbBeta_eq, hR2, frobeniusNorm_witnessBasisVec]
  exact ⟨hα0, hQ0, hR0, hβ0, hP1, hα1, hQ1, hR1, hβ1, hP2, hα2, hQ2, hR2, hβ2⟩

/-- **Joint Intended-Domain Non-Vacuity Theorem**: `Matrix.witnessTensor22` and
`Matrix.witnessStart22` simultaneously inhabit every hypothesis of `IsElbNonBreakdown` (`m = 3`),
`IsEinsteinInvertible`, `¬ IsEinsteinDiag`, `IsLanczosFactorization`, `ritzAlphaInit_pos_of_elb`
(`k = 1 < 3`), `ritz_eq_ritz1`, `ritz_eq_ritz2`, and `globalResNorm_approx_eq_zero` on a genuine
non-diagonal order-`(2, 2)` tensor. -/
theorem exists_joint_einsteinLanczos_witness :
    let A := witnessTensor22
    let P₁ := witnessStart22
    let F := elbFactorization A P₁ 3
    let D := canonicalFullSVD (elbBidiag A P₁ 3)
    ¬ IsEinsteinDiag A ∧
      IsEinsteinInvertible A ∧
      IsElbNonBreakdown A P₁ 3 ∧
      elbBeta A P₁ 2 = 1 ∧
      IsLanczosFactorization A F ∧
      0 < ritzAlphaInit A F D (by decide : 1 ≤ 3) (by decide : 0 < 3) ∧
      IsLanczosFactorization A
        ⟨ritzInitP F D (by decide : 1 ≤ 3),
          ritzInitQ A F D (by decide : 1 ≤ 3) (by decide : 0 < 3),
          ritzInitMat A F D (by decide : 1 ≤ 3) (by decide : 0 < 3),
          ritzFInit A F D (by decide : 1 ≤ 3) (by decide : 0 < 3)⟩ ∧
      globalResNorm A
        (fun i : Fin 1 ↦ approxSingularVal D (Fin.castLE (by decide : 1 ≤ 3) i))
        (fun i : Fin 1 ↦ approxLeftSingular F.Q D (Fin.castLE (by decide : 1 ≤ 3) i))
        (fun i : Fin 1 ↦ approxRightSingular F.P D (Fin.castLE (by decide : 1 ≤ 3) i)) = 0 := by
  intro A P₁ F D
  have hit := witness_elb_iterates
  have hnot_diag : ¬ IsEinsteinDiag A := by
    intro hdiag
    let i0 : MultiIdx ![2, 2] := (colMajorEquiv ![2, 2]).symm ⟨0, by decide⟩
    let j1 : MultiIdx ![2, 2] := (colMajorEquiv ![2, 2]).symm ⟨1, by decide⟩
    have hij_ne : i0 ≠ j1 := fun h ↦ by
      have := (colMajorEquiv ![2, 2]).symm.injective h
      exact absurd (congrArg Fin.val this) (by decide)
    have hval0 : A i0 j1 = 0 := isEinsteinDiag_iff_eq_zero_of_ne.mp hdiag i0 j1 hij_ne
    have hval1 : A i0 j1 = 1 := by
      have hmat : einsteinMatrixEquiv ℝ ![2, 2] ![2, 2] witnessTensor22 = witnessBidiag4 := by
        rw [witnessTensor22_def, LinearEquiv.apply_symm_apply]
      have hent := congr_fun (congr_fun hmat ⟨0, by decide⟩) ⟨1, by decide⟩
      rw [einsteinMatrixEquiv_apply] at hent
      exact hent.trans (by norm_num [witnessBidiag4])
    linarith
  have hinv : IsEinsteinInvertible A := by
    rw [isEinsteinInvertible_iff_einsteinMatrixEquiv]
    dsimp only [A]
    rw [witnessTensor22_def, LinearEquiv.apply_symm_apply, Matrix.isUnit_iff_isUnit_det]
    have htri : witnessBidiag4.IsUpperTriangular := by
      intro i j hij
      change (j : ℕ) < (i : ℕ) at hij
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | simp [witnessBidiag4]
    rw [Matrix.det_of_isUpperTriangular htri]
    have h4 : ∏ p, ![2, 2] p = 4 := by decide
    have hprod : (∏ i : Fin (∏ p, ![2, 2] p), witnessBidiag4 i i) = 120 := by
      rw [← Equiv.prod_comp (finCongr h4).symm, Fin.prod_univ_four]
      norm_num [witnessBidiag4]
    rw [hprod]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hP1_norm : frobeniusNorm P₁ = 1 := by
    dsimp only [P₁]
    rw [witnessStart22_eq]
    exact frobeniusNorm_witnessBasisVec _
  have hnb : IsElbNonBreakdown A P₁ 3 := by
    refine ⟨by decide, hP1_norm, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · interval_cases j
      · rw [hit.1]; norm_num
      · rw [hit.2.2.2.2.2.1]; norm_num
      · rw [hit.2.2.2.2.2.2.2.2.2.2.1]; norm_num
    · have hj2 : j < 2 := by omega
      interval_cases j
      · rw [hit.2.2.2.1]; norm_num
      · rw [hit.2.2.2.2.2.2.2.2.1]; norm_num
  have hβ2 : elbBeta A P₁ 2 = 1 := hit.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hF : IsLanczosFactorization A F := isLanczosFactorization_elb hnb
  have hD : D.IsFullSVD F.B := isFullSVD_canonicalFullSVD (elbBidiag A P₁ 3)
  have hα_pos : 0 < ritzAlphaInit A F D (by decide : 1 ≤ 3) (by decide : 0 < 3) :=
    ritzAlphaInit_pos_of_elb (by decide : 1 < 3) hnb (by rw [hβ2]; norm_num) hD
  have hβ_res : frobeniusNorm F.res ≠ 0 := by
    dsimp only [F]
    rw [elbFactorization_def, elbRes_def, ← elbBeta_eq, hβ2]
    norm_num
  have hF0 : IsLanczosFactorization A
      ⟨ritzInitP F D (by decide : 1 ≤ 3),
        ritzInitQ A F D (by decide : 1 ≤ 3) (by decide : 0 < 3),
        ritzInitMat A F D (by decide : 1 ≤ 3) (by decide : 0 < 3),
        ritzFInit A F D (by decide : 1 ≤ 3) (by decide : 0 < 3)⟩ := by
    have h2 := ritz_eq_ritz2 hF hD (by decide : 1 ≤ 3) hβ_res hα_pos.ne'
    refine ⟨by decide, isOrthonormalCols_ritzInitP hF hD (by decide : 1 ≤ 3) hβ_res,
      isOrthonormalCols_ritzInitQ hF hD (by decide : 1 ≤ 3) hβ_res hα_pos.ne',
      h2.1, ritz_eq_ritz1 hF hD (by decide : 1 ≤ 3) hα_pos.ne', ?_⟩
    rw [dite_eq_left (by decide : 0 < 2)]
    simpa [Fin.last] using h2.2
  exact ⟨hnot_diag, hinv, hnb, hβ2, hF, hα_pos, hF0,
    globalResNorm_approx_eq_zero hF hD (by decide : 1 ≤ 3)⟩

end JointLanczosWitness

/-! ### 2. Concrete Einstein-PCA Facial-Recognition Database Witness -/

section PCAWitness

/-- Concrete `2 × 2 × 2` two-image database witness (`s = 2`, `k = 1`) for Section 4
(`EinsteinPCA`): exhibits an orthonormal projector slice `U`, distinct reshaped images, zero-sum
centered training slices, exact nearest-neighbor classification (`pcaMinDist = 0` at `i = 0` when
testing `imgs 0`), and `identificationRate 2 2 = 100`. -/
theorem exists_einsteinPCA_database_witness :
    ∃ (imgs : Fin 2 → MultiIdx ![2, 2, 2] → ℝ)
      (U : Fin 1 → MultiIdx ![2 * 2, 2] → ℝ),
      imgs 0 ≠ imgs 1 ∧
      (∀ a b : Fin 1, frobeniusInner (U a) (U b) = if a = b then 1 else 0) ∧
      (∑ i : Fin 2, fun idx ↦ pcaCenteredTraining imgs idx (fun _ ↦ i)) = 0 ∧
      pcaMinDist (by decide : 0 < 2) U imgs (imgs 0) = 0 ∧
      pcaClosestIndex (by decide : 0 < 2) U imgs (imgs 0) = 0 ∧
      identificationRate 2 2 = 100 := by
  let p0 : MultiIdx ![2 * 2, 2] := (colMajorEquiv ![2 * 2, 2]).symm ⟨0, by decide⟩
  let q0 : MultiIdx ![2, 2, 2] := (reshapeImageIdxEquiv 2 2 2).symm p0
  let imgs : Fin 2 → MultiIdx ![2, 2, 2] → ℝ :=
    fun i x ↦ if i = 0 then (if x = q0 then 2 else 0) else 0
  let U : Fin 1 → MultiIdx ![2 * 2, 2] → ℝ :=
    fun _ idx ↦ if idx = p0 then 1 else 0
  have himgs_ne : imgs 0 ≠ imgs 1 := by
    intro h
    have hq := congrFun h q0
    simp [imgs, q0] at hq
  have hU : ∀ a b : Fin 1, frobeniusInner (U a) (U b) = if a = b then 1 else 0 := by
    intro a b
    fin_cases a; fin_cases b
    rw [ite_eq_left rfl, frobeniusInner_def, Finset.sum_eq_single p0]
    · simp [U]
    · intro x _ hx; simp [U, hx]
    · intro hm; exact absurd (Finset.mem_univ p0) hm
  have hresh0 : reshapeImage (imgs 0) = fun idx ↦ if idx = p0 then (2 : ℝ) else 0 := by
    ext idx
    rw [reshapeImage_apply]
    dsimp only [imgs, q0]
    simp [(reshapeImageIdxEquiv 2 2 2).symm.injective.eq_iff]
  have hresh1 : reshapeImage (imgs 1) = 0 := by
    ext idx; simp [reshapeImage_apply, imgs]
  have hmean : pcaMeanImage imgs = fun idx ↦ if idx = p0 then (1 : ℝ) else 0 := by
    ext idx
    rw [pcaMeanImage_def, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, hresh0, hresh1,
      Pi.zero_apply, add_zero, smul_eq_mul]
    by_cases h : idx = p0 <;> simp [h]
  have hproj0 : ∀ r : MultiIdx (fun _ : Fin 1 ↦ 1),
      pcaProjectTest U imgs (imgs 0) r = 1 := by
    intro r
    rw [(pcaProjectTraining_col_eq U imgs (imgs 0) 0 r).1, frobeniusInner_def,
      Finset.sum_eq_single p0]
    · simp [U, hresh0, hmean]; norm_num
    · intro idx _ hidx; simp [U, hidx]
    · intro hm; exact absurd (Finset.mem_univ p0) hm
  have hproj1 : ∀ r : MultiIdx (fun _ : Fin 1 ↦ 1),
      pcaProjectTest U imgs (imgs 1) r = -1 := by
    intro r
    rw [(pcaProjectTraining_col_eq U imgs (imgs 1) 1 r).1, frobeniusInner_def,
      Finset.sum_eq_single p0]
    · simp [U, hresh1, hmean]
    · intro idx _ hidx; simp [U, hidx]
    · intro hm; exact absurd (Finset.mem_univ p0) hm
  have hdist0 : frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ 0)) -
      pcaProjectTest U imgs (imgs 0)) = 0 := by
    have hsub : ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ 0)) -
        pcaProjectTest U imgs (imgs 0)) = 0 := by
      ext r
      rw [Pi.sub_apply, (pcaProjectTraining_col_eq U imgs (imgs 0) 0 r).2, sub_self, Pi.zero_apply]
    rw [hsub, frobeniusNorm_zero]
  have hdist1 : frobeniusNorm ((fun r ↦ pcaProjectTraining U imgs r (fun _ ↦ 1)) -
      pcaProjectTest U imgs (imgs 0)) ≠ 0 := by
    rw [ne_eq, frobeniusNorm_eq_zero]
    intro hzero
    have hr := congrFun hzero (fun _ ↦ 0)
    rw [Pi.sub_apply, (pcaProjectTraining_col_eq U imgs (imgs 1) 1 (fun _ ↦ 0)).2,
      hproj1, hproj0, Pi.zero_apply] at hr
    norm_num at hr
  have hspec := pcaClosestIndex_attains_minDist (by decide : 0 < 2) U imgs (imgs 0)
  have hmin0 : pcaMinDist (by decide : 0 < 2) U imgs (imgs 0) = 0 := by
    have hle := hspec.2 0
    rw [hdist0] at hle
    have hge : 0 ≤ pcaMinDist (by decide : 0 < 2) U imgs (imgs 0) := by
      rw [← hspec.1]; exact frobeniusNorm_nonneg _
    linarith
  have hclosest : pcaClosestIndex (by decide : 0 < 2) U imgs (imgs 0) = 0 := by
    have hatt := hspec.1
    rw [hmin0] at hatt
    generalize pcaClosestIndex (by decide : 0 < 2) U imgs (imgs 0) = idx at hatt
    fin_cases idx
    · rfl
    · exact absurd hatt hdist1
  refine ⟨imgs, U, himgs_ne, hU, sum_pcaCenteredSlice_eq_zero (by decide : 0 < 2) imgs,
    hmin0, hclosest, ?_⟩
  rw [identificationRate_def]
  norm_num

end PCAWitness

/-! ### 3. Compiling Source-Errata Disproofs on Genuine `EinsteinTensor` Carriers -/

section ErrataDisproofs

private lemma einsteinRank_mul_orthogonal_left {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    {U : EinsteinTensor I I ℝ} (hU : IsEinsteinOrthogonal U) (S : EinsteinTensor I J ℝ) :
    einsteinRank (einsteinMul U S) = einsteinRank S := by
  refine le_antisymm (einsteinRank_einsteinMul_le_right U S) ?_
  calc einsteinRank S
      = einsteinRank (einsteinMul (einsteinTranspose U) (einsteinMul U S)) := by
          rw [← einsteinMul_assoc, ((isEinsteinOrthogonal_def U).mp hU).1, einsteinOne_einsteinMul]
    _ ≤ einsteinRank (einsteinMul U S) := einsteinRank_einsteinMul_le_right _ _

private lemma einsteinRank_mul_orthogonal_right {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (S : EinsteinTensor I J ℝ) {V : EinsteinTensor J J ℝ} (hV : IsEinsteinOrthogonal V) :
    einsteinRank (einsteinMul S V) = einsteinRank S := by
  refine le_antisymm (einsteinRank_einsteinMul_le_left S V) ?_
  calc einsteinRank S
      = einsteinRank (einsteinMul (einsteinMul S V) (einsteinTranspose V)) := by
          rw [einsteinMul_assoc, ((isEinsteinOrthogonal_def V).mp hV).2, einsteinMul_einsteinOne]
    _ ≤ einsteinRank (einsteinMul S V) := einsteinRank_einsteinMul_le_left _ _

/-- **Erratum 1a Counterexample (`arXiv:2311.03109v1`, Section 2, Theorem 1 & lines 231–251)**:
under the standing assumption `M ≤ N` and with all mode dimensions `≥ 2`, there exist genuine real
tensors `C : EinsteinTensor ![2, 3] ![3, 2] ℝ` (`M = N = 2`) and
`C' : EinsteinTensor ![2, 3] ![4] ℝ` (`M = 1 < 2 = N`) admitting **no** orthogonal factorization
`A = U *_N S *_M Vᵀ` with a multi-index diagonal core `IsEinsteinDiag S` (nor a dyadic sum of at
most `∏_{k=1}^M min(I_k, J_k)` rank-one terms). -/
theorem not_exists_einsteinDiag_svd_of_mismatched_modes :
    (∃ C : EinsteinTensor ![2, 3] ![3, 2] ℝ,
      ¬ ∃ (U : EinsteinTensor ![2, 3] ![2, 3] ℝ) (S : EinsteinTensor ![2, 3] ![3, 2] ℝ)
          (V : EinsteinTensor ![3, 2] ![3, 2] ℝ),
          IsEinsteinOrthogonal U ∧ IsEinsteinOrthogonal V ∧ IsEinsteinDiag S ∧
            C = einsteinMul (einsteinMul U S) (einsteinTranspose V)) ∧
    (∃ C' : EinsteinTensor ![2, 3] ![4] ℝ,
      ¬ ∃ (U : EinsteinTensor ![2, 3] ![2, 3] ℝ) (S' : EinsteinTensor ![2, 3] ![4] ℝ)
          (V : EinsteinTensor ![4] ![4] ℝ),
          IsEinsteinOrthogonal U ∧ IsEinsteinOrthogonal V ∧ IsEinsteinDiag S' ∧
            C' = einsteinMul (einsteinMul U S') (einsteinTranspose V)) := by
  obtain ⟨⟨C, hC6, hle4⟩, ⟨C', hC4, hle2⟩⟩ := exists_einsteinRank_gt_prod_min_fin_two_three
  refine ⟨⟨C, ?_⟩, ⟨C', ?_⟩⟩
  · rintro ⟨U, S, V, hU, hV, hS, rfl⟩
    rw [einsteinRank_mul_orthogonal_right _ hV.transpose, einsteinRank_mul_orthogonal_left hU S]
      at hC6
    have h4 := hle4 S hS
    omega
  · rintro ⟨U, S', V, hU, hV, hS', rfl⟩
    rw [einsteinRank_mul_orthogonal_right _ hV.transpose, einsteinRank_mul_orthogonal_left hU S']
      at hC4
    have h2 := hle2 S' hS'
    omega

/-- **Erratum 1b Counterexample (`arXiv:2311.03109v1`, Section 2, Theorem 1, line 225)**:
even on matched-dimension square tensors `EinsteinTensor ![2, 2] ![2, 2] ℝ` (`M = N = 2`), a
nonzero tensor `A ≠ 0` need not have strictly positive singular values `μ > 0`: there exists
`A ≠ 0` such that for **every** Einstein SVD `D` of `A`, `¬ ∀ k, 0 < D.s k`. -/
theorem exists_einsteinSVD_not_all_pos :
    ∃ A : EinsteinTensor ![2, 2] ![2, 2] ℝ,
      A ≠ 0 ∧ ∀ D : EinsteinSVD ![2, 2] ![2, 2], D.IsEinsteinSVD A →
        ¬ ∀ k : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)), 0 < D.s k := by
  obtain ⟨A, D₀, hD₀, hrank, hnorm, _⟩ := exists_einsteinSVD_rank_two_fin_two
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, einsteinFrobNorm_zero] at hnorm
    norm_num at hnorm
  refine ⟨A, hA_ne, fun D hD hall ↦ ?_⟩
  have hcard := hD.card_pos_eq_einsteinRank
  have huniv : (Finset.univ.filter fun k : Fin (min (∏ p, ![2, 2] p) (∏ q, ![2, 2] q)) ↦
      0 < D.s k) = Finset.univ := by
    ext k; simp [hall k]
  rw [huniv, Finset.card_univ, Fintype.card_fin, hrank] at hcard
  exact absurd hcard (by decide)

/-- **Erratum 2 Counterexample (`arXiv:2311.03109v1`, Section 3.3, unnumbered Ritz equation on
line 446)**: for `A = (2 : ℝ) • einsteinOne ![2, 2]` on `EinsteinTensor ![2, 2] ![2, 2] ℝ`, unit
starting tensor `P₁ = witnessStart22`, and `m = 1 ≤ 4`, `IsElbNonBreakdown A P₁ 1` holds and
`(Aᵀ *_2 A) *_2 Ṽ_{1,1} = 4 • Ṽ_{1,1}`, whereas the un-squared right-hand side printed on line
446 (`s̃_{1,1} • Ṽ_{1,1} + s̃_{1,1} • ((R_1 ∘ e_1) ×_3 u_1^T)`) equals
`2 • Ṽ_{1,1} ≠ 4 • Ṽ_{1,1}`. -/
theorem not_unrepaired_ritz_normal_eq_line446 :
    let A : EinsteinTensor ![2, 2] ![2, 2] ℝ := (2 : ℝ) • einsteinOne ![2, 2]
    let P₁ : MultiIdx ![2, 2] → ℝ := witnessStart22
    let P := elbPMat A P₁ 1
    let B := elbBidiag A P₁ 1
    let R := elbRes A P₁ 1
    let D := canonicalFullSVD B
    let i₀ : Fin 1 := 0
    let uCol : Fin 1 → ℝ := fun r ↦ D.U r i₀
    let e₁ : Fin 1 → ℝ := Pi.single 0 1
    IsElbNonBreakdown A P₁ 1 ∧
      einsteinMulVec (einsteinMul (einsteinTranspose A) A) (approxRightSingular P D i₀) ≠
        approxSingularVal D i₀ • approxRightSingular P D i₀ +
          approxSingularVal D i₀ •
            tensorStackSlice
              (modeProdLast (Matrix.replicateRow (Fin 1) uCol) (tensorVecOuter R e₁)) 0 := by
  intro A P₁ P B R D i₀ uCol e₁
  have hP1_norm : frobeniusNorm P₁ = 1 := by
    dsimp only [P₁]
    rw [witnessStart22_eq]
    exact frobeniusNorm_witnessBasisVec _
  have hAP1 : einsteinMulVec A P₁ = (2 : ℝ) • P₁ := by
    dsimp only [A]
    rw [smul_einsteinMulVec, einsteinMulVec_einsteinOne]
  have hα0 : elbAlpha A P₁ 0 = 2 := by
    rw [elbAlpha_zero, hAP1, frobeniusNorm_smul, hP1_norm]
    norm_num
  have hQ0 : elbQ A P₁ 0 = P₁ := by
    rw [elbQ_zero, hα0, hAP1, smul_smul]
    norm_num
  have hAt : einsteinTranspose A = A := by
    dsimp only [A]
    rw [einsteinTranspose_smul, einsteinTranspose_einsteinOne]
  have hR0 : R = 0 := by
    dsimp only [R]
    rw [elbRes_def, Nat.sub_self, elbR_eq, hAt, hQ0, hα0, elbP_zero, hAP1, sub_self]
  have hnb : IsElbNonBreakdown A P₁ 1 := by
    refine ⟨by decide, hP1_norm, fun j hj ↦ ?_, fun j hj ↦ by omega⟩
    have hj0 : j = 0 := by omega
    subst hj0; rw [hα0]; norm_num
  refine ⟨hnb, ?_⟩
  have hD : D.IsFullSVD B := isFullSVD_canonicalFullSVD B
  have hV_norm : frobeniusNorm (approxRightSingular P D i₀) = 1 := by
    have h1 := frobeniusInner_approxRightSingular (isOrthonormalCols_elbPMat hnb) hD i₀ i₀
    rw [ite_eq_left rfl, ← sq_frobeniusNorm] at h1
    have hnn := frobeniusNorm_nonneg (approxRightSingular P D i₀)
    nlinarith
  have hV_ne : approxRightSingular P D i₀ ≠ 0 := by
    intro h0; rw [h0, frobeniusNorm_zero] at hV_norm; norm_num at hV_norm
  have hs_eq : approxSingularVal D i₀ = 2 := by
    have hrel := einsteinMulVec_approxRightSingular_eq (elb_eq_lb1 hnb).1 hD i₀
    have hnormL : frobeniusNorm (einsteinMulVec A (approxRightSingular P D i₀)) = 2 := by
      dsimp only [A]
      rw [smul_einsteinMulVec, einsteinMulVec_einsteinOne, frobeniusNorm_smul, hV_norm]
      norm_num
    have hnormR :
        frobeniusNorm (approxSingularVal D i₀ • approxLeftSingular (elbQMat A P₁ 1) D i₀) =
          approxSingularVal D i₀ := by
      have hU_norm : frobeniusNorm (approxLeftSingular (elbQMat A P₁ 1) D i₀) = 1 := by
        have h1 := frobeniusInner_approxLeftSingular (isOrthonormalCols_elbQMat hnb) hD i₀ i₀
        rw [ite_eq_left rfl, ← sq_frobeniusNorm] at h1
        have hnn := frobeniusNorm_nonneg (approxLeftSingular (elbQMat A P₁ 1) D i₀)
        nlinarith
      have hs_nn : 0 ≤ approxSingularVal D i₀ := hD.2.2.1 _
      rw [frobeniusNorm_smul, hU_norm, mul_one, abs_of_nonneg hs_nn]
    have hcomb : frobeniusNorm (einsteinMulVec A (approxRightSingular P D i₀)) =
        approxSingularVal D i₀ := by
      change frobeniusNorm (einsteinMulVec A (approxRightSingular (elbPMat A P₁ 1) D i₀)) = _
      rw [hrel, hnormR]
    linarith
  have hlhs : einsteinMulVec (einsteinMul (einsteinTranspose A) A) (approxRightSingular P D i₀) =
      (4 : ℝ) • approxRightSingular P D i₀ := by
    rw [hAt]
    dsimp only [A]
    rw [einsteinMulVec_einsteinMul, smul_einsteinMulVec, smul_einsteinMulVec,
      einsteinMulVec_einsteinOne, smul_smul]
    norm_num
  have hrem0 : tensorStackSlice
      (modeProdLast (Matrix.replicateRow (Fin 1) uCol) (tensorVecOuter R e₁)) 0 = 0 := by
    rw [tensorStackSlice_modeProdLast_tensorVecOuter_single, hR0, smul_zero]
  intro heq
  rw [hlhs, hs_eq, hrem0, smul_zero, add_zero] at heq
  have hsub : ((4 : ℝ) - 2) • approxRightSingular P D i₀ = 0 := by
    rw [sub_smul, heq, sub_self]
  exact hV_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

end ErrataDisproofs

end Papers.arxiv_2311_03109
