module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04092.SSSLanczos

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# MRS^3 Least-Squares Reduction and Two-Term Short Recurrences

This module formalizes the least-squares reduction and short-recurrence update derivation of
Section 3.2 of R. Idema and C. Vuik, *A comparison of Krylov
methods for Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`): the Givens-rotated right-hand
side `\tilde{\mathbf{v}}_j`, its least-squares upper-triangular reduction
`U_j \boldsymbol{\xi}_j = \mathbf{v}_j`, and the two-term short-recurrence matrix `W_j` solving
`W_j U_j = Q_j`.

## Main declarations

- **Rotated right-hand side & least-squares reduction**: `mrs3RotatedRhs`, `mrs3RhsTop`,
  `mrs3ResScalar`, `mrs3StepMu`, incremental Givens updates (`mrs3RotatedRhs_succ_castSucc`,
  `mrs3RotatedRhs_succ_last_castSucc`, `mrs3ResScalar_succ`), `mrs3ResScalar_nonpos`,
  `norm_linearResidual_lanczosMatQ_eq`, `norm_sq_rotatedRitz_sub_mrs3RotatedRhs`,
  `isUnit_upperBandU_of_hZ_succ`, and minimal-residual characterization
  `isLeastSquaresSol_upperBandU_mrs3RhsTop`.
- **Two-term short recurrence `W_j` & solution update**: `mrs3VecW`, `mrs3MatW`,
  `mrs3MatW_mul_upperBandU_eq`, uniqueness `eq_mrs3MatW_of_mul_upperBandU_eq`, and
  `sum_mrs3StepMu_smul_mrs3VecW_eq`.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`, Section 3.2):
- `\eqref{eq:q1}`--`\eqref{eq:minres_system}`: `norm_linearResidual_lanczosMatQ_eq`.
- `\eqref{eq:rhs_rotated}`--`\eqref{eq:minres_res}`: `mrs3RotatedRhs`, `mrs3RhsTop`,
  `mrs3ResScalar`, `mrs3StepMu`, `mrs3ResScalar_nonpos`,
  `norm_sq_rotatedRitz_sub_mrs3RotatedRhs`, `isUnit_upperBandU_of_hZ_succ`,
  `isLeastSquaresSol_upperBandU_mrs3RhsTop`.
- `\eqref{eq:w_implicit}`--`\eqref{x_solution}`: `mrs3VecW`, `mrs3MatW`,
  `mrs3MatW_mul_upperBandU_eq`, `eq_mrs3MatW_of_mul_upperBandU_eq`,
  `sum_mrs3StepMu_smul_mrs3VecW_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2304_04092

/-! ### 1. Rotated Right-Hand Side and Least-Squares Reduction -/

section RotatedRhs

private lemma toEuclideanLin_single_zero {I : Type*} {m : ℕ} (M : Matrix I (Fin (m + 1)) ℝ) :
    M.toEuclideanLin (EuclideanSpace.single 0 1) = WithLp.toLp 2 (fun i ↦ M i 0) := by
  apply WithLp.ofLp_injective 2; ext i
  simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]

private lemma inv_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma givensChain_castSucc_mulVec_lastCases_zero (α : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    ∀ m ≤ j, ∀ (v : Fin (j + 1) → ℝ),
      (∀ r : Fin (j + 1),
        (givensChain (j + 2) α β m *ᵥ Fin.lastCases 0 v) r.castSucc =
          (givensChain (j + 1) α β m *ᵥ v) r) ∧
      (givensChain (j + 2) α β m *ᵥ Fin.lastCases 0 v) (Fin.last (j + 1)) = 0
  | 0, _, v => by
    simp only [givensChain_zero, Matrix.one_mulVec]
    exact ⟨fun r ↦ by simp, by simp⟩
  | m + 1, hm, v => by
    obtain ⟨ih_cast, ih_last⟩ :=
      givensChain_castSucc_mulVec_lastCases_zero α β j m (Nat.le_of_succ_le hm) v
    have hm1 : m + 1 < j + 1 := by omega
    have hm2 : m + 1 < j + 2 := by omega
    rw [givensChain_succ (j + 2) α β m, givensChain_succ (j + 1) α β m]
    split_ifs
    simp only [← Matrix.mulVec_mulVec]
    set w' := givensChain (j + 2) α β m *ᵥ Fin.lastCases 0 v
    set w := givensChain (j + 1) α β m *ᵥ v
    have hw_m : w' ⟨m, by omega⟩ = w ⟨m, by omega⟩ := ih_cast ⟨m, by omega⟩
    have hw_m1 : w' ⟨m + 1, hm2⟩ = w ⟨m + 1, hm1⟩ := ih_cast ⟨m + 1, hm1⟩
    refine ⟨fun r ↦ ?_, ?_⟩
    · by_cases hrm : (r : ℕ) = m
      · have hr1 : r = ⟨m, by omega⟩ := Fin.ext hrm
        have hcast : r.castSucc = ⟨m, by omega⟩ := Fin.ext (by simpa using hrm)
        rw [hcast, givensStepMat_mulVec_fst, hr1, givensStepMat_mulVec_fst, hw_m, hw_m1]
      · by_cases hrm1 : (r : ℕ) = m + 1
        · have hr1 : r = ⟨m + 1, hm1⟩ := Fin.ext hrm1
          have hcast : r.castSucc = ⟨m + 1, hm2⟩ := Fin.ext (by simpa using hrm1)
          rw [hcast, givensStepMat_mulVec_snd, hr1, givensStepMat_mulVec_snd, hw_m, hw_m1]
        · rw [givensStepMat_mulVec_of_ne (j + 2) α β hm2 w' (by simp [hrm]) (by simp [hrm1]),
            givensStepMat_mulVec_of_ne (j + 1) α β hm1 w hrm hrm1, ih_cast r]
    · rw [givensStepMat_mulVec_of_ne (j + 2) α β hm2 w' (by simp; omega) (by simp; omega), ih_last]

/-- Rotated right-hand side vector `\tilde{\mathbf{v}}_j = -G_j \cdots G_1 (\rho_0 \mathbf{e}_0)`
in `EuclideanSpace ℝ (Fin (j + 1))`. -/
def mrs3RotatedRhs (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin (j + 1)) :=
  (givensChain (j + 1) α β j).toEuclideanLin (EuclideanSpace.single 0 (-ρ₀))

/-- Definitional expansion of `mrs3RotatedRhs`. -/
theorem mrs3RotatedRhs_def (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    mrs3RotatedRhs α β ρ₀ j =
      (givensChain (j + 1) α β j).toEuclideanLin (EuclideanSpace.single 0 (-ρ₀)) := by rfl

/-- Leading `j` entries `\mathbf{v}_j : EuclideanSpace ℝ (Fin j)` of `mrs3RotatedRhs`. -/
def mrs3RhsTop (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin j) :=
  WithLp.toLp 2 (fun c : Fin j ↦ (mrs3RotatedRhs α β ρ₀ j).ofLp c.castSucc)

/-- Definitional expansion of `mrs3RhsTop`. -/
theorem mrs3RhsTop_def (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    mrs3RhsTop α β ρ₀ j =
      WithLp.toLp 2 (fun c : Fin j ↦ (mrs3RotatedRhs α β ρ₀ j).ofLp c.castSucc) := by rfl

/-- Entrywise evaluation of `mrs3RhsTop`. -/
@[simp, grind =]
theorem mrs3RhsTop_apply (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) (c : Fin j) :
    (mrs3RhsTop α β ρ₀ j).ofLp c = (mrs3RotatedRhs α β ρ₀ j).ofLp c.castSucc := by rfl

/-- Residual scalar `\varepsilon_j` at the bottom entry `Fin.last j` of `mrs3RotatedRhs`. -/
def mrs3ResScalar (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) : ℝ :=
  (mrs3RotatedRhs α β ρ₀ j).ofLp (Fin.last j)

/-- Definitional expansion of `mrs3ResScalar`. -/
theorem mrs3ResScalar_def (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    mrs3ResScalar α β ρ₀ j = (mrs3RotatedRhs α β ρ₀ j).ofLp (Fin.last j) := by rfl

/-- 1-based step-size scalar `\mu_k` appended to `\mathbf{v}_k`: `\mu_0 = 0` and
`\mu_{j+1} = c_{j+1} \varepsilon_j`. -/
def mrs3StepMu (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => givensCosSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j

/-- Definitional expansion of `mrs3StepMu`. -/
theorem mrs3StepMu_def (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) :
    mrs3StepMu α β ρ₀ = fun k ↦ match k with
      | 0 => 0
      | j + 1 => givensCosSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j := by
  funext k; cases k <;> rfl

@[simp, grind =]
theorem mrs3StepMu_zero (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) : mrs3StepMu α β ρ₀ 0 = 0 := by rfl

@[simp, grind =]
theorem mrs3StepMu_succ (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    mrs3StepMu α β ρ₀ (j + 1) = givensCosSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j := by rfl

/-- Initial residual scalar `\varepsilon_0 = -\rho_0`. -/
@[simp, grind =]
theorem mrs3ResScalar_zero (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) :
    mrs3ResScalar α β ρ₀ 0 = -ρ₀ := by
  rw [mrs3ResScalar_def, mrs3RotatedRhs_def, givensChain_zero]
  simp [toEuclideanLin, toLpLin_one, EuclideanSpace.single]

private lemma mrs3RotatedRhs_ofLp_eq_mulVec (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    (mrs3RotatedRhs α β ρ₀ j).ofLp =
      givensChain (j + 1) α β j *ᵥ (-ρ₀ • Pi.single 0 1) := by
  ext r
  rw [mrs3RotatedRhs_def]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, EuclideanSpace.single,
    PiLp.ofLp_single, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

private lemma single_zero_eq_lastCases_zero (ρ₀ : ℝ) (j : ℕ) :
    (-ρ₀ • Pi.single (0 : Fin (j + 2)) (1 : ℝ)) =
      Fin.lastCases 0 (-ρ₀ • Pi.single (0 : Fin (j + 1)) (1 : ℝ)) := by
  ext r
  cases r using Fin.lastCases with
  | last =>
    have hne : (Fin.last (j + 1) : Fin (j + 2)) ≠ 0 := Fin.ne_of_gt Fin.last_pos
    simp [hne]
  | cast i =>
    rw [Fin.lastCases_castSucc]
    by_cases hi : i = 0
    · subst hi; simp
    · have hne : i.castSucc ≠ 0 := fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hi, hne]

private lemma mrs3RotatedRhs_succ_mulVec (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    (mrs3RotatedRhs α β ρ₀ (j + 1)).ofLp =
      givensStepMat (j + 2) α β j (by omega) *ᵥ
        Fin.lastCases 0 (mrs3RotatedRhs α β ρ₀ j).ofLp := by
  have hchain := givensChain_castSucc_mulVec_lastCases_zero α β j j le_rfl
    (-ρ₀ • Pi.single (0 : Fin (j + 1)) (1 : ℝ))
  have hlast_eq : givensChain (j + 2) α β j *ᵥ
      Fin.lastCases 0 (-ρ₀ • Pi.single (0 : Fin (j + 1)) (1 : ℝ)) =
      Fin.lastCases 0 (mrs3RotatedRhs α β ρ₀ j).ofLp := by
    ext r
    cases r using Fin.lastCases with
    | last => rw [hchain.2, Fin.lastCases_last]
    | cast i =>
      rw [Fin.lastCases_castSucc, mrs3RotatedRhs_ofLp_eq_mulVec]
      exact hchain.1 i
  rw [mrs3RotatedRhs_ofLp_eq_mulVec, single_zero_eq_lastCases_zero, givensChain_succ (j + 2) α β j]
  split_ifs with hlt
  · rw [← Matrix.mulVec_mulVec, hlast_eq]
  · exact absurd (Nat.lt_succ_self _) hlt

/-- Incremental preservation of the top `j` entries of `mrs3RotatedRhs` from step `j` to `j + 1`. -/
theorem mrs3RotatedRhs_succ_castSucc (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) (c : Fin j) :
    (mrs3RotatedRhs α β ρ₀ (j + 1)).ofLp c.castSucc.castSucc =
      (mrs3RotatedRhs α β ρ₀ j).ofLp c.castSucc := by
  rw [mrs3RotatedRhs_succ_mulVec,
    givensStepMat_mulVec_of_ne (j + 2) α β (by omega) _ (by simp; omega) (by simp; omega),
    Fin.lastCases_castSucc]

/-- Incremental formula for entry `j` of `mrs3RotatedRhs` at step `j + 1` (`\mu_{j+1}`). -/
theorem mrs3RotatedRhs_succ_last_castSucc (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    (mrs3RotatedRhs α β ρ₀ (j + 1)).ofLp (Fin.last j).castSucc =
      givensCosSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j := by
  have hidx : (Fin.last j).castSucc = (⟨j, by omega⟩ : Fin (j + 2)) := Fin.ext (by simp)
  have hlast : (⟨j + 1, by omega⟩ : Fin (j + 2)) = Fin.last (j + 1) := Fin.ext (by simp)
  rw [mrs3RotatedRhs_succ_mulVec, hidx, givensStepMat_mulVec_fst, ← hidx, Fin.lastCases_castSucc,
    hlast, Fin.lastCases_last, mrs3ResScalar_def, mul_zero, add_zero]

/-- Incremental formula for the bottom entry `Fin.last (j + 1)` of `mrs3RotatedRhs`
(`\varepsilon_{j+1}`). -/
theorem mrs3RotatedRhs_succ_last (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    (mrs3RotatedRhs α β ρ₀ (j + 1)).ofLp (Fin.last (j + 1)) =
      -givensSinSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j := by
  have hidx : (Fin.last j).castSucc = (⟨j, by omega⟩ : Fin (j + 2)) := Fin.ext (by simp)
  have hlast : Fin.last (j + 1) = (⟨j + 1, by omega⟩ : Fin (j + 2)) := Fin.ext (by simp)
  rw [mrs3RotatedRhs_succ_mulVec, hlast, givensStepMat_mulVec_snd, ← hidx, Fin.lastCases_castSucc,
    ← hlast, Fin.lastCases_last, mrs3ResScalar_def, mul_zero, add_zero]

/-- Recurrence `\varepsilon_{j+1} = -s_{j+1} \varepsilon_j`. -/
@[simp, grind =]
theorem mrs3ResScalar_succ (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    mrs3ResScalar α β ρ₀ (j + 1) = -givensSinSeq α β (j + 1) * mrs3ResScalar α β ρ₀ j :=
  mrs3RotatedRhs_succ_last α β ρ₀ j

/-- Prefix preservation for `mrs3RhsTop`. -/
theorem mrs3RhsTop_succ_castSucc (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) (c : Fin j) :
    (mrs3RhsTop α β ρ₀ (j + 1)).ofLp c.castSucc = (mrs3RhsTop α β ρ₀ j).ofLp c :=
  mrs3RotatedRhs_succ_castSucc α β ρ₀ j c

/-- Final coordinate of `mrs3RhsTop` at step `j + 1` equals `\mu_{j+1}`. -/
theorem mrs3RhsTop_succ_last (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ) :
    (mrs3RhsTop α β ρ₀ (j + 1)).ofLp (Fin.last j) = mrs3StepMu α β ρ₀ (j + 1) := by
  rw [mrs3RhsTop_apply, mrs3RotatedRhs_succ_last_castSucc, mrs3StepMu_succ]

/-- Every coordinate `c : Fin j` of `mrs3RhsTop α β ρ₀ j` equals `\mu_{c+1}`. -/
theorem mrs3RhsTop_eq_stepMu (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) :
    ∀ (j : ℕ) (c : Fin j), (mrs3RhsTop α β ρ₀ j).ofLp c = mrs3StepMu α β ρ₀ ((c : ℕ) + 1)
  | 0, c => Fin.elim0 c
  | j + 1, c => by
    cases c using Fin.lastCases with
    | last => rw [mrs3RhsTop_succ_last, Fin.val_last]
    | cast i =>
      rw [mrs3RhsTop_succ_castSucc, mrs3RhsTop_eq_stepMu α β ρ₀ j i, Fin.val_castSucc]

/-- Sign property of the rotated residual scalar: `\varepsilon_j \le 0` whenever `0 \le \rho_0`
and `0 \le \beta_k` for `2 \le k \le j + 1`. -/
theorem mrs3ResScalar_nonpos (α : ℝ) (β : ℕ → ℝ) {ρ₀ : ℝ} (hρ : 0 ≤ ρ₀) :
    ∀ j : ℕ, (∀ k, 2 ≤ k → k ≤ j + 1 → 0 ≤ β k) → mrs3ResScalar α β ρ₀ j ≤ 0
  | 0, _ => by rw [mrs3ResScalar_zero]; linarith
  | j + 1, hβ => by
    have hprev := mrs3ResScalar_nonpos α β hρ j (fun k hk1 hk2 ↦ hβ k hk1 (by omega))
    have hsin_nonneg : 0 ≤ -givensSinSeq α β (j + 1) := by
      rw [givensSinSeq_def]; split_ifs
      · simp
      · rw [show (j + 1 + 1 : ℕ) = j + 2 from rfl, neg_div, neg_neg]
        exact div_nonneg (hβ (j + 2) (by omega) (by omega)) (Real.sqrt_nonneg _)
    rw [mrs3ResScalar_succ]
    exact mul_nonpos_of_nonneg_of_nonpos hsin_nonneg hprev

/-- Nonvanishing of `\varepsilon_j` prior to breakdown: if `\rho_0 \ne 0`, `\beta_k \ne 0` for
`2 \le k \le j + 1`, and `Z_k \ne 0` for `2 \le k \le j + 1`, then `\varepsilon_j \ne 0`. -/
theorem mrs3ResScalar_ne_zero (α : ℝ) (β : ℕ → ℝ) {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) :
    ∀ j : ℕ, (∀ k, 2 ≤ k → k ≤ j + 1 → β k ≠ 0) →
      (∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α β k ≠ 0) → mrs3ResScalar α β ρ₀ j ≠ 0
  | 0, _, _ => by rw [mrs3ResScalar_zero]; exact neg_ne_zero.mpr hρ
  | j + 1, hβ, hZ => by
    have hprev := mrs3ResScalar_ne_zero α β hρ j (fun k hk1 hk2 ↦ hβ k hk1 (by omega))
      (fun k hk1 hk2 ↦ hZ k hk1 (by omega))
    have hsin : -givensSinSeq α β (j + 1) ≠ 0 := by
      rw [givensSinSeq_def]
      have hz := hZ (j + 2) (by omega) (by omega)
      have hbk := hβ (j + 2) (by omega) (by omega)
      rw [show (j + 1 + 1 : ℕ) = j + 2 from rfl]
      split_ifs with hz0
      · exact absurd hz0 hz
      · rw [neg_div, neg_neg]
        exact div_ne_zero hbk
          (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (ZSeq_nonneg α β _) hz.symm))
    rw [mrs3ResScalar_succ]
    exact mul_ne_zero hsin hprev

/-- When `\beta_{j+2} = 0` (`j` step corresponds to 1-based step `j + 1`), `mrs3ResScalar` vanishes
at step `j + 1`. -/
theorem mrs3ResScalar_succ_eq_zero_of_beta_eq_zero (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) {j : ℕ}
    (hb : β (j + 2) = 0) : mrs3ResScalar α β ρ₀ (j + 1) = 0 := by
  have hsin : givensSinSeq α β (j + 1) = 0 := by rw [givensSinSeq_def]; split_ifs <;> simp [hb]
  rw [mrs3ResScalar_succ, hsin, neg_zero, zero_mul]

section LeastSquaresReduction

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma linearResidual_lanczosMatQ_vec_eq (α : ℝ) (S : Matrix I I ℝ)
    (b x₀ : EuclideanSpace ℝ I) (j : ℕ) (ξ : EuclideanSpace ℝ (Fin j)) :
    let r₀ := b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀
    let β := lanczosBeta S r₀
    (α • (1 : Matrix I I ℝ) + S).linearResidual b (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ) =
      (lanczosMatQ S r₀ (j + 1)).toEuclideanLin
        ((-‖r₀‖) • EuclideanSpace.single 0 1 - (extendedRitz α β j).toEuclideanLin ξ) := by
  intro r₀ β
  have hr₀ : r₀ = (-‖r₀‖) • (lanczosMatQ S r₀ (j + 1)).toEuclideanLin
      (EuclideanSpace.single 0 1) := by
    rw [toEuclideanLin_single_zero]
    have hq1 : WithLp.toLp 2 (fun i ↦ lanczosMatQ S r₀ (j + 1) i 0) = lanczosQ S r₀ 1 := by
      apply WithLp.ofLp_injective 2; ext i; rfl
    rw [hq1, neg_smul, ← lanczosBeta_one S r₀, lanczosQ_smul_beta, lanczosP_one]
  have hmul : (α • (1 : Matrix I I ℝ) + S).toEuclideanLin
      ((lanczosMatQ S r₀ j).toEuclideanLin ξ) =
      (lanczosMatQ S r₀ (j + 1)).toEuclideanLin ((extendedRitz α β j).toEuclideanLin ξ) := by
    have hcomp : ((α • (1 : Matrix I I ℝ) + S) * lanczosMatQ S r₀ j).toEuclideanLin ξ =
        (lanczosMatQ S r₀ (j + 1) * extendedRitz α β j).toEuclideanLin ξ := by
      rw [mul_lanczosMatQ_eq α S r₀ j]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  calc (α • (1 : Matrix I I ℝ) + S).linearResidual b
        (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)
      = r₀ - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin
          ((lanczosMatQ S r₀ j).toEuclideanLin ξ) := by
        rw [Matrix.linearResidual_def, map_add, sub_add_eq_sub_sub]
    _ = (-‖r₀‖) • (lanczosMatQ S r₀ (j + 1)).toEuclideanLin (EuclideanSpace.single 0 1) -
          (lanczosMatQ S r₀ (j + 1)).toEuclideanLin ((extendedRitz α β j).toEuclideanLin ξ) := by
        rw [hmul]; conv_lhs => lhs; rw [hr₀]
    _ = (lanczosMatQ S r₀ (j + 1)).toEuclideanLin
          ((-‖r₀‖) • EuclideanSpace.single 0 1 - (extendedRitz α β j).toEuclideanLin ξ) := by
        rw [map_sub, map_smul]

/-- Exact least-squares residual reduction for shifted skew-symmetric Lanczos (`\beta_k \ne 0` for
`1 \le k \le j`):
`‖b - A (x₀ + Q_j \xi)‖ = ‖\tilde{T}_j \xi + ‖r₀‖ e₀‖ = ‖\tilde{U}_j \xi - \tilde{v}_j‖`.
Valid both before breakdown (`\beta_{j+1} \ne 0`, via `isRectArnoldi_lanczosMatQ`) and at happy
breakdown (`\beta_{j+1} = 0`). -/
theorem norm_linearResidual_lanczosMatQ_eq (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta S (b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀)
      k ≠ 0) (ξ : EuclideanSpace ℝ (Fin j)) :
    let A := α • (1 : Matrix I I ℝ) + S
    let r₀ := b - A.toEuclideanLin x₀
    let β := lanczosBeta S r₀
    ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖ =
        ‖(extendedRitz α β j).toEuclideanLin ξ + ‖r₀‖ • EuclideanSpace.single 0 1‖ ∧
      ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖ =
        ‖(rotatedRitz α β j).toEuclideanLin ξ - mrs3RotatedRhs α β ‖r₀‖ j‖ := by
  intro A r₀ β
  have hres₀ : b - A.toEuclideanLin x₀ =
      (-‖r₀‖) • (lanczosMatQ S r₀ (j + 1)).toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [toEuclideanLin_single_zero]
    have hq1 : WithLp.toLp 2 (fun i ↦ lanczosMatQ S r₀ (j + 1) i 0) = lanczosQ S r₀ 1 := by
      apply WithLp.ofLp_injective 2; ext i; rfl
    rw [hq1, neg_smul, ← lanczosBeta_one S r₀, lanczosQ_smul_beta, lanczosP_one]
  have hnorm_ritz :
      ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖ =
        ‖(extendedRitz α β j).toEuclideanLin ξ + ‖r₀‖ • EuclideanSpace.single 0 1‖ := by
    set w := (-‖r₀‖) • EuclideanSpace.single (0 : Fin (j + 1)) (1 : ℝ) -
      (extendedRitz α β j).toEuclideanLin ξ
    have hneg : -(‖r₀‖ • EuclideanSpace.single (0 : Fin (j + 1)) (1 : ℝ) +
        (extendedRitz α β j).toEuclideanLin ξ) = w := by simp only [w, neg_smul]; abel
    by_cases hβlast : β (j + 1) = 0
    · rw [← Matrix.linearResidual_def, linearResidual_lanczosMatQ_vec_eq]
      have hw_last : w.ofLp (Fin.last j) = 0 := by
        cases j with
        | zero =>
          have hr0 : ‖r₀‖ = 0 := by simpa [β, lanczosBeta_one] using hβlast
          simp [w, hr0]
        | succ m =>
          have h0 : Fin.last (m + 1) ≠ 0 := by simp [Fin.ext_iff]
          simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
            PiLp.ofLp_single, Pi.single_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
          split_ifs with heq
          · exact False.elim (h0 heq)
          · rw [mul_zero, zero_sub, neg_eq_zero]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            by_cases hcm : (c : ℕ) = m
            · have hlast : Fin.last (m + 1) = c.succ := Fin.ext (by simp [hcm])
              rw [hlast, extendedRitz_apply_succ, show (c : ℕ) + 2 = m + 2 by omega, hβlast,
                neg_zero, zero_mul]
            · rw [extendedRitz_apply_of_off_tridiag _ _ (Or.inl (by simp; omega)), zero_mul]
      have hQ_eq : (lanczosMatQ S r₀ (j + 1)).toEuclideanLin w =
          (lanczosMatQ S r₀ j).toEuclideanLin
            (WithLp.toLp 2 (fun c : Fin j ↦ w.ofLp c.castSucc)) := by
        apply WithLp.ofLp_injective 2; ext i
        simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_castSucc,
          lanczosMatQ_castSucc, lanczosMatQ_last, hw_last, mul_zero, add_zero]
      have hw_norm : ‖w‖ = ‖WithLp.toLp 2 (fun c : Fin j ↦ w.ofLp c.castSucc)‖ := by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, hw_last,
          norm_zero, zero_pow two_ne_zero, add_zero]
      have hU := isUnitaryCols_lanczosMatQ hS hβ
      change ‖(lanczosMatQ S r₀ (j + 1)).toEuclideanLin w‖ = _
      rw [hQ_eq, hU.norm_toEuclideanLin, ← hw_norm, ← hneg, norm_neg,
        add_comm ((extendedRitz α β j).toEuclideanLin ξ)]
    · have hβ' : ∀ k, 1 ≤ k → k ≤ j + 1 → β k ≠ 0 := fun k hk1 hk2 ↦ by
        rcases eq_or_lt_of_le hk2 with rfl | hlt
        · exact hβlast
        · exact hβ k hk1 (Nat.lt_succ_iff.mp hlt)
      have hrect := isRectArnoldi_lanczosMatQ α hS hβ'
      have hnr := hrect.norm_linearResidual_eq hres₀ ξ
      rw [Matrix.linearResidual_def, lanczosMatQ_firstCols] at hnr
      change _ = ‖(extendedRitz α β j).toEuclideanLin ξ + ‖r₀‖ • EuclideanSpace.single 0 1‖
      rw [hnr, show (-‖r₀‖) • EuclideanSpace.single (0 : Fin (j + 1)) (1 : ℝ) -
          (extendedRitz α β j).toEuclideanLin ξ = w from rfl, ← hneg, norm_neg,
        add_comm ((extendedRitz α β j).toEuclideanLin ξ)]
  refine ⟨hnorm_ritz, ?_⟩
  rw [hnorm_ritz]
  have hG : (givensChain (j + 1) α β j).IsUnitaryCols :=
    Matrix.IsUnitaryCols.of_mem_unitaryGroup (givensChain_mem_unitaryGroup (j + 1) α β j)
  rw [← hG.norm_toEuclideanLin]
  congr 1
  have hrot : (givensChain (j + 1) α β j).toEuclideanLin ((extendedRitz α β j).toEuclideanLin ξ) =
      (rotatedRitz α β j).toEuclideanLin ξ := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, rotatedRitz_def]
  have hrhs_in : ‖r₀‖ • EuclideanSpace.single (0 : Fin (j + 1)) (1 : ℝ) =
      -EuclideanSpace.single (0 : Fin (j + 1)) (-‖r₀‖) := by
    apply WithLp.ofLp_injective 2; ext i; simp [EuclideanSpace.single]; split_ifs <;> ring
  have hrhs : (givensChain (j + 1) α β j).toEuclideanLin
      (‖r₀‖ • EuclideanSpace.single (0 : Fin (j + 1)) 1) = -mrs3RotatedRhs α β ‖r₀‖ j := by
    rw [hrhs_in, map_neg, mrs3RotatedRhs_def]
  rw [map_add, hrot, hrhs, sub_eq_add_neg]

/-- Pythagorean splitting of the rotated least-squares residual when `Z_2, \dots, Z_j \ne 0`:
`‖\tilde{U}_j \xi - \tilde{v}_j‖^2 = ‖U_j \xi - \mathbf{v}_j‖^2 + \varepsilon_j^2`. -/
theorem norm_sq_rotatedRitz_sub_mrs3RotatedRhs (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0) (ξ : EuclideanSpace ℝ (Fin j)) :
    ‖(rotatedRitz α β j).toEuclideanLin ξ - mrs3RotatedRhs α β ρ₀ j‖ ^ 2 =
      ‖(upperBandU α β j).toEuclideanLin ξ - mrs3RhsTop α β ρ₀ j‖ ^ 2 +
        mrs3ResScalar α β ρ₀ j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have htop : (∑ r : Fin j, ‖((rotatedRitz α β j).toEuclideanLin ξ -
      mrs3RotatedRhs α β ρ₀ j).ofLp r.castSucc‖ ^ 2) =
      ∑ r : Fin j, ‖((upperBandU α β j).toEuclideanLin ξ - mrs3RhsTop α β ρ₀ j).ofLp r‖ ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [PiLp.sub_apply, mrs3RhsTop_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    have hsum : (∑ c : Fin j, rotatedRitz α β j r.castSucc c * ξ.ofLp c) =
        ∑ c : Fin j, upperBandU α β j r c * ξ.ofLp c :=
      Finset.sum_congr rfl fun c _ ↦ by rw [upperBandU_apply α β j r c]
    rw [hsum]
  have hbot : ((rotatedRitz α β j).toEuclideanLin ξ).ofLp (Fin.last j) = 0 := by
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [rotatedRitz_bottom_row_of_hZ α β j hZ c, zero_mul]
  rw [htop, PiLp.sub_apply, hbot, zero_sub, mrs3ResScalar_def, norm_neg, Real.norm_eq_abs, sq_abs]

/-- Invertibility of `upperBandU α β j` whenever `Z_2, \dots, Z_{j+1} \ne 0`. -/
theorem isUnit_upperBandU_of_hZ_succ (α : ℝ) (β : ℕ → ℝ) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α β k ≠ 0) :
    IsUnit (upperBandU α β j) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (upperBandU α β j).IsUpperTriangular :=
    upperBandU_isUpperTriangular_of_hZ α β j (fun k hk1 hk2 ↦ hZ k hk1 (by omega))
  have hdet : (upperBandU α β j).det = ∏ k : Fin j, upperBandU α β j k k :=
    Matrix.BlockTriangular.det_eq_prod_diag htri Function.injective_id
  rw [hdet, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [upperBandU_diag_of_hZ α β j (fun m hm1 hm2 ↦ hZ m hm1 (by omega)) k]
  exact Real.sqrt_ne_zero'.mpr
    (lt_of_le_of_ne (ZSeq_nonneg α β _) (hZ ((k : ℕ) + 2) (by omega) (by omega)).symm)

/-- When `Z_2, \dots, Z_{j+1} \ne 0`, `\hat{\xi}_j = U_j^{-1} \mathbf{v}_j` is the unique
minimal-residual coordinate vector, attaining residual norm `|\varepsilon_j|`. -/
theorem isLeastSquaresSol_upperBandU_mrs3RhsTop (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j →
      lanczosBeta S (b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀) k ≠ 0)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 →
      ZSeq α (lanczosBeta S (b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀)) k ≠ 0) :
    let A := α • (1 : Matrix I I ℝ) + S
    let r₀ := b - A.toEuclideanLin x₀
    let β := lanczosBeta S r₀
    let U := upperBandU α β j
    let v := mrs3RhsTop α β ‖r₀‖ j
    let ξHat := U⁻¹.toEuclideanLin v
    U.toEuclideanLin ξHat = v ∧
      ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξHat)‖ =
        |mrs3ResScalar α β ‖r₀‖ j| ∧
      (∀ ξ : EuclideanSpace ℝ (Fin j),
        ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξHat)‖ ≤
          ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin j),
        (∀ η, ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖ ≤
          ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin η)‖) → ξ = ξHat) := by
  intro A r₀ β U v ξHat
  have hU : IsUnit U := isUnit_upperBandU_of_hZ_succ α β j hZ
  have hUξ : U.toEuclideanLin ξHat = v := (inv_toEuclideanLin_apply hU v).2
  have hZ' : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0 := fun k hk1 hk2 ↦ hZ k hk1 (by omega)
  have hres_hat : ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξHat)‖ =
      |mrs3ResScalar α β ‖r₀‖ j| := by
    rw [(norm_linearResidual_lanczosMatQ_eq α hS b x₀ hβ ξHat).2,
      ← Real.sqrt_sq (norm_nonneg _), norm_sq_rotatedRitz_sub_mrs3RotatedRhs α β ‖r₀‖ j hZ' ξHat,
      hUξ, sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  refine ⟨hUξ, hres_hat, fun ξ ↦ ?_, fun ξ hmin ↦ ?_⟩
  · rw [hres_hat, (norm_linearResidual_lanczosMatQ_eq α hS b x₀ hβ ξ).2,
      ← Real.sqrt_sq_eq_abs (mrs3ResScalar α β ‖r₀‖ j)]
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [norm_sq_rotatedRitz_sub_mrs3RotatedRhs α β ‖r₀‖ j hZ' ξ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have hle : ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξ)‖ ≤
        ‖b - A.toEuclideanLin (x₀ + (lanczosMatQ S r₀ j).toEuclideanLin ξHat)‖ := hmin ξHat
    rw [hres_hat, (norm_linearResidual_lanczosMatQ_eq α hS b x₀ hβ ξ).2] at hle
    have hsq : ‖(rotatedRitz α β j).toEuclideanLin ξ - mrs3RotatedRhs α β ‖r₀‖ j‖ ^ 2 ≤
        mrs3ResScalar α β ‖r₀‖ j ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [sq_abs] at this
    rw [norm_sq_rotatedRitz_sub_mrs3RotatedRhs α β ‖r₀‖ j hZ' ξ] at hsq
    have hUv : U.toEuclideanLin ξ = v := sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))
    calc ξ = U⁻¹.toEuclideanLin (U.toEuclideanLin ξ) := (inv_toEuclideanLin_apply hU ξ).1.symm
      _ = ξHat := by rw [hUv]

end LeastSquaresReduction

end RotatedRhs

/-! ### 2. Two-Term Short-Recurrence `W_j` and Solution Update -/

section ShortRecurrenceW

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- 1-based auxiliary direction vectors `\mathbf{w}_k` solving `W_j U_j = Q_j` via the two-term
recurrence `\mathbf{w}_1 = \mathbf{q}_1 / \sqrt{Z_2}`, `\mathbf{w}_2 = \mathbf{q}_2 / \sqrt{Z_3}`,
and `\mathbf{w}_{i+3} = (\mathbf{q}_{i+3} - u_{i+1,i+3} \mathbf{w}_{i+1}) / \sqrt{Z_{i+4}}`. -/
def mrs3VecW (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) : ℕ → EuclideanSpace ℝ I
  | 0 => 0
  | 1 => (Real.sqrt (ZSeq α (lanczosBeta S r₀) 2))⁻¹ • lanczosQ S r₀ 1
  | 2 => (Real.sqrt (ZSeq α (lanczosBeta S r₀) 3))⁻¹ • lanczosQ S r₀ 2
  | i + 3 =>
    let β := lanczosBeta S r₀
    let u2 := -β (i + 2) * β (i + 3) / Real.sqrt (ZSeq α β (i + 2))
    (Real.sqrt (ZSeq α β (i + 4)))⁻¹ • (lanczosQ S r₀ (i + 3) - u2 • mrs3VecW S α r₀ (i + 1))

@[simp, grind =]
theorem mrs3VecW_zero (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) :
    mrs3VecW S α r₀ 0 = 0 := by rw [mrs3VecW.eq_1]

@[simp, grind =]
theorem mrs3VecW_one (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) :
    mrs3VecW S α r₀ 1 = (Real.sqrt (ZSeq α (lanczosBeta S r₀) 2))⁻¹ • lanczosQ S r₀ 1 := by
  rw [mrs3VecW.eq_2]

@[simp, grind =]
theorem mrs3VecW_two (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) :
    mrs3VecW S α r₀ 2 = (Real.sqrt (ZSeq α (lanczosBeta S r₀) 3))⁻¹ • lanczosQ S r₀ 2 := by
  rw [mrs3VecW.eq_3]

theorem mrs3VecW_add_three (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (i : ℕ) :
    mrs3VecW S α r₀ (i + 3) =
      (Real.sqrt (ZSeq α (lanczosBeta S r₀) (i + 4)))⁻¹ •
        (lanczosQ S r₀ (i + 3) -
          (-lanczosBeta S r₀ (i + 2) * lanczosBeta S r₀ (i + 3) /
            Real.sqrt (ZSeq α (lanczosBeta S r₀) (i + 2))) • mrs3VecW S α r₀ (i + 1)) := by
  rw [mrs3VecW.eq_4]

/-- Column matrix `W_j = [\mathbf{w}_1, \dots, \mathbf{w}_j] : Matrix I (Fin j) ℝ`. -/
def mrs3MatW (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (j : ℕ) : Matrix I (Fin j) ℝ :=
  Matrix.of fun i c ↦ (mrs3VecW S α r₀ ((c : ℕ) + 1)).ofLp i

/-- Definitional expansion of `mrs3MatW`. -/
theorem mrs3MatW_def (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (j : ℕ) :
    mrs3MatW S α r₀ j =
      Matrix.of fun (i : I) (c : Fin j) ↦ (mrs3VecW S α r₀ ((c : ℕ) + 1)).ofLp i := by rfl

/-- Entrywise evaluation of `mrs3MatW`. -/
@[simp, grind =]
theorem mrs3MatW_apply (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (j : ℕ)
    (i : I) (c : Fin j) :
    mrs3MatW S α r₀ j i c = (mrs3VecW S α r₀ ((c : ℕ) + 1)).ofLp i := by rfl

/-- Leading `j` columns of `mrs3MatW S α r₀ (j + 1)` coincide with `mrs3MatW S α r₀ j`. -/
@[simp, grind =]
theorem mrs3MatW_firstCols (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (j : ℕ) :
    (mrs3MatW S α r₀ (j + 1)).firstCols = mrs3MatW S α r₀ j := by
  ext i c; simp [Matrix.firstCols_apply]

/-- Implicit short-recurrence factorization `W_j U_j = Q_j` when `Z_2, \dots, Z_{j+1} \ne 0`. -/
theorem mrs3MatW_mul_upperBandU_eq (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I) (j : ℕ)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α (lanczosBeta S r₀) k ≠ 0) :
    mrs3MatW S α r₀ j * upperBandU α (lanczosBeta S r₀) j = lanczosMatQ S r₀ j := by
  set β := lanczosBeta S r₀
  have hZ' : ∀ k, 2 ≤ k → k ≤ j → ZSeq α β k ≠ 0 := fun k hk1 hk2 ↦ hZ k hk1 (by omega)
  have htri := upperBandU_isUpperTriangular_of_hZ α β j hZ'
  ext i c
  rw [Matrix.mul_apply, lanczosMatQ_apply]
  have hsqrt_ne : ∀ m, 2 ≤ m → m ≤ j + 1 → Real.sqrt (ZSeq α β m) ≠ 0 := fun m hm1 hm2 ↦
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (ZSeq_nonneg α β _) (hZ m hm1 hm2).symm)
  rcases Nat.lt_trichotomy (c : ℕ) 1 with hc0 | hc1 | hc2
  · have hcz : (c : ℕ) = 0 := by omega
    rw [Finset.sum_eq_single c]
    · have hs0 : Real.sqrt (ZSeq α β 2) ≠ 0 := hsqrt_ne 2 (le_refl 2) (by omega)
      rw [mrs3MatW_apply, hcz, zero_add, mrs3VecW_one, upperBandU_diag_of_hZ α β j hZ' c, hcz,
        zero_add]
      dsimp only [β] at hs0 ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hs0, one_mul]
    · intro r _ hrc
      have hgt : c < r := lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by simp [hcz])) hrc.symm
      rw [htri hgt, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · rw [Finset.sum_eq_single c]
    · have hs1 : Real.sqrt (ZSeq α β 3) ≠ 0 := hsqrt_ne 3 (by omega) (by omega)
      rw [mrs3MatW_apply, hc1, show (1 + 1 : ℕ) = 2 from rfl, mrs3VecW_two,
        upperBandU_diag_of_hZ α β j hZ' c, hc1, show (1 + 2 : ℕ) = 3 from rfl]
      dsimp only [β] at hs1 ⊢
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hs1, one_mul]
    · intro r _ hrc
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrc) with hlt | hgt
      · rw [upperBandU_apply_superdiag1_of_hZ α β j hZ' (by omega : (r : ℕ) + 1 = (c : ℕ)),
          mul_zero]
      · rw [htri hgt, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · set m : ℕ := (c : ℕ) - 2
    have hcm : (c : ℕ) = m + 2 := by omega
    let rm : Fin j := ⟨m, by omega⟩
    have hrm_ne : rm ≠ c := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    have hrm_c : (rm : ℕ) + 2 = (c : ℕ) := by simp [rm, hcm]
    have hsum : (∑ r : Fin j, mrs3MatW S α r₀ j i r * upperBandU α β j r c) =
        mrs3MatW S α r₀ j i rm * upperBandU α β j rm c +
          mrs3MatW S α r₀ j i c * upperBandU α β j c c := by
      have hsub : (∑ r : Fin j, mrs3MatW S α r₀ j i r * upperBandU α β j r c) -
          mrs3MatW S α r₀ j i c * upperBandU α β j c c =
          mrs3MatW S α r₀ j i rm * upperBandU α β j rm c := by
        rw [← Finset.sum_erase_eq_sub (Finset.mem_univ c)]
        refine Finset.sum_eq_single rm ?_ ?_
        · intro r hr hne
          have hr_ne_c : r ≠ c := (Finset.mem_erase.mp hr).1
          rcases Nat.lt_trichotomy ((r : ℕ) + 2) (c : ℕ) with hlt2 | heq2 | hgt2
          · rw [upperBandU_apply_of_add_two_lt_of_hZ α β j hZ' hlt2, mul_zero]
          · exact False.elim (hne (Fin.ext (by simp [rm]; omega)))
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne_c) with hrc_lt | hrc_gt
            · rw [upperBandU_apply_superdiag1_of_hZ α β j hZ' (by omega : (r : ℕ) + 1 = (c : ℕ)),
                mul_zero]
            · rw [htri hrc_gt, mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_erase.mpr ⟨hrm_ne, Finset.mem_univ rm⟩))
      linarith
    rw [hsum, mrs3MatW_apply, mrs3MatW_apply, hcm, show m + 2 + 1 = m + 3 from rfl,
      mrs3VecW_add_three, upperBandU_diag_of_hZ α β j hZ' c, hcm,
      upperBandU_superdiag2_of_hZ α β j hZ' hrm_c]
    have hs_diag : Real.sqrt (ZSeq α β (m + 4)) ≠ 0 := hsqrt_ne (m + 4) (by omega) (by omega)
    dsimp only [β, rm] at hs_diag ⊢
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, show (m + 2 + 2 : ℕ) = m + 4 from rfl]
    field_simp [hs_diag]; ring

/-- Uniqueness of the implicit matrix `W_j` solving `W_j U_j = Q_j` when `U_j` is invertible. -/
theorem eq_mrs3MatW_of_mul_upperBandU_eq (S : Matrix I I ℝ) (α : ℝ) (r₀ : EuclideanSpace ℝ I)
    (j : ℕ) (hZ : ∀ k, 2 ≤ k → k ≤ j → ZSeq α (lanczosBeta S r₀) k ≠ 0)
    (W : Matrix I (Fin j) ℝ)
    (hW : W * upperBandU α (lanczosBeta S r₀) j = lanczosMatQ S r₀ j)
    (hU : IsUnit (upperBandU α (lanczosBeta S r₀) j)) :
    W = mrs3MatW S α r₀ j := by
  set β := lanczosBeta S r₀
  have htri := upperBandU_isUpperTriangular_of_hZ α β j hZ
  have hdet : (upperBandU α β j).det = ∏ k : Fin j, upperBandU α β j k k :=
    Matrix.BlockTriangular.det_eq_prod_diag htri Function.injective_id
  have hdet_ne : (upperBandU α β j).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (upperBandU α β j)).mp hU |>.ne_zero
  rw [hdet] at hdet_ne
  have hZ_succ : ∀ k, 2 ≤ k → k ≤ j + 1 → ZSeq α β k ≠ 0 := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk2 with rfl | hlt
    · cases j with
      | zero => omega
      | succ m =>
        have hk_diag := (Finset.prod_ne_zero_iff.mp hdet_ne) (Fin.last m) (Finset.mem_univ _)
        rw [upperBandU_diag_of_hZ α β (m + 1) hZ (Fin.last m), Fin.val_last] at hk_diag
        intro hz0
        rw [show m + 2 = m + 1 + 1 from rfl, hz0, Real.sqrt_zero] at hk_diag
        exact hk_diag rfl
    · exact hZ k hk1 (Nat.lt_succ_iff.mp hlt)
  have hWU := mrs3MatW_mul_upperBandU_eq S α r₀ j hZ_succ
  have hdet_u : IsUnit (upperBandU α β j).det :=
    (Matrix.isUnit_iff_isUnit_det (upperBandU α β j)).mp hU
  calc W = W * (upperBandU α β j * (upperBandU α β j)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet_u, Matrix.mul_one]
    _ = (W * upperBandU α β j) * (upperBandU α β j)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (mrs3MatW S α r₀ j * upperBandU α β j) * (upperBandU α β j)⁻¹ := by rw [hW, hWU]
    _ = mrs3MatW S α r₀ j * (upperBandU α β j * (upperBandU α β j)⁻¹) := Matrix.mul_assoc _ _ _
    _ = mrs3MatW S α r₀ j := by rw [Matrix.mul_nonsing_inv _ hdet_u, Matrix.mul_one]

/-- Exact equivalence between the incremental two-term update `x₀ + ∑_{i < j} \mu_{i+1} w_{i+1}`,
the factored update `x₀ + W_j \mathbf{v}_j`, and the Lanczos least-squares iterate
`x₀ + Q_j \hat{\xi}_j`, attaining residual norm `|\varepsilon_j|` and minimal residual over
`x₀ + K_j(A, r₀)`. -/
theorem sum_mrs3StepMu_smul_mrs3VecW_eq (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j →
      lanczosBeta S (b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀) k ≠ 0)
    (hZ : ∀ k, 2 ≤ k → k ≤ j + 1 →
      ZSeq α (lanczosBeta S (b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀)) k ≠ 0) :
    let A := α • (1 : Matrix I I ℝ) + S
    let r₀ := b - A.toEuclideanLin x₀
    let β := lanczosBeta S r₀
    let U := upperBandU α β j
    let v := mrs3RhsTop α β ‖r₀‖ j
    let xj := x₀ + ∑ c : Fin j, mrs3StepMu α β ‖r₀‖ ((c : ℕ) + 1) • mrs3VecW S α r₀ ((c : ℕ) + 1)
    xj = x₀ + (mrs3MatW S α r₀ j).toEuclideanLin v ∧
      xj = x₀ + (lanczosMatQ S r₀ j).toEuclideanLin (U⁻¹.toEuclideanLin v) ∧
      ‖b - A.toEuclideanLin xj‖ = |mrs3ResScalar α β ‖r₀‖ j| ∧
      xj - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ j ∧
      ∀ y : EuclideanSpace ℝ I,
        y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ j →
          ‖b - A.toEuclideanLin xj‖ ≤ ‖b - A.toEuclideanLin y‖ := by
  intro A r₀ β U v xj
  have hsum : (∑ c : Fin j, mrs3StepMu α β ‖r₀‖ ((c : ℕ) + 1) • mrs3VecW S α r₀ ((c : ℕ) + 1)) =
      (mrs3MatW S α r₀ j).toEuclideanLin v := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mrs3MatW_apply, mul_comm]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mrs3RhsTop_eq_stepMu α β ‖r₀‖ j c]
  have hW_eq : xj = x₀ + (mrs3MatW S α r₀ j).toEuclideanLin v := by simp only [xj, hsum]
  have hQ_eq : (mrs3MatW S α r₀ j).toEuclideanLin v =
      (lanczosMatQ S r₀ j).toEuclideanLin (U⁻¹.toEuclideanLin v) := by
    have hU := isUnit_upperBandU_of_hZ_succ α β j hZ
    have hWU := mrs3MatW_mul_upperBandU_eq S α r₀ j hZ
    have hUv : U.toEuclideanLin (U⁻¹.toEuclideanLin v) = v := (inv_toEuclideanLin_apply hU v).2
    have hcomp : (mrs3MatW S α r₀ j * U).toEuclideanLin =
        (mrs3MatW S α r₀ j).toEuclideanLin.comp U.toEuclideanLin := by
      simp [toEuclideanLin, toLpLin_mul_same]
    calc (mrs3MatW S α r₀ j).toEuclideanLin v
        = (mrs3MatW S α r₀ j).toEuclideanLin (U.toEuclideanLin (U⁻¹.toEuclideanLin v)) := by
            rw [hUv]
      _ = (mrs3MatW S α r₀ j * U).toEuclideanLin (U⁻¹.toEuclideanLin v) := by
            rw [← LinearMap.comp_apply, ← hcomp]
      _ = (lanczosMatQ S r₀ j).toEuclideanLin (U⁻¹.toEuclideanLin v) := by rw [hWU]
  have hxQ : xj = x₀ + (lanczosMatQ S r₀ j).toEuclideanLin (U⁻¹.toEuclideanLin v) := by
    rw [hW_eq, hQ_eq]
  have hls := isLeastSquaresSol_upperBandU_mrs3RhsTop α hS b x₀ hβ hZ
  have hmem : xj - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ j := by
    rw [hxQ, add_sub_cancel_left, ← span_lanczosQ_eq_krylovSubspace α S r₀ j]
    have hlin : (lanczosMatQ S r₀ j).toEuclideanLin (U⁻¹.toEuclideanLin v) =
        ∑ c : Fin j, (U⁻¹.toEuclideanLin v).ofLp c • lanczosQ S r₀ ((c : ℕ) + 1) := by
      apply WithLp.ofLp_injective 2; ext i
      simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, lanczosMatQ_apply,
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
    rw [hlin]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  refine ⟨hW_eq, hxQ, ?_, hmem, fun y hy ↦ ?_⟩
  · rw [hxQ]; exact hls.2.1
  · have hspan : ∀ z ∈ Submodule.span ℝ (Set.range fun c : Fin j ↦ lanczosQ S r₀ ((c : ℕ) + 1)),
        ∃ η : EuclideanSpace ℝ (Fin j), z = (lanczosMatQ S r₀ j).toEuclideanLin η := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨c, rfl⟩
        refine ⟨EuclideanSpace.single c 1, ?_⟩
        apply WithLp.ofLp_injective 2; ext i
        simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
      | zero => exact ⟨0, by simp⟩
      | add z₁ z₂ _ _ h₁ h₂ =>
        rcases h₁ with ⟨η₁, rfl⟩; rcases h₂ with ⟨η₂, rfl⟩
        exact ⟨η₁ + η₂, by simp⟩
      | smul a z _ h₁ =>
        rcases h₁ with ⟨η₁, rfl⟩; exact ⟨a • η₁, by simp⟩
    rw [← span_lanczosQ_eq_krylovSubspace α S r₀ j] at hy
    obtain ⟨η, hη⟩ := hspan (y - x₀) hy
    have hy_eq : y = x₀ + (lanczosMatQ S r₀ j).toEuclideanLin η := by rw [← hη, add_sub_cancel]
    rw [hxQ, hy_eq]; exact hls.2.2.1 η

end ShortRecurrenceW

end Papers.arxiv_2304_04092
