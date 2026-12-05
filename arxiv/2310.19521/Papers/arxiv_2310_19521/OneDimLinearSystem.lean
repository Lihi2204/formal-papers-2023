module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Milani, Florent Renac, Jean Ruel,
   "Maximum principle preserving time implicit DGSEM for linear scalar hyperbolic conservation
   laws", arXiv:2310.19521, https://arxiv.org/abs/2310.19521. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19521.LagrangeDiff

/-!
# 1D Diagonal-Block Inversion and Global Linear System

This module formalizes Section 3.4 (`sec:1D_linear_sys_solution`) of `arXiv:2310.19521`:
unconditional invertibility and explicit Sherman–Morrison inversion of the 1D diagonal blocks
`L_{1d} M`, invertibility and rank-one Sherman–Morrison solution of the periodic global 1D system
`A_{1d} U^{(n+1)} = M_{1d} U^{(n)}` (Algorithm `algo:invert_A1d`), the uniform-mesh formula for
`e_{N_x}^p · W`, and the counterexample to the misprinted intermediate identity at line 834.

## Main declarations
- `calDMatrix_last_last_pos`, `omega_add_two_lam_calD_pos`, `isUnit_massMatrix1D`,
  `massMatrix1D_inv`, `isUnit_blockL1D`, `isUnit_blockL1D_mul_massMatrix1D`,
  `blockL1D_inv_sherman_morrison`, `blockL1D_mul_massMatrix1D_inv`, `blockL1D_inv_last_zero`
- `blockLowerTri1D`, `globalMatrix1D`, `globalMass1D`, `globalMatrix1D_eq_sub_rankOne`,
  `globalMatrix1D_mulVec_eq_iff_isDGSEM1DSolution`, `isUnit_blockLowerTri1D`,
  `isUnit_globalMatrix1D`, `algo_invert_A1d_denom_ne_zero`, `algo_invert_A1d_correct`,
  `uniform_W_last_entry`, `lagrangePoly_last_eq`, `gllRefWeights_last_eq`,
  `erratum_L834_counterexample`

## Source correspondence
- Section 3.4 (`sec:1D_linear_sys_solution`): Lemma `eq:1D_diag_blocks`, Sherman–Morrison formula,
  `eq:global_lin_sys_1D`, Algorithm `algo:invert_A1d` in `arXiv:2310.19521`.

## Formalization Notes
In Section 3.4 (`arXiv:2310.19521`, line 834 of source), the formula for `((L_{1d})⁻¹)_{p,0}`
misprints an extra factor `2 / ω_p` and numerator `2 λ calD_{p,0}` instead of `ω_p calD_{p,0}`
(see `blockL1D_inv_last_zero` and `erratum_L834_counterexample` for `p = 1, λ = 1`).
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

/-! ### Auxiliary matrix and SBP helpers -/

private theorem vecMulVec_mulVec_comm {m n R : Type*} [Fintype n] [CommSemiring R]
    (u : m → R) (v w : n → R) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

private theorem isUnit_of_mulVec_eq_zero_imp {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (h : ∀ v : n → K, A *ᵥ v = 0 → v = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet; obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (h v hAv)

private theorem mulVec_eq_zero_of_isUnit {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} (hA : IsUnit A) {v : n → K} (hv : A *ᵥ v = 0) : v = 0 := by
  rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

private theorem sum_ite_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (g : ι → ι → ℝ) :
    ∑ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l = g a a := by
  have hi : ∀ k : ι, ∑ l : ι, (if k = a ∧ l = a then (1 : ℝ) else 0) * g k l =
      if k = a then g a a else 0 := fun k ↦ by by_cases hk : k = a <;> simp [hk]
  simp_rw [hi]; simp

private theorem gll_sbp_bilin_symm {p : ℕ} (hp : 1 ≤ p) (f : Fin (p + 1) → Fin (p + 1) → ℝ)
    (hsym : ∀ k l, f k l = f l k) :
    ∑ k : Fin (p + 1), ∑ l : Fin (p + 1), gllRefWeights p l * gllDiffMatrix p l k * f k l =
      (f (Fin.last p) (Fin.last p) - f 0 0) / 2 := by
  have hswap : ∑ k, ∑ l, gllRefWeights p k * gllDiffMatrix p k l * f k l =
      ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * f k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hsym l k]
  have h2 : 2 * ∑ k, ∑ l, gllRefWeights p l * gllDiffMatrix p l k * f k l =
      ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
        gllRefWeights p l * gllDiffMatrix p l k) * f k l := by
    simp_rw [add_mul, Finset.sum_add_distrib, hswap]; ring
  have hsbp : ∑ k, ∑ l, (gllRefWeights p k * gllDiffMatrix p k l +
        gllRefWeights p l * gllDiffMatrix p l k) * f k l =
      f (Fin.last p) (Fin.last p) - f 0 0 := by
    simp_rw [gll_sbp_entry hp, sub_mul, Finset.sum_sub_distrib, sum_ite_and_eq]
  linarith

/-! ### Section 3.4: Invertibility and Sherman–Morrison inverse of 1D diagonal blocks -/

/-- For `p ≥ 1` and `λ > 0`, the bottom-right entry `calD_{p, p}` is strictly positive
(used in Lemma `eq:1D_diag_blocks`). -/
theorem calDMatrix_last_last_pos {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    0 < calDMatrix p lam (Fin.last p) (Fin.last p) := by
  rw [calDMatrix_apply]
  refine Finset.sum_pos (fun m hm ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos p)⟩
  exact mul_pos (pow_pos (by linarith) m)
    (genDiffMatrix_last_last_pos hp (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))

/-- For `p ≥ 1` and `λ > 0`, the Sherman–Morrison denominator `ω_p + 2 λ calD_{p, p}` is strictly
positive (Lemma `eq:1D_diag_blocks`). -/
theorem omega_add_two_lam_calD_pos {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    0 < gllRefWeights p (Fin.last p) + 2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p) := by
  have hω := gllRefWeights_pos hp (Fin.last p)
  have hD := calDMatrix_last_last_pos hp hlam
  nlinarith

/-- The 1D reference mass matrix `M = (1/2) diag(ω_0, ..., ω_p)` is invertible for `p ≥ 1`. -/
theorem isUnit_massMatrix1D {p : ℕ} (hp : 1 ≤ p) : IsUnit (massMatrix1D p) := by
  refine isUnit_of_mulVec_eq_zero_imp fun v hv ↦ funext fun k ↦ ?_
  have hk := congrFun hv k
  rw [massMatrix1D_def, Matrix.mulVec_diagonal, weightVec_apply] at hk
  exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt (div_pos (gllRefWeights_pos hp k) zero_lt_two))

/-- Explicit inverse of the 1D mass matrix `M⁻¹ = diag(2 / ω_0, ..., 2 / ω_p)`. -/
theorem massMatrix1D_inv {p : ℕ} (hp : 1 ≤ p) :
    (massMatrix1D p)⁻¹ = Matrix.diagonal (fun k ↦ 2 / gllRefWeights p k) := by
  refine Matrix.inv_eq_right_inv ?_
  ext k l; rw [massMatrix1D_def, Matrix.diagonal_mul_diagonal]
  by_cases hkl : k = l
  · subst hkl
    have hω : gllRefWeights p k ≠ 0 := ne_of_gt (gllRefWeights_pos hp k)
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, weightVec_apply]
    field_simp
  · simp [hkl]

private theorem blockL1D_mul_sherman_morrison {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    blockL1D p lam *
        ((1 - (2 * lam /
          (gllRefWeights p (Fin.last p) +
            2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p))) •
          (calDMatrix p lam *
            Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ))
              (Pi.single (Fin.last p) (1 : ℝ)))) *
          calDMatrix p lam) = 1 := by
  set E : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ)) (Pi.single (Fin.last p) (1 : ℝ))
  set A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := 1 - (2 * lam) • (gllDiffMatrix p)ᵀ
  set D : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := calDMatrix p lam
  set ω : ℝ := gllRefWeights p (Fin.last p)
  set c : ℝ := 2 * lam / (ω + 2 * lam * D (Fin.last p) (Fin.last p))
  have hL : blockL1D p lam = A + (2 * lam * ω⁻¹) • E := by
    rw [blockL1D_def, calLMatrix_def, smul_sub, sub_sub_eq_add_sub, add_sub_right_comm, smul_smul]
  have hAD : A * D = 1 := one_sub_two_smul_transpose_mul_calD p lam
  have hEDE : E * D * E = D (Fin.last p) (Fin.last p) • E := by
    ext k l
    simp only [E, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.single_apply]
    by_cases hk : k = Fin.last p <;> by_cases hl : l = Fin.last p <;> simp [hk, hl]
  have hω_ne : ω ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
  have hden_ne : ω + 2 * lam * D (Fin.last p) (Fin.last p) ≠ 0 :=
    ne_of_gt (omega_add_two_lam_calD_pos hp hlam)
  have hcoeff : 2 * lam * ω⁻¹ - c - (2 * lam * ω⁻¹) * c * D (Fin.last p) (Fin.last p) = 0 := by
    dsimp only [c]; field_simp; ring
  rw [hL, sub_mul, one_mul, mul_sub, add_mul, add_mul, hAD]
  have h1 : A * (c • (D * E) * D) = c • (E * D) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAD, one_mul]
  have h2 : (2 * lam * ω⁻¹) • E * (c • (D * E) * D) =
      ((2 * lam * ω⁻¹) * c * D (Fin.last p) (Fin.last p)) • (E * D) := by
    calc
      (2 * lam * ω⁻¹) • E * (c • (D * E) * D)
        = ((2 * lam * ω⁻¹) * c) • ((E * D * E) * D) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = ((2 * lam * ω⁻¹) * c * D (Fin.last p) (Fin.last p)) • (E * D) := by
          rw [hEDE, Matrix.smul_mul, smul_smul]
  rw [h1, h2, Matrix.smul_mul]
  calc
    1 + (2 * lam * ω⁻¹) • (E * D) -
        (c • (E * D) + ((2 * lam * ω⁻¹) * c * D (Fin.last p) (Fin.last p)) • (E * D))
      = 1 + (2 * lam * ω⁻¹ - c - (2 * lam * ω⁻¹) * c * D (Fin.last p) (Fin.last p)) • (E * D) := by
        rw [sub_smul, sub_smul]; abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- For all `p ≥ 1` and `λ > 0`, the 1D diagonal block factor `L_{1d}` is invertible
(Lemma `eq:1D_diag_blocks`). -/
theorem isUnit_blockL1D {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (blockL1D p lam) := by
  have hR := blockL1D_mul_sherman_morrison hp hlam
  exact ⟨⟨blockL1D p lam, _, hR, mul_eq_one_comm.mp hR⟩, rfl⟩

/-- For all `p ≥ 1` and `λ > 0`, the 1D diagonal block `L_{1d} M` is invertible
(Lemma `eq:1D_diag_blocks`). -/
theorem isUnit_blockL1D_mul_massMatrix1D {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (blockL1D p lam * massMatrix1D p) :=
  (isUnit_blockL1D hp hlam).mul (isUnit_massMatrix1D hp)

/-- Explicit Sherman–Morrison formula for `L_{1d}⁻¹` (Section 3.4, `eq:1D_diag_blocks`). -/
theorem blockL1D_inv_sherman_morrison {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    (blockL1D p lam)⁻¹ =
      (1 - (2 * lam /
        (gllRefWeights p (Fin.last p) +
          2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p))) •
        (calDMatrix p lam *
          Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ))
            (Pi.single (Fin.last p) (1 : ℝ)))) *
        calDMatrix p lam :=
  Matrix.inv_eq_right_inv (blockL1D_mul_sherman_morrison hp hlam)

/-- Explicit inverse `(L_{1d} M)⁻¹ = M⁻¹ L_{1d}⁻¹` (Section 3.4). -/
theorem blockL1D_mul_massMatrix1D_inv {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    (blockL1D p lam * massMatrix1D p)⁻¹ = (massMatrix1D p)⁻¹ * (blockL1D p lam)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (massMatrix1D p),
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_massMatrix1D hp)),
    one_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockL1D hp hlam))]

/-- Explicit bottom-left entry `(L_{1d}⁻¹)_{p, 0} = ω_p calD_{p, 0} / (ω_p + 2 λ calD_{p, p})`. -/
theorem blockL1D_inv_last_zero {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : 0 < lam) :
    (blockL1D p lam)⁻¹ (Fin.last p) 0 =
      gllRefWeights p (Fin.last p) * calDMatrix p lam (Fin.last p) 0 /
        (gllRefWeights p (Fin.last p) + 2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p)) := by
  rw [blockL1D_inv_sherman_morrison hp hlam, sub_mul, one_mul, Matrix.sub_apply,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hmul :
      (calDMatrix p lam *
        Matrix.vecMulVec (Pi.single (Fin.last p) (1 : ℝ)) (Pi.single (Fin.last p) (1 : ℝ)) *
        calDMatrix p lam) (Fin.last p) 0 =
      calDMatrix p lam (Fin.last p) (Fin.last p) * calDMatrix p lam (Fin.last p) 0 := by
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply]
  have hden : gllRefWeights p (Fin.last p) +
      2 * lam * calDMatrix p lam (Fin.last p) (Fin.last p) ≠ 0 :=
    ne_of_gt (omega_add_two_lam_calD_pos hp hlam)
  rw [hmul]; field_simp; ring

/-! ### Section 3.4: Global 1D linear system and Algorithm `algo:invert_A1d` -/

/-- Block lower-triangular part `A_0` of the periodic 1D global DGSEM matrix `A_{1d}`. -/
noncomputable def blockLowerTri1D {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ) :
    Matrix (Fin Nx × Fin (p + 1)) (Fin Nx × Fin (p + 1)) ℝ :=
  Matrix.of fun ik jm ↦
    if ik.1 = jm.1 then (blockL1D p (lam ik.1) * massMatrix1D p) ik.2 jm.2
    else if ik.1.val = jm.1.val + 1 then
      -(lam ik.1) * (if ik.2 = 0 ∧ jm.2 = Fin.last p then 1 else 0)
    else 0

theorem blockLowerTri1D_def {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ) :
    blockLowerTri1D p lam =
      Matrix.of fun ik jm ↦
        if ik.1 = jm.1 then (blockL1D p (lam ik.1) * massMatrix1D p) ik.2 jm.2
        else if ik.1.val = jm.1.val + 1 then
          -(lam ik.1) * (if ik.2 = 0 ∧ jm.2 = Fin.last p then 1 else 0)
        else 0 := by rfl

@[simp]
theorem blockLowerTri1D_apply {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ)
    (i j : Fin Nx) (k m : Fin (p + 1)) :
    blockLowerTri1D p lam (i, k) (j, m) =
      if i = j then (blockL1D p (lam i) * massMatrix1D p) k m
      else if i.val = j.val + 1 then -(lam i) * (if k = 0 ∧ m = Fin.last p then 1 else 0)
      else 0 := by rfl

/-- Global 1D periodic backward-Euler DGSEM system matrix `A_{1d}` (`eq:global_lin_sys_1D`). -/
noncomputable def globalMatrix1D {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) :
    Matrix (Fin Nx × Fin (p + 1)) (Fin Nx × Fin (p + 1)) ℝ :=
  blockLowerTri1D p lam -
    lam 0 •
      Matrix.vecMulVec (Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ))
        (Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ))

theorem globalMatrix1D_def {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) :
    globalMatrix1D p lam =
      blockLowerTri1D p lam -
        lam 0 •
          Matrix.vecMulVec (Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ))
            (Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ)) := by rfl

/-- Rank-one decomposition `A_{1d} = A_0 - λ_0 e_0^0 (e_{N_x - 1}^p)ᵀ` (Section 3.4). -/
theorem globalMatrix1D_eq_sub_rankOne {Nx : ℕ} [NeZero Nx] (p : ℕ) (lam : Fin Nx → ℝ) :
    globalMatrix1D p lam =
      blockLowerTri1D p lam -
        lam 0 •
          Matrix.vecMulVec (Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ))
            (Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ)) := by rfl

/-- Global 1D block-diagonal mass matrix `M_{1d} = I_{N_x} ⊗ M` (`eq:global_lin_sys_1D`). -/
noncomputable def globalMass1D {Nx : ℕ} (p : ℕ) :
    Matrix (Fin Nx × Fin (p + 1)) (Fin Nx × Fin (p + 1)) ℝ :=
  Matrix.of fun ik jm ↦ if ik.1 = jm.1 then massMatrix1D p ik.2 jm.2 else 0

theorem globalMass1D_def {Nx : ℕ} (p : ℕ) :
    globalMass1D (Nx := Nx) p =
      Matrix.of fun ik jm ↦ if ik.1 = jm.1 then massMatrix1D p ik.2 jm.2 else 0 := by rfl

@[simp]
theorem globalMass1D_apply {Nx : ℕ} (p : ℕ) (i j : Fin Nx) (k m : Fin (p + 1)) :
    globalMass1D p (i, k) (j, m) = if i = j then massMatrix1D p k m else 0 := by rfl

private theorem blockL1D_mul_massMatrix1D_mulVec_apply {p : ℕ} (hp : 1 ≤ p) (l : ℝ)
    (u : Fin (p + 1) → ℝ) (k : Fin (p + 1)) :
    ((blockL1D p l * massMatrix1D p) *ᵥ u) k =
      (gllRefWeights p k / 2) * u k +
        l * (-∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * u m +
          (if k = Fin.last p then u (Fin.last p) else 0)) := by
  have hω : gllRefWeights p (Fin.last p) ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
  have hMu : massMatrix1D p *ᵥ u = fun m ↦ (gllRefWeights p m / 2) * u m := by
    ext m; simp [massMatrix1D_def, Matrix.mulVec_diagonal]
  rw [← Matrix.mulVec_mulVec, hMu]
  change ∑ m : Fin (p + 1), blockL1D p l k m * ((gllRefWeights p m / 2) * u m) = _
  have hentry : ∀ m : Fin (p + 1), blockL1D p l k m * ((gllRefWeights p m / 2) * u m) =
      (if k = m then (gllRefWeights p k / 2) * u k else 0) +
        (-(l * (gllRefWeights p m * gllDiffMatrix p m k * u m)) +
          if k = Fin.last p ∧ m = Fin.last p then l * u (Fin.last p) else 0) := by
    intro m
    rw [blockL1D_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      calLMatrix_apply]
    by_cases hkm : k = m
    · subst hkm; by_cases hkp : k = Fin.last p
      · subst hkp; simp only [↓reduceIte, and_self]; field_simp [hω]; ring
      · simp only [↓reduceIte, hkp, and_self]; ring
    · have hnot : ¬ (k = Fin.last p ∧ m = Fin.last p) := fun ⟨h1, h2⟩ ↦ hkm (h1.trans h2.symm)
      simp only [hkm, ↓reduceIte, hnot]; ring
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have h2 : ∑ m : Fin (p + 1), (if k = Fin.last p ∧ m = Fin.last p then l * u (Fin.last p) else 0) =
      if k = Fin.last p then l * u (Fin.last p) else 0 := by
    by_cases hkp : k = Fin.last p <;> simp [hkp]
  rw [h2]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hkp : k = Fin.last p <;> simp [hkp]; ring

private theorem blockLowerTri1D_mulVec_apply {Nx : ℕ} (p : ℕ) (lam : Fin Nx → ℝ)
    (U : Fin Nx × Fin (p + 1) → ℝ) (i : Fin Nx) (k : Fin (p + 1)) :
    (blockLowerTri1D p lam *ᵥ U) (i, k) =
      ((blockL1D p (lam i) * massMatrix1D p) *ᵥ fun m ↦ U (i, m)) k -
        if hi : 0 < i.val then
          if k = 0 then lam i * U (⟨i.val - 1, by omega⟩, Fin.last p) else 0
        else 0 := by
  change ∑ jm : Fin Nx × Fin (p + 1), blockLowerTri1D p lam (i, k) jm * U jm = _
  rw [Fintype.sum_prod_type]
  set f : Fin Nx → ℝ := fun j ↦
    if i = j then ((blockL1D p (lam i) * massMatrix1D p) *ᵥ fun m ↦ U (i, m)) k
    else if i.val = j.val + 1 then if k = 0 then -(lam i) * U (j, Fin.last p) else 0 else 0
  have hsplit : ∀ j : Fin Nx, ∑ m : Fin (p + 1), blockLowerTri1D p lam (i, k) (j, m) * U (j, m) =
      f j := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [f, blockLowerTri1D_apply, ↓reduceIte]; rfl
    · by_cases hsucc : i.val = j.val + 1
      · simp only [f, blockLowerTri1D_apply, hij, ↓reduceIte, hsucc]
        by_cases hk : k = 0 <;> simp [hk]
      · simp [f, blockLowerTri1D_apply, hij, hsucc]
  simp_rw [hsplit]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hfi : f i = ((blockL1D p (lam i) * massMatrix1D p) *ᵥ fun m ↦ U (i, m)) k := by simp [f]
  rw [hfi]; by_cases hi : 0 < i.val
  · set j₀ : Fin Nx := ⟨i.val - 1, by omega⟩
    have hne : j₀ ≠ i := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀] at hv; omega
    have hsub : ∑ j ∈ Finset.univ.erase i, f j =
        if k = 0 then -lam i * U (j₀, Fin.last p) else 0 := by
      rw [Finset.sum_eq_single j₀]
      · simp [f, hne.symm, show i.val = j₀.val + 1 by dsimp [j₀]; omega]
      · intro j hj hjj₀
        simp [f, (Finset.mem_erase.mp hj).1.symm,
          show i.val ≠ j.val + 1 from fun h ↦ hjj₀ (Fin.ext (by dsimp [j₀]; omega))]
      · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₀⟩)).elim
    simp only [hsub, hi, ↓reduceDIte]; by_cases hk : k = 0 <;> simp [hk]; ring
  · have hzero : ∑ j ∈ Finset.univ.erase i, f j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [f, (Finset.mem_erase.mp hj).1.symm, show i.val ≠ j.val + 1 by omega]
    simp only [hzero, hi, ↓reduceDIte, add_zero, sub_zero]

private theorem globalMatrix1D_mulVec_apply {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    (lam : Fin Nx → ℝ) (U : Fin Nx × Fin (p + 1) → ℝ) (i : Fin Nx) (k : Fin (p + 1)) :
    (globalMatrix1D p lam *ᵥ U) (i, k) =
      (gllRefWeights p k / 2) * U (i, k) +
        lam i * (-∑ m : Fin (p + 1), gllRefWeights p m * gllDiffMatrix p m k * U (i, m) +
          (if k = Fin.last p then U (i, Fin.last p) else 0) -
          (if k = 0 then U (i - 1, Fin.last p) else 0)) := by
  rw [globalMatrix1D_def, Matrix.sub_mulVec, Pi.sub_apply, blockLowerTri1D_mulVec_apply,
    blockL1D_mul_massMatrix1D_mulVec_apply hp, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    vecMulVec_mulVec_comm]
  have hdot : Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ) ⬝ᵥ U = U (0 - 1, Fin.last p) := by
    simp [dotProduct, Pi.single_apply]
  rw [Pi.smul_apply, smul_eq_mul, hdot, Pi.single_apply]
  by_cases hi0 : i = 0
  · subst hi0; have hnot : ¬ (0 < (0 : Fin Nx).val) := by simp
    simp only [hnot, ↓reduceDIte, sub_zero]; by_cases hk : k = 0 <;> simp [hk]; ring
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi0 (Fin.ext hv)
    have hpred : (⟨i.val - 1, by omega⟩ : Fin Nx) = i - 1 :=
      Fin.ext (by rw [Fin.val_sub_one_of_ne_zero hi0])
    simp only [hpos, ↓reduceDIte, hpred]; by_cases hk : k = 0 <;> simp [hi0, hk]; ring

private theorem globalMass1D_mulVec_apply {Nx : ℕ} (p : ℕ) (U : Fin Nx × Fin (p + 1) → ℝ)
    (i : Fin Nx) (k : Fin (p + 1)) :
    (globalMass1D p *ᵥ U) (i, k) = (gllRefWeights p k / 2) * U (i, k) := by
  change ∑ jm : Fin Nx × Fin (p + 1), globalMass1D p (i, k) jm * U jm = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin Nx, ∑ m : Fin (p + 1), globalMass1D p (i, k) (j, m) * U (j, m) =
      if i = j then (gllRefWeights p k / 2) * U (i, k) else 0 := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp [globalMass1D_apply, massMatrix1D_apply]
    · simp [globalMass1D_apply, hij]
  simp_rw [h1]; simp

/-- Equivalence between the global 1D linear system `A_{1d} U^{(n+1)} = M_{1d} U^{(n)}`
(`eq:global_lin_sys_1D`) and the componentwise scheme `IsDGSEM1DSolution`. -/
theorem globalMatrix1D_mulVec_eq_iff_isDGSEM1DSolution {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    (lam : Fin Nx → ℝ) (Un Un1 : Fin Nx → Fin (p + 1) → ℝ) :
    globalMatrix1D p lam *ᵥ Function.uncurry Un1 = globalMass1D p *ᵥ Function.uncurry Un ↔
      IsDGSEM1DSolution p lam Un Un1 := by
  rw [isDGSEM1DSolution_def]
  exact ⟨fun h i k ↦ by
    have hik := congrFun h (i, k)
    rwa [globalMatrix1D_mulVec_apply hp, globalMass1D_mulVec_apply] at hik,
    fun h ↦ funext fun ⟨i, k⟩ ↦ by
      rw [globalMatrix1D_mulVec_apply hp, globalMass1D_mulVec_apply]; exact h i k⟩

/-- For `p ≥ 1` and `λ_i > 0`, the block lower-triangular matrix `A_0` is invertible
(Section 3.4). -/
theorem isUnit_blockLowerTri1D {Nx : ℕ} {p : ℕ} (hp : 1 ≤ p) {lam : Fin Nx → ℝ}
    (hlam : ∀ i, 0 < lam i) : IsUnit (blockLowerTri1D p lam) := by
  refine isUnit_of_mulVec_eq_zero_imp fun W hW ↦ ?_
  have hcell : ∀ n : ℕ, ∀ hn : n < Nx, ∀ k : Fin (p + 1), W (⟨n, hn⟩, k) = 0 := by
    intro n; induction n with
    | zero =>
      intro hn; set i₀ : Fin Nx := ⟨0, hn⟩
      refine fun k ↦ congrFun (mulVec_eq_zero_of_isUnit (v := fun m ↦ W (i₀, m))
        (isUnit_blockL1D_mul_massMatrix1D hp (hlam i₀)) (funext fun m ↦ ?_)) k
      have hk := congrFun hW (i₀, m); have hnot : ¬ (0 < i₀.val) := by simp [i₀]
      rw [blockLowerTri1D_mulVec_apply] at hk
      simp only [hnot, ↓reduceDIte, sub_zero] at hk; exact hk
    | succ n ih =>
      intro hn; set i : Fin Nx := ⟨n + 1, hn⟩
      have hprev : W (⟨n, by omega⟩, Fin.last p) = 0 := ih (by omega) (Fin.last p)
      refine fun k ↦ congrFun (mulVec_eq_zero_of_isUnit (v := fun m ↦ W (i, m))
        (isUnit_blockL1D_mul_massMatrix1D hp (hlam i)) (funext fun m ↦ ?_)) k
      have hk := congrFun hW (i, m); have hpos : 0 < i.val := Nat.succ_pos n
      have hsub0 : (⟨i.val - 1, by omega⟩ : Fin Nx) = ⟨n, by omega⟩ := Fin.ext (by simp [i])
      rw [blockLowerTri1D_mulVec_apply] at hk
      simp only [hpos, ↓reduceDIte, hsub0, hprev, mul_zero, ite_self, sub_zero] at hk; exact hk
  ext ⟨i, k⟩; exact hcell i.val i.isLt k

/-- For `p ≥ 1` and `λ_i > 0`, the periodic global 1D DGSEM matrix `A_{1d}` is unconditionally
invertible (Section 3.4, `eq:global_lin_sys_1D`), proved via discrete `L²` energy / SBP. -/
theorem isUnit_globalMatrix1D {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p) {lam : Fin Nx → ℝ}
    (hlam : ∀ i, 0 < lam i) : IsUnit (globalMatrix1D p lam) := by
  refine isUnit_of_mulVec_eq_zero_imp fun W hzero ↦ ?_
  set E : Fin Nx → ℝ := fun i ↦
    (lam i)⁻¹ * ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * (W (i, k)) ^ 2
  have hcell : ∀ i : Fin Nx, E i +
      ((W (i, Fin.last p)) ^ 2 / 2 + (W (i, 0)) ^ 2 / 2 -
        W (i, 0) * W (i - 1, Fin.last p)) = 0 := by
    intro i
    have hsum : ∑ k : Fin (p + 1), (lam i)⁻¹ * W (i, k) * (globalMatrix1D p lam *ᵥ W) (i, k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero]; simp
    have hlam_ne : lam i ≠ 0 := ne_of_gt (hlam i)
    have hterm : ∀ k : Fin (p + 1),
        (lam i)⁻¹ * W (i, k) * (globalMatrix1D p lam *ᵥ W) (i, k) =
          (lam i)⁻¹ * ((gllRefWeights p k / 2) * (W (i, k)) ^ 2) +
            (-(∑ m, gllRefWeights p m * gllDiffMatrix p m k * (W (i, k) * W (i, m))) +
              (if k = Fin.last p then (W (i, Fin.last p)) ^ 2 else 0) -
              (if k = 0 then W (i, 0) * W (i - 1, Fin.last p) else 0)) := fun k ↦ by
      rw [globalMatrix1D_mulVec_apply hp]
      have hms : W (i, k) * ∑ m, gllRefWeights p m * gllDiffMatrix p m k * W (i, m) =
          ∑ m, gllRefWeights p m * gllDiffMatrix p m k * (W (i, k) * W (i, m)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      have h0p : Fin.last p ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
      rw [← hms]; by_cases hkp : k = Fin.last p
      · subst hkp; simp only [↓reduceIte, h0p]; field_simp [hlam_ne]; ring
      · by_cases hk0 : k = 0
        · subst hk0; simp only [hkp, ↓reduceIte]; field_simp [hlam_ne]; ring
        · simp only [hkp, hk0, ↓reduceIte]; field_simp [hlam_ne]; ring
    simp_rw [hterm] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    rw [gll_sbp_bilin_symm hp (fun k m ↦ W (i, k) * W (i, m)) (fun _ _ ↦ mul_comm _ _)] at hsum
    dsimp only [E]
    linarith [show W (i, Fin.last p) * W (i, Fin.last p) = (W (i, Fin.last p)) ^ 2 by ring,
      show W (i, 0) * W (i, 0) = (W (i, 0)) ^ 2 by ring]
  have hshift : ∑ i : Fin Nx, (W (i, Fin.last p)) ^ 2 / 2 =
      ∑ i : Fin Nx, (W (i - 1, Fin.last p)) ^ 2 / 2 :=
    (Equiv.sum_comp (Equiv.subRight (1 : Fin Nx)) fun i ↦ (W (i, Fin.last p)) ^ 2 / 2).symm
  have htot : ∑ i : Fin Nx, E i + ∑ i : Fin Nx, (W (i, 0) - W (i - 1, Fin.last p)) ^ 2 / 2 = 0 := by
    have hsum0 : ∑ i : Fin Nx, (E i +
        ((W (i, Fin.last p)) ^ 2 / 2 + (W (i, 0)) ^ 2 / 2 -
          W (i, 0) * W (i - 1, Fin.last p))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcell i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hsum0
    simpa only [show ∀ i : Fin Nx, (W (i - 1, Fin.last p)) ^ 2 / 2 + (W (i, 0)) ^ 2 / 2 -
      W (i, 0) * W (i - 1, Fin.last p) = (W (i, 0) - W (i - 1, Fin.last p)) ^ 2 / 2 from
      fun _ ↦ by ring] using hsum0
  have hnn : ∀ i : Fin Nx, 0 ≤ E i := fun i ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt (hlam i)))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k))
      zero_le_two) (sq_nonneg _))
  have hnn1 : 0 ≤ ∑ i : Fin Nx, E i := Finset.sum_nonneg fun i _ ↦ hnn i
  have hnn2 : 0 ≤ ∑ i : Fin Nx, (W (i, 0) - W (i - 1, Fin.last p)) ^ 2 / 2 :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) zero_le_two
  have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp
    (by linarith : ∑ i : Fin Nx, E i = 0)
  ext ⟨i, k⟩
  have hsumk := (mul_eq_zero.mp (hi_zero i (Finset.mem_univ i))).resolve_left
    (inv_ne_zero (ne_of_gt (hlam i)))
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
    mul_nonneg (div_nonneg (le_of_lt (gllRefWeights_pos hp k')) zero_le_two)
      (sq_nonneg _)).mp hsumk k (Finset.mem_univ k)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left
    (ne_of_gt (div_pos (gllRefWeights_pos hp k) zero_lt_two)))

/-- The Sherman–Morrison denominator `1 - λ_0 e_{N_x - 1}^p · W` in Algorithm `algo:invert_A1d`
is unconditionally nonzero for `p ≥ 1` and `λ_i > 0` (even on non-uniform meshes). -/
theorem algo_invert_A1d_denom_ne_zero {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) :
    let W := (blockLowerTri1D p lam)⁻¹ *ᵥ Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ)
    1 - lam 0 * W (0 - 1, Fin.last p) ≠ 0 := by
  intro W hden
  set e0 : Fin Nx × Fin (p + 1) → ℝ := Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ)
  have hA0W : blockLowerTri1D p lam *ᵥ W = e0 := by
    dsimp only [W, e0]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockLowerTri1D hp hlam)),
      Matrix.one_mulVec]
  have hAW : globalMatrix1D p lam *ᵥ W = 0 := by
    rw [globalMatrix1D_eq_sub_rankOne, Matrix.sub_mulVec, hA0W, Matrix.smul_mulVec,
      vecMulVec_mulVec_comm, smul_smul]
    have hdot : Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ) ⬝ᵥ W = W (0 - 1, Fin.last p) := by
      simp [dotProduct, Pi.single_apply]
    rw [hdot]; ext ik
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 : (1 - lam 0 * W (0 - 1, Fin.last p)) * e0 ik = 0 := by rw [hden, zero_mul]
    linarith
  have hW0 := mulVec_eq_zero_of_isUnit (isUnit_globalMatrix1D hp hlam) hAW
  rw [hW0, Matrix.mulVec_zero] at hA0W
  have h00 := congrFun hA0W (0, 0); simp [e0] at h00

/-- Correctness of Algorithm `algo:invert_A1d` (Section 3.4): solving `A_0 V = M_{1d} U^{(n)}` and
`A_0 W = e_0^0` and setting `U^{(n+1)} = V + ((λ_0 V_{N_x-1}^p) / (1 - λ_0 W_{N_x-1}^p)) W` yields
the exact solution of `A_{1d} U^{(n+1)} = M_{1d} U^{(n)}`. -/
theorem algo_invert_A1d_correct {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p)
    {lam : Fin Nx → ℝ} (hlam : ∀ i, 0 < lam i) (Un : Fin Nx × Fin (p + 1) → ℝ) :
    let V := (blockLowerTri1D p lam)⁻¹ *ᵥ (globalMass1D p *ᵥ Un)
    let W := (blockLowerTri1D p lam)⁻¹ *ᵥ Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ)
    let Un1 := V + ((lam 0 * V (0 - 1, Fin.last p)) / (1 - lam 0 * W (0 - 1, Fin.last p))) • W
    globalMatrix1D p lam *ᵥ Un1 = globalMass1D p *ᵥ Un := by
  intro V W Un1
  have hA0_det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockLowerTri1D hp hlam)
  have hA0V : blockLowerTri1D p lam *ᵥ V = globalMass1D p *ᵥ Un := by
    dsimp only [V]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0_det, Matrix.one_mulVec]
  have hA0W : blockLowerTri1D p lam *ᵥ W = Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ) := by
    dsimp only [W]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA0_det, Matrix.one_mulVec]
  have hden : 1 - lam 0 * W (0 - 1, Fin.last p) ≠ 0 := algo_invert_A1d_denom_ne_zero hp hlam
  set α : ℝ := (lam 0 * V (0 - 1, Fin.last p)) / (1 - lam 0 * W (0 - 1, Fin.last p))
  rw [globalMatrix1D_eq_sub_rankOne, Matrix.sub_mulVec]
  have h1 : blockLowerTri1D p lam *ᵥ Un1 =
      globalMass1D p *ᵥ Un + α • Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ) := by
    dsimp only [Un1]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hA0V, hA0W]
  have h2 : (lam 0 •
      Matrix.vecMulVec (Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ))
        (Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ))) *ᵥ Un1 =
      (lam 0 * (V (0 - 1, Fin.last p) + α * W (0 - 1, Fin.last p))) •
        Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ) := by
    rw [Matrix.smul_mulVec, vecMulVec_mulVec_comm, smul_smul]
    have hdot : Pi.single ((0 - 1 : Fin Nx), Fin.last p) (1 : ℝ) ⬝ᵥ Un1 =
        V (0 - 1, Fin.last p) + α * W (0 - 1, Fin.last p) := by
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Un1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
    rw [hdot]
  have hcoeff : α = lam 0 * (V (0 - 1, Fin.last p) + α * W (0 - 1, Fin.last p)) := by
    dsimp only [α]; field_simp [hden]; ring
  rw [h1, h2, ← hcoeff, add_sub_cancel_right]

/-- On a uniform mesh `λ_i = l > 0`, the quantity `l * W_{N_x - 1}^p` in Algorithm `algo:invert_A1d`
equals `(2 l calD_{p, 0} / (ω_p + 2 l calD_{p, p})) ^ N_x`; under `SatisfiesMPPCond p l`, it lies
in `[0, 1)`, hence `0 < 1 - l * W_{N_x - 1}^p`. -/
theorem uniform_W_last_entry {Nx : ℕ} [NeZero Nx] {p : ℕ} (hp : 1 ≤ p) {l : ℝ} (hl : 0 < l) :
    let W := (blockLowerTri1D p (fun _ : Fin Nx ↦ l))⁻¹ *ᵥ
      Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ)
    l * W (0 - 1, Fin.last p) =
      (2 * l * calDMatrix p l (Fin.last p) 0 /
        (gllRefWeights p (Fin.last p) + 2 * l * calDMatrix p l (Fin.last p) (Fin.last p))) ^ Nx ∧
      (SatisfiesMPPCond p l →
        0 ≤ l * W (0 - 1, Fin.last p) ∧ l * W (0 - 1, Fin.last p) < 1 ∧
          0 < 1 - l * W (0 - 1, Fin.last p)) := by
  intro W
  set r : ℝ := 2 * l * calDMatrix p l (Fin.last p) 0 /
    (gllRefWeights p (Fin.last p) + 2 * l * calDMatrix p l (Fin.last p) (Fin.last p))
  have hB_entry : l * ((blockL1D p l * massMatrix1D p)⁻¹) (Fin.last p) 0 = r := by
    rw [blockL1D_mul_massMatrix1D_inv hp hl, massMatrix1D_inv hp, Matrix.diagonal_mul,
      blockL1D_inv_last_zero hp hl]
    have hω : gllRefWeights p (Fin.last p) ≠ 0 := ne_of_gt (gllRefWeights_pos hp (Fin.last p))
    have hden : gllRefWeights p (Fin.last p) +
        2 * l * calDMatrix p l (Fin.last p) (Fin.last p) ≠ 0 :=
      ne_of_gt (omega_add_two_lam_calD_pos hp hl)
    dsimp only [r]; field_simp
  have hA0W : blockLowerTri1D p (fun _ : Fin Nx ↦ l) *ᵥ W =
      Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ) := by
    dsimp only [W]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockLowerTri1D hp (fun _ ↦ hl))),
      Matrix.one_mulVec]
  have hB_det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_blockL1D_mul_massMatrix1D hp hl)
  have hstep : ∀ (i : Fin Nx) (c : ℝ),
      (blockL1D p l * massMatrix1D p) *ᵥ (fun m ↦ W (i, m)) =
        c • Pi.single (0 : Fin (p + 1)) (1 : ℝ) → l * W (i, Fin.last p) = c * r := by
    intro i c hblk
    have hsol : (fun m ↦ W (i, m)) =
        (blockL1D p l * massMatrix1D p)⁻¹ *ᵥ (c • Pi.single (0 : Fin (p + 1)) (1 : ℝ)) := by
      rw [← hblk, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
    have hval := congrFun hsol (Fin.last p)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    rw [hval, ← hB_entry]; ring
  have hind : ∀ n : ℕ, ∀ hn : n < Nx, l * W (⟨n, hn⟩, Fin.last p) = r ^ (n + 1) := by
    intro n; induction n with
    | zero =>
      intro hn; set i₀ : Fin Nx := ⟨0, hn⟩
      rw [pow_one, ← one_mul r]; refine hstep i₀ 1 (funext fun k ↦ ?_)
      have hk := congrFun hA0W (i₀, k)
      have hnot : ¬ (0 < i₀.val) := by simp [i₀]
      rw [blockLowerTri1D_mulVec_apply] at hk
      simp only [hnot, ↓reduceDIte, sub_zero] at hk
      rw [hk, one_smul]; by_cases hk0 : k = 0 <;> simp [i₀, hk0]
    | succ n ih =>
      intro hn; set i : Fin Nx := ⟨n + 1, hn⟩
      rw [pow_succ, ← ih (by omega)]; refine hstep i _ (funext fun k ↦ ?_)
      have hk := congrFun hA0W (i, k)
      have hpos : 0 < i.val := Nat.succ_pos n
      have hsub0 : (⟨i.val - 1, by omega⟩ : Fin Nx) = ⟨n, by omega⟩ := Fin.ext (by simp [i])
      have hi_ne : i ≠ 0 := fun h ↦ by have hv := congrArg Fin.val h; simp [i] at hv
      have hrhs : (Pi.single ((0 : Fin Nx), (0 : Fin (p + 1))) (1 : ℝ) :
          Fin Nx × Fin (p + 1) → ℝ) (i, k) = 0 := by simp [hi_ne]
      rw [blockLowerTri1D_mulVec_apply] at hk
      simp only [hpos, ↓reduceDIte, hsub0, hrhs] at hk
      by_cases hk0 : k = 0 <;> simp only [hk0, ↓reduceIte, sub_zero, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_one, mul_zero] at hk ⊢ <;> linarith
  have hNx_pos : 0 < Nx := Nat.pos_of_ne_zero (NeZero.ne Nx)
  have hfin : (0 - 1 : Fin Nx) = ⟨Nx - 1, by omega⟩ := by
    apply Fin.ext; rw [zero_sub]
    by_cases h1 : Nx = 1
    · subst h1; simp
    · have hval1 : (1 : Fin Nx).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < Nx)
      rw [Fin.val_neg', hval1, Nat.mod_eq_of_lt (by omega : Nx - 1 < Nx)]
  have hmain : l * W (0 - 1, Fin.last p) = r ^ Nx := by
    rw [hfin, hind (Nx - 1) (by omega), Nat.sub_add_cancel hNx_pos]
  refine ⟨hmain, fun hmpp ↦ ?_⟩
  rw [hmain]
  have hmpp' := (satisfiesMPPCond_def p l).mp hmpp
  have hden_pos := omega_add_two_lam_calD_pos hp hl
  have hsig_pos : 0 < sigmaCoeff p l := hmpp'.1
  rw [sigmaCoeff_def] at hsig_pos
  have hr_nonneg : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) hmpp'.2.1) (le_of_lt hden_pos)
  have hpow := pow_lt_one₀ hr_nonneg ((div_lt_one hden_pos).mpr (by linarith)) (NeZero.ne Nx)
  exact ⟨pow_nonneg hr_nonneg Nx, hpow, by linarith⟩

/-! ### Exact last Lagrange basis polynomial, endpoint weight, and L834 erratum counterexample -/

/-- Exact formula for the last GLL Lagrange basis polynomial:
`ℓ_p(X) = (1 / (p (p + 1))) (1 + X) P_p'(X)`. -/
theorem lagrangePoly_last_eq {p : ℕ} (hp : 1 ≤ p) :
    lagrangePoly p (Fin.last p) =
      Polynomial.C (1 / ((p : ℝ) * ((p : ℝ) + 1))) *
        ((1 + Polynomial.X) * (Polynomial.legendre p).derivative) := by
  have hnod := Quadrature.nodal_poly_eq_neg_mul_basis hp (Fin.last p)
  rw [Quadrature.gaussLobattoNodes_last hp, Polynomial.legendre_eval_one, mul_one,
    Polynomial.C_1] at hnod
  have hp_ne : (p : ℝ) * ((p : ℝ) + 1) ≠ 0 := by positivity
  have hX1 : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (Polynomial.eval 0) h0
  have hmul : (Polynomial.X - 1) * ((1 + Polynomial.X) * (Polynomial.legendre p).derivative) =
      (Polynomial.X - 1) *
        (Polynomial.C ((p : ℝ) * ((p : ℝ) + 1)) * lagrangePoly p (Fin.last p)) := by
    rw [lagrangePoly_def, gllRefNodes_eq_gaussLobattoNodes]
    have h1 : (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative =
        -((Polynomial.X - 1) * ((1 + Polynomial.X) * (Polynomial.legendre p).derivative)) := by ring
    rw [h1, map_neg] at hnod; linear_combination -hnod
  have hlin := mul_left_cancel₀ hX1 hmul
  rw [hlin, ← mul_assoc, ← map_mul, one_div_mul_cancel hp_ne, map_one, one_mul]

/-- Exact endpoint GLL weight: `ω_p = 2 / (p (p + 1))`. -/
theorem gllRefWeights_last_eq {p : ℕ} (hp : 1 ≤ p) :
    gllRefWeights p (Fin.last p) = 2 / ((p : ℝ) * ((p : ℝ) + 1)) := by
  rw [gllRefWeights_eq_gaussLobattoWeights, Quadrature.gaussLobattoWeights_eq hp,
    Quadrature.gaussLobattoNodes_last hp, Polynomial.legendre_eval_one, one_pow, mul_one]

/-- Counterexample to the misprinted formula for `(L_{1d}⁻¹)_{p, 0}` in Section 3.4 (line 834 of
`arXiv:2310.19521`): for `p = 1` and `λ = 1`, the true entry is `1 / 5`, whereas the misprinted
expression `2 λ calD_{p, 0} / (ω_p + 2 λ calD_{p, p})` evaluates to `2 / 5 ≠ 1 / 5`. -/
theorem erratum_L834_counterexample :
    (blockL1D 1 1)⁻¹ (Fin.last 1) 0 = 1 / 5 ∧
      2 * (1 : ℝ) * calDMatrix 1 1 (Fin.last 1) 0 /
        (gllRefWeights 1 (Fin.last 1) + 2 * 1 * calDMatrix 1 1 (Fin.last 1) (Fin.last 1)) =
        2 / 5 ∧
      (blockL1D 1 1)⁻¹ (Fin.last 1) 0 ≠
        2 * (1 : ℝ) * calDMatrix 1 1 (Fin.last 1) 0 /
          (gllRefWeights 1 (Fin.last 1) + 2 * 1 * calDMatrix 1 1 (Fin.last 1) (Fin.last 1)) := by
  have hω1 : gllRefWeights 1 (Fin.last 1) = 1 := by
    rw [gllRefWeights_last_eq (le_refl 1)]; norm_num
  have hlag1 : lagrangePoly 1 (Fin.last 1) = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
    rw [lagrangePoly_last_eq (le_refl 1), Polynomial.legendre_one, Polynomial.derivative_X, mul_one]
    congr 1; norm_num
  have hD1 : ∀ k : Fin 2, genDiffMatrix 1 1 k (Fin.last 1) = 1 / 2 := fun k ↦ by
    rw [genDiffMatrix_apply, Function.iterate_one, hlag1]; simp
  have hcalD_pp : calDMatrix 1 1 (Fin.last 1) (Fin.last 1) = 2 := by
    rw [calDMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one, genDiffMatrix_zero,
      Matrix.one_apply_eq, hD1]; norm_num
  have hcalD_p0 : calDMatrix 1 1 (Fin.last 1) 0 = 1 := by
    rw [calDMatrix_apply, Finset.sum_range_succ, Finset.sum_range_one, genDiffMatrix_zero, hD1]
    simp
  have htrue : (blockL1D 1 1)⁻¹ (Fin.last 1) 0 = 1 / 5 := by
    rw [blockL1D_inv_last_zero (le_refl 1) zero_lt_one, hω1, hcalD_p0, hcalD_pp]; norm_num
  have hmis : 2 * (1 : ℝ) * calDMatrix 1 1 (Fin.last 1) 0 /
      (gllRefWeights 1 (Fin.last 1) + 2 * 1 * calDMatrix 1 1 (Fin.last 1) (Fin.last 1)) =
        2 / 5 := by
    rw [hω1, hcalD_p0, hcalD_pp]; norm_num
  exact ⟨htrue, hmis, by rw [htrue, hmis]; norm_num⟩

end

end Papers.arxiv_2310_19521
