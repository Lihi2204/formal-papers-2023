module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengsheng Liu, Caishi Wang, Jijun Zhao,
   "Stationary Measures of Space-Inhomogeneous Three-State Quantum Walks on Line: Revisited",
   arXiv:2310.08898 (v1), https://arxiv.org/abs/2310.08898v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08898.ReducedMatrix

import Mathlib.Analysis.Complex.Norm

/-!
# Single-Defect Scattering Eigenstates and Stationary Measures

Formalizes the exact single-defect scattering eigenstate and closed-form stationary density for a
space-inhomogeneous three-state quantum walk on $\mathbb{Z}$ whose coin family assigns $\eta A$ at
$x = 0$ and a symmetric centrosymmetric $3 \times 3$ unitary matrix $A$ at $x \ne 0$. This unified
construction supplies the sharp repairs for both Model I and Model II
(Section 3.2 Theorem) of Liu, Wang, and Zhao (`arXiv:2310.08898v1`).

## Main declarations

- `Papers.arxiv_2310_08898.phaseMulUnitary`, `pointDefectCoin`: scalar unitary multiplication
  $\eta A$ and the point-defect coin family on $\mathbb{Z}$.
- `Papers.arxiv_2310_08898.IsSymmetricCentrosymmetric`: structural symmetry shared by
  $G^{(\phi)}$ and $A^{(\gamma)}$.
- `Papers.arxiv_2310_08898.singleDefectEigenvec`, `single_defect_eigenvector`: exact generalized
  eigenvector of `walkStep (pointDefectCoin A η hη)` with eigenvalue $\lambda = -C / a_{13}$.
- `Papers.arxiv_2310_08898.norm_sq_ansatz`, `single_defect_stationaryDensity`: closed-form
  stationary density induced by `singleDefectEigenvec`.

## Source correspondence

- Section 3: `pointDefectCoin`, `singleDefectEigenvec`,
  `single_defect_eigenvector`, `single_defect_stationaryDensity`.

## Formalization Notes

See `README.md#formalization-notes`: in Section 3, splicing homogeneous bulk solutions across
the defect at $x = 0$ without reflection/transmission mixing fails when $\eta \ne 1$.
`singleDefectEigenvec` incorporates the exact reflection/transmission amplitudes at $x = \pm 1$ and
central weight $y_0$ at $x = 0$.
-/

public section

namespace Papers.arxiv_2310_08898

open scoped BigOperators Matrix

/-- Scalar multiple of a unitary matrix by a unit-modulus complex number $\eta$ (`‖η‖ = 1`). -/
noncomputable def phaseMulUnitary (η : ℂ) (hη : ‖η‖ = 1) (A : Matrix.unitaryGroup (Fin 3) ℂ) :
    Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨η • A.1, by
    rw [Unitary.mem_iff]
    have hη_mul : star η * η = 1 := by
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hη,
        one_pow, Complex.ofReal_one]
    have hη_mul' : η * star η = 1 := by rw [mul_comm, hη_mul]
    constructor
    · rw [star_smul, smul_mul_smul, hη_mul, Unitary.coe_star_mul_self, one_smul]
    · rw [star_smul, smul_mul_smul, hη_mul', ← Unitary.coe_star, Unitary.coe_mul_star_self,
        one_smul]⟩

@[simp]
theorem phaseMulUnitary_coe (η : ℂ) (hη : ‖η‖ = 1) (A : Matrix.unitaryGroup (Fin 3) ℂ) :
    (phaseMulUnitary η hη A).1 = η • A.1 := by rfl

/-- Space-inhomogeneous coin family assigning $\eta A$ at $x = 0$ and $A$ at $x \ne 0$. -/
noncomputable def pointDefectCoin (A : Matrix.unitaryGroup (Fin 3) ℂ) (η : ℂ) (hη : ‖η‖ = 1) :
    CoinFamily :=
  fun x ↦ if x = 0 then phaseMulUnitary η hη A else A

@[simp]
theorem pointDefectCoin_zero (A : Matrix.unitaryGroup (Fin 3) ℂ) (η : ℂ) (hη : ‖η‖ = 1) :
    pointDefectCoin A η hη 0 = phaseMulUnitary η hη A := by
  simp [pointDefectCoin]

/-- Away from the defect site $x = 0$, `pointDefectCoin A η hη` coincides with $A$. -/
theorem pointDefectCoin_of_ne_zero (A : Matrix.unitaryGroup (Fin 3) ℂ) (η : ℂ) (hη : ‖η‖ = 1)
    {x : ℤ} (hx : x ≠ 0) :
    pointDefectCoin A η hη x = A := by
  simp [pointDefectCoin, hx]

/-- Symmetric and centrosymmetric structural condition shared by the Model I and Model II coins. -/
def IsSymmetricCentrosymmetric (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A 0 0 = A 2 2 ∧ A 0 1 = A 1 0 ∧ A 1 0 = A 1 2 ∧ A 1 2 = A 2 1 ∧ A 0 2 = A 2 0

@[simp]
theorem isSymmetricCentrosymmetric_iff (A : Matrix (Fin 3) (Fin 3) ℂ) :
    IsSymmetricCentrosymmetric A ↔
      A 0 0 = A 2 2 ∧ A 0 1 = A 1 0 ∧ A 1 0 = A 1 2 ∧ A 1 2 = A 2 1 ∧ A 0 2 = A 2 0 := by rfl

/-- Exact generalized eigenvector for a symmetric centrosymmetric $3 \times 3$ unitary coin $A$
with a point phase defect $\eta$ at $x = 0$, corresponding to $\lambda = -C / a_{13}$. -/
noncomputable def singleDefectEigenvec (A : Matrix (Fin 3) (Fin 3) ℂ) (η φ₁ φ₃ : ℂ) :
    ConfigSpace :=
  let lam₀ := -minorC A / A 0 2
  let k := A 0 2 / A 0 1
  let ã := A 0 0 - A 0 2
  let β := ã / lam₀
  let denom := lam₀ - η * A 1 1
  let y₀ := η * A 1 0 / denom * (φ₁ + φ₃)
  let u₁ := η * β * φ₁ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
  let w₁ := β⁻¹ * φ₃
  let uₘ₁ := β⁻¹ * φ₁
  let wₘ₁ := η * β * φ₃ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
  fun x ↦
    if x = 0 then
      mkState φ₁ y₀ φ₃
    else if 1 ≤ x then
      let ux := β ^ (x - 1) * u₁
      let wx := β ^ (1 - x) * w₁
      mkState ux (-k * (ux + wx)) wx
    else
      let ux := β ^ (x + 1) * uₘ₁
      let wx := β ^ (-x - 1) * wₘ₁
      mkState ux (-k * (ux + wx)) wx

/-- Value of `singleDefectEigenvec` at the defect site $x = 0$. -/
@[simp]
theorem singleDefectEigenvec_zero (A : Matrix (Fin 3) (Fin 3) ℂ) (η φ₁ φ₃ : ℂ) :
    singleDefectEigenvec A η φ₁ φ₃ 0 =
      mkState φ₁
        (η * A 1 0 / (-minorC A / A 0 2 - η * A 1 1) * (φ₁ + φ₃))
        φ₃ := by
  simp [singleDefectEigenvec]

/-- Value of `singleDefectEigenvec` on the positive half-line $x \ge 1$. -/
theorem singleDefectEigenvec_of_one_le (A : Matrix (Fin 3) (Fin 3) ℂ) (η φ₁ φ₃ : ℂ)
    {y : ℤ} (hy : 1 ≤ y) :
    singleDefectEigenvec A η φ₁ φ₃ y =
      let lam₀ := -minorC A / A 0 2
      let k := A 0 2 / A 0 1
      let β := (A 0 0 - A 0 2) / lam₀
      let denom := lam₀ - η * A 1 1
      let u₁ := η * β * φ₁ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
      let w₁ := β⁻¹ * φ₃
      mkState (β ^ (y - 1) * u₁) (-k * (β ^ (y - 1) * u₁ + β ^ (1 - y) * w₁))
        (β ^ (1 - y) * w₁) := by
  have hy0 : y ≠ 0 := by omega
  simp [singleDefectEigenvec, hy0, hy]

/-- Value of `singleDefectEigenvec` on the negative half-line $x \le -1$. -/
theorem singleDefectEigenvec_of_le_neg_one (A : Matrix (Fin 3) (Fin 3) ℂ) (η φ₁ φ₃ : ℂ)
    {y : ℤ} (hy : y ≤ -1) :
    singleDefectEigenvec A η φ₁ φ₃ y =
      let lam₀ := -minorC A / A 0 2
      let k := A 0 2 / A 0 1
      let β := (A 0 0 - A 0 2) / lam₀
      let denom := lam₀ - η * A 1 1
      let uₘ₁ := β⁻¹ * φ₁
      let wₘ₁ := η * β * φ₃ + η * (1 - η) * A 0 2 / denom * (φ₁ + φ₃)
      mkState (β ^ (y + 1) * uₘ₁) (-k * (β ^ (y + 1) * uₘ₁ + β ^ (-y - 1) * wₘ₁))
        (β ^ (-y - 1) * wₘ₁) := by
  have hy0 : y ≠ 0 := by omega
  have hyn : ¬(1 ≤ y) := by omega
  simp [singleDefectEigenvec, hy0, hyn]

private theorem ansatz_row_actions (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hsym : IsSymmetricCentrosymmetric A) (h01 : A 0 1 ≠ 0) (h02 : A 0 2 ≠ 0) (u w : ℂ) :
    applyMat A (mkState u (-(A 0 2 / A 0 1) * (u + w)) w) 0 = (A 0 0 - A 0 2) * u ∧
      applyMat A (mkState u (-(A 0 2 / A 0 1) * (u + w)) w) 1 =
        (-minorC A / A 0 2) * (-(A 0 2 / A 0 1) * (u + w)) ∧
      applyMat A (mkState u (-(A 0 2 / A 0 1) * (u + w)) w) 2 = (A 0 0 - A 0 2) * w := by
  rcases hsym with ⟨h00_22, h01_10, h10_12, h12_21, h02_20⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [applyMat_apply, Fin.sum_univ_three, mkState_apply_zero, mkState_apply_one,
      mkState_apply_two]
    field_simp [h01]
    ring
  · simp only [applyMat_apply, Fin.sum_univ_three, mkState_apply_zero, mkState_apply_one,
      mkState_apply_two, minorC_def]
    rw [← h01_10, ← h10_12, ← h01_10]
    field_simp [h01, h02]
    ring
  · simp only [applyMat_apply, Fin.sum_univ_three, mkState_apply_zero, mkState_apply_one,
      mkState_apply_two]
    rw [← h00_22, ← h02_20, ← h12_21, ← h10_12, ← h01_10]
    field_simp [h01]
    ring

/-- Exact eigenvector theorem for `singleDefectEigenvec` under `walkStep (pointDefectCoin A η)`. -/
theorem single_defect_eigenvector (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) (hsym : IsSymmetricCentrosymmetric A.1)
    (h22 : ‖A.1 1 1‖ < 1) (hlam_norm : ‖-minorC A.1 / A.1 0 2‖ = 1)
    (η : ℂ) (hη : ‖η‖ = 1) (φ₁ φ₃ : ℂ) :
    let lam₀ := -minorC A.1 / A.1 0 2
    walkStep (pointDefectCoin A η hη) (singleDefectEigenvec A.1 η φ₁ φ₃) =
      lam₀ • singleDefectEigenvec A.1 η φ₁ φ₃ := by
  have hã_nz : reducedA1_lem21 A.1 ≠ 0 := reducedA1_lem21_ne_zero A h_nz
  rcases A with ⟨M, hM⟩
  dsimp only at h_nz hsym h22 hlam_norm hã_nz ⊢
  let A₀ : Matrix.unitaryGroup (Fin 3) ℂ := ⟨M, hM⟩
  have hlam0 : -minorC M / M 0 2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlam_norm
    norm_num at hlam_norm
  have hã_eq : M 0 0 - M 0 2 = reducedA1_lem21 M := by
    rw [reducedA1_lem21_def, hsym.2.2.1, mul_div_cancel_right₀ _ (h_nz 1 2)]
  have hã0 : M 0 0 - M 0 2 ≠ 0 := hã_eq ▸ hã_nz
  have hβ0 : (M 0 0 - M 0 2) / (-minorC M / M 0 2) ≠ 0 := div_ne_zero hã0 hlam0
  have hdenom0 : -minorC M / M 0 2 - η * M 1 1 ≠ 0 := by
    intro h0
    have heq : -minorC M / M 0 2 = η * M 1 1 := sub_eq_zero.mp h0
    have hnorm : ‖-minorC M / M 0 2‖ = ‖M 1 1‖ := by rw [heq, norm_mul, hη, one_mul]
    linarith [hlam_norm, h22]
  have h01 : M 0 1 ≠ 0 := h_nz 0 1
  have h02 : M 0 2 ≠ 0 := h_nz 0 2
  have hrow := ansatz_row_actions M hsym h01 h02
  have hC_poly : minorC M = M 0 1 ^ 2 - M 0 2 * M 1 1 := by
    rw [minorC_def, ← hsym.2.2.1, ← hsym.2.1]
    ring
  have hlam_def : (-minorC M / M 0 2) * M 0 2 = -(M 0 1 ^ 2 - M 0 2 * M 1 1) := by
    rw [hC_poly]
    field_simp [h02]
  have hã_beta_inv :
      (M 0 0 - M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2))⁻¹) = -minorC M / M 0 2 := by
    rw [inv_div]
    field_simp [hã0]
  have hã_inv_mul : ∀ c : ℂ,
      (M 0 0 - M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2))⁻¹ * c) =
        (-minorC M / M 0 2) * c := by
    intro c
    rw [← mul_assoc, hã_beta_inv]
  have hã_zpow_mul : ∀ (e₁ e₂ : ℤ) (c : ℂ), e₁ = e₂ - 1 →
      (M 0 0 - M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2)) ^ e₁ * c) =
        (-minorC M / M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2)) ^ e₂ * c) := by
    intro e₁ e₂ c he
    rw [he, zpow_sub_one₀ hβ0]
    calc (M 0 0 - M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2)) ^ e₂ *
            ((M 0 0 - M 0 2) / (-minorC M / M 0 2))⁻¹ * c)
      _ = ((M 0 0 - M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2))⁻¹)) *
            (((M 0 0 - M 0 2) / (-minorC M / M 0 2)) ^ e₂ * c) := by ring
      _ = (-minorC M / M 0 2) * (((M 0 0 - M 0 2) / (-minorC M / M 0 2)) ^ e₂ * c) := by
            rw [hã_beta_inv]
  funext x
  rw [walkStep_apply_coords, Pi.smul_apply]
  rcases lt_trichotomy x (-1) with hx_lt2 | rfl | hx_gt_m1
  · -- Case x ≤ -2
    rw [pointDefectCoin_of_ne_zero A₀ η hη (by omega),
      pointDefectCoin_of_ne_zero A₀ η hη (by omega),
      pointDefectCoin_of_ne_zero A₀ η hη (by omega),
      singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : x - 1 ≤ -1),
      singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : x ≤ -1),
      singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : x + 1 ≤ -1)]
    dsimp only [A₀]
    simp only [smul_mkState]
    rw [mkState_eq_iff]
    refine ⟨?_, (hrow _ _).2.1, ?_⟩
    · rw [(hrow _ _).1]
      exact hã_zpow_mul (x - 1 + 1) (x + 1) _ (by ring)
    · rw [(hrow _ _).2.2]
      exact hã_zpow_mul (-(x + 1) - 1) (-x - 1) _ (by ring)
  · -- Case x = -1
    rw [pointDefectCoin_of_ne_zero A₀ η hη (by omega),
      pointDefectCoin_of_ne_zero A₀ η hη (by omega),
      show (-1 : ℤ) + 1 = 0 by ring, pointDefectCoin_zero,
      singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : (-1 : ℤ) - 1 ≤ -1),
      singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : (-1 : ℤ) ≤ -1),
      singleDefectEigenvec_zero]
    dsimp only [A₀]
    simp only [smul_mkState]
    rw [mkState_eq_iff]
    refine ⟨?_, (hrow _ _).2.1, ?_⟩
    · rw [(hrow _ _).1]
      exact hã_zpow_mul ((-1 : ℤ) - 1 + 1) (-1 + 1) _ (by ring)
    · simp only [phaseMulUnitary_coe, applyMat_apply, Fin.sum_univ_three, Matrix.smul_apply,
        smul_eq_mul, mkState_apply_zero, mkState_apply_one, mkState_apply_two,
        show -(-1 : ℤ) - 1 = 0 by norm_num, zpow_zero, one_mul]
      rw [← hsym.2.2.2.2, ← hsym.2.2.2.1, ← hsym.2.2.1, ← hsym.2.1, ← hsym.1]
      generalize hlam_g : -minorC M / M 0 2 = lam₀ at hlam0 hdenom0 hlam_def ⊢
      generalize hden_g : lam₀ - η * M 1 1 = den at hdenom0 ⊢
      field_simp
      rw [← hden_g]
      linear_combination η ^ 2 * (φ₁ + φ₃) * hlam_def
  · rcases lt_trichotomy x 0 with hx_between | rfl | hx_pos
    · omega
    · -- Case x = 0
      rw [pointDefectCoin_of_ne_zero A₀ η hη (by omega), pointDefectCoin_zero,
        pointDefectCoin_of_ne_zero A₀ η hη (by omega),
        singleDefectEigenvec_of_le_neg_one M η φ₁ φ₃ (by omega : (0 : ℤ) - 1 ≤ -1),
        singleDefectEigenvec_zero,
        singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ (0 : ℤ) + 1)]
      dsimp only [A₀]
      simp only [smul_mkState]
      rw [mkState_eq_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [(hrow _ _).1, show (0 : ℤ) - 1 + 1 = 0 by norm_num, zpow_zero, one_mul]
        exact hã_inv_mul φ₁
      · simp only [phaseMulUnitary_coe, applyMat_apply, Fin.sum_univ_three, Matrix.smul_apply,
          smul_eq_mul, mkState_apply_zero, mkState_apply_one, mkState_apply_two]
        rw [← hsym.2.2.1, ← hsym.2.1]
        generalize hlam_g : -minorC M / M 0 2 = lam₀ at hdenom0 ⊢
        generalize hden_g : lam₀ - η * M 1 1 = den at hdenom0 ⊢
        field_simp
        rw [← hden_g]
        ring
      · rw [(hrow _ _).2.2, show (1 : ℤ) - ((0 : ℤ) + 1) = 0 by norm_num, zpow_zero, one_mul]
        exact hã_inv_mul φ₃
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hx_pos) with rfl | hx_ge2
      · -- Case x = 1
        rw [show (0 + 1 : ℤ) - 1 = 0 by ring, pointDefectCoin_zero,
          pointDefectCoin_of_ne_zero A₀ η hη (by omega),
          pointDefectCoin_of_ne_zero A₀ η hη (by omega),
          singleDefectEigenvec_zero,
          singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ (0 + 1 : ℤ)),
          singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ (0 + 1 : ℤ) + 1)]
        dsimp only [A₀]
        simp only [smul_mkState]
        rw [mkState_eq_iff]
        refine ⟨?_, (hrow _ _).2.1, ?_⟩
        · simp only [phaseMulUnitary_coe, applyMat_apply, Fin.sum_univ_three, Matrix.smul_apply,
            smul_eq_mul, mkState_apply_zero, mkState_apply_one, mkState_apply_two,
            add_sub_cancel_right, zpow_zero, one_mul]
          rw [← hsym.2.1]
          generalize hlam_g : -minorC M / M 0 2 = lam₀ at hlam0 hdenom0 hlam_def ⊢
          generalize hden_g : lam₀ - η * M 1 1 = den at hdenom0 ⊢
          field_simp
          rw [← hden_g]
          linear_combination η ^ 2 * (φ₁ + φ₃) * hlam_def
        · rw [(hrow _ _).2.2]
          exact hã_zpow_mul (1 - ((0 + 1 : ℤ) + 1)) (1 - (0 + 1)) _ (by ring)
      · -- Case x ≥ 2
        rw [pointDefectCoin_of_ne_zero A₀ η hη (by omega),
          pointDefectCoin_of_ne_zero A₀ η hη (by omega),
          pointDefectCoin_of_ne_zero A₀ η hη (by omega),
          singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ x - 1),
          singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ x),
          singleDefectEigenvec_of_one_le M η φ₁ φ₃ (by omega : 1 ≤ x + 1)]
        dsimp only [A₀]
        simp only [smul_mkState]
        rw [mkState_eq_iff]
        refine ⟨?_, (hrow _ _).2.1, ?_⟩
        · rw [(hrow _ _).1]
          exact hã_zpow_mul (x - 1 - 1) (x - 1) _ (by ring)
        · rw [(hrow _ _).2.2]
          exact hã_zpow_mul (1 - (x + 1)) (1 - x) _ (by ring)

/-- Norm-squared formula for the reduced-matrix ansatz vector $(u, -k(u+w), w)^T$. -/
theorem norm_sq_ansatz (k u w : ℂ) :
    ‖mkState u (-k * (u + w)) w‖ ^ 2 =
      (1 + Complex.normSq k) * (‖u‖ ^ 2 + ‖w‖ ^ 2) +
        (2 * Complex.normSq k) * (u * star w).re := by
  rw [mkState_norm_sq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_neg,
    Complex.normSq_add, RCLike.star_def]
  ring

/-- Closed-form stationary density associated with `singleDefectEigenvec` when `‖ã‖ = 1`. -/
theorem single_defect_stationaryDensity (A : Matrix.unitaryGroup (Fin 3) ℂ)
    (h_nz : ∀ i j, A.1 i j ≠ 0) (hsym : IsSymmetricCentrosymmetric A.1)
    (h22 : ‖A.1 1 1‖ < 1) (hlam_norm : ‖-minorC A.1 / A.1 0 2‖ = 1)
    (hã_norm : ‖A.1 0 0 - A.1 0 2‖ = 1) (η : ℂ) (hη : ‖η‖ = 1) (φ₁ φ₃ : ℂ) :
    let lam₀ := -minorC A.1 / A.1 0 2
    let k := A.1 0 2 / A.1 0 1
    let β := (A.1 0 0 - A.1 0 2) / lam₀
    let denom := lam₀ - η * A.1 1 1
    let y₀ := η * A.1 1 0 / denom * (φ₁ + φ₃)
    let u₁ := η * β * φ₁ + η * (1 - η) * A.1 0 2 / denom * (φ₁ + φ₃)
    let w₁ := β⁻¹ * φ₃
    let uₘ₁ := β⁻¹ * φ₁
    let wₘ₁ := η * β * φ₃ + η * (1 - η) * A.1 0 2 / denom * (φ₁ + φ₃)
    let μ : ℤ → ℝ := fun x ↦
      if x = 0 then
        ‖φ₁‖ ^ 2 + ‖y₀‖ ^ 2 + ‖φ₃‖ ^ 2
      else if 1 ≤ x then
        (1 + Complex.normSq k) * (‖u₁‖ ^ 2 + ‖w₁‖ ^ 2) +
          (2 * Complex.normSq k) * (β ^ (2 * (x - 1)) * u₁ * star w₁).re
      else
        (1 + Complex.normSq k) * (‖uₘ₁‖ ^ 2 + ‖wₘ₁‖ ^ 2) +
          (2 * Complex.normSq k) * (β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁).re
    μ ∈ StationaryDensities (pointDefectCoin A η hη) := by
  dsimp only
  set lam₀ : ℂ := -minorC A.1 / A.1 0 2
  set k : ℂ := A.1 0 2 / A.1 0 1
  set β : ℂ := (A.1 0 0 - A.1 0 2) / lam₀
  have hβ_norm : ‖β‖ = 1 := by
    rw [norm_div, hã_norm, hlam_norm, div_one]
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hβ_norm
    norm_num at hβ_norm
  have hβ_star : ∀ m : ℤ, star (β ^ m) = β ^ (-m) := by
    intro m
    have hmul : β * star β = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hβ_norm, one_pow, Complex.ofReal_one]
    have hinv : star β = β⁻¹ := (inv_eq_of_mul_eq_one_right hmul).symm
    rw [star_zpow₀, hinv, zpow_neg, inv_zpow]
  have heig := single_defect_eigenvector A h_nz hsym h22 hlam_norm η hη φ₁ φ₃
  have hmem := eigenvector_mem_stationaryDensities (pointDefectCoin A η hη)
    (singleDefectEigenvec A.1 η φ₁ φ₃) lam₀ hlam_norm heig
  convert hmem using 1
  ext x
  rw [positionDensity_apply]
  dsimp only [singleDefectEigenvec]
  split_ifs with hx0 hx1
  · rw [mkState_norm_sq]
  · rw [norm_sq_ansatz]
    set u₁ : ℂ := η * β * φ₁ + η * (1 - η) * A.1 0 2 / (lam₀ - η * A.1 1 1) * (φ₁ + φ₃)
    set w₁ : ℂ := β⁻¹ * φ₃
    have hn1 : ‖β ^ (x - 1) * u₁‖ ^ 2 = ‖u₁‖ ^ 2 := by
      rw [norm_mul, norm_zpow, hβ_norm, one_zpow, one_mul]
    have hn2 : ‖β ^ (1 - x) * w₁‖ ^ 2 = ‖w₁‖ ^ 2 := by
      rw [norm_mul, norm_zpow, hβ_norm, one_zpow, one_mul]
    have hcross : (β ^ (x - 1) * u₁) * star (β ^ (1 - x) * w₁) =
        β ^ (2 * (x - 1)) * u₁ * star w₁ := by
      rw [star_mul, hβ_star (1 - x)]
      have hexp : β ^ (x - 1) * β ^ (-(1 - x)) = β ^ (2 * (x - 1)) := by
        rw [← zpow_add₀ hβ0]
        congr 1
        ring
      calc β ^ (x - 1) * u₁ * (star w₁ * β ^ (-(1 - x)))
        _ = (β ^ (x - 1) * β ^ (-(1 - x))) * u₁ * star w₁ := by ring
        _ = β ^ (2 * (x - 1)) * u₁ * star w₁ := by rw [hexp]
    rw [hn1, hn2, hcross]
  · rw [norm_sq_ansatz]
    set uₘ₁ : ℂ := β⁻¹ * φ₁
    set wₘ₁ : ℂ := η * β * φ₃ + η * (1 - η) * A.1 0 2 / (lam₀ - η * A.1 1 1) * (φ₁ + φ₃)
    have hn1 : ‖β ^ (x + 1) * uₘ₁‖ ^ 2 = ‖uₘ₁‖ ^ 2 := by
      rw [norm_mul, norm_zpow, hβ_norm, one_zpow, one_mul]
    have hn2 : ‖β ^ (-x - 1) * wₘ₁‖ ^ 2 = ‖wₘ₁‖ ^ 2 := by
      rw [norm_mul, norm_zpow, hβ_norm, one_zpow, one_mul]
    have hcross : (β ^ (x + 1) * uₘ₁) * star (β ^ (-x - 1) * wₘ₁) =
        β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁ := by
      rw [star_mul, hβ_star (-x - 1)]
      have hexp : β ^ (x + 1) * β ^ (-(-x - 1)) = β ^ (2 * (x + 1)) := by
        rw [← zpow_add₀ hβ0]
        congr 1
        ring
      calc β ^ (x + 1) * uₘ₁ * (star wₘ₁ * β ^ (-(-x - 1)))
        _ = (β ^ (x + 1) * β ^ (-(-x - 1))) * uₘ₁ * star wₘ₁ := by ring
        _ = β ^ (2 * (x + 1)) * uₘ₁ * star wₘ₁ := by rw [hexp]
    rw [hn1, hn2, hcross]

end Papers.arxiv_2310_08898
