module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_04084.BlockSubproblem

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Root-Incident Edge Subproblem (Proposition 2) and Section 3.2 Errata Counterexamples

This module formalizes the root-incident edge block-coordinate ascent subproblem and Proposition
2 (Section 3.2, lines 528–546), Higham's nearest
PSD projection certification for its closed-form solution, and two concrete `Fin 2` counterexamples
to compiled-source discrepancies in Section 3.2 of Naoki Marumo, Takeru Matsuda, and Yuto
Miyatake, *Modelling the discretization error of initial value problems using the Wishart
distribution* (`arXiv:2306.04084v1`).

1. **Root-incident edge subproblem and Proposition 2**:
   For an edge `e = (0, j)` incident to the root (`i = 0`, `j ≠ 0`) with positive-definite base
   covariance `Γ ≻ O`, weight `k_j > 0`, and symmetric `B ∈ 𝕊^p`, maximizing
   `-tr(Y Γ⁻¹) + k_j log det(B + k_j⁻¹ Y)` (`subproblemTwoObj`) over
   `{Y ∈ 𝕊_+^p | -k_j B ≺ Y}` (`subproblemTwoFeasible`) has the unique global maximizer
   `Y* = k_j Γ^{1/2} proj_{𝕊_+^p}(I - Γ^{-1/2} B Γ^{-1/2}) Γ^{1/2}` (`subproblemTwoSol`), where
   `proj_{𝕊_+^p}` is certified as the unique Euclidean (Frobenius) nearest PSD matrix via Higham's
   projection theorem (`subproblemTwoSol_higham_projection`, `subproblemTwoSol_isBestApprox`).

2. **Compiled-source discrepancy counterexamples (Section 3.2)**:
   - `not_posDef_subproblemOne_proof_intermediate_finTwo`: refutes the intermediate strict Loewner
     inequality `X* ≻ (k_i k_j / (k_i + k_j)) proj_{𝕊_+^p}(-(k_j / k_i) C - C)` claimed in the
     proof of Proposition 1 (`arxiv_v2.tex`, lines 501–503), because both PSD projections vanish
     when `C ⪰ I`.
   - `subproblemOneSol_ne_subproblemTwoSol_finTwo`: witnesses that `subproblemOneSol` and
     `subproblemTwoSol` differ on `Fin 2` for `Γ = A = I_2`, `B = 0`, `k_i = k_j = 1`, refuting
     the cross-reference to `\eqref{sub_opt_problem}` instead of `\eqref{sub_opt_problem_0j}` in
     the statement of Proposition 2 (`arxiv_v2.tex`, line 540).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

* `subproblemTwoFeasible`, `subproblemTwoFeasible_def`, `subproblemTwoFeasible_iff`,
  `subproblemTwoFeasible_iff_scaled`.
* `subproblemTwoObj`, `subproblemTwoObj_def`.
* `subproblemTwoSol`, `subproblemTwoSol_def`, `subproblemTwoSol_eq_of_isSymm`,
  `subproblemTwoSol_higham_projection`, `subproblemTwoSol_isBestApprox`,
  `subproblemTwoSol_feasible`, `subproblemTwoSol_isMaxOn`, `eq_subproblemTwoSol_of_isMaxOn`,
  `subproblemTwoSol_kkt`.
* `not_posDef_subproblemOne_proof_intermediate_finTwo`,
  `subproblemOneSol_ne_subproblemTwoSol_finTwo`.

## Source correspondence

* `arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 3.2):
  * Equation `\eqref{sub_opt_problem_0j}` (lines 528–537): `subproblemTwoFeasible`,
    `subproblemTwoObj`.
  * Proposition 2 (lines 539–545): `subproblemTwoSol`, `subproblemTwoSol_feasible`,
    `subproblemTwoSol_isMaxOn`, `eq_subproblemTwoSol_of_isMaxOn`, `subproblemTwoSol_kkt`,
    `subproblemTwoSol_higham_projection`, `subproblemTwoSol_isBestApprox`.
  * Proof of Proposition 1 (lines 501–503) and Proposition 2 cross-reference (line 540):
    `not_posDef_subproblemOne_proof_intermediate_finTwo`,
    `subproblemOneSol_ne_subproblemTwoSol_finTwo`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical details of the two Section 3.2
discrepancies certified by `not_posDef_subproblemOne_proof_intermediate_finTwo` and
`subproblemOneSol_ne_subproblemTwoSol_finTwo`.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### 1. Root-Incident Edge Block-Coordinate Subproblem and Optimality -/

section SubproblemTwo

/-- Feasibility predicate for the root-incident edge block-coordinate subproblem: `Y` is
positive semidefinite and satisfies `-k_j • B ≺ Y` in the strict Loewner order. -/
def subproblemTwoFeasible {p : ℕ} (k_j : ℝ) (B Y : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Y.PosSemidef ∧ (k_j • B + Y).PosDef

/-- Definitional expansion of `subproblemTwoFeasible`. -/
theorem subproblemTwoFeasible_def {p : ℕ} (k_j : ℝ) (B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemTwoFeasible k_j B Y = (Y.PosSemidef ∧ (k_j • B + Y).PosDef) :=
  (rfl)

/-- Equivalence characterization of `subproblemTwoFeasible`. -/
@[simp, grind =]
theorem subproblemTwoFeasible_iff {p : ℕ} (k_j : ℝ) (B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemTwoFeasible k_j B Y ↔ Y.PosSemidef ∧ (k_j • B + Y).PosDef :=
  Iff.rfl

/-- Scaled form of `subproblemTwoFeasible` when `0 < k_j`, expressing strict Loewner
feasibility via `(B + (1 / k_j) • Y).PosDef`. -/
theorem subproblemTwoFeasible_iff_scaled {p : ℕ} {k_j : ℝ} (hk_j : 0 < k_j)
    (B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemTwoFeasible k_j B Y ↔ Y.PosSemidef ∧ (B + (1 / k_j) • Y).PosDef := by
  rw [subproblemTwoFeasible_iff, posDef_smul_add_iff hk_j]

/-- Objective function of the root-incident edge block-coordinate subproblem:
`-(Y * Γ⁻¹).trace + k_j * Real.log (B + (1 / k_j) • Y).det`. -/
def subproblemTwoObj {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    (B Y : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  -(Y * Γ⁻¹).trace + k_j * Real.log (B + (1 / k_j) • Y).det

/-- Definitional expansion of `subproblemTwoObj`. -/
theorem subproblemTwoObj_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    (B Y : Matrix (Fin p) (Fin p) ℝ) :
    subproblemTwoObj Γ k_j B Y =
      -(Y * Γ⁻¹).trace + k_j * Real.log (B + (1 / k_j) • Y).det :=
  (rfl)

/-- Closed-form maximizer for the root-incident edge block-coordinate subproblem:
`k_j • (R * (1 - C)_+ * R)` where `R = CFC.sqrt Γ` and `C` is the symmetrization of
`R⁻¹ * B * R⁻¹` (agreeing with `R⁻¹ * B * R⁻¹` when `B` is symmetric). -/
def subproblemTwoSol {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let R := CFC.sqrt Γ
  let M := R⁻¹ * B * R⁻¹
  let C := (1 / 2 : ℝ) • (M + Mᵀ)
  have hC : (1 - C).IsHermitian :=
    Matrix.isHermitian_one.sub (by simp [C, Matrix.IsHermitian, add_comm])
  k_j • (R * hC.posSemidefPart * R)

/-- Definitional expansion of `subproblemTwoSol`. -/
theorem subproblemTwoSol_def {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ)
    (hC : (1 - (1 / 2 : ℝ) • ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹ +
      ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹)ᵀ)).IsHermitian) :
    subproblemTwoSol Γ k_j B =
      k_j • (CFC.sqrt Γ * hC.posSemidefPart * CFC.sqrt Γ) :=
  (rfl)

/-- When `B` is symmetric, `subproblemTwoSol` simplifies to
`k_j • (R * (1 - R⁻¹ * B * R⁻¹)_+ * R)` with `R = CFC.sqrt Γ`. -/
theorem subproblemTwoSol_eq_of_isSymm {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm)
    (hC : (1 - (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹).IsHermitian) :
    subproblemTwoSol Γ k_j B =
      k_j • (CFC.sqrt Γ * hC.posSemidefPart * CFC.sqrt Γ) := by
  have heq : (1 / 2 : ℝ) • ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹ +
      ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹)ᵀ) = (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹ :=
    inv_cfcSqrt_mul_symm_eq Γ hB
  have hC' : (1 - (1 / 2 : ℝ) • ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹ +
      ((CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹)ᵀ)).IsHermitian :=
    Matrix.isHermitian_one.sub (isHermitian_symmPart_inv_cfcSqrt Γ B)
  rw [subproblemTwoSol_def Γ k_j B hC']
  congr 2
  rw [hC'.posSemidefPart_eq_cfc, hC.posSemidefPart_eq_cfc, heq]

/-- **Higham PSD projection certification for `subproblemTwoSol`**: when `B.IsSymm`, the projection
factor `(1 - (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹)_+` is the unique Euclidean (Frobenius) nearest
positive semidefinite matrix to `1 - (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹`. -/
theorem subproblemTwoSol_higham_projection {p : ℕ} (Γ : Matrix (Fin p) (Fin p) ℝ) (k_j : ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    let C := (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹
    have h1C : (1 - C).IsHermitian :=
      Matrix.isHermitian_one.sub (isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB)
    h1C.posSemidefPart.PosSemidef ∧
      (∀ Z : Matrix (Fin p) (Fin p) ℝ, Z.PosSemidef →
        ‖(1 - C) - h1C.posSemidefPart‖ ≤ ‖(1 - C) - Z‖ ∧
        (‖(1 - C) - Z‖ = ‖(1 - C) - h1C.posSemidefPart‖ ↔ Z = h1C.posSemidefPart)) ∧
      subproblemTwoSol Γ k_j B =
        k_j • (CFC.sqrt Γ * h1C.posSemidefPart * CFC.sqrt Γ) := by
  intro C h1C
  refine ⟨h1C.posSemidef_posSemidefPart, fun Z hZ ↦ ?_,
    subproblemTwoSol_eq_of_isSymm Γ k_j hB h1C⟩
  exact ⟨h1C.frobenius_norm_sub_posSemidefPart_le hZ,
    h1C.frobenius_norm_sub_posSemidefPart_eq_iff hZ⟩

/-- **Weighted-congruence Frobenius projection optimality of `subproblemTwoSol`**: when `Γ.PosDef`,
`B.IsSymm`, and `0 < k_j`, `subproblemTwoSol Γ k_j B` is the unique positive semidefinite matrix `Y`
minimizing `‖(1 - Γ^{-1/2} B Γ^{-1/2}) - k_j⁻¹ Γ^{-1/2} Y Γ^{-1/2}‖`. -/
theorem subproblemTwoSol_isBestApprox {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    let R := CFC.sqrt Γ
    let C := R⁻¹ * B * R⁻¹
    let normalize : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ :=
      fun Y ↦ k_j⁻¹ • (R⁻¹ * Y * R⁻¹)
    let YStar := subproblemTwoSol Γ k_j B
    YStar.PosSemidef ∧
      ∀ Y : Matrix (Fin p) (Fin p) ℝ, Y.PosSemidef →
        ‖(1 - C) - normalize YStar‖ ≤ ‖(1 - C) - normalize Y‖ ∧
        (‖(1 - C) - normalize Y‖ = ‖(1 - C) - normalize YStar‖ ↔ Y = YStar) := by
  intro R C normalize YStar
  have h1C : (1 - C).IsHermitian :=
    Matrix.isHermitian_one.sub (isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB)
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hΓ
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt Γ).eq
  have hsol : YStar = k_j • (R * h1C.posSemidefPart * R) :=
    subproblemTwoSol_eq_of_isSymm Γ k_j hB h1C
  have hnorm_star : normalize YStar = h1C.posSemidefPart := by
    dsimp only [normalize]
    rw [hsol, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_mul_cancel₀ hk_j.ne', one_smul, inv_cfcSqrt_mul_cfcSqrt_mul hΓ]
  have hYStar_psd : YStar.PosSemidef := by
    rw [hsol]
    have hR_star' : star R = R := (isHermitian_cfcSqrt Γ).eq
    have hcongr : (R * h1C.posSemidefPart * R).PosSemidef := by
      have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff (isUnit_cfcSqrt hΓ)
        (x := h1C.posSemidefPart)).mpr h1C.posSemidef_posSemidefPart
      rwa [hR_star'] at h
    exact hcongr.smul hk_j.le
  refine ⟨hYStar_psd, fun Y hY ↦ ?_⟩
  have hnorm_psd : (normalize Y).PosSemidef := by
    dsimp only [normalize]
    have hcongr : (R⁻¹ * Y * R⁻¹).PosSemidef := by
      have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit (x := Y)).mpr hY
      rwa [hR_star] at h
    exact hcongr.smul (inv_pos.mpr hk_j).le
  rw [hnorm_star]
  refine ⟨h1C.frobenius_norm_sub_posSemidefPart_le hnorm_psd, ?_⟩
  rw [h1C.frobenius_norm_sub_posSemidefPart_eq_iff hnorm_psd]
  constructor
  · intro heq
    rw [← hnorm_star] at heq
    have hcongr_eq : R⁻¹ * Y * R⁻¹ = R⁻¹ * YStar * R⁻¹ := by
      have h := congrArg (fun M ↦ k_j • M) heq
      simpa only [normalize, smul_smul, mul_inv_cancel₀ hk_j.ne', one_smul] using h
    calc Y = R * (R⁻¹ * Y * R⁻¹) * R := (cfcSqrt_mul_inv_mul_cfcSqrt hΓ Y).symm
      _ = R * (R⁻¹ * YStar * R⁻¹) * R := by rw [hcongr_eq]
      _ = YStar := cfcSqrt_mul_inv_mul_cfcSqrt hΓ YStar
  · rintro rfl; exact hnorm_star

private lemma subproblemTwo_congruence_feasible {p : ℕ} {k_j : ℝ} (hk_j : 0 < k_j)
    {Γ B Y : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef) :
    subproblemTwoFeasible k_j B Y ↔
      let R := CFC.sqrt Γ
      let X := R⁻¹ * Y * R⁻¹
      let C := R⁻¹ * B * R⁻¹
      X.PosSemidef ∧ (C + (1 / k_j) • X).PosDef := by
  dsimp only
  set R := CFC.sqrt Γ
  set X := R⁻¹ * Y * R⁻¹
  set C := R⁻¹ * B * R⁻¹
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hΓ
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt Γ).eq
  have h2 : R⁻¹ * (B + (1 / k_j) • Y) * R⁻¹ = C + (1 / k_j) • X := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [subproblemTwoFeasible_iff_scaled hk_j]
  have hX_psd : X.PosSemidef ↔ Y.PosSemidef := by
    have h := Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit (x := Y)
    rwa [hR_star] at h
  have h2_pd : (C + (1 / k_j) • X).PosDef ↔ (B + (1 / k_j) • Y).PosDef := by
    rw [← h2]
    have h := Matrix.IsUnit.posDef_star_right_conjugate_iff hR_unit (x := B + (1 / k_j) • Y)
    rwa [hR_star] at h
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨hX_psd.mpr ha, h2_pd.mpr hb⟩,
    fun ⟨ha, hb⟩ ↦ ⟨hX_psd.mp ha, h2_pd.mp hb⟩⟩

private lemma subproblemTwo_obj_eq_congruence {p : ℕ} {k_j : ℝ} (hk_j : 0 < k_j)
    {Γ B Y : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    (hY : subproblemTwoFeasible k_j B Y) :
    let X := (CFC.sqrt Γ)⁻¹ * Y * (CFC.sqrt Γ)⁻¹
    let C := (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹
    subproblemTwoObj Γ k_j B Y =
      k_j * Real.log Γ.det + (-X.trace + k_j * Real.log (C + (1 / k_j) • X).det) := by
  dsimp only
  set R := CFC.sqrt Γ
  set X := R⁻¹ * Y * R⁻¹
  set C := R⁻¹ * B * R⁻¹
  obtain ⟨_, h2⟩ := (subproblemTwo_congruence_feasible hk_j hΓ).mp hY
  have hY_eq : Y = R * X * R := cfcSqrt_mul_inv_mul_cfcSqrt hΓ Y |>.symm
  have hBY : B + (1 / k_j) • Y = R * (C + (1 / k_j) • X) * R := by
    calc B + (1 / k_j) • Y
        = R * C * R + (1 / k_j) • (R * X * R) := by
          rw [cfcSqrt_mul_inv_mul_cfcSqrt hΓ B, hY_eq]
      _ = R * (C + (1 / k_j) • X) * R := by
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [subproblemTwoObj_def]
  conv_lhs =>
    rw [hY_eq, trace_cfcSqrt_mul_mul_cfcSqrt_mul_inv hΓ X,
      ← hY_eq, hBY, log_det_cfcSqrt_mul_mul_cfcSqrt hΓ h2]
  ring

private lemma subproblemTwo_XStar_specs {p : ℕ} {k_j : ℝ} (hk_j : 0 < k_j)
    (Γ : Matrix (Fin p) (Fin p) ℝ) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    let C := (CFC.sqrt Γ)⁻¹ * B * (CFC.sqrt Γ)⁻¹
    have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB
    let XStar := k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart
    XStar.PosSemidef ∧
      (C + (1 / k_j) • XStar).PosDef ∧
      (1 - (C + (1 / k_j) • XStar)⁻¹).PosSemidef ∧
      (((C + (1 / k_j) • XStar)⁻¹ - 1) * XStar).trace = 0 := by
  intro C hC XStar
  set U := hC.eigenvectorUnitary
  set Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U
  set lam : Fin p → ℝ := hC.eigenvalues
  have hC_eq : C = Φ (Matrix.diagonal lam) := spectral_theorem_real hC
  have hposPart_eq : (Matrix.isHermitian_one.sub hC).posSemidefPart =
      Φ (Matrix.diagonal fun m ↦ max (1 - lam m) 0) :=
    posSemidefPart_one_sub_eq_conjStarAlgAut hC (Matrix.isHermitian_one.sub hC)
  set x : Fin p → ℝ := fun m ↦ k_j * max (1 - lam m) 0
  set b : Fin p → ℝ := fun m ↦ lam m + (1 / k_j) * x m
  have hXStar_eq : XStar = Φ (Matrix.diagonal x) := by
    change k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart = Φ (Matrix.diagonal x)
    rw [hposPart_eq, conjStarAlgAut_diagonal_smul]
    rfl
  have h2_eq : C + (1 / k_j) • XStar = Φ (Matrix.diagonal b) := by
    rw [hC_eq, hXStar_eq, conjStarAlgAut_diagonal_smul, conjStarAlgAut_diagonal_add]
    rfl
  have hx_nonneg : ∀ m, 0 ≤ x m := fun m ↦ mul_nonneg hk_j.le (le_max_right _ _)
  have hb_eq_max : ∀ m, b m = max 1 (lam m) := by
    intro m
    dsimp only [b, x]
    rw [← mul_assoc, one_div_mul_cancel hk_j.ne', one_mul]
    rcases le_total (lam m) 1 with hm | hm
    · rw [max_eq_left (sub_nonneg.mpr hm), max_eq_left hm, add_sub_cancel]
    · rw [max_eq_right (sub_nonpos.mpr hm), max_eq_right hm, add_zero]
  have hb_pos : ∀ m, 0 < b m := fun m ↦ by
    rw [hb_eq_max m]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (lam m))
  have hinv2 : (C + (1 / k_j) • XStar)⁻¹ = Φ (Matrix.diagonal fun m ↦ (b m)⁻¹) := by
    rw [h2_eq]
    exact inv_conjStarAlgAut_diagonal U fun m ↦ (hb_pos m).ne'
  have hdiff_eq : (C + (1 / k_j) • XStar)⁻¹ - 1 =
      Φ (Matrix.diagonal fun m ↦ (b m)⁻¹ - 1) := by
    rw [hinv2, ← conjStarAlgAut_diagonal_one U, conjStarAlgAut_diagonal_sub]
    rfl
  have hcomp : ∀ m, ((b m)⁻¹ - 1) * x m = 0 ∧ 0 ≤ 1 - (b m)⁻¹ := by
    intro m
    have hbinv_le : (b m)⁻¹ ≤ 1 := by
      rw [hb_eq_max m]
      exact inv_le_one_of_one_le₀ (le_max_left 1 (lam m))
    refine ⟨?_, sub_nonneg.mpr hbinv_le⟩
    rcases le_total (lam m) 1 with hm | hm
    · have hb1 : b m = 1 := by rw [hb_eq_max m, max_eq_left hm]
      rw [hb1, inv_one, sub_self, zero_mul]
    · have hx0 : x m = 0 := by simp [x, max_eq_right (sub_nonpos.mpr hm)]
      rw [hx0, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXStar_eq, posSemidef_conjStarAlgAut_diagonal_iff]
    exact hx_nonneg
  · rw [h2_eq, posDef_conjStarAlgAut_diagonal_iff]
    exact hb_pos
  · rw [← neg_sub, hdiff_eq, conjStarAlgAut_diagonal_neg, posSemidef_conjStarAlgAut_diagonal_iff]
    intro m
    simpa only [Pi.neg_apply, neg_sub] using (hcomp m).2
  · rw [hdiff_eq, hXStar_eq, conjStarAlgAut_diagonal_mul, trace_conjStarAlgAut_diagonal]
    exact Finset.sum_eq_zero fun m _ ↦ (hcomp m).1

/-- Feasibility of `subproblemTwoSol` whenever `Γ` is positive definite, `0 < k_j`, and
`B` is symmetric. -/
theorem subproblemTwoSol_feasible {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    subproblemTwoFeasible k_j B (subproblemTwoSol Γ k_j B) := by
  set R := CFC.sqrt Γ
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB
  set XStar := k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hsol : subproblemTwoSol Γ k_j B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemTwoSol_eq_of_isSymm Γ k_j hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  obtain ⟨hX_psd, h2_pd, _, _⟩ := subproblemTwo_XStar_specs hk_j Γ hB
  rw [hsol, subproblemTwo_congruence_feasible hk_j hΓ]
  dsimp only
  rw [inv_cfcSqrt_mul_cfcSqrt_mul hΓ XStar]
  exact ⟨hX_psd, h2_pd⟩

private lemma subproblemTwo_obj_gap {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm)
    {Y : Matrix (Fin p) (Fin p) ℝ} (hY : subproblemTwoFeasible k_j B Y) :
    let R := CFC.sqrt Γ
    let X := R⁻¹ * Y * R⁻¹
    let C := R⁻¹ * B * R⁻¹
    have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB
    let XStar := k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart
    subproblemTwoObj Γ k_j B Y ≤ subproblemTwoObj Γ k_j B (subproblemTwoSol Γ k_j B) ∧
      (subproblemTwoObj Γ k_j B (subproblemTwoSol Γ k_j B) ≤ subproblemTwoObj Γ k_j B Y →
        C + (1 / k_j) • X = C + (1 / k_j) • XStar) := by
  intro R X C hC XStar
  have hYStar_feas : subproblemTwoFeasible k_j B (subproblemTwoSol Γ k_j B) :=
    subproblemTwoSol_feasible hΓ hk_j hB
  have hsol : subproblemTwoSol Γ k_j B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemTwoSol_eq_of_isSymm Γ k_j hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  have hXStar_eq : R⁻¹ * subproblemTwoSol Γ k_j B * R⁻¹ = XStar := by
    rw [hsol]
    exact inv_cfcSqrt_mul_cfcSqrt_mul hΓ XStar
  obtain ⟨hX_psd, h2_pd⟩ := (subproblemTwo_congruence_feasible hk_j hΓ).mp hY
  obtain ⟨_, h2Star_pd, hG_psd, hGX_tr⟩ := subproblemTwo_XStar_specs hk_j Γ hB
  set M := C + (1 / k_j) • X
  set MStar := C + (1 / k_j) • XStar
  have hM_diff : M - MStar = (1 / k_j) • (X - XStar) := by
    dsimp only [M, MStar]
    rw [smul_sub]
    abel
  have hlog := Matrix.log_det_le_add_trace_mul_sub h2Star_pd h2_pd
  have htr : k_j * (MStar⁻¹ * (M - MStar)).trace = (MStar⁻¹ * (X - XStar)).trace := by
    rw [hM_diff]
    simp only [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    field_simp
  have hG_nonpos : ((MStar⁻¹ - 1) * (X - XStar)).trace ≤ 0 := by
    have hsplit : ((MStar⁻¹ - 1) * (X - XStar)).trace =
        -((1 - MStar⁻¹) * X).trace - ((MStar⁻¹ - 1) * XStar).trace := by
      simp only [sub_mul, mul_sub, one_mul, Matrix.trace_sub]
      ring
    rw [hsplit, hGX_tr, sub_zero, neg_nonpos]
    exact trace_mul_nonneg_of_posSemidef hG_psd hX_psd
  have hobjY := subproblemTwo_obj_eq_congruence hk_j hΓ hY
  have hobjStar := subproblemTwo_obj_eq_congruence hk_j hΓ hYStar_feas
  dsimp only at hobjY hobjStar
  rw [hXStar_eq] at hobjStar
  have hle : k_j * Real.log M.det ≤
      k_j * Real.log MStar.det + k_j * (MStar⁻¹ * (M - MStar)).trace := by
    have h := mul_le_mul_of_nonneg_left hlog hk_j.le
    linarith
  have htr_diff : -X.trace + k_j * (MStar⁻¹ * (M - MStar)).trace =
      -XStar.trace + ((MStar⁻¹ - 1) * (X - XStar)).trace := by
    rw [htr]
    simp only [sub_mul, mul_sub, one_mul, Matrix.trace_sub]
    ring
  have hmain : -X.trace + k_j * Real.log M.det ≤
      -XStar.trace + k_j * Real.log MStar.det + ((MStar⁻¹ - 1) * (X - XStar)).trace := by
    linarith
  refine ⟨by linarith, fun hmax ↦ ?_⟩
  have hlog_eq : Real.log M.det = Real.log MStar.det + (MStar⁻¹ * (M - MStar)).trace :=
    mul_left_cancel₀ hk_j.ne' (by linarith)
  exact ((Matrix.log_det_eq_add_trace_mul_sub_iff h2Star_pd h2_pd).mp hlog_eq).symm

/-- Global optimality of `subproblemTwoSol` for the root-incident edge block-coordinate
subproblem over all feasible matrices `{Y | subproblemTwoFeasible k_j B Y}`. -/
theorem subproblemTwoSol_isMaxOn {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    IsMaxOn (subproblemTwoObj Γ k_j B) {Y | subproblemTwoFeasible k_j B Y}
      (subproblemTwoSol Γ k_j B) := by
  intro Y hY
  exact (subproblemTwo_obj_gap hΓ hk_j hB hY).1

/-- Uniqueness of the maximizer for the root-incident edge block-coordinate subproblem: any
feasible `Y` achieving at least the objective value of `subproblemTwoSol` equals
`subproblemTwoSol Γ k_j B`. -/
theorem eq_subproblemTwoSol_of_isMaxOn {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ}
    (hΓ : Γ.PosDef) {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) {Y : Matrix (Fin p) (Fin p) ℝ} (hY : subproblemTwoFeasible k_j B Y)
    (hmax : subproblemTwoObj Γ k_j B (subproblemTwoSol Γ k_j B) ≤
      subproblemTwoObj Γ k_j B Y) :
    Y = subproblemTwoSol Γ k_j B := by
  set R := CFC.sqrt Γ
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB
  set X := R⁻¹ * Y * R⁻¹
  set XStar := k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hM_eq := (subproblemTwo_obj_gap hΓ hk_j hB hY).2 hmax
  have hsmul_eq : (1 / k_j) • X = (1 / k_j) • XStar := add_left_cancel hM_eq
  have hX_eq : X = XStar := by
    have h1 := congrArg (fun M ↦ k_j • M) hsmul_eq
    simpa only [smul_smul, mul_one_div_cancel hk_j.ne', one_smul] using h1
  have hsol : subproblemTwoSol Γ k_j B = R * XStar * R := by
    dsimp only [R, XStar]
    rw [subproblemTwoSol_eq_of_isSymm Γ k_j hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  calc Y = R * X * R := (cfcSqrt_mul_inv_mul_cfcSqrt hΓ Y).symm
    _ = R * XStar * R := by rw [hX_eq]
    _ = subproblemTwoSol Γ k_j B := hsol.symm

/-- Complementary-slackness and Loewner-order KKT optimality conditions for `subproblemTwoSol`:
setting `YStar = subproblemTwoSol Γ k_j B` and `Q_j = B + (1 / k_j) • YStar`, `Q_j` is positive
definite, `Γ ≤ Q_j`, `(Γ⁻¹ - Q_j⁻¹).PosSemidef`, and `(YStar * (Γ⁻¹ - Q_j⁻¹)).trace = 0`. -/
theorem subproblemTwoSol_kkt {p : ℕ} {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k_j : ℝ} (hk_j : 0 < k_j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.IsSymm) :
    let YStar := subproblemTwoSol Γ k_j B
    let Q_j := B + (1 / k_j) • YStar
    Q_j.PosDef ∧ Γ ≤ Q_j ∧ (Γ⁻¹ - Q_j⁻¹).PosSemidef ∧
      (YStar * (Γ⁻¹ - Q_j⁻¹)).trace = 0 := by
  intro YStar Q_j
  have hYStar_feas := subproblemTwoSol_feasible hΓ hk_j hB
  obtain ⟨_, hQj_pd⟩ := (subproblemTwoFeasible_iff_scaled hk_j B YStar).mp hYStar_feas
  set R := CFC.sqrt Γ
  set C := R⁻¹ * B * R⁻¹
  have hC : C.IsHermitian := isHermitian_inv_cfcSqrt_mul_of_isSymm Γ hB
  set XStar := k_j • (Matrix.isHermitian_one.sub hC).posSemidefPart
  have hsol : YStar = R * XStar * R := by
    dsimp only [YStar, R, XStar]
    rw [subproblemTwoSol_eq_of_isSymm Γ k_j hB (Matrix.isHermitian_one.sub hC),
      mul_smul_comm, smul_mul_assoc]
  obtain ⟨_, h2_pd, hG_psd, htr0⟩ := subproblemTwo_XStar_specs hk_j Γ hB
  set M₂ := C + (1 / k_j) • XStar
  have hΓ_eq : Γ = R * (1 : Matrix (Fin p) (Fin p) ℝ) * R := by
    rw [mul_one, CFC.sqrt_mul_sqrt_self Γ hΓ.posSemidef.nonneg]
  have hQj_eq : Q_j = R * M₂ * R := by
    calc Q_j = R * C * R + (1 / k_j) • (R * XStar * R) := by
          change B + (1 / k_j) • YStar = _
          rw [cfcSqrt_mul_inv_mul_cfcSqrt hΓ B, hsol]
      _ = R * M₂ * R := by
          dsimp only [M₂]
          conv_rhs => rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hΓ_inv : Γ⁻¹ = R⁻¹ * (1 : Matrix (Fin p) (Fin p) ℝ) * R⁻¹ := by
    conv_lhs => rw [hΓ_eq]
    rw [inv_cfcSqrt_mul_mul_cfcSqrt hΓ Matrix.PosDef.one, inv_one]
  have hQj_inv : Q_j⁻¹ = R⁻¹ * M₂⁻¹ * R⁻¹ := by
    rw [hQj_eq]
    exact inv_cfcSqrt_mul_mul_cfcSqrt hΓ h2_pd
  have hdiff_inv : Γ⁻¹ - Q_j⁻¹ = R⁻¹ * (1 - M₂⁻¹) * R⁻¹ := by
    rw [hΓ_inv, hQj_inv]
    simp only [mul_sub, sub_mul]
  have hR_unit : IsUnit R⁻¹ := isUnit_inv_cfcSqrt hΓ
  have hR_star : star R⁻¹ = R⁻¹ := (isHermitian_inv_cfcSqrt Γ).eq
  have hdiff_psd : (Γ⁻¹ - Q_j⁻¹).PosSemidef := by
    rw [hdiff_inv]
    have h := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hR_unit
      (x := 1 - M₂⁻¹)).mpr hG_psd
    rwa [hR_star] at h
  have hΓ_le_Qj : Γ ≤ Q_j := by
    have hinv_le : Q_j⁻¹ ≤ Γ⁻¹ := Matrix.le_iff.mpr hdiff_psd
    have hQj_inv_pd : Q_j⁻¹.PosDef := hQj_pd.inv
    have hle := Matrix.PosDef.inv_le_inv hQj_inv_pd hinv_le
    let _ : Invertible Γ := hΓ.isUnit.invertible
    let _ : Invertible Q_j := hQj_pd.isUnit.invertible
    rwa [Matrix.inv_inv_of_invertible, Matrix.inv_inv_of_invertible] at hle
  have htr : (YStar * (Γ⁻¹ - Q_j⁻¹)).trace = 0 := by
    have hRu : IsUnit R.det := (posDef_cfcSqrt hΓ).det_pos.ne'.isUnit
    have hmul_eq : YStar * (Γ⁻¹ - Q_j⁻¹) = R * (-(XStar * (M₂⁻¹ - 1))) * R⁻¹ := by
      rw [hsol, hdiff_inv]
      calc (R * XStar * R) * (R⁻¹ * (1 - M₂⁻¹) * R⁻¹)
          = R * (XStar * ((R * R⁻¹) * (1 - M₂⁻¹))) * R⁻¹ := by simp only [mul_assoc]
        _ = R * (-(XStar * (M₂⁻¹ - 1))) * R⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hRu, one_mul, ← neg_sub M₂⁻¹ 1, mul_neg]
    rw [hmul_eq, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hRu, one_mul,
      Matrix.trace_neg, Matrix.trace_mul_comm, htr0, neg_zero]
  exact ⟨hQj_pd, hΓ_le_Qj, hdiff_psd, htr⟩

end SubproblemTwo

/-! ### 2. Concrete `Fin 2` Errata Counterexamples (Section 3.2) -/

section Counterexamples

/-- Concrete `Fin 2` counterexample showing that for `k_i = 1`, `k_j = 1`, `A = 1`,
`B = (2 : ℝ) • 1`, and `Y₀ = 0`, all standing/feasibility hypotheses hold while the
intermediate strict Loewner inequality
`X* ≻ (k_i * k_j / (k_i + k_j)) • (-(k_j / k_i) • C - C)_+` fails because `X* - rhs = 0`. -/
theorem not_posDef_subproblemOne_proof_intermediate_finTwo :
    let k_i : ℝ := 1
    let k_j : ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let C : Matrix (Fin 2) (Fin 2) ℝ := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹
    have hC : C.IsHermitian := by
      have hR : ((CFC.sqrt A)⁻¹).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
      simpa only [C, hR.eq] using
        Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹
          (Matrix.isHermitian_one.smul (rfl : IsSelfAdjoint (2 : ℝ)))
    have hNeg : (-(k_j / k_i) • C - C).IsHermitian :=
      (hC.smul (rfl : IsSelfAdjoint (-(k_j / k_i)))).sub hC
    let XStar : Matrix (Fin 2) (Fin 2) ℝ :=
      (k_i * k_j / (k_i + k_j)) • (Matrix.isHermitian_one.sub hC).posSemidefPart
    let rhs : Matrix (Fin 2) (Fin 2) ℝ :=
      (k_i * k_j / (k_i + k_j)) • hNeg.posSemidefPart
    A.PosDef ∧ B.IsSymm ∧ 0 < k_i ∧ 0 < k_j ∧
      subproblemOneFeasible k_i k_j A B Y₀ ∧ ¬ (XStar - rhs).PosDef := by
  intro k_i k_j A B Y₀ C hC hNeg XStar rhs
  have hApd : A.PosDef := Matrix.PosDef.one
  have hBsymm : B.IsSymm := by simp [B, Matrix.IsSymm]
  have hfeas : subproblemOneFeasible k_i k_j A B Y₀ := by
    rw [subproblemOneFeasible_iff]
    refine ⟨Matrix.PosSemidef.zero, ?_, ?_⟩
    · simpa [k_i, A, Y₀] using (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
    · simpa [k_j, B, Y₀] using
        (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
          (show (0 : ℝ) < 2 by norm_num)
  have hsqrt1 : CFC.sqrt A = 1 := CFC.sqrt_unique (mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hC_val : C = (2 : ℝ) • 1 := by
    simp [C, B, hsqrt1]
  have hXStar0 : XStar = 0 := by
    have hneg_psd : (-(1 - C)).PosSemidef := by
      have h1C : -(1 - C) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hC_val, neg_sub, two_smul, add_sub_cancel_right]
      rw [h1C]
      exact Matrix.PosSemidef.one
    have hpart0 : (Matrix.isHermitian_one.sub hC).posSemidefPart = 0 :=
      (Matrix.isHermitian_one.sub hC).posSemidefPart_eq_zero_iff.mpr hneg_psd
    simp [XStar, hpart0]
  have hrhs0 : rhs = 0 := by
    have hneg_psd : (-(-(k_j / k_i) • C - C)).PosSemidef := by
      have h4C : -(-(k_j / k_i) • C - C) = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [hC_val]
        simp only [k_i, k_j, div_one, neg_smul, one_smul]
        module
      rw [h4C]
      exact Matrix.PosSemidef.one.smul (by norm_num)
    have hpart0 : hNeg.posSemidefPart = 0 := hNeg.posSemidefPart_eq_zero_iff.mpr hneg_psd
    simp [rhs, hpart0]
  have hnot_pd : ¬ (XStar - rhs).PosDef := by
    rw [hXStar0, hrhs0, sub_zero]
    intro h0
    have hpos : (0 : ℝ) < (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := h0.diag_pos
    simp at hpos
  exact ⟨hApd, hBsymm, zero_lt_one, zero_lt_one, hfeas, hnot_pd⟩

/-- Concrete `Fin 2` counterexample with `Γ = A = I_2`, `B = 0`, and `k_i = k_j = 1`, jointly
satisfying all standing and subproblem feasibility hypotheses (`Γ.PosDef`, `A.PosDef`,
`A.IsSymm`, `B.IsSymm`, `0 < k_i`, `0 < k_j`, and existence of feasible `Y₀`, `Y₁`) while showing
`subproblemOneSol k_i k_j A B ≠ subproblemTwoSol Γ k_j B`. -/
theorem subproblemOneSol_ne_subproblemTwoSol_finTwo :
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Γ
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let k_i : ℝ := 1
    let k_j : ℝ := 1
    Γ.PosDef ∧ A.PosDef ∧ A.IsSymm ∧ B.IsSymm ∧ 0 < k_i ∧ 0 < k_j ∧
      (∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀) ∧
      (∃ Y₁, subproblemTwoFeasible k_j B Y₁) ∧
      subproblemOneSol k_i k_j A B ≠ subproblemTwoSol Γ k_j B := by
  intro Γ A B k_i k_j
  have hΓ : Γ.PosDef := Matrix.PosDef.one
  have hA : A.PosDef := hΓ
  have hAsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hB : B.IsSymm := by simp [B, Matrix.IsSymm]
  have hfeas1 : ∃ Y₀, subproblemOneFeasible k_i k_j A B Y₀ := by
    refine ⟨(1 / 2 : ℝ) • 1, (subproblemOneFeasible_iff k_i k_j A B _).mpr ⟨?_, ?_, ?_⟩⟩
    · exact (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef
    · have hsub :
          k_i • A - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 / 2 : ℝ) • 1 := by
        simp only [k_i, A, Γ, one_smul]
        module
      rw [hsub]
      exact Matrix.PosDef.one.smul (by norm_num)
    · simpa [k_j, B] using Matrix.PosDef.one.smul (show (0 : ℝ) < 1 / 2 by norm_num)
  have hfeas2 : ∃ Y₁, subproblemTwoFeasible k_j B Y₁ := by
    refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ),
      (subproblemTwoFeasible_iff k_j B _).mpr ⟨Matrix.PosSemidef.one, ?_⟩⟩
    simpa [k_j, B] using Matrix.PosDef.one
  have hne : subproblemOneSol k_i k_j A B ≠ subproblemTwoSol Γ k_j B := by
    intro heq
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      CFC.sqrt_unique (mul_one (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hC1 : (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian := by
      simp [A, B]
    rw [subproblemOneSol_eq_of_isSymm k_i k_j A hB hC1,
      subproblemTwoSol_eq_of_isSymm Γ k_j hB hC1] at heq
    have hpart1 : hC1.posSemidefPart = 1 := by
      have h1 : (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) = 1 := by simp [A, B]
      rw [hC1.posSemidefPart_eq_cfc, h1, ← Matrix.isHermitian_one.posSemidefPart_eq_cfc,
        Matrix.IsHermitian.posSemidefPart_one]
    rw [hpart1] at heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [A, Γ, k_i, k_j, hsqrt1] at h00
  exact ⟨hΓ, hA, hAsymm, hB, zero_lt_one, zero_lt_one, hfeas1, hfeas2, hne⟩

end Counterexamples

end

end Papers.arxiv_2306_04084
