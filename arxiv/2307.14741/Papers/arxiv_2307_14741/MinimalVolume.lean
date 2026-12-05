module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Optimality of Split Covariance Intersection
   Fusion", arXiv:2307.14741, https://arxiv.org/abs/2307.14741. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14741.BarShalom
public import Papers.arxiv_2307_14741.Model
public import Papers.arxiv_2307_14741.SCICalculus
public import Mathlib.Analysis.Matrix.Order

import Papers.arxiv_2307_14741.MatrixCalculus

/-!
# Minimal Volume Characterization of Split Covariance Intersection

This module formalizes the characterization of the minimal quadratic form `g` and minimal volume
`V^*` via Split Covariance Intersection (SCI) precision matrices and ellipsoids
(`arXiv:2307.14741`, Section 4).

## Main declarations

* `Papers.arxiv_2307_14741.dotProduct_sciPrecision_le_minQuadForm`: pointwise lower bound
  `x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x ≤ minQuadForm P_A Q_A P_B Q_B x`.
* `Papers.arxiv_2307_14741.exists_mem_admissibleSplit_eq_sciPrecision_zero_of_deriv_neg`,
  `Papers.arxiv_2307_14741.minQuadForm_eq_sciPrecision_zero_of_deriv_neg`: Case 1 boundary
  attainment (`ω = 0`).
* `Papers.arxiv_2307_14741.exists_mem_admissibleSplit_eq_sciPrecision_one_of_deriv_pos`,
  `Papers.arxiv_2307_14741.minQuadForm_eq_sciPrecision_one_of_deriv_pos`: Case 2 boundary
  attainment (`ω = 1`).
* `Papers.arxiv_2307_14741.exists_mem_admissibleSplit_eq_sciPrecision_of_deriv_eq_zero`,
  `Papers.arxiv_2307_14741.minQuadForm_eq_sciPrecision_of_deriv_eq_zero`: Case 3 stationary
  attainment for any `ω₀ ∈ Set.Icc 0 1`.
* `Papers.arxiv_2307_14741.expression_of_minQuadForm`,
  `Papers.arxiv_2307_14741.existsUnique_mem_Icc_minQuadForm_eq_sciPrecision`: three-case
  characterization of `minQuadForm` and unique parameter realization.
* `Papers.arxiv_2307_14741.isGreatest_dotProduct_sciPrecision_minQuadForm`,
  `Papers.arxiv_2307_14741.minQuadForm_eq_sSup_sci`: supremum characterization of `g(x)` over
  `[0, 1]`.
* `Papers.arxiv_2307_14741.minimalVolume_eq_iInter_sci`: intersection characterization
  `V^* = ⋂ ω ∈ Set.Icc 0 1, ellipsoid (sciBound P_A Q_A P_B Q_B ω)`.
* `Papers.arxiv_2307_14741.case3_printed_formula_ne_witness`: concrete `2 × 2` positive-definite
  witness exhibiting the discrepancy in the printed Case 3 formula.

## Source correspondence

* Section 4, `Theorem \label{the: Expression of g}` (= Theorem 8), Cases 1–3 and eqs. (24)–(26)
  (together with the intersection identity eq. (27)):
  `dotProduct_sciPrecision_le_minQuadForm`,
  `minQuadForm_eq_sciPrecision_zero_of_deriv_neg`,
  `minQuadForm_eq_sciPrecision_one_of_deriv_pos`,
  `minQuadForm_eq_sciPrecision_of_deriv_eq_zero`,
  `expression_of_minQuadForm`, `isGreatest_dotProduct_sciPrecision_minQuadForm`,
  `minQuadForm_eq_sSup_sci`, `minimalVolume_eq_iInter_sci`.

## Formalization Notes

* Proof of Theorem 8, Case 3 (`cros_optimality_2023.tex`,
  `arXiv:2307.14741`): in the second displayed equation for
  `\bar\omega_0^2 x^T B(\bar\omega_0) C_F^{**} B(\bar\omega_0) x`, the right-hand side is printed
  as `\bar\omega_0 x^T B(\omega_0) x - \omega_0 \bar\omega_0 \gamma - C` instead of
  `\bar\omega_0 x^T B(\bar\omega_0) x - \omega_0 \bar\omega_0 \gamma - C`. The formalization
  `minQuadForm_eq_sciPrecision_of_deriv_eq_zero` proves the identity using `B(\bar\omega_0)`, and
  `case3_printed_formula_ne_witness` witnesses that the two expressions differ at `ω₀ = 1 / 4`.
-/

@[expose] public section

namespace Papers.arxiv_2307_14741

open Matrix
open scoped MatrixOrder

noncomputable section

section OuterProductHelpers

private lemma transpose_smul_vecMulVec {ι : Type*} (c : ℝ) (u v : ι → ℝ) :
    (c • vecMulVec u v)ᵀ = c • vecMulVec v u := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

private lemma mulVec_smul_vecMulVec {ι : Type*} [Fintype ι] (c : ℝ) (u v y : ι → ℝ) :
    (c • vecMulVec u v) *ᵥ y = (c * (v ⬝ᵥ y)) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.smul_apply, vecMulVec_apply, dotProduct, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ j : ι, c * (u i * v j) * y j
      = ∑ j : ι, c * u i * (v j * y j) := Finset.sum_congr rfl fun j _ ↦ by ring
    _ = c * u i * ∑ j : ι, v j * y j := (Finset.mul_sum _ _ _).symm
    _ = c * (∑ j : ι, v j * y j) * u i := by ring

private lemma mul_smul_vecMulVec_mul {ι : Type*} [Fintype ι] (c : ℝ)
    (M N : Matrix ι ι ℝ) (u v : ι → ℝ) :
    M * (c • vecMulVec u v) * N = c • vecMulVec (M *ᵥ u) (Nᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, smul_eq_mul]
  have hterm (k : ι) : (c * ∑ r : ι, M i r * (u r * v k)) * N k j =
      c * ((∑ r : ι, M i r * u r) * (N k j * v k)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  calc ∑ k : ι, (c * ∑ r : ι, M i r * (u r * v k)) * N k j
      = ∑ k : ι, c * ((∑ r : ι, M i r * u r) * (N k j * v k)) :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = c * ((∑ r : ι, M i r * u r) * ∑ k : ι, N k j * v k) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]

private lemma mulVec_transpose_dotProduct {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  have hvec : x ᵥ* M = Mᵀ *ᵥ x := funext fun i ↦ by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [Matrix.dotProduct_mulVec, hvec]

private lemma dotProduct_mul_mul_mulVec_symm {ι : Type*} [Fintype ι]
    {M P : Matrix ι ι ℝ} (hM : M.IsSymm) (x : ι → ℝ) :
    x ⬝ᵥ (M * P * M) *ᵥ x = (M *ᵥ x) ⬝ᵥ P *ᵥ (M *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, mulVec_transpose_dotProduct, hM.eq,
    Matrix.mulVec_mulVec]

private lemma inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end OuterProductHelpers

section MinimalQuadFormCharacterization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sciBound_inv_eq {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosSemidef) (hPB : P_B.PosDef) (hQB : Q_B.PosSemidef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) :
    (sciBound P_A Q_A P_B Q_B ω)⁻¹ = sciPrecision P_A Q_A P_B Q_B ω := by
  let : Invertible (sciPrecision P_A Q_A P_B Q_B ω) :=
    (sciPrecision_posDef hPA hQA hPB hQB hω).isUnit.invertible
  rw [sciBound_def, Matrix.inv_inv_of_invertible]

/-- For every `ω ∈ [0, 1]` and every vector `x`, the SCI precision quadratic form is bounded above
by the minimal quadratic form `minQuadForm P_A Q_A P_B Q_B x`. -/
theorem dotProduct_sciPrecision_le_minQuadForm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (x : ι → ℝ) :
    x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x ≤ minQuadForm P_A Q_A P_B Q_B x := by
  rw [← sciBound_inv_eq hPA hQA.posSemidef hPB hQB.posSemidef hω]
  exact le_minQuadForm_of_conservative hPA.posSemidef hPB.posSemidef hQA hQB
    (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω) x

/-- Existence of a split-admissible cross-covariance attaining the `ω = 0` SCI precision quadratic
form in Case 1. -/
theorem exists_mem_admissibleSplit_eq_sciPrecision_zero_of_deriv_neg
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0)
    (hderiv : x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0) :
    ∃ P_AB ∈ admissibleSplit P_A P_B,
      x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x =
        x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 0 *ᵥ x := by
  let B₁ : Matrix ι ι ℝ := sciB P_B Q_B 1
  have hB₁_eq : B₁ = (P_B + Q_B)⁻¹ := sciB_one P_B Q_B
  have hB₁s : B₁.IsSymm := sciB_isSymm hPB.isHermitian.isSymm hQB.isHermitian.isSymm 1
  have hH0_eq : sciPrecision P_A Q_A P_B Q_B 0 = B₁ := by
    rw [sciPrecision_def, zero_smul, zero_add, sub_zero, one_smul]
  have hderiv_exp : x ⬝ᵥ P_A⁻¹ *ᵥ x < x ⬝ᵥ (B₁ * P_B * B₁) *ᵥ x := by
    rw [sciPrecisionDeriv_zero hPA.isUnit, ← hB₁_eq, Matrix.sub_mulVec, dotProduct_sub,
      sub_neg] at hderiv
    exact hderiv
  let d : ℝ := x ⬝ᵥ (B₁ * P_B * B₁) *ᵥ x
  have hu_pos : 0 < x ⬝ᵥ P_A⁻¹ *ᵥ x := by
    simpa only [star_trivial] using hPA.inv.dotProduct_mulVec_pos hx
  have hd_pos : 0 < d := hu_pos.trans hderiv_exp
  obtain ⟨S_A, hSA, hSA2⟩ := exists_posDef_mul_self_eq hPA
  obtain ⟨S_B, hSB, hSB2⟩ := exists_posDef_mul_self_eq hPB
  have hSAs : S_A.IsSymm := hSA.isHermitian.isSymm
  have hSBs : S_B.IsSymm := hSB.isHermitian.isSymm
  let u : ι → ℝ := S_A⁻¹ *ᵥ x
  let v : ι → ℝ := S_B *ᵥ (B₁ *ᵥ x)
  let Ω : Matrix ι ι ℝ := d⁻¹ • vecMulVec u v
  have hu_dot : u ⬝ᵥ u = x ⬝ᵥ P_A⁻¹ *ᵥ x := by
    have hmul : (S_A⁻¹ *ᵥ x) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_A⁻¹ *ᵥ x) =
        x ⬝ᵥ (S_A⁻¹ * 1 * S_A⁻¹) *ᵥ x :=
      (dotProduct_mul_mul_mulVec_symm hSAs.inv x).symm
    simpa only [u, Matrix.one_mulVec, Matrix.mul_one, inv_mul_inv_of_mul_self_eq hSA hSA2]
      using hmul
  have hv_dot : v ⬝ᵥ v = d := by
    have hmul1 : (S_B *ᵥ (B₁ *ᵥ x)) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_B *ᵥ (B₁ *ᵥ x)) =
        (B₁ *ᵥ x) ⬝ᵥ (S_B * 1 * S_B) *ᵥ (B₁ *ᵥ x) :=
      (dotProduct_mul_mul_mulVec_symm hSBs (B₁ *ᵥ x)).symm
    rw [Matrix.one_mulVec, Matrix.mul_one, hSB2] at hmul1
    have hmul2 : (B₁ *ᵥ x) ⬝ᵥ P_B *ᵥ (B₁ *ᵥ x) = d :=
      (dotProduct_mul_mul_mulVec_symm hB₁s x).symm
    exact hmul1.trans hmul2
  have huv_le : (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ d ^ 2 := by
    rw [hv_dot, sq]
    exact mul_le_mul_of_nonneg_right (hu_dot ▸ hderiv_exp.le) hd_pos.le
  have hΩ : Ωᵀ * Ω ≤ 1 := smul_vecMulVec_transpose_mul_le_one hd_pos.ne' huv_le
  let P_AB : Matrix ι ι ℝ := S_A * Ω * S_B
  have hPAB : P_AB ∈ admissibleSplit P_A P_B :=
    sqrt_mul_mul_sqrt_mem_admissibleSplit hSA hSB hSA2 hSB2 hΩ
  let : Invertible S_A := hSA.isUnit.invertible
  have hPAB_mul : P_AB *ᵥ (B₁ *ᵥ x) = x := by
    calc P_AB *ᵥ (B₁ *ᵥ x)
        = S_A *ᵥ (Ω *ᵥ v) := by
          simp only [P_AB, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, v]
      _ = S_A *ᵥ ((d⁻¹ * (v ⬝ᵥ v)) • u) := by
          rw [mulVec_smul_vecMulVec]
      _ = S_A *ᵥ u := by
          rw [hv_dot, inv_mul_cancel₀ hd_pos.ne', one_smul]
      _ = (S_A * S_A⁻¹) *ᵥ x := by
          simp only [u, Matrix.mulVec_mulVec]
      _ = x := by
          rw [Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hkill : (1 - P_AB * B₁) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hPAB_mul, sub_self]
  obtain ⟨_, hwood⟩ := barShalomInfo_eq_woodbury_B hQA hQB hPAB
  refine ⟨P_AB, hPAB, ?_⟩
  have hinfo_x : barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x = B₁ *ᵥ x := by
    rw [hwood, Matrix.add_mulVec, ← hB₁_eq, ← Matrix.mulVec_mulVec, hkill,
      Matrix.mulVec_zero, add_zero]
  rw [hinfo_x, hH0_eq]

/-- Case 1 characterization of `minQuadForm`: when the derivative at `0` is negative along `x`,
the minimal quadratic form equals `x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 0 *ᵥ x`. -/
theorem minQuadForm_eq_sciPrecision_zero_of_deriv_neg
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0)
    (hderiv : x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0) :
    minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 0 *ᵥ x := by
  obtain ⟨P_AB, hPAB, heq⟩ :=
    exists_mem_admissibleSplit_eq_sciPrecision_zero_of_deriv_neg hPA hQA hPB hQB hx hderiv
  exact le_antisymm ((minQuadForm_le hQA hQB hPAB x).trans heq.le)
    (dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB ⟨le_rfl, zero_le_one⟩ x)

/-- Existence of a split-admissible cross-covariance attaining the `ω = 1` SCI precision quadratic
form in Case 2. -/
theorem exists_mem_admissibleSplit_eq_sciPrecision_one_of_deriv_pos
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0)
    (hderiv : 0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x) :
    ∃ P_AB ∈ admissibleSplit P_A P_B,
      x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x =
        x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 1 *ᵥ x := by
  let A₁ : Matrix ι ι ℝ := sciA P_A Q_A 1
  have hA₁_eq : A₁ = (P_A + Q_A)⁻¹ := sciA_one P_A Q_A
  have hA₁s : A₁.IsSymm := sciA_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm 1
  have hH1_eq : sciPrecision P_A Q_A P_B Q_B 1 = A₁ := by
    rw [sciPrecision_def, one_smul, sub_self, zero_smul, add_zero]
  have hderiv_exp : x ⬝ᵥ P_B⁻¹ *ᵥ x < x ⬝ᵥ (A₁ * P_A * A₁) *ᵥ x := by
    rw [sciPrecisionDeriv_one hPB.isUnit, ← hA₁_eq, Matrix.sub_mulVec, dotProduct_sub,
      sub_pos] at hderiv
    exact hderiv
  let d : ℝ := x ⬝ᵥ (A₁ * P_A * A₁) *ᵥ x
  have hv_pos : 0 < x ⬝ᵥ P_B⁻¹ *ᵥ x := by
    simpa only [star_trivial] using hPB.inv.dotProduct_mulVec_pos hx
  have hd_pos : 0 < d := hv_pos.trans hderiv_exp
  obtain ⟨S_A, hSA, hSA2⟩ := exists_posDef_mul_self_eq hPA
  obtain ⟨S_B, hSB, hSB2⟩ := exists_posDef_mul_self_eq hPB
  have hSAs : S_A.IsSymm := hSA.isHermitian.isSymm
  have hSBs : S_B.IsSymm := hSB.isHermitian.isSymm
  let u : ι → ℝ := S_A *ᵥ (A₁ *ᵥ x)
  let v : ι → ℝ := S_B⁻¹ *ᵥ x
  let Ω : Matrix ι ι ℝ := d⁻¹ • vecMulVec u v
  have hu_dot : u ⬝ᵥ u = d := by
    have hmul1 : (S_A *ᵥ (A₁ *ᵥ x)) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_A *ᵥ (A₁ *ᵥ x)) =
        (A₁ *ᵥ x) ⬝ᵥ (S_A * 1 * S_A) *ᵥ (A₁ *ᵥ x) :=
      (dotProduct_mul_mul_mulVec_symm hSAs (A₁ *ᵥ x)).symm
    rw [Matrix.one_mulVec, Matrix.mul_one, hSA2] at hmul1
    have hmul2 : (A₁ *ᵥ x) ⬝ᵥ P_A *ᵥ (A₁ *ᵥ x) = d :=
      (dotProduct_mul_mul_mulVec_symm hA₁s x).symm
    exact hmul1.trans hmul2
  have hv_dot : v ⬝ᵥ v = x ⬝ᵥ P_B⁻¹ *ᵥ x := by
    have hmul : (S_B⁻¹ *ᵥ x) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_B⁻¹ *ᵥ x) =
        x ⬝ᵥ (S_B⁻¹ * 1 * S_B⁻¹) *ᵥ x :=
      (dotProduct_mul_mul_mulVec_symm hSBs.inv x).symm
    simpa only [v, Matrix.one_mulVec, Matrix.mul_one, inv_mul_inv_of_mul_self_eq hSB hSB2]
      using hmul
  have huv_le : (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ d ^ 2 := by
    rw [hu_dot, sq]
    exact mul_le_mul_of_nonneg_left (hv_dot ▸ hderiv_exp.le) hd_pos.le
  have hΩ : Ωᵀ * Ω ≤ 1 := smul_vecMulVec_transpose_mul_le_one hd_pos.ne' huv_le
  let P_AB : Matrix ι ι ℝ := S_A * Ω * S_B
  have hPAB : P_AB ∈ admissibleSplit P_A P_B :=
    sqrt_mul_mul_sqrt_mem_admissibleSplit hSA hSB hSA2 hSB2 hΩ
  let : Invertible S_B := hSB.isUnit.invertible
  have hPAB_T : P_ABᵀ = S_B * (d⁻¹ • vecMulVec v u) * S_A := by
    simp only [P_AB, Matrix.transpose_mul, hSAs.eq, hSBs.eq, Ω, transpose_smul_vecMulVec,
      Matrix.mul_assoc]
  have hPAB_mul : P_ABᵀ *ᵥ (A₁ *ᵥ x) = x := by
    calc P_ABᵀ *ᵥ (A₁ *ᵥ x)
        = S_B *ᵥ ((d⁻¹ • vecMulVec v u) *ᵥ u) := by
          simp only [hPAB_T, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, u]
      _ = S_B *ᵥ ((d⁻¹ * (u ⬝ᵥ u)) • v) := by
          rw [mulVec_smul_vecMulVec]
      _ = S_B *ᵥ v := by
          rw [hu_dot, inv_mul_cancel₀ hd_pos.ne', one_smul]
      _ = (S_B * S_B⁻¹) *ᵥ x := by
          simp only [v, Matrix.mulVec_mulVec]
      _ = x := by
          rw [Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hkill : (1 - P_ABᵀ * A₁) *ᵥ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hPAB_mul, sub_self]
  obtain ⟨_, hwood⟩ := barShalomInfo_eq_woodbury_A hQA hQB hPAB
  refine ⟨P_AB, hPAB, ?_⟩
  have hinfo_x : barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x = A₁ *ᵥ x := by
    rw [hwood, Matrix.add_mulVec, ← hA₁_eq, ← Matrix.mulVec_mulVec, hkill,
      Matrix.mulVec_zero, add_zero]
  rw [hinfo_x, hH1_eq]

/-- Case 2 characterization of `minQuadForm`: when the derivative at `1` is positive along `x`,
the minimal quadratic form equals `x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 1 *ᵥ x`. -/
theorem minQuadForm_eq_sciPrecision_one_of_deriv_pos
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0)
    (hderiv : 0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x) :
    minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 1 *ᵥ x := by
  obtain ⟨P_AB, hPAB, heq⟩ :=
    exists_mem_admissibleSplit_eq_sciPrecision_one_of_deriv_pos hPA hQA hPB hQB hx hderiv
  exact le_antisymm ((minQuadForm_le hQA hQB hPAB x).trans heq.le)
    (dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB ⟨zero_le_one, le_rfl⟩ x)

/-- Existence of a split-admissible cross-covariance attaining the `ω₀` SCI precision quadratic
form in Case 3 for any stationary point `ω₀ ∈ [0, 1]`. -/
theorem exists_mem_admissibleSplit_eq_sciPrecision_of_deriv_eq_zero
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hderiv : x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) :
    ∃ P_AB ∈ admissibleSplit P_A P_B,
      x ⬝ᵥ barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x =
        x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x := by
  let C_A : Matrix ι ι ℝ := P_A + Q_A
  let C_B : Matrix ι ι ℝ := P_B + Q_B
  let A₀ : Matrix ι ι ℝ := sciA P_A Q_A ω₀
  let B₀ : Matrix ι ι ℝ := sciB P_B Q_B (1 - ω₀)
  let H₀ : Matrix ι ι ℝ := sciPrecision P_A Q_A P_B Q_B ω₀
  let a : ι → ℝ := A₀ *ᵥ x
  let b : ι → ℝ := B₀ *ᵥ x
  let p_A : ι → ℝ := P_A *ᵥ a
  let p_B : ι → ℝ := P_B *ᵥ b
  let γ : ℝ := a ⬝ᵥ p_A
  have hPAw : (P_A + ω₀ • Q_A).PosDef := hPA.add_posSemidef (hQA.posSemidef.smul hω₀.1)
  have hPBw : (P_B + (1 - ω₀) • Q_B).PosDef :=
    hPB.add_posSemidef (hQB.posSemidef.smul (sub_nonneg.mpr hω₀.2))
  have hA₀ : A₀.PosDef := sciA_posDef hPA hQA.posSemidef hω₀.1
  have hB₀ : B₀.PosDef := sciB_posDef hPB hQB.posSemidef (sub_nonneg.mpr hω₀.2)
  have hA₀s : A₀.IsSymm := hA₀.isHermitian.isSymm
  have hB₀s : B₀.IsSymm := hB₀.isHermitian.isSymm
  have ha_ne : a ≠ 0 := fun ha0 ↦
    hx ((Matrix.mulVec_injective_iff_isUnit.mpr hA₀.isUnit)
      (ha0.trans (Matrix.mulVec_zero _).symm))
  have hγ_pos : 0 < γ := by
    simpa only [star_trivial, γ, p_A] using hPA.dotProduct_mulVec_pos ha_ne
  have hγ_A : γ = x ⬝ᵥ (A₀ * P_A * A₀) *ᵥ x :=
    (dotProduct_mul_mul_mulVec_symm hA₀s x).symm
  have hγ_B : b ⬝ᵥ p_B = γ := by
    have h1 : b ⬝ᵥ p_B = x ⬝ᵥ (B₀ * P_B * B₀) *ᵥ x :=
      (dotProduct_mul_mul_mulVec_symm hB₀s x).symm
    have h2 : x ⬝ᵥ (A₀ * P_A * A₀) *ᵥ x = x ⬝ᵥ (B₀ * P_B * B₀) *ᵥ x := by
      rw [sciPrecisionDeriv_def, Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero] at hderiv
      exact hderiv
    exact h1.trans (h2.symm.trans hγ_A.symm)
  obtain ⟨S_A, hSA, hSA2⟩ := exists_posDef_mul_self_eq hPA
  obtain ⟨S_B, hSB, hSB2⟩ := exists_posDef_mul_self_eq hPB
  have hSAs : S_A.IsSymm := hSA.isHermitian.isSymm
  have hSBs : S_B.IsSymm := hSB.isHermitian.isSymm
  let u : ι → ℝ := S_A *ᵥ a
  let v : ι → ℝ := S_B *ᵥ b
  let Ω : Matrix ι ι ℝ := γ⁻¹ • vecMulVec u v
  have hu_dot : u ⬝ᵥ u = γ := by
    have hmul : (S_A *ᵥ a) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_A *ᵥ a) = a ⬝ᵥ (S_A * 1 * S_A) *ᵥ a :=
      (dotProduct_mul_mul_mulVec_symm hSAs a).symm
    simpa only [u, Matrix.one_mulVec, Matrix.mul_one, hSA2] using hmul
  have hv_dot : v ⬝ᵥ v = γ := by
    have hmul : (S_B *ᵥ b) ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ (S_B *ᵥ b) = b ⬝ᵥ (S_B * 1 * S_B) *ᵥ b :=
      (dotProduct_mul_mul_mulVec_symm hSBs b).symm
    simp only [Matrix.one_mulVec, Matrix.mul_one, hSB2] at hmul
    exact hmul.trans hγ_B
  have huv_le : (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ γ ^ 2 := by
    rw [hu_dot, hv_dot, sq]
  have hΩ : Ωᵀ * Ω ≤ 1 := smul_vecMulVec_transpose_mul_le_one hγ_pos.ne' huv_le
  let P_AB : Matrix ι ι ℝ := S_A * Ω * S_B
  have hPAB : P_AB ∈ admissibleSplit P_A P_B :=
    sqrt_mul_mul_sqrt_mem_admissibleSplit hSA hSB hSA2 hSB2 hΩ
  have hPAB_eq : P_AB = γ⁻¹ • vecMulVec p_A p_B := by
    calc P_AB = γ⁻¹ • vecMulVec (S_A *ᵥ u) (S_Bᵀ *ᵥ v) := mul_smul_vecMulVec_mul γ⁻¹ S_A S_B u v
      _ = γ⁻¹ • vecMulVec p_A p_B := by
          simp only [hSBs.eq, u, v, Matrix.mulVec_mulVec, hSA2, hSB2, p_A, p_B]
  have hPAB_b : P_AB *ᵥ b = p_A := by
    rw [hPAB_eq, mulVec_smul_vecMulVec, dotProduct_comm p_B b, hγ_B,
      inv_mul_cancel₀ hγ_pos.ne', one_smul]
  have hPAB_T_a : P_ABᵀ *ᵥ a = p_B := by
    rw [hPAB_eq, transpose_smul_vecMulVec, mulVec_smul_vecMulVec, dotProduct_comm p_A a]
    change (γ⁻¹ * γ) • p_B = p_B
    rw [inv_mul_cancel₀ hγ_pos.ne', one_smul]
  let : Invertible (P_A + ω₀ • Q_A) := hPAw.isUnit.invertible
  let : Invertible (P_B + (1 - ω₀) • Q_B) := hPBw.isUnit.invertible
  have hPAw_a : (P_A + ω₀ • Q_A) *ᵥ a = x := by
    simp only [a, A₀, sciA_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
  have hPBw_b : (P_B + (1 - ω₀) • Q_B) *ᵥ b = x := by
    simp only [b, B₀, sciB_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
  have hCA_a : ω₀ • (C_A *ᵥ a) = x - (1 - ω₀) • p_A := by
    have h1 : (1 - ω₀) • p_A + ω₀ • (C_A *ᵥ a) = x := by
      rw [← hPAw_a]
      simp only [C_A, Matrix.add_mulVec, Matrix.smul_mulVec, p_A]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact eq_sub_of_add_eq' h1
  have hCB_b : (1 - ω₀) • (C_B *ᵥ b) = x - ω₀ • p_B := by
    have h1 : ω₀ • p_B + (1 - ω₀) • (C_B *ᵥ b) = x := by
      rw [← hPBw_b]
      simp only [C_B, Matrix.add_mulVec, Matrix.smul_mulVec, p_B]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact eq_sub_of_add_eq' h1
  let w : ι → ℝ := x - (1 - ω₀) • p_A - ω₀ • p_B
  have hwA : (C_A - P_ABᵀ) *ᵥ (ω₀ • a) = w := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub, hCA_a, hPAB_T_a]
  have hwB : (C_B - P_AB) *ᵥ ((1 - ω₀) • b) = w := by
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub, hCB_b, hPAB_b]
    ext i
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hR : (barShalomR C_A C_B P_AB).PosDef := barShalomR_posDef hQA hQB hPAB
  let R : Matrix ι ι ℝ := barShalomR C_A C_B P_AB
  let C_F : Matrix ι ι ℝ := barShalomMSE C_A C_B P_AB
  let C : ℝ := w ⬝ᵥ R⁻¹ *ᵥ w
  have hCAs : C_A.IsSymm := (hPA.add hQA).isHermitian.isSymm
  have hCBs : C_B.IsSymm := (hPB.add hQB).isHermitian.isSymm
  have hCFs : C_F.IsSymm := barShalomMSE_isSymm hCAs hCBs
  have hquad_A : (ω₀ • a) ⬝ᵥ C_F *ᵥ (ω₀ • a) = ω₀ * (x ⬝ᵥ a) - ω₀ * (1 - ω₀) * γ - C := by
    rw [show C_F = C_A - (C_A - P_AB) * R⁻¹ * (C_A - P_ABᵀ) from
        barShalomMSE_eq_sub_A hR.isUnit,
      Matrix.sub_mulVec, dotProduct_sub]
    have hterm1 : (ω₀ • a) ⬝ᵥ C_A *ᵥ (ω₀ • a) = ω₀ * (x ⬝ᵥ a) - ω₀ * (1 - ω₀) * γ := by
      rw [Matrix.mulVec_smul, hCA_a, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_comm a x]
      change ω₀ * (x ⬝ᵥ a - (1 - ω₀) * γ) = _
      ring
    have hterm2 : (ω₀ • a) ⬝ᵥ ((C_A - P_AB) * R⁻¹ * (C_A - P_ABᵀ)) *ᵥ (ω₀ • a) = C := by
      rw [← Matrix.mulVec_mulVec, hwA, ← Matrix.mulVec_mulVec, mulVec_transpose_dotProduct,
        Matrix.transpose_sub, hCAs.eq, hwA]
    rw [hterm1, hterm2]
  have hquad_B : ((1 - ω₀) • b) ⬝ᵥ C_F *ᵥ ((1 - ω₀) • b) =
      (1 - ω₀) * (x ⬝ᵥ b) - ω₀ * (1 - ω₀) * γ - C := by
    rw [show C_F = C_B - (C_B - P_ABᵀ) * R⁻¹ * (C_B - P_AB) from
        barShalomMSE_eq_sub_B hR.isUnit,
      Matrix.sub_mulVec, dotProduct_sub]
    have hterm1 : ((1 - ω₀) • b) ⬝ᵥ C_B *ᵥ ((1 - ω₀) • b) =
        (1 - ω₀) * (x ⬝ᵥ b) - ω₀ * (1 - ω₀) * γ := by
      rw [Matrix.mulVec_smul, hCB_b, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, dotProduct_comm b x, hγ_B]
      ring
    have hterm2 : ((1 - ω₀) • b) ⬝ᵥ ((C_B - P_ABᵀ) * R⁻¹ * (C_B - P_AB)) *ᵥ ((1 - ω₀) • b) =
        C := by
      rw [← Matrix.mulVec_mulVec, hwB, ← Matrix.mulVec_mulVec, mulVec_transpose_dotProduct,
        Matrix.transpose_sub, hCBs.eq, Matrix.transpose_transpose, hwB]
    rw [hterm1, hterm2]
  have hquad_AB : (ω₀ • a) ⬝ᵥ C_F *ᵥ ((1 - ω₀) • b) = ω₀ * (1 - ω₀) * γ + C := by
    rw [show C_F = P_AB + (C_A - P_AB) * R⁻¹ * (C_B - P_AB) from
        barShalomMSE_eq_add_AB hR.isUnit,
      Matrix.add_mulVec, dotProduct_add]
    have hterm1 : (ω₀ • a) ⬝ᵥ P_AB *ᵥ ((1 - ω₀) • b) = ω₀ * (1 - ω₀) * γ := by
      rw [Matrix.mulVec_smul, hPAB_b, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change ω₀ * ((1 - ω₀) * γ) = _
      ring
    have hterm2 : (ω₀ • a) ⬝ᵥ ((C_A - P_AB) * R⁻¹ * (C_B - P_AB)) *ᵥ ((1 - ω₀) • b) = C := by
      rw [← Matrix.mulVec_mulVec, hwB, ← Matrix.mulVec_mulVec, mulVec_transpose_dotProduct,
        Matrix.transpose_sub, hCAs.eq, hwA]
    rw [hterm1, hterm2]
  have hquad_BA : ((1 - ω₀) • b) ⬝ᵥ C_F *ᵥ (ω₀ • a) = ω₀ * (1 - ω₀) * γ + C := by
    rw [hCFs.dotProduct_mulVec_comm (x := (1 - ω₀) • b) (y := ω₀ • a), hquad_AB]
  have hH₀_x : H₀ *ᵥ x = ω₀ • a + (1 - ω₀) • b := by
    dsimp only [H₀, a, b]
    rw [sciPrecision_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hquad_total : (H₀ *ᵥ x) ⬝ᵥ C_F *ᵥ (H₀ *ᵥ x) = x ⬝ᵥ H₀ *ᵥ x := by
    have hsum : ω₀ * (x ⬝ᵥ a) + (1 - ω₀) * (x ⬝ᵥ b) = x ⬝ᵥ (ω₀ • a + (1 - ω₀) • b) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hH₀_x, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hquad_A, hquad_B, hquad_AB, hquad_BA, ← hsum]
    ring
  have hH₀s : H₀.IsSymm :=
    sciPrecision_isSymm hPA.isHermitian.isSymm hQA.isHermitian.isSymm
      hPB.isHermitian.isSymm hQB.isHermitian.isSymm ω₀
  have hH₀pos : H₀.PosDef := sciPrecision_posDef hPA hQA.posSemidef hPB hQB.posSemidef hω₀
  have hCF_le_B : C_F ≤ sciBound P_A Q_A P_B Q_B ω₀ := by
    have h1 := barShalomMSE_le_fusedMSE_of_posDef_split hQA hQB hPAB
      (isUnbiasedGains_sciGains hPA hQA.posSemidef hPB hQB.posSemidef hω₀)
    have h2 := (isConservativeFusion_sci hPA hQA.posSemidef hPB hQB.posSemidef hω₀).2.2 P_AB hPAB
    exact h1.trans h2
  have hHCFH_le : H₀ * C_F * H₀ ≤ H₀ := by
    let : Invertible H₀ := hH₀pos.isUnit.invertible
    have hle := le_congruence_of_isSymm hCF_le_B hH₀s
    rwa [sciBound_def, show (sciPrecision P_A Q_A P_B Q_B ω₀)⁻¹ = H₀⁻¹ from rfl,
      Matrix.mul_inv_of_invertible, Matrix.one_mul] at hle
  have hHCFH_dot : x ⬝ᵥ (H₀ * C_F * H₀) *ᵥ x = x ⬝ᵥ H₀ *ᵥ x := by
    rw [dotProduct_mul_mul_mulVec_symm hH₀s x, hquad_total]
  have hHCFH_x : (H₀ * C_F * H₀) *ᵥ x = H₀ *ᵥ x :=
    mulVec_eq_of_le_of_dotProduct_eq hHCFH_le hHCFH_dot
  have hCF_pos : C_F.PosDef := barShalomMSE_posDef_of_split hQA hQB hPAB
  let : Invertible H₀ := hH₀pos.isUnit.invertible
  let : Invertible C_F := hCF_pos.isUnit.invertible
  have hinfo_x : barShalomInfo C_A C_B P_AB *ᵥ x = H₀ *ᵥ x := by
    have hmul := congrArg ((barShalomInfo C_A C_B P_AB * H₀⁻¹) *ᵥ ·) hHCFH_x
    have hL : (barShalomInfo C_A C_B P_AB * H₀⁻¹) *ᵥ ((H₀ * C_F * H₀) *ᵥ x) = H₀ *ᵥ x := by
      rw [Matrix.mulVec_mulVec]
      have hmat : barShalomInfo C_A C_B P_AB * H₀⁻¹ * (H₀ * C_F * H₀) = H₀ := by
        calc barShalomInfo C_A C_B P_AB * H₀⁻¹ * (H₀ * C_F * H₀)
            = barShalomInfo C_A C_B P_AB * ((H₀⁻¹ * H₀) * C_F) * H₀ := by
              simp only [Matrix.mul_assoc]
          _ = (C_F⁻¹ * C_F) * H₀ := by
              rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, barShalomInfo_def]
          _ = H₀ := by
              rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      rw [hmat]
    have hR' : (barShalomInfo C_A C_B P_AB * H₀⁻¹) *ᵥ (H₀ *ᵥ x) =
        barShalomInfo C_A C_B P_AB *ᵥ x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    exact (hL.symm.trans hmul).trans hR' |>.symm
  refine ⟨P_AB, hPAB, ?_⟩
  rw [show barShalomInfo (P_A + Q_A) (P_B + Q_B) P_AB *ᵥ x = H₀ *ᵥ x from hinfo_x]

/-- Case 3 characterization of `minQuadForm`: when the derivative vanishes at `ω₀ ∈ [0, 1]` along
`x`, the minimal quadratic form equals `x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x`. -/
theorem minQuadForm_eq_sciPrecision_of_deriv_eq_zero
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) {ω₀ : ℝ} (hω₀ : ω₀ ∈ Set.Icc 0 1)
    (hderiv : x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) :
    minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x := by
  obtain ⟨P_AB, hPAB, heq⟩ :=
    exists_mem_admissibleSplit_eq_sciPrecision_of_deriv_eq_zero hPA hQA hPB hQB hx hω₀ hderiv
  exact le_antisymm ((minQuadForm_le hQA hQB hPAB x).trans heq.le)
    (dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB hω₀ x)

/-- Three-case characterization of `minQuadForm`: for every nonzero vector `x`, the three cases
`f'(0) < 0`, `0 < f'(1)`, and `∃! ω₀ ∈ [0, 1], f'(ω₀) = 0` are mutually exclusive and collectively
exhaustive, and `minQuadForm` equals `x ⬝ᵥ sciPrecision ... ω₀ *ᵥ x` in each case. -/
theorem expression_of_minQuadForm {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∨
        0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x ∨
        ∃! ω₀, ω₀ ∈ Set.Icc 0 1 ∧
          x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      ¬ (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∧
        0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x) ∧
      ¬ (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 ∧
        ∃ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      ¬ (0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x ∧
        ∃ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0) ∧
      (x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 0 *ᵥ x < 0 →
        minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 0 *ᵥ x) ∧
      (0 < x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B 1 *ᵥ x →
        minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B 1 *ᵥ x) ∧
      (∀ ω₀ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0 →
        (∀ ω₁ ∈ Set.Icc 0 1, x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₁ *ᵥ x = 0 → ω₁ = ω₀) ∧
        minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x) := by
  obtain ⟨hexh, h12, h13, h23, _, _, hmax3⟩ :=
    sciPrecisionDeriv_trichotomy hPA hQA hPB hQB hx
  refine ⟨?_, h12, h13, h23,
    fun h ↦ minQuadForm_eq_sciPrecision_zero_of_deriv_neg hPA hQA hPB hQB hx h,
    fun h ↦ minQuadForm_eq_sciPrecision_one_of_deriv_pos hPA hQA hPB hQB hx h,
    fun ω₀ hω₀ h ↦ ⟨(hmax3 ω₀ hω₀ h).1,
      minQuadForm_eq_sciPrecision_of_deriv_eq_zero hPA hQA hPB hQB hx hω₀ h⟩⟩
  rcases hexh with h | h | ⟨ω₀, hω₀, hz⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ω₀, ⟨hω₀, hz⟩, fun ω₁ ⟨hω₁, hz₁⟩ ↦ (hmax3 ω₀ hω₀ hz).1 ω₁ hω₁ hz₁⟩)

/-- For every nonzero vector `x`, there is a unique parameter `ω₀ ∈ [0, 1]` at which the SCI
precision quadratic form equals `minQuadForm P_A Q_A P_B Q_B x`. -/
theorem existsUnique_mem_Icc_minQuadForm_eq_sciPrecision
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) :
    ∃! ω₀, ω₀ ∈ Set.Icc 0 1 ∧
      minQuadForm P_A Q_A P_B Q_B x = x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω₀ *ᵥ x := by
  obtain ⟨hexh, _, _, _, hmax1, hmax2, hmax3⟩ :=
    sciPrecisionDeriv_trichotomy hPA hQA hPB hQB hx
  rcases hexh with h0 | h1 | ⟨ω₀, hω₀, hz⟩
  · refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩,
      minQuadForm_eq_sciPrecision_zero_of_deriv_neg hPA hQA hPB hQB hx h0⟩, ?_⟩
    rintro ω ⟨hω, heq⟩
    by_contra hne
    have hlt := hmax1 h0 ω hω hne
    rw [← heq, minQuadForm_eq_sciPrecision_zero_of_deriv_neg hPA hQA hPB hQB hx h0] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨1, ⟨⟨zero_le_one, le_rfl⟩,
      minQuadForm_eq_sciPrecision_one_of_deriv_pos hPA hQA hPB hQB hx h1⟩, ?_⟩
    rintro ω ⟨hω, heq⟩
    by_contra hne
    have hlt := hmax2 h1 ω hω hne
    rw [← heq, minQuadForm_eq_sciPrecision_one_of_deriv_pos hPA hQA hPB hQB hx h1] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨ω₀, ⟨hω₀,
      minQuadForm_eq_sciPrecision_of_deriv_eq_zero hPA hQA hPB hQB hx hω₀ hz⟩, ?_⟩
    rintro ω ⟨hω, heq⟩
    by_contra hne
    have hlt := (hmax3 ω₀ hω₀ hz).2 ω hω hne
    rw [← heq, minQuadForm_eq_sciPrecision_of_deriv_eq_zero hPA hQA hPB hQB hx hω₀ hz] at hlt
    exact lt_irrefl _ hlt

/-- For every vector `x` (including `0`), `minQuadForm P_A Q_A P_B Q_B x` is the greatest element
of the image of `[0, 1]` under `ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x`. -/
theorem isGreatest_dotProduct_sciPrecision_minQuadForm
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (x : ι → ℝ) :
    IsGreatest ((fun ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x) '' Set.Icc 0 1)
      (minQuadForm P_A Q_A P_B Q_B x) := by
  refine ⟨?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [zero_dotProduct, minQuadForm_zero]
    · obtain ⟨ω₀, ⟨hω₀, heq⟩, _⟩ :=
        existsUnique_mem_Icc_minQuadForm_eq_sciPrecision hPA hQA hPB hQB hx
      exact ⟨ω₀, hω₀, heq.symm⟩
  · rintro _ ⟨ω, hω, rfl⟩
    exact dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB hω x

/-- Supremum characterization of the minimal quadratic form:
`minQuadForm P_A Q_A P_B Q_B x = sSup ((fun ω ↦ x ⬝ᵥ sciPrecision ... ω *ᵥ x) '' Set.Icc 0 1)`. -/
theorem minQuadForm_eq_sSup_sci
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef)
    (x : ι → ℝ) :
    minQuadForm P_A Q_A P_B Q_B x =
      sSup ((fun ω ↦ x ⬝ᵥ sciPrecision P_A Q_A P_B Q_B ω *ᵥ x) '' Set.Icc 0 1) :=
  (isGreatest_dotProduct_sciPrecision_minQuadForm hPA hQA hPB hQB x).csSup_eq.symm

/-- Intersection characterization of the minimal volume:
`minimalVolume P_A Q_A P_B Q_B = ⋂ ω ∈ Set.Icc 0 1, ellipsoid (sciBound P_A Q_A P_B Q_B ω)`. -/
theorem minimalVolume_eq_iInter_sci
    {P_A Q_A P_B Q_B : Matrix ι ι ℝ}
    (hPA : P_A.PosDef) (hQA : Q_A.PosDef) (hPB : P_B.PosDef) (hQB : Q_B.PosDef) :
    minimalVolume P_A Q_A P_B Q_B =
      ⋂ ω ∈ Set.Icc 0 1, ellipsoid (sciBound P_A Q_A P_B Q_B ω) := by
  rw [minimalVolume_eq_setOf_minQuadForm_le hPA.posSemidef hPB.posSemidef hQA hQB]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_iInter₂]
  constructor
  · intro hx ω hω
    rw [mem_ellipsoid_iff, sciBound_inv_eq hPA hQA.posSemidef hPB hQB.posSemidef hω]
    exact (dotProduct_sciPrecision_le_minQuadForm hPA hQA hPB hQB hω x).trans hx
  · intro hx
    obtain ⟨⟨ω₀, hω₀, heq⟩, _⟩ :=
      isGreatest_dotProduct_sciPrecision_minQuadForm hPA hQA hPB hQB x
    dsimp only at heq
    have hmem := hx ω₀ hω₀
    rw [mem_ellipsoid_iff, sciBound_inv_eq hPA hQA.posSemidef hPB hQB.posSemidef hω₀, heq]
      at hmem
    exact hmem

end MinimalQuadFormCharacterization

section ErrataWitness

/-- Concrete `2 × 2` positive-definite witness at `ω₀ = 1 / 4` showing that the printed Case 3
expression `(1 - ω₀) * (x ⬝ᵥ sciB P_B Q_B ω₀ *ᵥ x)` differs from the true term
`(1 - ω₀) * (x ⬝ᵥ sciB P_B Q_B (1 - ω₀) *ᵥ x)`. -/
theorem case3_printed_formula_ne_witness :
    let P_A : Matrix (Fin 2) (Fin 2) ℝ := (9 : ℝ) • 1
    let Q_A : Matrix (Fin 2) (Fin 2) ℝ := (12 : ℝ) • 1
    let P_B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q_B : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let x : Fin 2 → ℝ := ![1, 0]
    let ω₀ : ℝ := 1 / 4
    P_A.PosDef ∧ Q_A.PosDef ∧ P_B.PosDef ∧ Q_B.PosDef ∧ x ≠ 0 ∧ ω₀ ∈ Set.Icc 0 1 ∧
      x ⬝ᵥ sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ *ᵥ x = 0 ∧
      (1 - ω₀) * (x ⬝ᵥ sciB P_B Q_B ω₀ *ᵥ x) ≠
        (1 - ω₀) * (x ⬝ᵥ sciB P_B Q_B (1 - ω₀) *ᵥ x) := by
  intro P_A Q_A P_B Q_B x ω₀
  have hB1 : sciB P_B Q_B (1 - ω₀) = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sciB_def, show P_B + (1 - ω₀) • Q_B = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      simp only [P_B, Q_B, ω₀, smul_smul]
      nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
      rw [← add_smul]
      norm_num]
    exact inv_smul_one (by norm_num)
  refine ⟨Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), ?_, ⟨by norm_num, by norm_num⟩,
    ?_, ?_⟩
  · intro hx
    have h0 := congrFun hx 0
    simp [x] at h0
  · have hA : sciA P_A Q_A ω₀ = (12⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sciA_def, show P_A + ω₀ • Q_A = (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        simp only [P_A, Q_A, ω₀, smul_smul, ← add_smul]; norm_num]
      exact inv_smul_one (by norm_num)
    have hderiv0 : sciPrecisionDeriv P_A Q_A P_B Q_B ω₀ = 0 := by
      rw [sciPrecisionDeriv_def, hA, hB1]
      simp only [P_A, P_B, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
      norm_num
    rw [hderiv0, Matrix.zero_mulVec, dotProduct_zero]
  · have hB0 : sciB P_B Q_B ω₀ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [sciB_def, show P_B + ω₀ • Q_B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
        simp only [P_B, Q_B, ω₀, smul_smul]
        nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
        rw [← add_smul]
        norm_num]
      exact inv_smul_one (by norm_num)
    rw [hB0, hB1]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hxx : x ⬝ᵥ x = 1 := by simp [x, dotProduct]
    rw [hxx]
    norm_num [ω₀]

end ErrataWitness

end

end Papers.arxiv_2307_14741
