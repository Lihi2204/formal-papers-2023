module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Hansen, "Geometric properties for a
   class of deformed trace functions", arXiv:2307.13097, https://arxiv.org/abs/2307.13097, DOI:
   https://doi.org/10.1007/s43034-024-00353-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13097.Variational

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 3 (Part 1): Main Deformed Trace Function and Variational Forms

Formalization of the definitions, domain properties, power-form and deformed-exponential
identities, and variational representations $F(X, A)$ and $G(X, A)$ for the main trace functional
$\varphi^L_{p,q}(A)$ in Section 3 (`lines 322–394`) of Frank Hansen,
*Geometric properties for a class of deformed trace functions* (`arXiv:2307.13097v1`,
`main.tex`), proved under standard Lean axioms over an `RCLike`
field `𝕜`.

## Main declarations

- **Domain membership for contractions**:
  - `conjTranspose_mul_matrixDeformedLog_gt_of_one_lt`,
    `conjTranspose_mul_matrixDeformedLog_lt_of_lt_one`,
    `posDef_one_sub_conjTranspose_mul_self_add_rpow`,
    `inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog`.
- **Main trace functional $\varphi^L_{p,q}$ and equivalent expressions**:
  - `phiTraceFun`, `phiTraceFun_def`, `phiTraceFun_apply`, `phiTraceFun_one_left`,
    `phiTraceFun_zero_right`, `phiTraceFun_eq_psiTraceFun`,
    `phiTraceFun_eq_re_trace_matrixDeformedExp_beta`.
- **Variational expressions $F(X,A)$ and $G(X,A)$**:
  - `phiVarF`, `phiVarF_def`, `phiVarF_apply`, `phiVarG`, `phiVarG_def`, `phiVarG_apply`,
    `phiTraceFun_eq_sSup_phiVarF`, `phiTraceFun_eq_sInf_phiVarF`,
    `phiVarF_eq_linear_add_phiVarG`.

## Source correspondence

- Section 3 (`lines 324–337`):
  `conjTranspose_mul_matrixDeformedLog_gt_of_one_lt`,
  `conjTranspose_mul_matrixDeformedLog_lt_of_lt_one`,
  `posDef_one_sub_conjTranspose_mul_self_add_rpow`,
  `inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog`.
- Section 3 (`lines 338–347`), Eqs. (2) and (3):
  `phiTraceFun`, `phiTraceFun_one_left`, `phiTraceFun_zero_right`,
  `phiTraceFun_eq_psiTraceFun`.
- Section 3 (`lines 357–393`), Eqs. (4)–(7):
  `phiTraceFun_eq_re_trace_matrixDeformedExp_beta`, `phiVarF`, `phiVarG`,
  `phiTraceFun_eq_sSup_phiVarF`, `phiTraceFun_eq_sInf_phiVarF`,
  `phiVarF_eq_linear_add_phiVarG`.

## Formalization Notes

- In line 385 of `main.tex` (`arXiv:2307.13097v1`), the intermediate algebraic expansion of
  $F(X,A)$ omits a factor $X^{2-\beta}$ multiplying $(p - 1)L$, which is restored in Eq. (7)
  (`line 391`); `phiVarF_eq_linear_add_phiVarG` proves Eq. (7) directly.
-/

public section

namespace Papers.arxiv_2307_13097

open Filter Matrix NormedSpace Set Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

section Domain

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Strict Loewner lower bound: for an invertible contraction `H` (`IsUnit H`,
`‖H‖ ≤ 1`), positive definite `A`, and `1 < p`,
`(-(p - 1)⁻¹) • 1 ≤ (-(p - 1)⁻¹) • (Hᴴ * H)` and
`(Hᴴ * matrixDeformedLog p A * H - (-(p - 1)⁻¹) • (Hᴴ * H)).PosDef`. -/
theorem conjTranspose_mul_matrixDeformedLog_gt_of_one_lt {H A : Matrix n n 𝕜}
    (hHu : IsUnit H) (hH : ‖H‖ ≤ 1) (hA : A.PosDef) {p : ℝ} (hp : 1 < p) :
    (-(p - 1)⁻¹) • (1 : Matrix n n 𝕜) ≤ (-(p - 1)⁻¹) • (Hᴴ * H) ∧
      (Hᴴ * matrixDeformedLog p A * H - (-(p - 1)⁻¹) • (Hᴴ * H)).PosDef := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hle : (-(p - 1)⁻¹) • (1 : Matrix n n 𝕜) ≤ (-(p - 1)⁻¹) • (Hᴴ * H) := by
    rw [Matrix.le_iff]
    have hEq : (-(p - 1)⁻¹) • (Hᴴ * H) - (-(p - 1)⁻¹) • (1 : Matrix n n 𝕜) =
        (p - 1)⁻¹ • (1 - Hᴴ * H) := by
      rw [neg_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← smul_sub]
    rw [hEq]
    exact h1H.smul (inv_nonneg.mpr hp1.le)
  refine ⟨hle, ?_⟩
  have hdiff : Hᴴ * matrixDeformedLog p A * H - (-(p - 1)⁻¹) • (Hᴴ * H) =
      (p - 1)⁻¹ • (Hᴴ * A ^ (p - 1) * H) := by
    rw [matrixDeformedLog_eq_smul_rpow_sub hA hp.ne', Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, neg_smul, sub_neg_eq_add, ← smul_add,
      sub_add_cancel]
  rw [hdiff]
  have hinj : Function.Injective H.mulVec := by
    obtain ⟨u, rfl⟩ := hHu
    intro x y hxy
    simpa [mulVec_mulVec] using congrArg (u⁻¹ : Matrix n n 𝕜).mulVec hxy
  exact ((hA.rpow_posDef (p - 1)).conjTranspose_mul_mul_same hinj).smul (inv_pos.mpr hp1)

/-- Strict Loewner upper bound: for an invertible contraction `H` (`IsUnit H`,
`‖H‖ ≤ 1`), positive definite `A`, and `p < 1`,
`(-(p - 1)⁻¹) • (Hᴴ * H) ≤ (-(p - 1)⁻¹) • 1` and
`((-(p - 1)⁻¹) • (Hᴴ * H) - Hᴴ * matrixDeformedLog p A * H).PosDef`. -/
theorem conjTranspose_mul_matrixDeformedLog_lt_of_lt_one {H A : Matrix n n 𝕜}
    (hHu : IsUnit H) (hH : ‖H‖ ≤ 1) (hA : A.PosDef) {p : ℝ} (hp : p < 1) :
    (-(p - 1)⁻¹) • (Hᴴ * H) ≤ (-(p - 1)⁻¹) • (1 : Matrix n n 𝕜) ∧
      ((-(p - 1)⁻¹) • (Hᴴ * H) - Hᴴ * matrixDeformedLog p A * H).PosDef := by
  have hp1 : 0 < 1 - p := sub_pos.mpr hp
  have hinv_pos : 0 < -(p - 1)⁻¹ := by
    have : -(p - 1)⁻¹ = (1 - p)⁻¹ := by
      have hp_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne
      have h1p_ne : 1 - p ≠ 0 := hp1.ne'
      field_simp [hp_ne, h1p_ne]
      ring
    rw [this]
    exact inv_pos.mpr hp1
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hle : (-(p - 1)⁻¹) • (Hᴴ * H) ≤ (-(p - 1)⁻¹) • (1 : Matrix n n 𝕜) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact h1H.smul hinv_pos.le
  refine ⟨hle, ?_⟩
  have hdiff : (-(p - 1)⁻¹) • (Hᴴ * H) - Hᴴ * matrixDeformedLog p A * H =
      (-(p - 1)⁻¹) • (Hᴴ * A ^ (p - 1) * H) := by
    rw [matrixDeformedLog_eq_smul_rpow_sub hA hp.ne, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, neg_smul, neg_smul, sub_eq_add_neg,
      ← neg_add, ← smul_add]
    congr 2
    abel
  rw [hdiff]
  have hinj : Function.Injective H.mulVec := by
    obtain ⟨u, rfl⟩ := hHu
    intro x y hxy
    simpa [mulVec_mulVec] using congrArg (u⁻¹ : Matrix n n 𝕜).mulVec hxy
  exact ((hA.rpow_posDef (p - 1)).conjTranspose_mul_mul_same hinj).smul hinv_pos

/-- For a contraction `H` (`‖H‖ ≤ 1`), `0 ≤ (p - 1) • L`, and positive definite `A`, the matrix
`1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H` is positive definite, even when `H` is
singular. -/
theorem posDef_one_sub_conjTranspose_mul_self_add_rpow {H A : Matrix n n 𝕜}
    (L : Matrix n n 𝕜) {p : ℝ} (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hA : A.PosDef) :
    (1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H).PosDef := by
  have h1H : (1 - Hᴴ * H).PosSemidef :=
    (posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one H).mpr hH
  have hAp : (A ^ (p - 1)).PosDef := hA.rpow_posDef (p - 1)
  have hherm : (1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H).IsHermitian :=
    ((h1H.isHermitian.add hpL.isHermitian).add
      (isHermitian_conjTranspose_mul_mul H hAp.isHermitian))
  refine PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hquad1 : 0 ≤ star x ⬝ᵥ (1 - Hᴴ * H) *ᵥ x := h1H.dotProduct_mulVec_nonneg x
  have hquad2 : 0 ≤ star x ⬝ᵥ ((p - 1) • L) *ᵥ x := hpL.dotProduct_mulVec_nonneg x
  have hquad3 : star x ⬝ᵥ (Hᴴ * A ^ (p - 1) * H) *ᵥ x =
      star (H *ᵥ x) ⬝ᵥ (A ^ (p - 1)) *ᵥ (H *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]
  have hsplit : star x ⬝ᵥ (1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H) *ᵥ x =
      star x ⬝ᵥ (1 - Hᴴ * H) *ᵥ x + star x ⬝ᵥ ((p - 1) • L) *ᵥ x +
        star (H *ᵥ x) ⬝ᵥ (A ^ (p - 1)) *ᵥ (H *ᵥ x) := by
    simp only [Matrix.add_mulVec, dotProduct_add, hquad3]
  rw [hsplit]
  by_cases hHx : H *ᵥ x = 0
  · have hHmul : (Hᴴ * H) *ᵥ x = 0 := by rw [← mulVec_mulVec, hHx, mulVec_zero]
    have hq1 : star x ⬝ᵥ (1 - Hᴴ * H) *ᵥ x = star x ⬝ᵥ (1 : Matrix n n 𝕜) *ᵥ x := by
      rw [Matrix.sub_mulVec, hHmul, sub_zero]
    have hpos1 : 0 < star x ⬝ᵥ (1 : Matrix n n 𝕜) *ᵥ x := PosDef.one.dotProduct_mulVec_pos hx
    have hq3 : star (H *ᵥ x) ⬝ᵥ (A ^ (p - 1)) *ᵥ (H *ᵥ x) = 0 := by
      rw [hHx, mulVec_zero, dotProduct_zero]
    rw [hq1, hq3, add_zero]
    exact add_pos_of_pos_of_nonneg hpos1 hquad2
  · have hpos3 : 0 < star (H *ᵥ x) ⬝ᵥ (A ^ (p - 1)) *ᵥ (H *ᵥ x) :=
      hAp.dotProduct_mulVec_pos hHx
    exact add_pos_of_nonneg_of_pos (add_nonneg hquad1 hquad2) hpos3

private lemma add_smul_conjTranspose_mul_deformedLog_eq {L H A : Matrix n n 𝕜}
    (hA : A.PosDef) {p : ℝ} (hp : p ≠ 1) :
    (1 : Matrix n n 𝕜) + (p - 1) • (L + Hᴴ * matrixDeformedLog p A * H) =
      1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [matrixDeformedLog_eq_smul_rpow_sub hA hp, smul_add, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, mul_inv_cancel₀ hp1, one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  abel

/-- Domain membership for $\varphi^L_{p,q}$: for every real `p`, contraction `H` (`‖H‖ ≤ 1`),
Hermitian `L` with `0 ≤ (p - 1) • L`, and positive definite `A`, the matrix
`L + Hᴴ * matrixDeformedLog p A * H` lies in `InMatrixDeformedExpDomain p`. -/
theorem inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog {L H A : Matrix n n 𝕜}
    (hL : L.IsHermitian) {p : ℝ} (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1)
    (hA : A.PosDef) :
    InMatrixDeformedExpDomain p (L + Hᴴ * matrixDeformedLog p A * H) := by
  rw [inMatrixDeformedExpDomain_def]
  refine ⟨hL.add (isHermitian_conjTranspose_mul_mul H (isHermitian_matrixDeformedLog p A)), ?_⟩
  by_cases hp : p = 1
  · exact Or.inl hp
  · refine Or.inr ?_
    rw [add_smul_conjTranspose_mul_deformedLog_eq hA hp]
    exact posDef_one_sub_conjTranspose_mul_self_add_rpow L hpL hH hA

end Domain

/-! ### The main trace function $\varphi^L_{p,q}$ and its equivalent forms -/

section MainTraceFun

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The deformed trace function $\varphi^L_{p,q}(A) = \mathrm{Re}\,\mathrm{tr}\bigl((\exp_p(L +
H^* \log_p(A) H))^q\bigr)$ defined for matrices `L`, `H`, `A` and exponents `p`, `q`. -/
noncomputable def phiTraceFun (L H : Matrix n n 𝕜) (p q : ℝ) (A : Matrix n n 𝕜) : ℝ :=
  RCLike.re ((matrixDeformedExp p (L + Hᴴ * matrixDeformedLog p A * H)) ^ q).trace

/-- Definitional expansion of `phiTraceFun`. -/
theorem phiTraceFun_def :
    phiTraceFun (n := n) (𝕜 := 𝕜) = fun L H p q A ↦
      RCLike.re ((matrixDeformedExp p (L + Hᴴ * matrixDeformedLog p A * H)) ^ q).trace := by
  rfl

/-- Evaluation of `phiTraceFun` on `(L, H, p, q, A)`. -/
theorem phiTraceFun_apply (L H : Matrix n n 𝕜) (p q : ℝ) (A : Matrix n n 𝕜) :
    phiTraceFun L H p q A =
      RCLike.re ((matrixDeformedExp p (L + Hᴴ * matrixDeformedLog p A * H)) ^ q).trace := by
  rfl

/-- At `p = 1`, `phiTraceFun L H 1 q A = RCLike.re (exp (q • (L + Hᴴ * cfc Real.log A * H))).trace`
for any Hermitian `L`. -/
theorem phiTraceFun_one_left {L : Matrix n n 𝕜} (hL : L.IsHermitian) (H : Matrix n n 𝕜)
    (q : ℝ) (A : Matrix n n 𝕜) :
    phiTraceFun L H 1 q A =
      RCLike.re (NormedSpace.exp (q • (L + Hᴴ * cfc Real.log A * H))).trace := by
  have hlog : (cfc Real.log A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)
  have hM : (L + Hᴴ * cfc Real.log A * H).IsHermitian :=
    hL.add (isHermitian_conjTranspose_mul_mul H hlog)
  rw [phiTraceFun_apply, matrixDeformedLog_one, matrixDeformedExp_one hM,
    hM.posDef_exp.rpow_eq_exp_smul_cfc_log, hM.cfc_log_exp]

/-- At `q = 0`, `phiTraceFun L H p 0 A = Fintype.card n` on positive definite `A` (under domain
hypotheses). -/
@[simp]
theorem phiTraceFun_zero_right {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p : ℝ}
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hA : A.PosDef) :
    phiTraceFun L H p 0 A = Fintype.card n := by
  have hpos := posDef_matrixDeformedExp
    (inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog hL hpL hH hA)
  rw [phiTraceFun_apply, CFC.rpow_zero _ hpos.posSemidef.nonneg, trace_one, RCLike.natCast_re]

/-- Power-form representation: for `p ≠ 1`, contraction `H`, Hermitian `L` with
`0 ≤ (p - 1) • L`, and positive definite `A`,
`phiTraceFun L H p q A = psiTraceFun (1 - Hᴴ * H + (p - 1) • L) H (p - 1) (q / (p - 1)) A`. -/
theorem phiTraceFun_eq_psiTraceFun {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p : ℝ}
    (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (q : ℝ) (hA : A.PosDef) :
    phiTraceFun L H p q A =
      psiTraceFun (1 - Hᴴ * H + (p - 1) • L) H (p - 1) (q / (p - 1)) A := by
  set M := L + Hᴴ * matrixDeformedLog p A * H
  have hdom : InMatrixDeformedExpDomain p M :=
    inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog hL hpL hH hA
  have hpos : (1 + (p - 1) • M).PosDef :=
    ((inMatrixDeformedExpDomain_def p M).mp hdom).2.resolve_left hp
  have heq : 1 + (p - 1) • M = 1 - Hᴴ * H + (p - 1) • L + Hᴴ * A ^ (p - 1) * H :=
    add_smul_conjTranspose_mul_deformedLog_eq hA hp
  rw [phiTraceFun_apply, psiTraceFun_apply, matrixDeformedExp_eq_rpow hp hpos,
    CFC.rpow_rpow _ (1 / (p - 1)) q hpos.isStrictlyPositive, heq,
    show 1 / (p - 1) * q = q / (p - 1) by ring]

/-- Deformed-exponential $\exp_\beta$ expression: for `q ≠ 0`, contraction `H`, Hermitian `L`
with `0 ≤ (p - 1) • L`, and positive definite `A`, setting `β = 1 + (p - 1) / q`,
`q • (L + Hᴴ * matrixDeformedLog p A * H)` lies in `InMatrixDeformedExpDomain β` and
`phiTraceFun L H p q A` equals
`RCLike.re (matrixDeformedExp β (q • L + q • (Hᴴ * matrixDeformedLog p A * H))).trace`. -/
theorem phiTraceFun_eq_re_trace_matrixDeformedExp_beta {L H A : Matrix n n 𝕜} (hL : L.IsHermitian)
    {p q : ℝ} (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0) (hA : A.PosDef) :
    InMatrixDeformedExpDomain (1 + (p - 1) / q)
        (q • L + q • (Hᴴ * matrixDeformedLog p A * H)) ∧
      phiTraceFun L H p q A =
        RCLike.re (matrixDeformedExp (1 + (p - 1) / q)
          (q • L + q • (Hᴴ * matrixDeformedLog p A * H))).trace := by
  have hdom := inMatrixDeformedExpDomain_add_conjTranspose_mul_deformedLog hL hpL hH hA
  have hpow := rpow_matrixDeformedExp hq hdom
  rw [smul_add] at hpow
  exact ⟨hpow.1, by rw [phiTraceFun_apply, hpow.2]⟩

end MainTraceFun

/-! ### Variational representation $F(X, A)$ and $G(X, A)$ -/

section VariationalForm

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The variational objective $F(X, A)$ for $\varphi^L_{p,q}(A)$ with
$\beta = 1 + (p - 1) / q$. -/
noncomputable def phiVarF (L H : Matrix n n 𝕜) (p q : ℝ) (X A : Matrix n n 𝕜) : ℝ :=
  varDeformedObj (1 + (p - 1) / q) X
    (matrixDeformedExp (1 + (p - 1) / q) (q • L + q • (Hᴴ * matrixDeformedLog p A * H)))

/-- Definitional expansion of `phiVarF`. -/
theorem phiVarF_def :
    phiVarF (n := n) (𝕜 := 𝕜) = fun L H p q X A ↦
      varDeformedObj (1 + (p - 1) / q) X
        (matrixDeformedExp (1 + (p - 1) / q) (q • L + q • (Hᴴ * matrixDeformedLog p A * H))) := by
  rfl

/-- Evaluation of `phiVarF` on `(L, H, p, q, X, A)`. -/
theorem phiVarF_apply (L H : Matrix n n 𝕜) (p q : ℝ) (X A : Matrix n n 𝕜) :
    phiVarF L H p q X A =
      varDeformedObj (1 + (p - 1) / q) X
        (matrixDeformedExp (1 + (p - 1) / q) (q • L + q • (Hᴴ * matrixDeformedLog p A * H))) := by
  rfl

/-- The second-variable kernel $G(X, A)$ in the variational decomposition:
$G(X, A) = (\beta - 1)^{-1} \mathrm{Re}\,\mathrm{tr}\bigl(X^{2-\beta}(I - H^* H + (p - 1) L) +
X^{2-\beta} H^* A^{p-1} H\bigr)$, where $\beta = 1 + (p - 1)/q$. -/
noncomputable def phiVarG (L H : Matrix n n 𝕜) (p q : ℝ) (X A : Matrix n n 𝕜) : ℝ :=
  ((p - 1) / q)⁻¹ *
    (RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
      RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A ^ (p - 1) * H).trace)

/-- Definitional expansion of `phiVarG`. -/
theorem phiVarG_def :
    phiVarG (n := n) (𝕜 := 𝕜) = fun L H p q X A ↦
      ((p - 1) / q)⁻¹ *
        (RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
          RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A ^ (p - 1) * H).trace) := by
  rfl

/-- Evaluation of `phiVarG` on `(L, H, p, q, X, A)`. -/
theorem phiVarG_apply (L H : Matrix n n 𝕜) (p q : ℝ) (X A : Matrix n n 𝕜) :
    phiVarG L H p q X A =
      ((p - 1) / q)⁻¹ *
        (RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * (1 - Hᴴ * H + (p - 1) • L)).trace +
          RCLike.re (X ^ (2 - (1 + (p - 1) / q)) * Hᴴ * A ^ (p - 1) * H).trace) := by
  rfl

/-- Supremum variational representation of $\varphi^L_{p,q}(A)$ when $q \ne 0$ and
$\beta = 1 + (p - 1) / q \le 2$. -/
theorem phiTraceFun_eq_sSup_phiVarF {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p q : ℝ}
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0)
    (hβ : 1 + (p - 1) / q ≤ 2) (hA : A.PosDef) :
    phiTraceFun L H p q A = sSup ((fun X ↦ phiVarF L H p q X A) '' {X | X.PosDef}) := by
  obtain ⟨hdom, heq⟩ := phiTraceFun_eq_re_trace_matrixDeformedExp_beta hL hpL hH hq hA
  have hY : (matrixDeformedExp (1 + (p - 1) / q)
      (q • L + q • (Hᴴ * matrixDeformedLog p A * H))).PosDef :=
    posDef_matrixDeformedExp hdom
  simpa only [phiVarF_apply, ← heq] using re_trace_eq_sSup_varDeformedObj hY hβ

/-- Infimum variational representation of $\varphi^L_{p,q}(A)$ when $q \ne 0$ and
$2 \le \beta = 1 + (p - 1) / q$. -/
theorem phiTraceFun_eq_sInf_phiVarF {L H A : Matrix n n 𝕜} (hL : L.IsHermitian) {p q : ℝ}
    (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0)
    (hβ : 2 ≤ 1 + (p - 1) / q) (hA : A.PosDef) :
    phiTraceFun L H p q A = sInf ((fun X ↦ phiVarF L H p q X A) '' {X | X.PosDef}) := by
  obtain ⟨hdom, heq⟩ := phiTraceFun_eq_re_trace_matrixDeformedExp_beta hL hpL hH hq hA
  have hY : (matrixDeformedExp (1 + (p - 1) / q)
      (q • L + q • (Hᴴ * matrixDeformedLog p A * H))).PosDef :=
    posDef_matrixDeformedExp hdom
  simpa only [phiVarF_apply, ← heq] using re_trace_eq_sInf_varDeformedObj hY hβ

/-- Pointwise decomposition of $F(X, A)$: for `p ≠ 1`, `q ≠ 0`, contraction `H`,
Hermitian `L` with `0 ≤ (p - 1) • L`, and positive definite `X`, `A`,
`phiVarF L H p q X A = (1 - ((p - 1) / q)⁻¹) * RCLike.re X.trace + phiVarG L H p q X A`. -/
theorem phiVarF_eq_linear_add_phiVarG {L H X A : Matrix n n 𝕜} (hL : L.IsHermitian) {p q : ℝ}
    (hp : p ≠ 1) (hpL : ((p - 1) • L).PosSemidef) (hH : ‖H‖ ≤ 1) (hq : q ≠ 0)
    (hX : X.PosDef) (hA : A.PosDef) :
    phiVarF L H p q X A =
      (1 - ((p - 1) / q)⁻¹) * RCLike.re X.trace + phiVarG L H p q X A := by
  set β : ℝ := 1 + (p - 1) / q
  set M : Matrix n n 𝕜 := q • L + q • (Hᴴ * matrixDeformedLog p A * H)
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have hβ1 : β - 1 ≠ 0 := by simp only [β, add_sub_cancel_left]; exact div_ne_zero hp1 hq
  have hβ1_eq : β - 1 = (p - 1) / q := by simp [β]
  obtain ⟨hdom, _⟩ := phiTraceFun_eq_re_trace_matrixDeformedExp_beta hL hpL hH hq hA
  have hlogY : matrixDeformedLog β (matrixDeformedExp β M) = M :=
    matrixDeformedLog_matrixDeformedExp hdom
  have hlogX : matrixDeformedLog β X = (β - 1)⁻¹ • (X ^ (β - 1) - 1) :=
    matrixDeformedLog_eq_smul_rpow_sub hX (sub_ne_zero.mp hβ1)
  have hlogA : q • (Hᴴ * matrixDeformedLog p A * H) =
      (β - 1)⁻¹ • (Hᴴ * A ^ (p - 1) * H - Hᴴ * H) := by
    have hinv : q * (p - 1)⁻¹ = (β - 1)⁻¹ := by
      rw [hβ1_eq, inv_div, div_eq_mul_inv]
    rw [matrixDeformedLog_eq_smul_rpow_sub hA hp, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hinv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  have hqL : q • L = (β - 1)⁻¹ • ((p - 1) • L) := by
    rw [hβ1_eq, inv_div, smul_smul, div_mul_cancel₀ _ hp1]
  have hM : M = (β - 1)⁻¹ • ((1 - Hᴴ * H + (p - 1) • L) + Hᴴ * A ^ (p - 1) * H - 1) := by
    dsimp only [M]
    rw [hqL, hlogA, ← smul_add]
    congr 1
    abel
  have hsub : matrixDeformedLog β X - matrixDeformedLog β (matrixDeformedExp β M) =
      (β - 1)⁻¹ • (X ^ (β - 1) - ((1 - Hᴴ * H + (p - 1) • L) + Hᴴ * A ^ (p - 1) * H)) := by
    rw [hlogY, hlogX, hM, ← smul_sub]
    congr 1
    abel
  have hpowX : X ^ (2 - β) * X ^ (β - 1) = X := by
    rw [← CFC.rpow_add hX.isUnit, show 2 - β + (β - 1) = 1 by ring,
      CFC.rpow_one X hX.posSemidef.nonneg]
  have hprod : X ^ (2 - β) * (matrixDeformedLog β X - matrixDeformedLog β (matrixDeformedExp β M)) =
      (β - 1)⁻¹ • (X - (X ^ (2 - β) * (1 - Hᴴ * H + (p - 1) • L) +
        X ^ (2 - β) * Hᴴ * A ^ (p - 1) * H)) := by
    rw [hsub, Matrix.mul_smul, Matrix.mul_sub, hpowX, Matrix.mul_add]
    congr 2
    simp only [Matrix.mul_assoc]
  rw [phiVarF_apply, varDeformedObj_apply]
  change RCLike.re X.trace -
      RCLike.re (X ^ (2 - β) * (matrixDeformedLog β X -
        matrixDeformedLog β (matrixDeformedExp β M))).trace = _
  rw [hprod, trace_smul, RCLike.smul_re, trace_sub, trace_add, map_sub, map_add, hβ1_eq,
    phiVarG_apply]
  ring

end VariationalForm

end Papers.arxiv_2307_13097
