/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Diagonal and off-diagonal blocks of positive definite partitioned matrices",
   arXiv:2307.02034, https://arxiv.org/abs/2307.02034, DOI:
   https://doi.org/10.1016/j.laa.2023.12.012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitaryPolar
public import PaperLib.Analysis.Matrix.WeakLogMajorization

import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Formalized Source Discrepancies for Bourin–Lee (`arXiv:2307.02034`)

Compiling, self-contained Lean 4 disproofs witnessing all genuine mathematical errata in
`main.tex`, using the canonical matrix-analysis carriers
(`Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.IsSymmetry`, `unitaryGroup`, `CFC.abs`,
`Matrix.posSemidefGeometricMean`, and `Matrix.eigenvalues₀Ext`):

1. **Erratum 1 (`\label{corShur2}` for $\diamond = -$)**:
   Taking $A = B = I_2$ and $X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ in $M_2(\mathbb{K})$
   yields a positive semidefinite block matrix `[[A, X], [Xᴴ, B]]`, yet
   $\lambda_1^{\downarrow}(|X - X^*|)^2 = 4 \not\le 0 = \lambda_1^{\downarrow}(A - B)^2$.
2. **Erratum 2 (`\label{prop0}` verbatim left-hand side $|X| \oplus |X|$)**:
   For the rank-one positive semidefinite block matrix with $A = E_{00}$, $X = E_{01}$, and
   $B = E_{11}$ in $M_2(\mathbb{K})$, evaluating the quadratic form on $(t e_1, e_1)$ shows that
   no unitary $U \in U(4)$ satisfies
   $|X| \oplus |X| \le (A \oplus B) \# (U (A \oplus B) U^*)$.
3. **Erratum 3 (`\label{corminus}` line 334 real-entries claim and $4 \times 4$ real-symmetry
   failure)**:
   - Over $\mathbb{C}$, $A = B = I_2$ and $X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ has
     all real entries, yet every unitary polar factor $V$ satisfying $V |iX - iX^*| = iX - iX^*$
     necessarily equals $\begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$ and has non-real entries.
   - Over $\mathbb{R}$ in dimension $4 \times 4$, there exists a positive semidefinite block
     matrix `[[T, X], [Xᵀ, T]]` for which no real symmetry matrix $V \in M_4(\mathbb{R})$
     satisfies $|X - X^{\mathsf{T}}| \le (T + T) \# (V (T + T) V)$.
4. **Erratum 4 (`1/4` optimality omissions for dimension $\le 1$)**:
   When `Fintype.card n ≤ 1`, every matrix reduces to a scalar multiple of the identity, so the
   constant $c = 0 < 1/4$ suffices in all the $1/4$ estimates (and $k/4$ in the triangle bound for
   contractions). Thus $2 \le \mathrm{card}(n)$ is necessary for optimality claims.

## Main declarations

- `Matrix.not_corShur2_minus`
- `Matrix.not_prop0_verbatim`
- `Matrix.not_corminus_real_entries_polar_factor`
- `Matrix.eq_of_posDef_le_det_eq`
- `Matrix.not_corminus_real_isSymmetry`
- `Matrix.mainThm_zero_const_of_card_le_one`
- `Matrix.corminus_zero_const_of_card_le_one`
- `Matrix.cormean_zero_const_of_card_le_one`
- `Matrix.isStarNormal_of_card_le_one`
- `Matrix.corschurnormal_zero_const_of_card_le_one`
- `Matrix.corschurnormal2_zero_const_of_card_le_one`
- `Matrix.abs_le_zero_const_of_neg_le_and_le_of_card_le_one`
- `Matrix.cortriangle_zero_const_of_card_le_one`

## Source correspondence

Corresponds to `main.tex`:

- `\label{corShur2}` ($\diamond = -$): `Matrix.not_corShur2_minus`.
- `\label{prop0}` (verbatim LHS): `Matrix.not_prop0_verbatim`.
- `\label{corminus}` (line 334 real-entries polar factor):
  `Matrix.not_corminus_real_entries_polar_factor`.
- `\label{corminus}` (real-symmetry failure in $4 \times 4$):
  `Matrix.eq_of_posDef_le_det_eq`, `Matrix.not_corminus_real_isSymmetry`.
- `\label{mainThm}`, Section 4 unlabelled Corollary ($\pm S \le T$), and
  `\label{cortriangle}` (omitted $n \ge 2$ hypothesis for $1/4$ optimality):
  `Matrix.mainThm_zero_const_of_card_le_one`,
  `Matrix.corminus_zero_const_of_card_le_one`,
  `Matrix.cormean_zero_const_of_card_le_one`,
  `Matrix.corschurnormal_zero_const_of_card_le_one`,
  `Matrix.corschurnormal2_zero_const_of_card_le_one`,
  `Matrix.abs_le_zero_const_of_neg_le_and_le_of_card_le_one`,
  `Matrix.cortriangle_zero_const_of_card_le_one`.

## Formalization Notes

Four mathematical errata in `main.tex` are formally refuted here:

1. **Corollary**: includes $\diamond = -$ with right-hand side
   $\lambda_{1+j}^{\downarrow}(A - B)\lambda_{1+k}^{\downarrow}(A - B)$ instead of $A + B$.
2. **Proposition**: states $|X| \oplus |X|$ instead of $|X^*| \oplus |X|$ on the
   left-hand side.
3. **Corollary (`\label{corminus}`, line 334)**: claims $V_-$ has real entries whenever $X$ does,
   and omits complex scalars in the requirement that $V_-$ be a symmetry; even without using the
   complex polar construction, no real symmetry $V_-$ works in general in $4 \times 4$.
4. **Optimality of $1/4$ (`\label{mainThm}`, Section 4 unlabelled Corollary
   $\pm S \le T$)**: omits $n \ge 2$ in the optimality statements; for
   $\mathrm{card}(n) \le 1$, constant $0 < 1/4$ already holds.
-/

public section

noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Shared `Fin 2` Skew-Hermitian Block Positivity Helper -/

private lemma posSemidef_fromBlocks_skew_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, (1 : 𝕜)], ![-1, 0]]
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) 𝕜) X Xᴴ 1).PosSemidef := by
  intro X
  have hXX : Xᴴ * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  let V : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromCols 1 X
  have hVV : Vᴴ * V = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) 𝕜) X Xᴴ 1 := by
    rw [show V = Matrix.fromCols 1 X from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_one, fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.mul_one, hXX]
  exact hVV ▸ posSemidef_conjTranspose_mul_self V

/-! ### Erratum 1: `\label{corShur2}` for $\diamond = -$ -/

/-- Counterexample refuting the $\diamond = -$ case of the multiplicative Weyl block eigenvalue
inequality with $A - B$ on the right-hand side: for $A = B = I_2$ and
$X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ over `𝕜` (`[RCLike 𝕜]`), the partitioned matrix
`[[A, X], [Xᴴ, B]]` is positive semidefinite, whereas
`eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (0 + 0) ^ 2 = 4` fails to be bounded by
`eigenvalues₀Ext (A - B) 0 * eigenvalues₀Ext (A - B) 0 = 0`. -/
theorem not_corShur2_minus {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := 1
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, (1 : 𝕜)], ![-1, 0]]
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      ¬ (eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (0 + 0) ^ 2 ≤
        eigenvalues₀Ext (A - B) 0 * eigenvalues₀Ext (A - B) 0) := by
  intro A B X
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := posSemidef_fromBlocks_skew_fin_two
  have hsq : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * ((2 : ℝ) • 1) =
      (X - Xᴴ)ᴴ * (X - Xᴴ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      show (2 : ℝ) * 2 = 4 by norm_num, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two, RCLike.ofReal_ofNat] <;> norm_num
  have h2_psd : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).PosSemidef :=
    PosSemidef.one.smul (by norm_num)
  have habs : CFC.abs (X - Xᴴ) = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) :=
    (h2_psd.eq_abs_of_mul_self_eq hsq).symm
  have heig1 : eigenvalues₀Ext (1 : Matrix (Fin 2) (Fin 2) 𝕜) 0 = 1 := by
    rw [eigenvalues₀Ext_eq_eigenvalues₀ isHermitian_one (by decide),
      ← PosSemidef.one.l2_opNorm_eq_eigenvalues₀_zero, ← diagonal_one, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp) ?_
    simp
  have heig_lhs : eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (0 + 0) = 2 := by
    rw [Nat.add_zero, habs, eigenvalues₀Ext_smul_of_nonneg 1 (by norm_num) 0, heig1, mul_one]
  have heig_rhs : eigenvalues₀Ext (A - B) 0 = 0 := by
    rw [sub_self, eigenvalues₀Ext_zero]
  refine ⟨hM, fun hle ↦ ?_⟩
  rw [heig_lhs, heig_rhs] at hle
  norm_num at hle

/-! ### Erratum 2: `\label{prop0}` Verbatim Left-Hand Side -/

/-- Counterexample refuting the verbatim $|X| \oplus |X|$ block geometric mean inequality:
for $A = E_{00}$, $X = E_{01}$, and $B = E_{11}$ in $M_2(\mathbb{K})$, the partitioned matrix
`[[A, X], [Xᴴ, B]]` is positive semidefinite, yet no unitary $U \in U(4)$ satisfies
`fromBlocks (CFC.abs X) 0 0 (CFC.abs X) ≤ posSemidefGeometricMean D (U * D * Uᴴ)` where
$D = A \oplus B$. -/
theorem not_prop0_verbatim {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 0 1
    let X : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 1 1 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      ∀ U ∈ unitaryGroup (Fin 2 ⊕ Fin 2) 𝕜,
        ¬ (Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) ≤
          posSemidefGeometricMean (Matrix.fromBlocks A 0 0 B)
            (U * Matrix.fromBlocks A 0 0 B * Uᴴ)) := by
  intro A X B
  let v : Matrix (Fin 2 ⊕ Fin 2) Unit 𝕜 := Matrix.of fun i _ ↦ Sum.elim ![1, 0] ![0, 1] i
  have hM_fac : Matrix.fromBlocks A X Xᴴ B = v * vᴴ := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A, X, B, v, Matrix.mul_apply, Matrix.single]
  have hM_psd : (Matrix.fromBlocks A X Xᴴ B).PosSemidef :=
    hM_fac ▸ posSemidef_self_mul_conjTranspose v
  have hA_diag : A = diagonal ![1, (0 : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.single]
  have hB_diag : B = diagonal ![0, (1 : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.single]
  have hA_psd : A.PosSemidef := hA_diag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hB_psd : B.PosSemidef := hB_diag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hX_sq : (diagonal ![0, (1 : 𝕜)]) * (diagonal ![0, (1 : 𝕜)]) = Xᴴ * X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  have habsX : CFC.abs X = diagonal ![0, (1 : 𝕜)] :=
    ((PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp).eq_abs_of_mul_self_eq hX_sq).symm
  have hD_psd : (Matrix.fromBlocks A 0 0 B).PosSemidef := by
    have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
      simp [IsHermitian, fromBlocks_conjTranspose, hA_psd.isHermitian.eq, hB_psd.isHermitian.eq]
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
    rw [fromBlocks_mulVec, dotProduct_block]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
      zero_add]
    exact add_nonneg (hA_psd.dotProduct_mulVec_nonneg _) (hB_psd.dotProduct_mulVec_nonneg _)
  refine ⟨hM_psd, fun U _ hle ↦ ?_⟩
  let D : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := Matrix.fromBlocks A 0 0 B
  let G : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜 := posSemidefGeometricMean D (U * D * Uᴴ)
  have hUDU_psd : (U * D * Uᴴ).PosSemidef := hD_psd.mul_mul_conjTranspose_same U
  have hblock_psd : (Matrix.fromBlocks D G G (U * D * Uᴴ)).PosSemidef :=
    hD_psd.fromBlocks_posSemidefGeometricMean hUDU_psd
  let e : Fin 2 ⊕ Fin 2 → 𝕜 := Pi.single (Sum.inl 1) 1
  have hDe : D *ᵥ e = 0 := by
    ext (i | i) <;> fin_cases i <;>
      simp [D, A, B, e, Matrix.mulVec_single, Matrix.single]
  let q : ℝ := RCLike.re (star e ⬝ᵥ G *ᵥ e)
  let b : ℝ := RCLike.re (star e ⬝ᵥ (U * D * Uᴴ) *ᵥ e)
  have hquad_ge : ∀ t : ℝ, 0 ≤ 2 * t * q + b := fun t ↦ by
    let w : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → 𝕜 := Sum.elim ((t : 𝕜) • e) e
    have hw := hblock_psd.re_dotProduct_nonneg w
    have hwl : star w ∘ Sum.inl = star ((t : 𝕜) • e) := rfl
    have hwr : star w ∘ Sum.inr = star e := rfl
    have hwl' : w ∘ Sum.inl = (t : 𝕜) • e := rfl
    have hwr' : w ∘ Sum.inr = e := rfl
    have ht1 : star ((t : 𝕜) • e) ⬝ᵥ D *ᵥ ((t : 𝕜) • e) = 0 := by
      simp [Matrix.mulVec_smul, hDe]
    have ht2 : star ((t : 𝕜) • e) ⬝ᵥ G *ᵥ e = (t : 𝕜) * (star e ⬝ᵥ G *ᵥ e) := by
      rw [star_smul, RCLike.star_def, RCLike.conj_ofReal, smul_dotProduct, smul_eq_mul]
    have ht3 : star e ⬝ᵥ G *ᵥ ((t : 𝕜) • e) = (t : 𝕜) * (star e ⬝ᵥ G *ᵥ e) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hexpand : RCLike.re (star w ⬝ᵥ Matrix.fromBlocks D G G (U * D * Uᴴ) *ᵥ w) =
        2 * t * q + b := by
      rw [fromBlocks_mulVec, dotProduct_block, hwl', hwr', Sum.elim_comp_inl, Sum.elim_comp_inr,
        hwl, hwr, dotProduct_add, dotProduct_add, ht1, ht2, ht3, zero_add, map_add, map_add,
        RCLike.re_ofReal_mul]
      change t * q + (t * q + b) = 2 * t * q + b
      ring
    linarith
  have hq0 : q = 0 := by
    by_contra hq
    have hneg := hquad_ge (-(b + 1) / (2 * q))
    have hcalc : 2 * (-(b + 1) / (2 * q)) * q + b = -1 := by
      field_simp [hq]
      ring
    linarith
  have hle_q : RCLike.re (star e ⬝ᵥ Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) *ᵥ e) ≤ q := by
    have hdiff := (Matrix.le_iff.mp hle).re_dotProduct_nonneg e
    simpa only [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg, q] using hdiff
  have hlhs_eq :
      RCLike.re (star e ⬝ᵥ Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) *ᵥ e) = 1 := by
    have hquad : star e ⬝ᵥ Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) *ᵥ e = 1 := by
      simp [e, habsX, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    simp [hquad]
  linarith

/-! ### Erratum 3a: Line 334 Real-Entries Claim for $V_-$ -/

/-- Counterexample refuting the claim that if `X` has real entries then its skew-Hermitian unitary
polar factor `V` also has real entries: for $A = B = I_2$ and real matrix
$X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, the partitioned matrix `[[A, X], [Xᴴ, B]]` is
positive semidefinite, yet every $V \in U(2)$ satisfying
`V * CFC.abs (Complex.I • X - Complex.I • Xᴴ) = Complex.I • X - Complex.I • Xᴴ` has a nonzero
imaginary entry. -/
theorem not_corminus_real_entries_polar_factor :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, (1 : ℂ)], ![-1, 0]]
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      (∀ i j, (X i j).im = 0) ∧
      ∀ V ∈ unitaryGroup (Fin 2) ℂ,
        V * CFC.abs (Complex.I • X - Complex.I • Xᴴ) = Complex.I • X - Complex.I • Xᴴ →
        ∃ i j, (V i j).im ≠ 0 := by
  intro A B X
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := posSemidef_fromBlocks_skew_fin_two
  have hreal : ∀ i j, (X i j).im = 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • X - Complex.I • Xᴴ
  have hsq : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℝ) • 1) = Hᴴ * H := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
      show (2 : ℝ) * 2 = 4 by norm_num, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, X, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [Complex.ext_iff]
  have habs : CFC.abs H = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ((PosSemidef.one.smul (by norm_num)).eq_abs_of_mul_self_eq hsq).symm
  refine ⟨hM, hreal, fun V _ hV ↦ ⟨0, 1, ?_⟩⟩
  have h01 := congrFun (congrFun hV 0) 1
  rw [habs] at h01
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_neg, star_one] at h01
  have him := congrArg Complex.im h01
  rw [Complex.real_smul] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, Complex.I_re, Complex.I_im, one_mul, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, neg_zero] at him
  linarith

/-! ### Erratum 3b: $4 \times 4$ Real-Symmetry Failure of `\label{corminus}` -/

/-- Determinant rigidity in the Loewner order: if `P` is positive definite, `P ≤ Q`, and
`P.det = Q.det`, then `P = Q`. -/
theorem eq_of_posDef_le_det_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {P Q : Matrix n n 𝕜} (hP : P.PosDef) (hle : P ≤ Q) (hdet : P.det = Q.det) : P = Q := by
  have hQ : Q.PosDef := by
    simpa only [add_sub_cancel] using hP.add_posSemidef (Matrix.le_iff.mp hle)
  let S : Matrix n n 𝕜 := (CFC.sqrt P)⁻¹
  have hS_unit : IsUnit (CFC.sqrt P) := hP.isStrictlyPositive.isUnit_cfcSqrt P
  let _ : Invertible (CFC.sqrt P) := hS_unit.invertible
  have hS_herm : S.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.inv
  have hSPS : S * P * S = 1 := by
    calc S * P * S = S * (CFC.sqrt P * CFC.sqrt P) * S := by
          rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
      _ = (S * CFC.sqrt P) * (CFC.sqrt P * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  let R : Matrix n n 𝕜 := S * Q * S
  have hR_herm : R.IsHermitian := by
    simpa only [hS_herm.eq] using isHermitian_conjTranspose_mul_mul S hQ.isHermitian
  have hR_ge : 1 ≤ R := by
    rw [Matrix.le_iff] at hle ⊢
    have hsub : R - 1 = Sᴴ * (Q - P) * S := by
      rw [hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, ← hSPS]
    exact hsub ▸ hle.conjTranspose_mul_mul_same S
  have hR_det : R.det = 1 := by
    calc R.det = S.det * Q.det * S.det := by simp only [R, det_mul]
      _ = S.det * P.det * S.det := by rw [hdet]
      _ = (S * P * S).det := by simp only [det_mul]
      _ = 1 := by rw [hSPS, det_one]
  let U : Matrix n n 𝕜 := (hR_herm.eigenvectorUnitary : Matrix n n 𝕜)
  let μ : n → ℝ := hR_herm.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hR_herm.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hR_herm.eigenvectorUnitary
  have hspec : R = U * diagonal (fun i ↦ (μ i : 𝕜)) * Uᴴ := by
    have h0 := hR_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h0
    exact h0
  have hμ_ge : ∀ i : n, 1 ≤ μ i := by
    have hdiag_eq : diagonal (fun i ↦ ((μ i - 1 : ℝ) : 𝕜)) = Uᴴ * (R - 1) * U := by
      calc diagonal (fun i ↦ ((μ i - 1 : ℝ) : 𝕜))
          = diagonal (fun i ↦ (μ i : 𝕜)) - 1 := by
              ext i j; by_cases hij : i = j <;> simp [hij]
        _ = Uᴴ * (U * (diagonal (fun i ↦ (μ i : 𝕜)) - 1) * Uᴴ) * U := by
              simp only [← Matrix.mul_assoc, hUU', Matrix.one_mul]
              rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
        _ = Uᴴ * (R - 1) * U := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU, ← hspec]
    have hdiag_psd : (diagonal (fun i ↦ ((μ i - 1 : ℝ) : 𝕜))).PosSemidef :=
      hdiag_eq ▸ (Matrix.le_iff.mp hR_ge).conjTranspose_mul_mul_same U
    intro i
    have h0 := hdiag_psd.re_dotProduct_nonneg (Pi.single i 1)
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_one, one_mul,
      RCLike.ofReal_re, sub_nonneg] at h0
    exact h0
  have hprod : ∏ i : n, μ i = 1 := by
    have hdet_eq : R.det = ((∏ i : n, μ i : ℝ) : 𝕜) := by
      rw [hR_herm.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rw [hR_det] at hdet_eq
    exact (RCLike.ofReal_re _).symm.trans ((congrArg (RCLike.re (K := 𝕜)) hdet_eq.symm).trans
      RCLike.one_re)
  have hμ_eq : ∀ i : n, μ i = 1 := fun i ↦ by
    have herase : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, μ j := by
      induction (Finset.univ.erase i) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hμ_ge a) ih
    have hmul : μ i * ∏ j ∈ Finset.univ.erase i, μ j = 1 := by
      rw [Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ i), hprod]
    nlinarith [hμ_ge i]
  have hdiag_one : diagonal (fun i ↦ (μ i : 𝕜)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hμ_eq]
    · simp [hij]
  have hR_one : R = 1 := by
    rw [hspec, hdiag_one, Matrix.mul_one, hUU]
  calc P = CFC.sqrt P * 1 * CFC.sqrt P := by
        rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    _ = CFC.sqrt P * R * CFC.sqrt P := by rw [hR_one]
    _ = (CFC.sqrt P * S) * Q * (S * CFC.sqrt P) := by simp only [R, Matrix.mul_assoc]
    _ = Q := by
        rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
          Matrix.mul_one]

private def err3M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 5, 7]

private def err3T : Matrix (Fin 4) (Fin 4) ℝ := err3M * err3M

private def err3K0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 1, 2, 2], ![-1, 0, 2, -2], ![-2, -2, 0, 1], ![-2, 2, -1, 0]]

private def err3K : Matrix (Fin 4) (Fin 4) ℝ := (3⁻¹ : ℝ) • err3K0

private def err3X : Matrix (Fin 4) (Fin 4) ℝ := err3M * err3K * err3M

private def err3W0 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 37, 38, 34], ![-37, 0, 34, -38], ![-38, -34, 0, 37], ![-34, 38, -37, 0]]

private def err3W : Matrix (Fin 4) (Fin 4) ℝ := (63⁻¹ : ℝ) • err3W0

private def err3P00 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![310, -64, 150, -98], ![-64, 606, -320, -224],
      ![150, -320, 785, -140], ![-98, -224, -140, 945]]

private def err3P0 : Matrix (Fin 4) (Fin 4) ℝ := (63⁻¹ : ℝ) • err3P00

private def err3P : Matrix (Fin 4) (Fin 4) ℝ := (21⁻¹ : ℝ) • (err3Xᵀ * err3X + (70 : ℝ) • 1)

private def err3X00 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 2, 10, 14], ![-2, 0, 20, -28], ![-10, -20, 0, 35], ![-14, 28, -35, 0]]

private def err3X0 : Matrix (Fin 4) (Fin 4) ℝ := (3⁻¹ : ℝ) • err3X00

private lemma err3T_diagonal : err3T = Matrix.diagonal ![1, 4, 25, 49] := by
  rw [err3T, err3M, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> norm_num

private lemma err3T_inv : err3T⁻¹ = Matrix.diagonal ![1, 4⁻¹, 25⁻¹, 49⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [err3T_diagonal, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; fin_cases i <;> norm_num
  · simp [hij]

private lemma err3K_transpose : err3Kᵀ = -err3K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [err3K, err3K0]

private lemma err3K_orth : err3Kᵀ * err3K = 1 := by
  have hK0 : err3K0ᵀ * err3K0 = (9 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [err3K0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [err3K, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hK0, smul_smul]
  norm_num

private lemma err3X_eq : err3X = err3X0 := by
  rw [err3X, err3K, Matrix.mul_smul, Matrix.smul_mul, err3X0]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [err3M, err3K0, err3X00, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma err3X_transpose : err3Xᵀ = -err3X := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [err3X_eq, err3X0, err3X00]

private lemma err3_fromBlocks_posSemidef :
    (Matrix.fromBlocks err3T err3X err3Xᵀ err3T).PosSemidef := by
  let U : Matrix (Fin 4) (Fin 4 ⊕ Fin 4) ℝ := Matrix.fromCols err3M (err3K * err3M)
  have hM_tr : err3Mᵀ = err3M := by simp [err3M]
  have hUU : Uᴴ * U = Matrix.fromBlocks err3T err3X err3Xᵀ err3T := by
    have hU_tr : Uᴴ = Matrix.fromRows err3M (err3M * err3Kᵀ) := by
      rw [show U = Matrix.fromCols err3M (err3K * err3M) from rfl,
        conjTranspose_fromCols_eq_fromRows_conjTranspose]
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hM_tr]
    rw [hU_tr, show U = Matrix.fromCols err3M (err3K * err3M) from rfl, fromRows_mul_fromCols]
    have h11 : err3M * err3M = err3T := rfl
    have h12 : err3M * (err3K * err3M) = err3X := by simp [err3X, Matrix.mul_assoc]
    have h21 : (err3M * err3Kᵀ) * err3M = err3Xᵀ := by
      calc (err3M * err3Kᵀ) * err3M = err3M * (-err3K) * err3M := by rw [err3K_transpose]
        _ = -err3X := by simp [err3X]
        _ = err3Xᵀ := err3X_transpose.symm
    have h22 : (err3M * err3Kᵀ) * (err3K * err3M) = err3T := by
      calc (err3M * err3Kᵀ) * (err3K * err3M)
          = err3M * (err3Kᵀ * err3K) * err3M := by simp only [Matrix.mul_assoc]
        _ = err3T := by rw [err3K_orth, Matrix.mul_one]; rfl
    rw [h11, h12, h21, h22]
  exact hUU ▸ posSemidef_conjTranspose_mul_self U

private lemma err3X00_gram : err3X00ᵀ * err3X00 = (3 : ℝ) • err3P00 - (630 : ℝ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [err3X00, err3P00, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma err3P_eq : err3P = err3P0 := by
  have hXX_eq : err3Xᵀ * err3X = (9⁻¹ : ℝ) • (err3X00ᵀ * err3X00) := by
    rw [err3X_eq, err3X0, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [err3P, hXX_eq, err3X00_gram, err3P0]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

private lemma err3P_sq : err3P * err3P = err3Xᵀ * err3X := by
  have hP00_sq : err3P00 * err3P00 = (441 : ℝ) • (err3X00ᵀ * err3X00) := by
    rw [err3X00_gram]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [err3P00, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hXX_eq : err3Xᵀ * err3X = (9⁻¹ : ℝ) • (err3X00ᵀ * err3X00) := by
    rw [err3X_eq, err3X0, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [err3P_eq, err3P0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP00_sq, smul_smul, hXX_eq]
  congr 1
  norm_num

private lemma err3W_transpose : err3Wᵀ = -err3W := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [err3W, err3W0]

private lemma err3W_orth : err3Wᵀ * err3W = 1 := by
  have hW0 : err3W0ᵀ * err3W0 = (3969 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [err3W0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [err3W, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW0, smul_smul]
  norm_num

private lemma err3W_mul_transpose : err3W * err3Wᵀ = 1 := by
  calc err3W * err3Wᵀ = (-err3Wᵀ) * (-err3W) := by rw [err3W_transpose, neg_neg]
    _ = 1 := by simp [err3W_orth]

private lemma mul_diagonal_mul_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ)
    (B : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * diagonal d * B) i j = ∑ k : Fin 4, A i k * d k * B k j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

private lemma err3_riccati_W : err3P * err3T⁻¹ * err3P = err3W * err3T * err3Wᵀ := by
  have hdiag_int :
      err3P00 * diagonal ![49 * 25 * 4, 49 * 25, 49 * 4, 25 * 4] * err3P00 =
        err3W0 * diagonal ![(1 : ℝ) * 4900, 4 * 4900, 25 * 4900, 49 * 4900] * err3W0ᵀ := by
    ext i j
    rw [mul_diagonal_mul_apply, mul_diagonal_mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [err3P00, err3W0] <;> norm_num
  have hdL : diagonal ![1, (4⁻¹ : ℝ), 25⁻¹, 49⁻¹] =
      (4900⁻¹ : ℝ) • diagonal ![49 * 25 * 4, 49 * 25, 49 * 4, 25 * 4] := by
    rw [← diagonal_smul]; congr 1; ext k; fin_cases k <;> norm_num
  have hdR : diagonal ![1, (4 : ℝ), 25, 49] =
      (4900⁻¹ : ℝ) • diagonal ![(1 : ℝ) * 4900, 4 * 4900, 25 * 4900, 49 * 4900] := by
    rw [← diagonal_smul]; congr 1; ext k; fin_cases k <;> norm_num
  rw [err3P_eq, err3P0, err3T_inv, err3W, err3T_diagonal, transpose_smul, hdL, hdR]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hdiag_int, show (63⁻¹ * (4900⁻¹ * 63⁻¹) : ℝ) = 63⁻¹ * (63⁻¹ * 4900⁻¹) by ring]

private lemma err3T_posDef : err3T.PosDef := by
  rw [err3T_diagonal]
  exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma err3P_posDef : err3P.PosDef := by
  have hXX : (err3Xᵀ * err3X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self err3X
  have h70 : ((70 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  rw [show err3P = (21⁻¹ : ℝ) • ((70 : ℝ) • 1 + err3Xᵀ * err3X) by rw [err3P, add_comm]]
  exact (h70.add_posSemidef hXX).smul (by norm_num : (0 : ℝ) < 21⁻¹)

private lemma err3_abs_eq : CFC.abs (err3X - err3Xᵀ) = (2 : ℝ) • err3P := by
  have hsq : ((2 : ℝ) • err3P) * ((2 : ℝ) • err3P) = (err3X - err3Xᴴ)ᴴ * (err3X - err3Xᴴ) := by
    have hX_herm : err3Xᴴ = -err3X := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using err3X_transpose
    rw [hX_herm, sub_neg_eq_add, ← two_smul ℝ err3X]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, conjTranspose_smul, star_trivial,
      hX_herm, err3P_sq]
    ext i j; simp [err3X_transpose]
  exact ((err3P_posDef.posSemidef.smul (by norm_num)).eq_abs_of_mul_self_eq hsq).symm

private lemma err3P_det_eq : err3P.det = err3T.det := by
  have hdetW : err3W.det * err3W.det = 1 := by
    have h := congrArg Matrix.det err3W_orth
    simpa [det_mul, det_transpose] using h
  have hdetR := congrArg Matrix.det err3_riccati_W
  rw [det_mul, det_mul, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv,
    det_transpose] at hdetR
  have hT0 : err3T.det ≠ 0 := err3T_posDef.det_pos.ne'
  have hsq_eq : err3P.det ^ 2 = err3T.det ^ 2 := by
    have h1 : err3P.det * err3T.det⁻¹ * err3P.det = err3T.det := by
      calc err3P.det * err3T.det⁻¹ * err3P.det = err3W.det * err3T.det * err3W.det := hdetR
        _ = (err3W.det * err3W.det) * err3T.det := by ring
        _ = err3T.det := by rw [hdetW, one_mul]
    calc err3P.det ^ 2 = (err3P.det * err3T.det⁻¹ * err3P.det) * err3T.det := by
          field_simp [hT0]
      _ = err3T.det ^ 2 := by rw [h1, sq]
  exact (sq_eq_sq₀ err3P_posDef.det_pos.le err3T_posDef.det_pos.le).mp hsq_eq

/-- Concrete `4 × 4` real counterexample refuting the real-symmetry skew-Hermitian modulus
geometric mean inequality: for $M = \mathrm{diag}(1, 2, 5, 7)$, $T = M^2$, skew-orthogonal $K$, and
$X = M K M$, the partitioned real matrix `[[T, X], [Xᵀ, T]]` is positive semidefinite, yet no real
symmetry matrix `V : Matrix (Fin 4) (Fin 4) ℝ` satisfies
`CFC.abs (X - Xᵀ) ≤ posSemidefGeometricMean (T + T) (V * (T + T) * V)`. -/
theorem not_corminus_real_isSymmetry :
    let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 5, 7]
    let T : Matrix (Fin 4) (Fin 4) ℝ := M * M
    let K : Matrix (Fin 4) (Fin 4) ℝ :=
      (3⁻¹ : ℝ) • Matrix.of ![![0, 1, 2, 2], ![-1, 0, 2, -2], ![-2, -2, 0, 1], ![-2, 2, -1, 0]]
    let X : Matrix (Fin 4) (Fin 4) ℝ := M * K * M
    (Matrix.fromBlocks T X Xᵀ T).PosSemidef ∧
      ∀ V : Matrix (Fin 4) (Fin 4) ℝ, V.IsSymmetry →
        ¬ (CFC.abs (X - Xᵀ) ≤ posSemidefGeometricMean (T + T) (V * (T + T) * V)) := by
  change (Matrix.fromBlocks err3T err3X err3Xᵀ err3T).PosSemidef ∧
    ∀ V : Matrix (Fin 4) (Fin 4) ℝ, V.IsSymmetry →
      ¬ (CFC.abs (err3X - err3Xᵀ) ≤
        posSemidefGeometricMean (err3T + err3T) (V * (err3T + err3T) * V))
  refine ⟨err3_fromBlocks_posSemidef, fun V hV hle ↦ ?_⟩
  have hV_tr : Vᵀ = V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_eq
  have hVTV_pd : (V * err3T * V).PosDef := hV.conj_posDef err3T_posDef
  have hgm_smul : posSemidefGeometricMean (err3T + err3T) (V * (err3T + err3T) * V) =
      (2 : ℝ) • posSemidefGeometricMean err3T (V * err3T * V) := by
    have h1 : err3T + err3T = (2 : ℝ) • err3T := by rw [two_smul]
    rw [h1, show V * ((2 : ℝ) • err3T) * V = (2 : ℝ) • (V * err3T * V) by
      rw [Matrix.mul_smul, Matrix.smul_mul]]
    rw [err3T_posDef.posSemidef.posSemidefGeometricMean_smul hVTV_pd.posSemidef
      (by norm_num) (by norm_num), show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hPQ_le : err3P ≤ posSemidefGeometricMean err3T (V * err3T * V) := by
    rw [err3_abs_eq, hgm_smul] at hle
    have hsm := smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    simpa only [smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul] using hsm
  let Q : Matrix (Fin 4) (Fin 4) ℝ := posSemidefGeometricMean err3T (V * err3T * V)
  have hQ_det : Q.det = err3T.det := by
    rw [show Q = posSemidefGeometricMean err3T (V * err3T * V) from rfl,
      err3T_posDef.posSemidefGeometricMean_eq_weightedGeometricMean hVTV_pd.posSemidef,
      err3T_posDef.det_weightedGeometricMean hVTV_pd (1 / 2)]
    have hVTV_det : (V * err3T * V).det = err3T.det := by
      calc (V * err3T * V).det = (V * V).det * err3T.det := by simp [det_mul]; ring
        _ = err3T.det := by rw [hV.mul_self, det_one, one_mul]
    simp only [RCLike.re_to_real, hVTV_det, RCLike.ofReal_real_eq_id, id_eq]
    rw [← Real.rpow_add err3T_posDef.det_pos, show (1 - (1 / 2 : ℝ)) + 1 / 2 = 1 by norm_num,
      Real.rpow_one]
  have hPQ_eq : err3P = Q :=
    eq_of_posDef_le_det_eq err3P_posDef hPQ_le (err3P_det_eq.trans hQ_det.symm)
  have hricc_V : err3P * err3T⁻¹ * err3P = V * err3T * V := by
    have hQ_gm : err3P = TauCeti.geometricMean err3T (V * err3T * V) := by
      rw [hPQ_eq]
      exact err3T_posDef.posSemidefGeometricMean_eq_geometricMean hVTV_pd
    rw [hQ_gm, Matrix.nonsing_inv_eq_ringInverse]
    exact TauCeti.geometricMean_mul_ringInverse_mul_geometricMean err3T_posDef.isStrictlyPositive
      hVTV_pd.posSemidef.nonneg
  have hconj_eq : err3W * err3T * err3Wᵀ = V * err3T * V := err3_riccati_W.symm.trans hricc_V
  let D : Matrix (Fin 4) (Fin 4) ℝ := err3Wᵀ * V
  have hWD : err3W * D = V := by
    calc err3W * D = (err3W * err3Wᵀ) * V := by simp only [D, Matrix.mul_assoc]
      _ = V := by rw [err3W_mul_transpose, Matrix.one_mul]
  have hD_tr : Dᵀ = V * err3W := by simp [D, transpose_mul, hV_tr]
  have hDD : D * Dᵀ = 1 := by
    calc D * Dᵀ = err3Wᵀ * (V * V) * err3W := by rw [hD_tr]; simp only [D, Matrix.mul_assoc]
      _ = 1 := by rw [hV.mul_self, Matrix.mul_one, err3W_orth]
  have hDD' : Dᵀ * D = 1 := by
    calc Dᵀ * D = V * (err3W * err3Wᵀ) * V := by rw [hD_tr]; simp only [D, Matrix.mul_assoc]
      _ = 1 := by rw [err3W_mul_transpose, Matrix.mul_one, hV.mul_self]
  have hDTD : D * err3T * Dᵀ = err3T := by
    calc D * err3T * Dᵀ = err3Wᵀ * (V * err3T * V) * err3W := by
          rw [hD_tr]; simp only [D, Matrix.mul_assoc]
      _ = (err3Wᵀ * err3W) * err3T * (err3Wᵀ * err3W) := by
          rw [← hconj_eq]; simp only [Matrix.mul_assoc]
      _ = err3T := by rw [err3W_orth, Matrix.one_mul, Matrix.mul_one]
  have hDT_comm : D * err3T = err3T * D := by
    calc D * err3T = (D * err3T * Dᵀ) * D := by simp only [Matrix.mul_assoc, hDD', Matrix.mul_one]
      _ = err3T * D := by rw [hDTD]
  have hD_offdiag : ∀ i j : Fin 4, i ≠ j → D i j = 0 := fun i j hij ↦ by
    have hcomp := congrFun (congrFun hDT_comm i) j
    have hL : (D * err3T) i j = D i j * ![1, 4, 25, 49] j := by
      rw [err3T_diagonal, Matrix.mul_diagonal]
    have hR : (err3T * D) i j = ![1, 4, 25, 49] i * D i j := by
      rw [err3T_diagonal, Matrix.diagonal_mul]
    rw [hL, hR] at hcomp
    have hTne : (![1, 4, 25, 49] : Fin 4 → ℝ) i ≠ ![1, 4, 25, 49] j := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hmul0 : D i j * (![1, 4, 25, 49] j - ![1, 4, 25, 49] i) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hD0 | hT0
    · exact hD0
    · exact absurd (sub_eq_zero.mp hT0).symm hTne
  have hD_sq : ∀ i : Fin 4, D i i * D i i = 1 := fun i ↦ by
    have hii := congrFun (congrFun hDD i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
    have hsum : (∑ j : Fin 4, D i j * Dᵀ j i) = D i i * D i i := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hD_offdiag i j hji.symm, zero_mul]
    rwa [hsum] at hii
  have hD_tr_eq : Dᵀ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hD_offdiag j i (Ne.symm hij), hD_offdiag i j hij]
  have hDW : D * err3W + err3W * D = 0 := by
    have hsym : (err3W * D)ᵀ = err3W * D := by rw [hWD, hV_tr]
    rw [transpose_mul, err3W_transpose, hD_tr_eq, Matrix.mul_neg] at hsym
    rw [← hsym, add_neg_cancel]
  have hD_anti : ∀ i j : Fin 4, err3W i j ≠ 0 → D i i + D j j = 0 := fun i j hWij ↦ by
    have hij := congrFun (congrFun hDW i) j
    have h1 : (D * err3W) i j = D i i * err3W i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
      rw [hD_offdiag i k hki.symm, zero_mul]
    have h2 : (err3W * D) i j = err3W i j * D j j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
      rw [hD_offdiag k j hkj, mul_zero]
    rw [Matrix.add_apply, Matrix.zero_apply, h1, h2] at hij
    have hfac : (D i i + D j j) * err3W i j = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right hWij
  have h01 : D 0 0 + D 1 1 = 0 := hD_anti 0 1 (by simp [err3W, err3W0])
  have h02 : D 0 0 + D 2 2 = 0 := hD_anti 0 2 (by simp [err3W, err3W0])
  have h12 : D 1 1 + D 2 2 = 0 := hD_anti 1 2 (by simp [err3W, err3W0])
  have hD00 : D 0 0 = 0 := by linarith
  have hsq0 := hD_sq 0
  rw [hD00, zero_mul] at hsq0
  norm_num at hsq0

/-! ### Erratum 4: Constant `0 < 1 / 4` Suffices for `Fintype.card n ≤ 1` -/

section CardLeOne

section DecEqHelpers

attribute [local instance] Classical.decEq

private lemma eq_smul_one_of_subsingleton {𝕜 n : Type*} [CommRing 𝕜] [DecidableEq n]
    [Subsingleton n] (i₀ : n) (A : Matrix n n 𝕜) :
    A = A i₀ i₀ • (1 : Matrix n n 𝕜) := by
  ext i j
  simp [Subsingleton.elim i i₀, Subsingleton.elim j i₀]

private lemma abs_eq_norm_smul_one_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Subsingleton n] (i₀ : n) (A : Matrix n n 𝕜) :
    CFC.abs A = ‖A i₀ i₀‖ • (1 : Matrix n n 𝕜) := by
  let D : Matrix n n 𝕜 := ‖A i₀ i₀‖ • (1 : Matrix n n 𝕜)
  have hD_psd : D.PosSemidef := PosSemidef.one.smul (norm_nonneg _)
  have hA : A = A i₀ i₀ • (1 : Matrix n n 𝕜) := eq_smul_one_of_subsingleton i₀ A
  have hA_adj : Aᴴ = star (A i₀ i₀) • (1 : Matrix n n 𝕜) := by
    nth_rw 1 [hA]
    rw [conjTranspose_smul, conjTranspose_one]
  have hD_sq : D * D = Aᴴ * A := by
    rw [hA_adj]
    conv_rhs => rhs; rw [hA]
    simp only [D, RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    rw [← RCLike.ofReal_mul, ← sq, RCLike.ofReal_pow, ← RCLike.conj_mul, RCLike.star_def,
      mul_comm]
  exact (hD_psd.eq_abs_of_mul_self_eq hD_sq).symm

private lemma abs_apply_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [Subsingleton n] (i₀ : n) (A : Matrix n n 𝕜) :
    (CFC.abs A) i₀ i₀ = (‖A i₀ i₀‖ : 𝕜) := by
  rw [abs_eq_norm_smul_one_of_subsingleton i₀ A, Matrix.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), Matrix.one_apply_eq, smul_eq_mul, mul_one]

private lemma le_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Subsingleton n] (i₀ : n)
    {A B : Matrix n n 𝕜} (hre : RCLike.re (A i₀ i₀) ≤ RCLike.re (B i₀ i₀))
    (him : RCLike.im (A i₀ i₀) = RCLike.im (B i₀ i₀)) : A ≤ B := by
  rw [Matrix.le_iff]
  have hBA : B - A = RCLike.re (B i₀ i₀ - A i₀ i₀) • (1 : Matrix n n 𝕜) := by
    rw [eq_smul_one_of_subsingleton i₀ (B - A), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 1
    exact RCLike.ext (by simp) (by simp [him])
  rw [hBA]
  exact (Matrix.PosSemidef.one (n := n) (R := 𝕜)).smul
    (show (0 : ℝ) ≤ RCLike.re (B i₀ i₀ - A i₀ i₀) by simp [hre])

private lemma norm_le_re_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [Subsingleton n] (i₀ : n) {A B : Matrix n n 𝕜}
    (hB_re : RCLike.im (B i₀ i₀) = 0) (hnorm : ‖A i₀ i₀‖ ≤ RCLike.re (B i₀ i₀)) :
    CFC.abs A ≤ B := by
  apply le_of_subsingleton i₀
  · rw [abs_apply_of_subsingleton i₀ A, RCLike.ofReal_re]
    exact hnorm
  · rw [abs_apply_of_subsingleton i₀ A, RCLike.ofReal_im, hB_re]

end DecEqHelpers

private lemma block_entry_bounds_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Subsingleton n]
    (i₀ : n) {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    0 ≤ RCLike.re (A i₀ i₀) ∧ RCLike.im (A i₀ i₀) = 0 ∧
      0 ≤ RCLike.re (B i₀ i₀) ∧ RCLike.im (B i₀ i₀) = 0 ∧
      ‖X i₀ i₀‖ ^ 2 ≤ RCLike.re (A i₀ i₀) * RCLike.re (B i₀ i₀) := by
  classical
  have : Fintype n := Fintype.ofFinite n
  have hA_nonneg : 0 ≤ A i₀ i₀ := hM.diag_nonneg (i := Sum.inl i₀)
  have hB_nonneg : 0 ≤ B i₀ i₀ := hM.diag_nonneg (i := Sum.inr i₀)
  obtain ⟨ha0, haim⟩ := RCLike.nonneg_iff.mp hA_nonneg
  obtain ⟨hb0, hbim⟩ := RCLike.nonneg_iff.mp hB_nonneg
  set a : ℝ := RCLike.re (A i₀ i₀)
  set b : ℝ := RCLike.re (B i₀ i₀)
  have hA_eq : A = (a : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [eq_smul_one_of_subsingleton i₀ A]
    congr 1; exact RCLike.ext (by simp [a]) (by simp [haim])
  have hB_eq : B = (b : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [eq_smul_one_of_subsingleton i₀ B]
    congr 1; exact RCLike.ext (by simp [b]) (by simp [hbim])
  have hX_eq : X = X i₀ i₀ • (1 : Matrix n n 𝕜) := eq_smul_one_of_subsingleton i₀ X
  have hX_adj : Xᴴ = star (X i₀ i₀) • (1 : Matrix n n 𝕜) := by
    nth_rw 1 [hX_eq]
    rw [conjTranspose_smul, conjTranspose_one]
  have hquad_const : ∀ u v : 𝕜,
      0 ≤ RCLike.re (star u * (a : 𝕜) * u + star u * X i₀ i₀ * v +
        star v * star (X i₀ i₀) * u + star v * (b : 𝕜) * v) := fun u v ↦ by
    let w : n ⊕ n → 𝕜 := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
    have hq := hM.re_dotProduct_nonneg w
    have hdot (c y z : 𝕜) :
        ((fun _ : n ↦ star y) ⬝ᵥ (c • (1 : Matrix n n 𝕜)) *ᵥ (fun _ : n ↦ z)) =
          star y * c * z := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct]
      rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ absurd (Subsingleton.elim j i₀) hji)
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      ring
    have heq : star w ⬝ᵥ Matrix.fromBlocks A X Xᴴ B *ᵥ w =
        star u * (a : 𝕜) * u + star u * X i₀ i₀ * v +
          star v * star (X i₀ i₀) * u + star v * (b : 𝕜) * v := by
      rw [fromBlocks_mulVec, dotProduct_block]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Pi.star_def, Function.comp_def, dotProduct_add]
      rw [hA_eq, hB_eq, hX_adj]
      nth_rw 1 [hX_eq]
      simp only [hdot]
      ring
    rwa [heq] at hq
  have hnorm_sq : ‖X i₀ i₀‖ ^ 2 ≤ a * b := by
    rcases eq_or_lt_of_le ha0 with ha_eq0 | ha_pos
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * ‖X i₀ i₀‖ ^ 2 + b := fun t ↦ by
        have hq := hquad_const (-(t : 𝕜) * X i₀ i₀) 1
        have hxx : star (X i₀ i₀) * X i₀ i₀ = ((‖X i₀ i₀‖ ^ 2 : ℝ) : 𝕜) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        have ha0k : (a : 𝕜) = 0 := by rw [← ha_eq0, RCLike.ofReal_zero]
        have hsim : star (-(t : 𝕜) * X i₀ i₀) * (a : 𝕜) * (-(t : 𝕜) * X i₀ i₀) +
            star (-(t : 𝕜) * X i₀ i₀) * X i₀ i₀ * 1 +
            star (1 : 𝕜) * star (X i₀ i₀) * (-(t : 𝕜) * X i₀ i₀) +
            star (1 : 𝕜) * (b : 𝕜) * 1 =
            ((-2 * t * ‖X i₀ i₀‖ ^ 2 + b : ℝ) : 𝕜) := by
          rw [ha0k]
          simp only [mul_zero, zero_mul, zero_add, star_mul, star_neg, star_one, one_mul, mul_one]
          rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def]
          have hgrp : star (X i₀ i₀) * -(t : 𝕜) * X i₀ i₀ +
              star (X i₀ i₀) * (-(t : 𝕜) * X i₀ i₀) + (b : 𝕜) =
              -((2 : 𝕜) * (t : 𝕜) * (star (X i₀ i₀) * X i₀ i₀)) + (b : 𝕜) := by ring
          rw [hgrp, hxx]
          push_cast
          ring
        rw [hsim, RCLike.ofReal_re] at hq
        exact hq
      have hx0 : ‖X i₀ i₀‖ ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < ‖X i₀ i₀‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hnorm_ne : ‖X i₀ i₀‖ ≠ 0 := by intro h; simp [h] at hne
        have hneg := h0 ((b + 1) / (2 * ‖X i₀ i₀‖ ^ 2))
        have hcalc : -2 * ((b + 1) / (2 * ‖X i₀ i₀‖ ^ 2)) * ‖X i₀ i₀‖ ^ 2 + b = -1 := by
          field_simp [hnorm_ne]
          ring
        linarith
      rw [hx0, ← ha_eq0, zero_mul]
    · have hq := hquad_const (-(X i₀ i₀)) (a : 𝕜)
      have hxx : star (X i₀ i₀) * X i₀ i₀ = ((‖X i₀ i₀‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      have hsim : star (-(X i₀ i₀)) * (a : 𝕜) * (-(X i₀ i₀)) +
          star (-(X i₀ i₀)) * X i₀ i₀ * (a : 𝕜) +
          star (a : 𝕜) * star (X i₀ i₀) * (-(X i₀ i₀)) +
          star (a : 𝕜) * (b : 𝕜) * (a : 𝕜) =
          ((a * (a * b - ‖X i₀ i₀‖ ^ 2) : ℝ) : 𝕜) := by
        simp only [star_neg, neg_mul, mul_neg, neg_neg]
        rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def]
        have hgrp : star (X i₀ i₀) * (a : 𝕜) * X i₀ i₀ + -(star (X i₀ i₀) * X i₀ i₀ * (a : 𝕜)) +
              -((a : 𝕜) * star (X i₀ i₀) * X i₀ i₀) + (a : 𝕜) * (b : 𝕜) * (a : 𝕜) =
              -((a : 𝕜) * (star (X i₀ i₀) * X i₀ i₀)) + (a : 𝕜) * ((a : 𝕜) * (b : 𝕜)) := by ring
        rw [hgrp, hxx]
        push_cast
        ring
      rw [hsim, RCLike.ofReal_re] at hq
      have hsub : 0 ≤ a * b - ‖X i₀ i₀‖ ^ 2 := nonneg_of_mul_nonneg_right hq ha_pos
      linarith
  exact ⟨ha0, haim, hb0, hbim, hnorm_sq⟩

private lemma two_mul_norm_le_add_of_subsingleton {𝕜 n : Type*} [RCLike 𝕜] [Subsingleton n]
    (i₀ : n) {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    2 * ‖X i₀ i₀‖ ≤ RCLike.re ((A + B) i₀ i₀) := by
  obtain ⟨ha0, -, hb0, -, hsq⟩ := block_entry_bounds_of_subsingleton i₀ hM
  have hsq_le : (2 * ‖X i₀ i₀‖) ^ 2 ≤ (RCLike.re (A i₀ i₀) + RCLike.re (B i₀ i₀)) ^ 2 := by
    nlinarith [sq_nonneg (RCLike.re (A i₀ i₀) - RCLike.re (B i₀ i₀))]
  have hle : 2 * ‖X i₀ i₀‖ ≤ RCLike.re (A i₀ i₀) + RCLike.re (B i₀ i₀) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_le
  simpa [map_add] using hle

/-- When `Fintype.card n ≤ 1`, constant `0 < 1 / 4` suffices in both the additive (`+`) and
Hadamard (`⊙`) forms of the block modulus inequality: there exists a symmetry `V` such that
`CFC.abs (X + Xᴴ) ≤ (A + B) + 0 • (V * (A + B) * Vᴴ)` and
`CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + 0 • (V * (A ⊙ B) * Vᴴ)`. -/
theorem mainThm_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 1) {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X + Xᴴ) ≤ (A + B) + (0 : ℝ) • (V * (A + B) * Vᴴ) ∧
      CFC.abs (X ⊙ Xᴴ) ≤ (A ⊙ B) + (0 : ℝ) • (V * (A ⊙ B) * Vᴴ) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨1, isSymmetry_one, ?_, ?_⟩ <;> simp only [zero_smul, add_zero]
  · rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (CFC.abs (X + Xᴴ)) (A + B)]
    · obtain ⟨_, haim, _, hbim, _⟩ := block_entry_bounds_of_subsingleton i₀ hM
      refine norm_le_re_of_subsingleton i₀ (by simp [haim, hbim]) ?_
      have htri : ‖(X + Xᴴ) i₀ i₀‖ ≤ 2 * ‖X i₀ i₀‖ := by
        simp only [Matrix.add_apply, Matrix.conjTranspose_apply]
        calc ‖X i₀ i₀ + star (X i₀ i₀)‖ ≤ ‖X i₀ i₀‖ + ‖star (X i₀ i₀)‖ := norm_add_le _ _
          _ = 2 * ‖X i₀ i₀‖ := by rw [norm_star, two_mul]
      exact htri.trans (two_mul_norm_le_add_of_subsingleton i₀ hM)
  · rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (CFC.abs (X ⊙ Xᴴ)) (A ⊙ B)]
    · obtain ⟨_, haim, _, hbim, hsq⟩ := block_entry_bounds_of_subsingleton i₀ hM
      have hAB_im : RCLike.im ((A ⊙ B) i₀ i₀) = 0 := by
        simp [Matrix.hadamard_apply, RCLike.mul_im, haim, hbim]
      have hAB_re : RCLike.re ((A ⊙ B) i₀ i₀) = RCLike.re (A i₀ i₀) * RCLike.re (B i₀ i₀) := by
        simp [Matrix.hadamard_apply, RCLike.mul_re, haim, hbim]
      refine norm_le_re_of_subsingleton i₀ hAB_im ?_
      rw [hAB_re]
      simpa [Matrix.hadamard_apply, norm_mul, norm_star, sq] using hsq

/-- When `Fintype.card n ≤ 1`, constant `0 < 1 / 4` suffices in the difference (`-`) block modulus
inequality: there exists a symmetry `V` such that
`CFC.abs (X - Xᴴ) ≤ (A + B) + 0 • (V * (A + B) * V)`. -/
theorem corminus_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 1) {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X - Xᴴ) ≤ (A + B) + (0 : ℝ) • (V * (A + B) * V) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨1, isSymmetry_one, ?_⟩
  simp only [zero_smul, add_zero]
  rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim (CFC.abs (X - Xᴴ)) (A + B)]
  · obtain ⟨_, haim, _, hbim, _⟩ := block_entry_bounds_of_subsingleton i₀ hM
    refine norm_le_re_of_subsingleton i₀ (by simp [haim, hbim]) ?_
    have htri : ‖(X - Xᴴ) i₀ i₀‖ ≤ 2 * ‖X i₀ i₀‖ := by
      simp only [Matrix.sub_apply, Matrix.conjTranspose_apply]
      calc ‖X i₀ i₀ - star (X i₀ i₀)‖ ≤ ‖X i₀ i₀‖ + ‖star (X i₀ i₀)‖ := norm_sub_le _ _
        _ = 2 * ‖X i₀ i₀‖ := by rw [norm_star, two_mul]
    exact htri.trans (two_mul_norm_le_add_of_subsingleton i₀ hM)

/-- When `Fintype.card n ≤ 1`, constant `0 < 1 / 4` suffices in the symmetrized arithmetic-mean
bound for both `X + Xᴴ` and `X - Xᴴ`: there exists a symmetry `V` realizing both the `0`-constant
bound `A + B + 0 • (V * (A + B) * V)` and the half-sum bound `(2⁻¹ : ℝ) • ((A + B) + V *
(A + B) * V)`. -/
theorem cormean_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 1) {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (X + Xᴴ) ≤ (A + B) + (0 : ℝ) • (V * (A + B) * V) ∧
      CFC.abs (X - Xᴴ) ≤ (A + B) + (0 : ℝ) • (V * (A + B) * V) ∧
      CFC.abs (X + Xᴴ) ≤ (2⁻¹ : ℝ) • ((A + B) + V * (A + B) * V) ∧
      CFC.abs (X - Xᴴ) ≤ (2⁻¹ : ℝ) • ((A + B) + V * (A + B) * V) := by
  obtain ⟨_, _, hplus, _⟩ := mainThm_zero_const_of_card_le_one hn hM
  obtain ⟨_, _, hminus⟩ := corminus_zero_const_of_card_le_one hn hM
  simp only [zero_smul, add_zero] at hplus hminus
  refine ⟨1, isSymmetry_one, ?_, ?_, ?_, ?_⟩
  · simpa using hplus
  · simpa using hminus
  · simpa [← two_smul ℝ (A + B), smul_smul] using hplus
  · simpa [← two_smul ℝ (A + B), smul_smul] using hminus

/-- When `Fintype.card n ≤ 1`, every square matrix `A : Matrix n n 𝕜` is automatically normal
(`IsStarNormal A`). -/
theorem isStarNormal_of_card_le_one {𝕜 n : Type*} [CommRing 𝕜] [StarRing 𝕜] [Fintype n]
    (hn : Fintype.card n ≤ 1) (A : Matrix n n 𝕜) : IsStarNormal A := by
  classical
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨?_⟩
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · exact Subsingleton.elim _ _
  · have hA : A = A i₀ i₀ • (1 : Matrix n n 𝕜) := eq_smul_one_of_subsingleton i₀ A
    have hAs : star A = star (A i₀ i₀) • (1 : Matrix n n 𝕜) := by
      rw [star_eq_conjTranspose]
      nth_rw 1 [hA]
      rw [conjTranspose_smul, conjTranspose_one]
    change star A * A = A * star A
    rw [hAs, hA]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_comm]

/-- When `Fintype.card n ≤ 1`, every matrix is normal (`isStarNormal_of_card_le_one`) and
constant `0 < 1 / 4` suffices for the Schur product modulus bound: there exists
`V ∈ unitaryGroup n 𝕜` such that
`CFC.abs (A ⊙ B) ≤ (CFC.abs A ⊙ CFC.abs B) + 0 • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)`. -/
theorem corschurnormal_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (hn : Fintype.card n ≤ 1) (A B : Matrix n n 𝕜) :
    ∃ V ∈ unitaryGroup n 𝕜,
      CFC.abs (A ⊙ B) ≤ (CFC.abs A ⊙ CFC.abs B) +
        (0 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨1, one_mem _, ?_⟩
  simp only [zero_smul, add_zero]
  rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim (CFC.abs (A ⊙ B)) (CFC.abs A ⊙ CFC.abs B)]
  · have hAB_eq : (CFC.abs A ⊙ CFC.abs B) i₀ i₀ = ((‖A i₀ i₀‖ * ‖B i₀ i₀‖ : ℝ) : 𝕜) := by
      rw [Matrix.hadamard_apply, abs_apply_of_subsingleton i₀ A, abs_apply_of_subsingleton i₀ B,
        RCLike.ofReal_mul]
    have hAB_im : RCLike.im ((CFC.abs A ⊙ CFC.abs B) i₀ i₀) = 0 := by rw [hAB_eq]; simp
    have hAB_re : RCLike.re ((CFC.abs A ⊙ CFC.abs B) i₀ i₀) = ‖A i₀ i₀‖ * ‖B i₀ i₀‖ := by
      rw [hAB_eq]; simp
    refine norm_le_re_of_subsingleton i₀ hAB_im ?_
    rw [hAB_re, Matrix.hadamard_apply, norm_mul]

/-- When `Fintype.card n ≤ 1`, every matrix is normal (`isStarNormal_of_card_le_one`) and
constant `0 < 1 / 4` suffices for the symmetrized Schur product modulus bound: there exists
`V ∈ unitaryGroup n 𝕜` such that `(2⁻¹ : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤ (CFC.abs A ⊙ CFC.abs B) +
0 • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ)`. -/
theorem corschurnormal2_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (hn : Fintype.card n ≤ 1) (A B : Matrix n n 𝕜) :
    ∃ V ∈ unitaryGroup n 𝕜,
      (2⁻¹ : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ) ≤
        (CFC.abs A ⊙ CFC.abs B) + (0 : ℝ) • (V * (CFC.abs A ⊙ CFC.abs B) * Vᴴ) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨1, one_mem _, ?_⟩
  simp only [zero_smul, add_zero]
  rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim ((2⁻¹ : ℝ) • CFC.abs (A ⊙ B + Aᴴ ⊙ Bᴴ)) (CFC.abs A ⊙ CFC.abs B)]
  · have hAB_eq : (CFC.abs A ⊙ CFC.abs B) i₀ i₀ = ((‖A i₀ i₀‖ * ‖B i₀ i₀‖ : ℝ) : 𝕜) := by
      rw [Matrix.hadamard_apply, abs_apply_of_subsingleton i₀ A, abs_apply_of_subsingleton i₀ B,
        RCLike.ofReal_mul]
    have hAB_im : RCLike.im ((CFC.abs A ⊙ CFC.abs B) i₀ i₀) = 0 := by rw [hAB_eq]; simp
    have hAB_re : RCLike.re ((CFC.abs A ⊙ CFC.abs B) i₀ i₀) = ‖A i₀ i₀‖ * ‖B i₀ i₀‖ := by
      rw [hAB_eq]; simp
    have htri : ‖(A ⊙ B + Aᴴ ⊙ Bᴴ) i₀ i₀‖ ≤ 2 * (‖A i₀ i₀‖ * ‖B i₀ i₀‖) := by
      simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.conjTranspose_apply]
      calc ‖A i₀ i₀ * B i₀ i₀ + star (A i₀ i₀) * star (B i₀ i₀)‖
          ≤ ‖A i₀ i₀ * B i₀ i₀‖ + ‖star (A i₀ i₀) * star (B i₀ i₀)‖ := norm_add_le _ _
        _ = 2 * (‖A i₀ i₀‖ * ‖B i₀ i₀‖) := by
            rw [norm_mul, norm_mul, norm_star, norm_star, two_mul]
    apply le_of_subsingleton i₀
    · rw [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
        abs_apply_of_subsingleton i₀, ← RCLike.ofReal_mul, RCLike.ofReal_re, hAB_re]
      linarith
    · rw [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul,
        abs_apply_of_subsingleton i₀, ← RCLike.ofReal_mul, RCLike.ofReal_im, hAB_im]

/-- When `Fintype.card n ≤ 1`, constant `0 < 1 / 4` suffices for Hermitian matrices `S, T`
satisfying `-S ≤ T` and `S ≤ T`: there exists a symmetry `V` such that
`CFC.abs S ≤ T + 0 • (V * T * Vᴴ)`. -/
theorem abs_le_zero_const_of_neg_le_and_le_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (hn : Fintype.card n ≤ 1) {S T : Matrix n n 𝕜} (hS : S.IsHermitian)
    (hT : T.IsHermitian) (hneg : -S ≤ T) (hpos : S ≤ T) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧ CFC.abs S ≤ T + (0 : ℝ) • (V * T * Vᴴ) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  refine ⟨1, isSymmetry_one, ?_⟩
  simp only [zero_smul, add_zero]
  rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim (CFC.abs S) T]
  · have hSim : RCLike.im (S i₀ i₀) = 0 := by
      have h := congrFun (congrFun hS.eq i₀) i₀
      simpa [RCLike.star_def, RCLike.conj_eq_iff_im] using h
    have hTim : RCLike.im (T i₀ i₀) = 0 := by
      have h := congrFun (congrFun hT.eq i₀) i₀
      simpa [RCLike.star_def, RCLike.conj_eq_iff_im] using h
    have hS_eq : S i₀ i₀ = (RCLike.re (S i₀ i₀) : 𝕜) :=
      RCLike.ext (by simp) (by simp [hSim])
    have hlo : -RCLike.re (T i₀ i₀) ≤ RCLike.re (S i₀ i₀) := by
      have h := (Matrix.le_iff.mp hneg).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply, Matrix.neg_apply, sub_neg_eq_add] at h
      have hre := (RCLike.nonneg_iff.mp h).1
      rw [map_add] at hre
      linarith
    have hhi : RCLike.re (S i₀ i₀) ≤ RCLike.re (T i₀ i₀) := by
      have h := (Matrix.le_iff.mp hpos).diag_nonneg (i := i₀)
      simp only [Matrix.sub_apply] at h
      have hre := (RCLike.nonneg_iff.mp h).1
      rw [map_sub] at hre
      linarith
    refine norm_le_re_of_subsingleton i₀ hTim ?_
    rw [hS_eq, RCLike.norm_ofReal, abs_le]
    exact ⟨hlo, hhi⟩

/-- When `Fintype.card n ≤ 1`, constant `0 < k / 4` suffices in the triangle inequality for `k > 1`
contractions: `(0 : ℝ) < (k : ℝ) / 4`, `CFC.abs (∑ j, A j) ≤ (0 : ℝ) • 1 + ∑ j, CFC.abs (A j)`,
and `∑ j, CFC.abs (A j) ≤ (k : ℝ) • 1`. -/
theorem cortriangle_zero_const_of_card_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (hn : Fintype.card n ≤ 1) {k : ℕ} (hk : 1 < k) (A : Fin k → Matrix n n 𝕜)
    (hA : ∀ j, ‖A j‖ ≤ 1) :
    (0 : ℝ) < (k : ℝ) / 4 ∧
      CFC.abs (∑ j, A j) ≤ (0 : ℝ) • (1 : Matrix n n 𝕜) + ∑ j, CFC.abs (A j) ∧
      ∑ j, CFC.abs (A j) ≤ (k : ℝ) • (1 : Matrix n n 𝕜) := by
  have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
  have hk_pos : (0 : ℝ) < (k : ℝ) / 4 := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨hk_pos, ?_, ?_⟩
  · simp only [zero_smul, zero_add]
    rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (CFC.abs (∑ j, A j)) (∑ j, CFC.abs (A j))]
    · have hsum_eq : (∑ j, CFC.abs (A j)) i₀ i₀ = ((∑ j, ‖A j i₀ i₀‖ : ℝ) : 𝕜) := by
        simp [Matrix.sum_apply, abs_apply_of_subsingleton i₀]
      have hsum_im : RCLike.im ((∑ j, CFC.abs (A j)) i₀ i₀) = 0 := by rw [hsum_eq]; simp
      have hsum_re : RCLike.re ((∑ j, CFC.abs (A j)) i₀ i₀) = ∑ j, ‖A j i₀ i₀‖ := by
        rw [hsum_eq]; simp
      refine norm_le_re_of_subsingleton i₀ hsum_im ?_
      rw [hsum_re, Matrix.sum_apply]
      exact norm_sum_le _ _
  · rcases isEmpty_or_nonempty n with he | ⟨⟨i₀⟩⟩
    · rw [Subsingleton.elim (∑ j, CFC.abs (A j)) ((k : ℝ) • (1 : Matrix n n 𝕜))]
    · have hsum_eq : (∑ j, CFC.abs (A j)) i₀ i₀ = ((∑ j, ‖A j i₀ i₀‖ : ℝ) : 𝕜) := by
        simp [Matrix.sum_apply, abs_apply_of_subsingleton i₀]
      apply le_of_subsingleton i₀
      · rw [hsum_eq, RCLike.ofReal_re, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.ofReal_re]
        calc ∑ j : Fin k, ‖A j i₀ i₀‖
            ≤ ∑ j : Fin k, (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ (norm_apply_le_l2_opNorm (A j) i₀ i₀).trans (hA j)
          _ = k := by simp
      · rw [hsum_eq, RCLike.ofReal_im, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.ofReal_im]

end CardLeOne

end Papers.arxiv_2307_02034
