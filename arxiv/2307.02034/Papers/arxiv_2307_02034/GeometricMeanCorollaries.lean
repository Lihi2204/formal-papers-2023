/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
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
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_2307_02034.ClassicalBlockInequalities
import Papers.arxiv_2307_02034.MainInequalities
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Bourin–Lee Geometric Mean Corollaries (Section 3, `\eqref{intro}`, and `[BL2019, Cor. 3.2]`)

Formalization of Section 3, Introduction `\eqref{intro}`, and `[BL2019, Cor. 3.2]` of
Jean-Christophe Bourin and Eun-Young Lee, *Diagonal and off-diagonal blocks of positive definite
partitioned matrices* (`main.tex`), over `[RCLike 𝕜]`
($\mathbb{R}$ or $\mathbb{C}$):

1. **Multiplicative Weyl and norm corollaries (`\ref{corShur2}`, `\ref{corShur4}`, `\eqref{intro}`,
   `\ref{corShur3}`, `\ref{corShur5}`, `[BK2, Prop. 6.2]`)**:
   squared eigenvalue estimates for $|X + X^*|$, $|X \circ X^*|$, and the Erratum-1 repaired
   $|X - X^*|$ inequality (with $A + B$ on the right-hand side), their specializations to $j = k$
   and Gram blocks $[[A^* A, A^* B], [B^* A, B^* B]]$, `\eqref{intro}`, and the unitarily
   invariant seminorm inequalities for all $\alpha > 0$.
2. **Sorted diagonal entries $\delta_k^\downarrow(H)$, Corollary `\ref{corShur6}`, and
   `[BL2019, Cor. 3.2]`**:
   zero-extended descending diagonal enumeration `Matrix.diagSorted₀` via `Tuple.sortDesc` with
   full equivalence-independence and `1 ⊙ H` spectral identification API, the Schur–diagonal
   min-bound for $|Z \circ Z^*|$, and the Hadamard contraction bound $|S \circ A|$ (plus its
   Hermitian specialization for $S \circ A$).
3. **Weak log-majorization and geometric-mean bounds for $|Z \diamond Z^*|$ (`\ref{corA}`,
   `\ref{corB}`)**:
   $|Z + Z^*| \prec_{w\log} |Z| + |Z^*|$, $|Z \circ Z^*| \prec_{w\log} |Z| \circ |Z^*|$, and
   their symmetry-conjugate geometric-mean upper bounds.
4. **Erratum-2 repaired Proposition `\ref{prop0}`, Audeh–Kittaneh, `\ref{cor-akext}`, and
   `\ref{cor-akext2}`**:
   both the $|X^*| \oplus |X|$ form and the unitary-congruence left-hand side form
   $W(|X| \oplus |X|)W^* \le (A \oplus B) \# U(A \oplus B)U^*$, Audeh–Kittaneh's eigenvalue bound,
   its square-root pair extension, and the additive singular-value bound (with `[BK2, Thm. 6.3]`).
5. **Joint intended-domain non-vacuity witness**:
   non-diagonal, non-commuting `Fin 2` matrices jointly witnessing the Section 3 corollaries.

## Main declarations

- **Multiplicative Weyl and seminorm corollaries (`\ref{corShur2}`, `\ref{corShur4}`,
  `\eqref{intro}`, `\ref{corShur3}`, `\ref{corShur5}`)**:
  - `Matrix.PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le`,
    `Matrix.PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le`,
    `Matrix.PosSemidef.eigenvalues₀Ext_abs_sub_conjTranspose_sq_le`,
    `Matrix.PosSemidef.eigenvalues₀Ext_two_mul_abs_add_conjTranspose_le`,
    `Matrix.eigenvalues₀Ext_two_mul_abs_conjTranspose_mul_add_le`.
  - `Matrix.eigenvalues₀Ext_abs_conjTranspose_mul_add_sq_le`,
    `Matrix.eigenvalues₀Ext_abs_conjTranspose_mul_hadamard_sq_le`,
    `Matrix.PosSemidef.eigenvalues₀Ext_two_abs_mul_hadamard_mul_rev_le_one`.
  - `Matrix.PosSemidef.seminorm_rpow_abs_add_conjTranspose_le`,
    `Matrix.PosSemidef.seminorm_rpow_abs_hadamard_conjTranspose_le`,
    `Matrix.seminorm_rpow_abs_conjTranspose_mul_add_le`,
    `Matrix.seminorm_rpow_abs_conjTranspose_mul_hadamard_le`.
- **Sorted diagonal entries, `\ref{corShur6}`, and `[BL2019, Cor. 3.2]`**:
  - `Matrix.diagSorted₀`, `Matrix.diagSorted₀_def`, `Matrix.diagSorted₀_of_le`,
    `Matrix.diagSorted₀_zero`, `Matrix.diagSorted₀_eq_tuple_sortDesc`,
    `Matrix.diagSorted₀_eq_eigenvalues₀Ext_diagonal_re`,
    `Matrix.IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard`,
    `Matrix.diagSorted₀_antitone_of_posSemidef`, `Matrix.diagSorted₀_fin_three_witness`.
  - `Matrix.eigenvalues₀Ext_two_mul_abs_hadamard_conjTranspose_le_min_diagSorted₀`,
    `Matrix.eigenvalues₀Ext_two_abs_hadamard_conjTranspose_le_diagSorted₀_one`.
  - `Matrix.PosSemidef.eigenvalues₀Ext_two_mul_abs_hadamard_le_diagSorted₀`,
    `Matrix.PosSemidef.eigenvalues₀Ext_two_hadamard_le_diagSorted₀_one`.
- **Weak log-majorization and modulus geometric-mean corollaries (`\ref{corA}`, `\ref{corB}`)**:
  - `Matrix.isWeaklyLogMajorizedBy_abs_add_conjTranspose`,
    `Matrix.isWeaklyLogMajorizedBy_abs_hadamard_conjTranspose`,
    `Matrix.exists_isSymmetry_abs_add_conjTranspose_le_posSemidefGeometricMean`,
    `Matrix.exists_isSymmetry_abs_hadamard_conjTranspose_le_posSemidefGeometricMean`.
- **Repaired `\ref{prop0}`, Audeh–Kittaneh, `\ref{cor-akext}`, `\ref{cor-akext2}`**:
  - `Matrix.PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean`,
    `Matrix.PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean`,
    `Matrix.PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag`,
    `Matrix.PosSemidef.eigenvalues₀Ext_abs_le_fromBlocks_diag`,
    `Matrix.PosSemidef.eigenvalues₀_abs_le_fromBlocks_diag`,
    `Matrix.eigenvalues₀Ext_abs_add_le_sqrt_mul_fromBlocks_abs`,
    `Matrix.eigenvalues₀Ext_abs_add_le_fromBlocks_abs`.
- **Joint intended-domain non-vacuity witness**:
  - `Matrix.exists_nondiagonal_noncommuting_section3_witness_fin_two`.

## Source correspondence

Corresponds to `main.tex`, lines 158–168 and 352–523:
- `[BL2019, Cor. 3.2]` (lines 158–163):
  `Matrix.PosSemidef.eigenvalues₀Ext_two_mul_abs_hadamard_le_diagSorted₀`,
  `Matrix.PosSemidef.eigenvalues₀Ext_two_hadamard_le_diagSorted₀_one`.
- `\eqref{intro}` (lines 166–168):
  `Matrix.PosSemidef.eigenvalues₀Ext_two_abs_mul_hadamard_mul_rev_le_one`.
- Corollary `\ref{corShur2}` (lines 357–376, including line 369 and `[BK2, Prop. 6.2]`):
  `Matrix.PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le`,
  `Matrix.PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le`,
  `Matrix.PosSemidef.eigenvalues₀Ext_abs_sub_conjTranspose_sq_le`,
  `Matrix.PosSemidef.eigenvalues₀Ext_two_mul_abs_add_conjTranspose_le`,
  `Matrix.eigenvalues₀Ext_two_mul_abs_conjTranspose_mul_add_le`.
- Corollary `\ref{corShur4}` (lines 379–386):
  `Matrix.eigenvalues₀Ext_abs_conjTranspose_mul_add_sq_le`,
  `Matrix.eigenvalues₀Ext_abs_conjTranspose_mul_hadamard_sq_le`,
  `Matrix.PosSemidef.eigenvalues₀Ext_two_abs_mul_hadamard_mul_rev_le_one`.
- Corollary `\ref{corShur3}` (lines 393–398):
  `Matrix.PosSemidef.seminorm_rpow_abs_add_conjTranspose_le`,
  `Matrix.PosSemidef.seminorm_rpow_abs_hadamard_conjTranspose_le`.
- Corollary `\ref{corShur5}` (lines 403–408):
  `Matrix.seminorm_rpow_abs_conjTranspose_mul_add_le`,
  `Matrix.seminorm_rpow_abs_conjTranspose_mul_hadamard_le`.
- Sorted diagonal entries $\delta_k^\downarrow(H)$ and Corollary `\ref{corShur6}` (lines 411–437):
  `Matrix.diagSorted₀` API,
  `Matrix.eigenvalues₀Ext_two_mul_abs_hadamard_conjTranspose_le_min_diagSorted₀`,
  `Matrix.eigenvalues₀Ext_two_abs_hadamard_conjTranspose_le_diagSorted₀_one`.
- Corollary `\ref{corA}` (lines 454–455):
  `Matrix.isWeaklyLogMajorizedBy_abs_add_conjTranspose`,
  `Matrix.isWeaklyLogMajorizedBy_abs_hadamard_conjTranspose`.
- Corollary `\ref{corB}` (lines 458–460):
  `Matrix.exists_isSymmetry_abs_add_conjTranspose_le_posSemidefGeometricMean`,
  `Matrix.exists_isSymmetry_abs_hadamard_conjTranspose_le_posSemidefGeometricMean`.
- Proposition `\ref{prop0}` (lines 470–479), Audeh–Kittaneh (lines 485–493),
  Corollary `\ref{cor-akext}` (lines 498–504), and Corollary `\ref{cor-akext2}`
  (lines 509–522, including `[BK2, Thm. 6.3]`):
  `Matrix.PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean`,
  `Matrix.PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean`,
  `Matrix.PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag`,
  `Matrix.PosSemidef.eigenvalues₀Ext_abs_le_fromBlocks_diag`,
  `Matrix.PosSemidef.eigenvalues₀_abs_le_fromBlocks_diag`,
  `Matrix.eigenvalues₀Ext_abs_add_le_sqrt_mul_fromBlocks_abs`,
  `Matrix.eigenvalues₀Ext_abs_add_le_fromBlocks_abs`.

## Formalization Notes

Two genuine source discrepancies formalized and refuted in `Papers/arxiv_2307_02034/Errata.lean` are
repaired here:

1. **Erratum 1 (`\label{corShur2}` for $\diamond = -$, line 360)**:
   `main.tex` claims
   $\lambda_{1+j+k}^{\downarrow 2}(|X - X^*|) \le
   \lambda_{1+j}^{\downarrow}(A - B)\lambda_{1+k}^{\downarrow}(A - B)$,
   which is false (`Matrix.not_corShur2_minus` in `Errata.lean` takes $A = B = I_2$ and
   skew-symmetric $X = [[0, 1], [-1, 0]]$, giving $4 \not\le 0$). The repaired statement
   `Matrix.PosSemidef.eigenvalues₀Ext_abs_sub_conjTranspose_sq_le` places $A + B$ on the
   right-hand side via the difference-sign geometric-mean inequality over `[RCLike 𝕜]`.
2. **Erratum 2 (`\label{prop0}` verbatim left-hand side $|X| \oplus |X|$, line 473)**:
   `main.tex` claims
   $|X| \oplus |X| \le (A \oplus B) \# U(A \oplus B)U^*$, which is false
   (`Matrix.not_prop0_verbatim` in `Errata.lean` takes $A = E_{00}$, $X = E_{01}$, $B = E_{11}$).
   We formalize both valid forms: the exact $|X^*| \oplus |X|$ inequality
   (`Matrix.PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean`) and the
   left unitary-congruence form $W(|X| \oplus |X|)W^* \le (A \oplus B) \# U(A \oplus B)U^*$
   (`Matrix.PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean`).
-/

public section

noncomputable section

open Finset Module Set
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_02034

open Matrix

/-! ### Private Algebraic and Spectral Helpers -/

section PrivateHelpers

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma posSemidef_fromBlocks_inl {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : A.PosSemidef := by
  have heq : A = (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inl Sum.inl := by ext i j; rfl
  exact heq ▸ hM.submatrix Sum.inl

private lemma posSemidef_fromBlocks_inr {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : B.PosSemidef := by
  have heq : B = (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inr Sum.inr := by ext i j; rfl
  exact heq ▸ hM.submatrix Sum.inr

private lemma posSemidef_fromBlocks_add_diag {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : (A + B).PosSemidef :=
  (posSemidef_fromBlocks_inl hM).add (posSemidef_fromBlocks_inr hM)

private lemma posSemidef_fromBlocks_hadamard_diag {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) : (A ⊙ B).PosSemidef :=
  (posSemidef_fromBlocks_inl hM).hadamard (posSemidef_fromBlocks_inr hM)

private lemma hadamard_comm_ring {m R : Type*} [CommSemiring R] (A B : Matrix m m R) :
    A ⊙ B = B ⊙ A := by
  ext i j
  simp [hadamard_apply, mul_comm]

private lemma posSemidef_fromBlocks_gram [Fintype n] (A B : Matrix n n 𝕜) :
    (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B)).PosSemidef := by
  let M : Matrix n (n ⊕ n) 𝕜 := Matrix.fromCols A B
  have hM : Mᴴ * M = Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Bᴴ * A) (Bᴴ * B) := by
    have hMh : Mᴴ = Matrix.fromRows Aᴴ Bᴴ :=
      conjTranspose_fromCols_eq_fromRows_conjTranspose A B
    rw [hMh, show M = Matrix.fromCols A B from rfl, fromRows_mul_fromCols]
  rw [← hM]
  exact posSemidef_conjTranspose_mul_self M

private lemma eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    [Fintype n] [DecidableEq n] {H T U : Matrix n n 𝕜}
    (hH : H.PosSemidef) (hT : T.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜)
    (hle : H ≤ posSemidefGeometricMean T (U * T * Uᴴ)) (j k : ℕ) :
    eigenvalues₀Ext H (j + k) ^ 2 ≤ eigenvalues₀Ext T j * eigenvalues₀Ext T k := by
  have hUTU : (U * T * Uᴴ).PosSemidef := hT.mul_mul_conjTranspose_same U
  have hsq := hH.eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean hT hUTU hle j k
  rwa [eigenvalues₀Ext_unitary_conj T hU k] at hsq

private lemma seminorm_rpow_unitary_conj [Fintype n] [DecidableEq n]
    {Q U : Matrix n n 𝕜} (hQ : Q.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N ((U * Q * Uᴴ) ^ α).toEuclideanLin = N (Q ^ α).toEuclideanLin := by
  rw [hQ.rpow_unitary_conj hU α]
  let U₁ : EuclideanSpace 𝕜 n ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  let U₂ : EuclideanSpace 𝕜 n ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    UnitaryGroup.toLinearIsometryEquiv ⟨Uᴴ, Unitary.star_mem hU⟩
  have hcoe (W : unitaryGroup n 𝕜) :
      ((UnitaryGroup.toLinearIsometryEquiv W :
          EuclideanSpace 𝕜 n ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 n) :
        EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) = (W : Matrix n n 𝕜).toEuclideanLin := by
    ext x i
    change ((UnitaryGroup.toLinearIsometryEquiv W x).ofLp i) =
      (((W : Matrix n n 𝕜).toEuclideanLin x).ofLp i)
    rw [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]
  have hcomp : (U * (Q ^ α) * Uᴴ).toEuclideanLin =
      (U₁ : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) ∘ₗ
        (Q ^ α).toEuclideanLin ∘ₗ (U₂ : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := by
    rw [hcoe ⟨U, hU⟩, hcoe ⟨Uᴴ, Unitary.star_mem hU⟩, Matrix.mul_assoc,
      toLpLin_mul_same (p := 2), toLpLin_mul_same (p := 2)]
  rw [hcomp]
  exact N.map_linearIsometryEquiv_comp_comp U₁ U₂ (Q ^ α).toEuclideanLin

private lemma seminorm_rpow_le_of_le_posSemidefGeometricMean_symmetry [Fintype n] [DecidableEq n]
    {H T V : Matrix n n 𝕜} (hH : H.PosSemidef) (hT : T.PosSemidef) (hV : V.IsSymmetry)
    (hle : H ≤ posSemidefGeometricMean T (V * T * V)) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (H ^ α).toEuclideanLin ≤ N (T ^ α).toEuclideanLin := by
  have hVTV : (V * T * V).PosSemidef := hV.conj_posSemidef hT
  have hBD := hH.seminorm_rpow_sq_le_of_le_posSemidefGeometricMean hT hVTV hle hα N
  have hV_conj : V * T * V = V * T * Vᴴ := by rw [hV.conjTranspose_eq]
  rw [hV_conj, seminorm_rpow_unitary_conj hT hV.mem_unitaryGroup α N, ← sq] at hBD
  exact (sq_le_sq₀ (apply_nonneg N _) (apply_nonneg N _)).mp hBD

private lemma posSemidef_fromBlocks_zero_local [Finite n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have hHerm : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.isHermitian.eq,
      hB.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
    zero_add]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hB.dotProduct_mulVec_nonneg _)

private lemma posSemidef_fromBlocks_one_contraction [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : ‖A‖ ≤ 1) :
    (Matrix.fromBlocks (1 : Matrix n n 𝕜) A Aᴴ 1).PosSemidef := by
  have hAA_norm : ‖Aᴴ * A‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg A]
  have hAA_le : Aᴴ * A ≤ (1 : Matrix n n 𝕜) :=
    (posSemidef_conjTranspose_mul_self A).l2_opNorm_le_one_iff.mp hAA_norm
  let _ : Invertible (1 : Matrix n n 𝕜) := invertibleOne
  refine (Matrix.PosDef.one (n := n) (R := 𝕜)).fromBlocks₁₁ A 1 |>.mpr ?_
  rw [inv_one, Matrix.mul_one]
  exact Matrix.le_iff.mp hAA_le

private lemma eigenvalues₀_eq_of_charpoly_prod [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) {μ : Fin (Fintype.card n) → ℝ}
    (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

end PrivateHelpers

/-! ### Multiplicative Weyl and Norm Corollaries (`\ref{corShur2}`, `\ref{corShur4}`) -/

section MultiplicativeWeylCorollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Multiplicative Weyl block eigenvalue inequality (`+` case)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then `eigenvalues₀Ext (CFC.abs (X + Xᴴ)) (j + k) ^ 2 ≤
eigenvalues₀Ext (A + B) j * eigenvalues₀Ext (A + B) k` for all `j, k : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j k : ℕ) :
    eigenvalues₀Ext (CFC.abs (X + Xᴴ)) (j + k) ^ 2 ≤
      eigenvalues₀Ext (A + B) j * eigenvalues₀Ext (A + B) k := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  have hgm' : CFC.abs (X + Xᴴ) ≤ posSemidefGeometricMean (A + B) (V * (A + B) * Vᴴ) := by
    simpa only [hV.conjTranspose_eq] using hgm
  exact eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    (posSemidef_abs _) (posSemidef_fromBlocks_add_diag hM) hV.mem_unitaryGroup hgm' j k

/-- **Multiplicative Weyl block eigenvalue inequality (`⊙` case)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then `eigenvalues₀Ext (CFC.abs (X ⊙ Xᴴ)) (j + k) ^ 2 ≤
eigenvalues₀Ext (A ⊙ B) j * eigenvalues₀Ext (A ⊙ B) k` for all `j, k : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j k : ℕ) :
    eigenvalues₀Ext (CFC.abs (X ⊙ Xᴴ)) (j + k) ^ 2 ≤
      eigenvalues₀Ext (A ⊙ B) j * eigenvalues₀Ext (A ⊙ B) k := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le hM)
  have hgm' : CFC.abs (X ⊙ Xᴴ) ≤ posSemidefGeometricMean (A ⊙ B) (V * (A ⊙ B) * Vᴴ) := by
    simpa only [hV.conjTranspose_eq] using hgm
  exact eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    (posSemidef_abs _) (posSemidef_fromBlocks_hadamard_diag hM) hV.mem_unitaryGroup hgm' j k

/-- **Repaired multiplicative Weyl block eigenvalue inequality (`-` case)**: if
`[[A, X], [Xᴴ, B]]` is positive semidefinite, then `eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (j + k) ^ 2
≤ eigenvalues₀Ext (A + B) j * eigenvalues₀Ext (A + B) k` for all `j, k : ℕ`. This repairs the
source claim with `A - B` on the right-hand side, which is refuted in `Errata.lean`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_sub_conjTranspose_sq_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j k : ℕ) :
    eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (j + k) ^ 2 ≤
      eigenvalues₀Ext (A + B) j * eigenvalues₀Ext (A + B) k := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_sub_conjTranspose_le hM)
  exact eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    (posSemidef_abs _) (posSemidef_fromBlocks_add_diag hM) hV hgm j k

/-- **Diagonal (`j = k`) specialization of the additive block eigenvalue inequality**: if
`[[A, X], [Xᴴ, B]]` is positive semidefinite, then
`eigenvalues₀Ext (CFC.abs (X + Xᴴ)) (2 * j) ≤ eigenvalues₀Ext (A + B) j` for all `j : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_two_mul_abs_add_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (X + Xᴴ)) (2 * j) ≤ eigenvalues₀Ext (A + B) j := by
  have hsq := (PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le hM) j j
  rw [← two_mul, ← sq] at hsq
  exact (sq_le_sq₀ (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs _) _)
    (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_fromBlocks_add_diag hM) j)).mp hsq

/-- **Bhatia–Kittaneh block-Gram eigenvalue inequality**: for arbitrary matrices
`A, B : Matrix n n 𝕜` and all `j : ℕ`,
`eigenvalues₀Ext (CFC.abs (Aᴴ * B + Bᴴ * A)) (2 * j) ≤ eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) j`. -/
theorem eigenvalues₀Ext_two_mul_abs_conjTranspose_mul_add_le (A B : Matrix n n 𝕜) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (Aᴴ * B + Bᴴ * A)) (2 * j) ≤
      eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) j := by
  have hM : (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B)).PosSemidef := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using posSemidef_fromBlocks_gram A B
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    (PosSemidef.eigenvalues₀Ext_two_mul_abs_add_conjTranspose_le hM) j

/-- **Gram-block multiplicative Weyl eigenvalue inequality (`+` case)**: for arbitrary matrices
`A, B : Matrix n n 𝕜` and all `j, k : ℕ`,
`eigenvalues₀Ext (CFC.abs (Aᴴ * B + Bᴴ * A)) (j + k) ^ 2 ≤
eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) j * eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) k`. -/
theorem eigenvalues₀Ext_abs_conjTranspose_mul_add_sq_le (A B : Matrix n n 𝕜) (j k : ℕ) :
    eigenvalues₀Ext (CFC.abs (Aᴴ * B + Bᴴ * A)) (j + k) ^ 2 ≤
      eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) j * eigenvalues₀Ext (Aᴴ * A + Bᴴ * B) k := by
  have hM : (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B)).PosSemidef := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using posSemidef_fromBlocks_gram A B
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    (PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le hM) j k

/-- **Gram-block multiplicative Weyl eigenvalue inequality (`⊙` case)**: for arbitrary matrices
`A, B : Matrix n n 𝕜` and all `j, k : ℕ`,
`eigenvalues₀Ext (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A))) (j + k) ^ 2 ≤
eigenvalues₀Ext ((Aᴴ * A) ⊙ (Bᴴ * B)) j * eigenvalues₀Ext ((Aᴴ * A) ⊙ (Bᴴ * B)) k`. -/
theorem eigenvalues₀Ext_abs_conjTranspose_mul_hadamard_sq_le (A B : Matrix n n 𝕜) (j k : ℕ) :
    eigenvalues₀Ext (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A))) (j + k) ^ 2 ≤
      eigenvalues₀Ext ((Aᴴ * A) ⊙ (Bᴴ * B)) j * eigenvalues₀Ext ((Aᴴ * A) ⊙ (Bᴴ * B)) k := by
  have hM : (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B)).PosSemidef := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using posSemidef_fromBlocks_gram A B
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
    (PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le hM) j k

/-- **Introduction Hadamard product eigenvalue inequality**: for positive semidefinite matrices
`A, B : Matrix n n 𝕜`,
`eigenvalues₀Ext (CFC.abs ((A * B) ⊙ (B * A))) 2 ≤ eigenvalues₀Ext (A ^ 2 ⊙ B ^ 2) 1`. -/
theorem PosSemidef.eigenvalues₀Ext_two_abs_mul_hadamard_mul_rev_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    eigenvalues₀Ext (CFC.abs ((A * B) ⊙ (B * A))) 2 ≤ eigenvalues₀Ext ((A ^ 2) ⊙ (B ^ 2)) 1 := by
  have hsq := eigenvalues₀Ext_abs_conjTranspose_mul_hadamard_sq_le A B 1 1
  have hA2 : Aᴴ * A = A ^ 2 := by rw [hA.isHermitian.eq, sq]
  have hB2 : Bᴴ * B = B ^ 2 := by rw [hB.isHermitian.eq, sq]
  rw [hA.isHermitian.eq, hB.isHermitian.eq, ← sq A, ← sq B, ← sq] at hsq
  have hAB_psd : ((A ^ 2) ⊙ (B ^ 2)).PosSemidef := by
    rw [← hA2, ← hB2]
    exact (posSemidef_conjTranspose_mul_self A).hadamard (posSemidef_conjTranspose_mul_self B)
  exact (sq_le_sq₀ (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs _) _)
    (eigenvalues₀Ext_nonneg_of_posSemidef hAB_psd 1)).mp hsq

end MultiplicativeWeylCorollaries

/-! ### Unitarily Invariant Seminorm Corollaries (`\ref{corShur3}`, `\ref{corShur5}`) -/

section SeminormCorollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Block unitarily invariant seminorm inequality (`+` case)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then `N (CFC.abs (X + Xᴴ) ^ α).toEuclideanLin ≤
N ((A + B) ^ α).toEuclideanLin` for every `α > 0` and every unitarily invariant seminorm `N`. -/
theorem PosSemidef.seminorm_rpow_abs_add_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (CFC.abs (X + Xᴴ) ^ α).toEuclideanLin ≤ N ((A + B) ^ α).toEuclideanLin := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_add_conjTranspose_le hM)
  exact seminorm_rpow_le_of_le_posSemidefGeometricMean_symmetry
    (posSemidef_abs _) (posSemidef_fromBlocks_add_diag hM) hV hgm hα N

/-- **Block unitarily invariant seminorm inequality (`⊙` case)**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite, then `N (CFC.abs (X ⊙ Xᴴ) ^ α).toEuclideanLin ≤
N ((A ⊙ B) ^ α).toEuclideanLin` for every `α > 0` and every unitarily invariant seminorm `N`. -/
theorem PosSemidef.seminorm_rpow_abs_hadamard_conjTranspose_le {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (CFC.abs (X ⊙ Xᴴ) ^ α).toEuclideanLin ≤ N ((A ⊙ B) ^ α).toEuclideanLin := by
  obtain ⟨V, hV, hgm, -⟩ := (PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le hM)
  exact seminorm_rpow_le_of_le_posSemidefGeometricMean_symmetry
    (posSemidef_abs _) (posSemidef_fromBlocks_hadamard_diag hM) hV hgm hα N

/-- **Gram-block unitarily invariant seminorm inequality (`+` case)**: for arbitrary
`A, B : Matrix n n 𝕜`, `α > 0`, and any unitarily invariant seminorm `N`,
`N (CFC.abs (Aᴴ * B + Bᴴ * A) ^ α).toEuclideanLin ≤
N (CFC.abs (Aᴴ * A + Bᴴ * B) ^ α).toEuclideanLin`. -/
theorem seminorm_rpow_abs_conjTranspose_mul_add_le (A B : Matrix n n 𝕜) {α : ℝ} (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (CFC.abs (Aᴴ * B + Bᴴ * A) ^ α).toEuclideanLin ≤
      N (CFC.abs (Aᴴ * A + Bᴴ * B) ^ α).toEuclideanLin := by
  have hM : (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B)).PosSemidef := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using posSemidef_fromBlocks_gram A B
  have hle : N (CFC.abs (Aᴴ * B + Bᴴ * A) ^ α).toEuclideanLin ≤
      N ((Aᴴ * A + Bᴴ * B) ^ α).toEuclideanLin := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      (PosSemidef.seminorm_rpow_abs_add_conjTranspose_le hM) hα N
  rwa [abs_of_posSemidef ((posSemidef_conjTranspose_mul_self A).add
    (posSemidef_conjTranspose_mul_self B))]

/-- **Gram-block unitarily invariant seminorm inequality (`⊙` case)**: for arbitrary
`A, B : Matrix n n 𝕜`, `α > 0`, and any unitarily invariant seminorm `N`,
`N (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A)) ^ α).toEuclideanLin ≤
N (CFC.abs ((Aᴴ * A) ⊙ (Bᴴ * B)) ^ α).toEuclideanLin`. -/
theorem seminorm_rpow_abs_conjTranspose_mul_hadamard_le (A B : Matrix n n 𝕜) {α : ℝ}
    (hα : 0 < α)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n)) :
    N (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A)) ^ α).toEuclideanLin ≤
      N (CFC.abs ((Aᴴ * A) ⊙ (Bᴴ * B)) ^ α).toEuclideanLin := by
  have hM : (Matrix.fromBlocks (Aᴴ * A) (Aᴴ * B) (Aᴴ * B)ᴴ (Bᴴ * B)).PosSemidef := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using posSemidef_fromBlocks_gram A B
  have hle : N (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A)) ^ α).toEuclideanLin ≤
      N (((Aᴴ * A) ⊙ (Bᴴ * B)) ^ α).toEuclideanLin := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      (PosSemidef.seminorm_rpow_abs_hadamard_conjTranspose_le hM) hα N
  rwa [abs_of_posSemidef ((posSemidef_conjTranspose_mul_self A).hadamard
    (posSemidef_conjTranspose_mul_self B))]

end SeminormCorollaries

/-! ### Sorted Diagonal Entries $\delta_k^\downarrow(H)$ and `\ref{corShur6}` -/

section DiagSortedAndSchur

section DiagSortedAPI

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- Zero-extended descending enumeration of the real parts of the diagonal entries of a square
matrix `H : Matrix n n 𝕜`: equals the `k`-th largest value of `RCLike.re (H i i)` when
`k < Fintype.card n`, and `0` for `Fintype.card n ≤ k`. -/
def diagSorted₀ (H : Matrix n n 𝕜) (k : ℕ) : ℝ :=
  if hk : k < Fintype.card n then
    let f : Fin (Fintype.card n) → ℝ :=
      fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
    f (Tuple.sortDesc f ⟨k, hk⟩)
  else 0

/-- Definitional expansion of `Matrix.diagSorted₀`. -/
theorem diagSorted₀_def (H : Matrix n n 𝕜) (k : ℕ) :
    diagSorted₀ H k =
      if hk : k < Fintype.card n then
        let f : Fin (Fintype.card n) → ℝ :=
          fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i))
        f (Tuple.sortDesc f ⟨k, hk⟩)
      else 0 := by rfl

/-- Beyond the matrix dimension `Fintype.card n ≤ k`, `Matrix.diagSorted₀` vanishes. -/
@[simp, grind =]
theorem diagSorted₀_of_le (H : Matrix n n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    diagSorted₀ H k = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

/-- The zero matrix has zero `Matrix.diagSorted₀` at every index. -/
@[simp]
theorem diagSorted₀_zero (k : ℕ) :
    diagSorted₀ (0 : Matrix n n 𝕜) k = 0 := by
  rw [diagSorted₀_def]
  split_ifs <;> simp

/-- For any equivalence `e : n ≃ Fin (Fintype.card n)` and `k < Fintype.card n`,
`Matrix.diagSorted₀ H k` equals the `k`-th entry of the descending sort of
`fun i ↦ RCLike.re (H (e.symm i) (e.symm i))`. -/
theorem diagSorted₀_eq_tuple_sortDesc (e : n ≃ Fin (Fintype.card n)) (H : Matrix n n 𝕜)
    {k : ℕ} (hk : k < Fintype.card n) :
    diagSorted₀ H k =
      (fun i ↦ RCLike.re (H (e.symm i) (e.symm i)))
        (Tuple.sortDesc (fun i ↦ RCLike.re (H (e.symm i) (e.symm i))) ⟨k, hk⟩) := by
  rw [diagSorted₀_def]
  rw [show (if hk' : k < Fintype.card n then
      (fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i)))
        (Tuple.sortDesc
          (fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i)))
          ⟨k, hk'⟩) else 0) =
      (fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i)))
        (Tuple.sortDesc
          (fun i ↦ RCLike.re (H ((Fintype.equivFin n).symm i) ((Fintype.equivFin n).symm i)))
          ⟨k, hk⟩) from by split_ifs; rfl]
  let e₀ := Fintype.equivFin n
  let f₀ : Fin (Fintype.card n) → ℝ := fun i ↦ RCLike.re (H (e₀.symm i) (e₀.symm i))
  let σ : Equiv.Perm (Fin (Fintype.card n)) := e.symm.trans e₀
  have hcomp : (fun i ↦ RCLike.re (H (e.symm i) (e.symm i))) = f₀ ∘ σ := by
    ext i
    simp [f₀, σ]
  rw [hcomp]
  exact (congrFun (Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := f₀) (σ := σ))
    ⟨k, hk⟩).symm

/-- `Matrix.diagSorted₀ H k` coincides with `eigenvalues₀Ext` of the real diagonal matrix
`diagonal (fun i ↦ (RCLike.re (H i i) : 𝕜))`. -/
theorem diagSorted₀_eq_eigenvalues₀Ext_diagonal_re [DecidableEq n] (H : Matrix n n 𝕜) (k : ℕ) :
    diagSorted₀ H k = eigenvalues₀Ext (diagonal (fun i : n ↦ (RCLike.re (H i i) : 𝕜))) k := by
  let D : Matrix n n 𝕜 := diagonal (fun i : n ↦ (RCLike.re (H i i) : 𝕜))
  have hD : D.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · let e := Fintype.equivFin n
    let f : Fin (Fintype.card n) → ℝ := fun i ↦ RCLike.re (H (e.symm i) (e.symm i))
    let μ : Fin (Fintype.card n) → ℝ := f ∘ Tuple.sortDesc f
    have hchar : D.charpoly =
        ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜)) := by
      rw [charpoly_diagonal]
      calc ∏ i : n, (Polynomial.X - Polynomial.C (RCLike.re (H i i) : 𝕜))
          = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (f i : 𝕜)) :=
            (Fintype.prod_equiv e.symm _ _ fun i ↦ by simp [f]).symm
        _ = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜)) :=
            (Fintype.prod_equiv (Tuple.sortDesc f) _ _ fun i ↦ by rfl).symm
    have heig : hD.eigenvalues₀ = μ :=
      eigenvalues₀_eq_of_charpoly_prod hD (Tuple.antitone_sortDesc f) hchar
    rw [eigenvalues₀Ext_eq_eigenvalues₀ hD hk, diagSorted₀_eq_tuple_sortDesc e H hk]
    exact (congrFun heig ⟨k, hk⟩).symm
  · rw [diagSorted₀_of_le H hk, eigenvalues₀Ext_of_le D hk]

/-- For a Hermitian matrix `H`, `Matrix.diagSorted₀ H k` equals
`eigenvalues₀Ext ((1 : Matrix n n 𝕜) ⊙ H) k`. -/
theorem IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) (k : ℕ) :
    diagSorted₀ H k = eigenvalues₀Ext ((1 : Matrix n n 𝕜) ⊙ H) k := by
  have heq : diagonal (fun i : n ↦ (RCLike.re (H i i) : 𝕜)) = (1 : Matrix n n 𝕜) ⊙ H := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have him : RCLike.im (H i i) = 0 := by
        have h := congrFun (congrFun hH.eq i) i
        simpa [RCLike.star_def, RCLike.conj_eq_iff_im] using h
      simp [RCLike.ext (by simp : RCLike.re ((RCLike.re (H i i) : 𝕜)) = RCLike.re (H i i))
        (by simp [him])]
    · simp [hij]
  rw [diagSorted₀_eq_eigenvalues₀Ext_diagonal_re, heq]

/-- For a positive semidefinite matrix `H`, `Matrix.diagSorted₀ H` is globally antitone on `ℕ`. -/
theorem diagSorted₀_antitone_of_posSemidef {H : Matrix n n 𝕜} (hH : H.PosSemidef) :
    Antitone (diagSorted₀ H) := by
  classical
  have hD_psd : (diagonal (fun i : n ↦ (RCLike.re (H i i) : 𝕜))).PosSemidef := by
    refine PosSemidef.diagonal fun i ↦ ?_
    have hdiag := (RCLike.nonneg_iff.mp (hH.diag_nonneg (i := i))).1
    exact RCLike.nonneg_iff.mpr ⟨by simpa using hdiag, by simp⟩
  intro j k hjk
  rw [diagSorted₀_eq_eigenvalues₀Ext_diagonal_re, diagSorted₀_eq_eigenvalues₀Ext_diagonal_re]
  exact eigenvalues₀Ext_antitone_of_posSemidef hD_psd hjk

/-- Concrete `Fin 3` sanity witness for `Matrix.diagSorted₀`: a non-diagonal Hermitian `3 × 3`
matrix with unsorted diagonal `(1, 5, 3)` has sorted diagonal values `5, 3, 1, 0`. -/
theorem diagSorted₀_fin_three_witness :
    let H : Matrix (Fin 3) (Fin 3) 𝕜 :=
      Matrix.of fun i j ↦ if i = j then ![(1 : 𝕜), 5, 3] i else 1
    H.IsHermitian ∧ H 0 1 ≠ 0 ∧
      diagSorted₀ H 0 = 5 ∧ diagSorted₀ H 1 = 3 ∧
        diagSorted₀ H 2 = 1 ∧ diagSorted₀ H 3 = 0 := by
  intro H
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have h01 : H 0 1 ≠ 0 := by simp [H]
  let f : Fin 3 → ℝ := fun i ↦ RCLike.re (H i i)
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hanti : Antitone (f ∘ σ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, σ, H]; norm_num
  have hsort : f ∘ Tuple.sortDesc f = ![5, 3, 1] := by
    rw [Tuple.unique_antitone (Tuple.antitone_sortDesc f) hanti]
    ext i
    fin_cases i <;> simp [f, σ, H]
  have hd (k : ℕ) (hk : k < 3) : diagSorted₀ H k = (![5, 3, 1] : Fin 3 → ℝ) ⟨k, hk⟩ := by
    rw [diagSorted₀_eq_tuple_sortDesc (Equiv.refl (Fin 3)) H hk]
    exact congrFun hsort ⟨k, hk⟩
  refine ⟨hH, h01, ?_, ?_, ?_, diagSorted₀_of_le H (by decide)⟩
  · simpa using hd 0 (by decide)
  · simpa using hd 1 (by decide)
  · simpa using hd 2 (by decide)

end DiagSortedAPI

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Schur–diagonal eigenvalue inequality**: for any square matrix `Z : Matrix n n 𝕜` and any
`j : ℕ`, `eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) (2 * j) ≤
min (diagSorted₀ (Zᴴ * Z) j) (diagSorted₀ (Z * Zᴴ) j)`. -/
theorem eigenvalues₀Ext_two_mul_abs_hadamard_conjTranspose_le_min_diagSorted₀
    (Z : Matrix n n 𝕜) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) (2 * j) ≤
      min (diagSorted₀ (Zᴴ * Z) j) (diagSorted₀ (Z * Zᴴ) j) := by
  have hblk (W : Matrix n n 𝕜) :
      (Matrix.fromBlocks (1 : Matrix n n 𝕜) W Wᴴ (Wᴴ * W)).PosSemidef := by
    let M : Matrix n (n ⊕ n) 𝕜 := Matrix.fromCols 1 W
    have hM : Mᴴ * M = Matrix.fromBlocks (1 : Matrix n n 𝕜) W Wᴴ (Wᴴ * W) := by
      have hMh : Mᴴ = Matrix.fromRows (1 : Matrix n n 𝕜) Wᴴ := by
        rw [show M = Matrix.fromCols 1 W from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
          conjTranspose_one]
      rw [hMh, show M = Matrix.fromCols 1 W from rfl, fromRows_mul_fromCols]
      simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← hM]
    exact posSemidef_conjTranspose_mul_self M
  have h1 : eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) (2 * j) ≤ diagSorted₀ (Zᴴ * Z) j := by
    have hsq := PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le (hblk Z) j j
    rw [← two_mul, ← sq,
      ← IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard
        (isHermitian_conjTranspose_mul_self Z)] at hsq
    have hdiag_nn : 0 ≤ diagSorted₀ (Zᴴ * Z) j := by
      rw [IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard
        (isHermitian_conjTranspose_mul_self Z)]
      exact eigenvalues₀Ext_nonneg_of_posSemidef
        (PosSemidef.one.hadamard (posSemidef_conjTranspose_mul_self Z)) j
    exact (sq_le_sq₀ (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs _) _) hdiag_nn).mp hsq
  have h2 : eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) (2 * j) ≤ diagSorted₀ (Z * Zᴴ) j := by
    have hsq := PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le (hblk Zᴴ) j j
    rw [conjTranspose_conjTranspose, hadamard_comm_ring Zᴴ Z, ← two_mul, ← sq,
      ← IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard
        (isHermitian_mul_conjTranspose_self Z)] at hsq
    have hdiag_nn : 0 ≤ diagSorted₀ (Z * Zᴴ) j := by
      rw [IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard
        (isHermitian_mul_conjTranspose_self Z)]
      exact eigenvalues₀Ext_nonneg_of_posSemidef
        (PosSemidef.one.hadamard (posSemidef_self_mul_conjTranspose Z)) j
    exact (sq_le_sq₀ (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs _) _) hdiag_nn).mp hsq
  exact le_min h1 h2

/-- **Specialization (`j = 1`) of the Schur–diagonal inequality**: for any `Z : Matrix n n 𝕜`,
`eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) 2 ≤ diagSorted₀ (Zᴴ * Z) 1`. -/
theorem eigenvalues₀Ext_two_abs_hadamard_conjTranspose_le_diagSorted₀_one (Z : Matrix n n 𝕜) :
    eigenvalues₀Ext (CFC.abs (Z ⊙ Zᴴ)) 2 ≤ diagSorted₀ (Zᴴ * Z) 1 :=
  (eigenvalues₀Ext_two_mul_abs_hadamard_conjTranspose_le_min_diagSorted₀ Z 1).trans
    (min_le_left _ _)

/-- **Bourin–Lee Hadamard contraction eigenvalue bound**: if `S` is positive semidefinite and
`‖A‖ ≤ 1`, then `eigenvalues₀Ext (CFC.abs (S ⊙ A)) (2 * j) ≤ diagSorted₀ S j` for all `j : ℕ`.
-/
theorem PosSemidef.eigenvalues₀Ext_two_mul_abs_hadamard_le_diagSorted₀ {S A : Matrix n n 𝕜}
    (hS : S.PosSemidef) (hA : ‖A‖ ≤ 1) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (S ⊙ A)) (2 * j) ≤ diagSorted₀ S j := by
  have hSS : (Matrix.fromBlocks S S S S).PosSemidef := by
    let R : Matrix (n ⊕ n) n 𝕜 := Matrix.fromRows 1 1
    have hR : R * S * Rᴴ = Matrix.fromBlocks S S S S := by
      have hRh : Rᴴ = Matrix.fromCols (1 : Matrix n n 𝕜) 1 := by
        rw [show R = Matrix.fromRows 1 1 from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
          conjTranspose_one]
      rw [show R = Matrix.fromRows 1 1 from rfl, hRh, fromRows_mul, Matrix.one_mul,
        Matrix.fromRows_mul_fromCols, Matrix.mul_one]
    rw [← hR]
    exact hS.mul_mul_conjTranspose_same R
  have h1A : (Matrix.fromBlocks (1 : Matrix n n 𝕜) A Aᴴ 1).PosSemidef :=
    posSemidef_fromBlocks_one_contraction hA
  have hprod : (Matrix.fromBlocks (S ⊙ 1) (S ⊙ A) (S ⊙ A)ᴴ (S ⊙ 1)).PosSemidef := by
    have hconj : (S ⊙ A)ᴴ = S ⊙ Aᴴ := by
      have hS_star : ∀ a b : n, star (S b a) = S a b := fun a b ↦ by
        simpa [conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq a) b
      ext i k
      simp only [conjTranspose_apply, hadamard_apply, star_mul, hS_star, mul_comm]
    have heq : Matrix.fromBlocks (S ⊙ 1) (S ⊙ A) (S ⊙ A)ᴴ (S ⊙ 1) =
        Matrix.fromBlocks S S S S ⊙ Matrix.fromBlocks 1 A Aᴴ 1 := by
      ext (i | i) (k | k) <;> simp [hconj]
    rw [heq]
    exact hSS.hadamard h1A
  obtain ⟨V, hV, hgm, -⟩ :=
    PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hprod.fromBlocks_swap
  have hS1 : (S ⊙ (1 : Matrix n n 𝕜)).PosSemidef := hS.hadamard PosSemidef.one
  have hgm' : CFC.abs (S ⊙ A) ≤ posSemidefGeometricMean (S ⊙ 1) (Vᴴ * (S ⊙ 1) * V) := hgm
  have hVh : (Vᴴ : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := Unitary.star_mem hV
  have hsq := eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    (posSemidef_abs _) hS1 hVh (by simpa only [conjTranspose_conjTranspose] using hgm') j j
  rw [← two_mul, ← sq, hadamard_comm_ring S 1,
    ← IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard hS.isHermitian] at hsq
  have hdiag_nn : 0 ≤ diagSorted₀ S j := by
    rw [IsHermitian.diagSorted₀_eq_eigenvalues₀Ext_one_hadamard hS.isHermitian,
      hadamard_comm_ring 1 S]
    exact eigenvalues₀Ext_nonneg_of_posSemidef hS1 j
  exact (sq_le_sq₀ (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs _) _) hdiag_nn).mp hsq

/-- **Bourin–Lee Hadamard Hermitian-contraction specialization (`j = 1`)**: if `S` is positive
semidefinite and `A` is a Hermitian contraction (`A.IsHermitian`, `‖A‖ ≤ 1`), then
`eigenvalues₀Ext (S ⊙ A) 2 ≤ diagSorted₀ S 1`. -/
theorem PosSemidef.eigenvalues₀Ext_two_hadamard_le_diagSorted₀_one {S A : Matrix n n 𝕜}
    (hS : S.PosSemidef) (hAh : A.IsHermitian) (hAn : ‖A‖ ≤ 1) :
    eigenvalues₀Ext (S ⊙ A) 2 ≤ diagSorted₀ S 1 := by
  have hSA : (S ⊙ A).IsHermitian := hS.isHermitian.hadamard hAh
  have hle_abs : S ⊙ A ≤ CFC.abs (S ⊙ A) := by
    rw [Matrix.le_iff, CFC.abs_sub_self (S ⊙ A) hSA.isSelfAdjoint]
    exact (nonneg_iff_posSemidef.mp (nsmul_nonneg (CFC.negPart_nonneg (S ⊙ A)) 2))
  exact (eigenvalues₀Ext_mono hSA (isHermitian_abs (S ⊙ A)) hle_abs 2).trans
    ((PosSemidef.eigenvalues₀Ext_two_mul_abs_hadamard_le_diagSorted₀ hS) hAn 1)

end DiagSortedAndSchur

/-! ### Weak Log-Majorization and Geometric-Mean Bounds (`\ref{corA}`, `\ref{corB}`) -/

section WeakLogMajorizationCorollaries

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Weak log-majorization modulus inequality (`+` case)**: for every `Z : Matrix n n 𝕜`,
`CFC.abs (Z + Zᴴ)` is weakly log-majorized by `CFC.abs Z + CFC.abs Zᴴ`. -/
theorem isWeaklyLogMajorizedBy_abs_add_conjTranspose (Z : Matrix n n 𝕜) :
    IsWeaklyLogMajorizedBy (CFC.abs (Z + Zᴴ)) (CFC.abs Z + CFC.abs Zᴴ) := by
  have hM := posSemidef_fromBlocks_abs_conjTranspose_abs Z
  have hRHS : (CFC.abs Z + CFC.abs Zᴴ).PosSemidef := (posSemidef_abs Z).add (posSemidef_abs Zᴴ)
  refine isWeaklyLogMajorizedBy_iff_forall_seminorm_rpow_le.mpr
    ⟨posSemidef_abs _, hRHS, fun α hα N ↦ ?_⟩
  simpa only [add_comm (CFC.abs Zᴴ) (CFC.abs Z)] using
    (PosSemidef.seminorm_rpow_abs_add_conjTranspose_le hM) hα N

/-- **Weak log-majorization modulus inequality (`⊙` case)**: for every `Z : Matrix n n 𝕜`,
`CFC.abs (Z ⊙ Zᴴ)` is weakly log-majorized by `CFC.abs Z ⊙ CFC.abs Zᴴ`. -/
theorem isWeaklyLogMajorizedBy_abs_hadamard_conjTranspose (Z : Matrix n n 𝕜) :
    IsWeaklyLogMajorizedBy (CFC.abs (Z ⊙ Zᴴ)) (CFC.abs Z ⊙ CFC.abs Zᴴ) := by
  have hM := posSemidef_fromBlocks_abs_conjTranspose_abs Z
  have hRHS : (CFC.abs Z ⊙ CFC.abs Zᴴ).PosSemidef :=
    (posSemidef_abs Z).hadamard (posSemidef_abs Zᴴ)
  refine isWeaklyLogMajorizedBy_iff_forall_seminorm_rpow_le.mpr
    ⟨posSemidef_abs _, hRHS, fun α hα N ↦ ?_⟩
  simpa only [hadamard_comm_ring (CFC.abs Zᴴ) (CFC.abs Z)] using
    (PosSemidef.seminorm_rpow_abs_hadamard_conjTranspose_le hM) hα N

/-- **Symmetry geometric-mean modulus inequality (`+` case)**: for every `Z : Matrix n n 𝕜`,
there exists a symmetry matrix `V` (`V.IsSymmetry`) such that
`CFC.abs (Z + Zᴴ) ≤ posSemidefGeometricMean (CFC.abs Z + CFC.abs Zᴴ)
(V * (CFC.abs Z + CFC.abs Zᴴ) * V)`. -/
theorem exists_isSymmetry_abs_add_conjTranspose_le_posSemidefGeometricMean (Z : Matrix n n 𝕜) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (Z + Zᴴ) ≤
        posSemidefGeometricMean (CFC.abs Z + CFC.abs Zᴴ) (V * (CFC.abs Z + CFC.abs Zᴴ) * V) := by
  obtain ⟨V, hV, hgm, -⟩ :=
    PosSemidef.fromBlocks_abs_add_conjTranspose_le (posSemidef_fromBlocks_abs_conjTranspose_abs Z)
  rw [add_comm (CFC.abs Zᴴ) (CFC.abs Z)] at hgm
  exact ⟨V, hV, hgm⟩

/-- **Symmetry geometric-mean modulus inequality (`⊙` case)**: for every `Z : Matrix n n 𝕜`,
there exists a symmetry matrix `V` (`V.IsSymmetry`) such that
`CFC.abs (Z ⊙ Zᴴ) ≤ posSemidefGeometricMean (CFC.abs Z ⊙ CFC.abs Zᴴ)
(V * (CFC.abs Z ⊙ CFC.abs Zᴴ) * V)`. -/
theorem exists_isSymmetry_abs_hadamard_conjTranspose_le_posSemidefGeometricMean
    (Z : Matrix n n 𝕜) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧
      CFC.abs (Z ⊙ Zᴴ) ≤
        posSemidefGeometricMean (CFC.abs Z ⊙ CFC.abs Zᴴ) (V * (CFC.abs Z ⊙ CFC.abs Zᴴ) * V) := by
  obtain ⟨V, hV, hgm, -⟩ :=
    PosSemidef.fromBlocks_abs_hadamard_conjTranspose_le
      (posSemidef_fromBlocks_abs_conjTranspose_abs Z)
  rw [hadamard_comm_ring (CFC.abs Zᴴ) (CFC.abs Z)] at hgm
  exact ⟨V, hV, hgm⟩

end WeakLogMajorizationCorollaries

/-! ### Repaired Block-Modulus Proposition, Audeh–Kittaneh, and Singular-Value Extensions -/

section BlockModulusAndAudehKittaneh

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Repaired block-modulus geometric-mean inequality (`|Xᴴ| ⊕ |X|` form)**: if
`[[A, X], [Xᴴ, B]]` is positive semidefinite, then there exists a unitary matrix
`U ∈ unitaryGroup (n ⊕ n) 𝕜` such that `fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) ≤
posSemidefGeometricMean (fromBlocks A 0 0 B) (U * fromBlocks A 0 0 B * Uᴴ)`. This repairs the
verbatim `|X| ⊕ |X|` claim refuted in `Errata.lean`. -/
theorem PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean
    {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ U ∈ unitaryGroup (n ⊕ n) 𝕜,
      Matrix.fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) ≤
        posSemidefGeometricMean (Matrix.fromBlocks A 0 0 B)
          (U * Matrix.fromBlocks A 0 0 B * Uᴴ) := by
  have hA : A.PosSemidef := posSemidef_fromBlocks_inl hM
  have hB : B.PosSemidef := posSemidef_fromBlocks_inr hM
  have hM' : (Matrix.fromBlocks A (Xᴴ)ᴴ Xᴴ B).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hM
  obtain ⟨V₁, hV₁, hle₁, -⟩ :=
    PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hM'
  obtain ⟨V₂, hV₂, hle₂, -⟩ :=
    PosSemidef.fromBlocks_abs_le_posSemidefGeometricMean_and_half_add hM.fromBlocks_swap
  have hV₁BV₁ : (V₁ᴴ * B * V₁).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hB.mul_mul_conjTranspose_same V₁ᴴ
  have hV₂AV₂ : (V₂ᴴ * A * V₂).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hA.mul_mul_conjTranspose_same V₂ᴴ
  have hblk_le :
      Matrix.fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) ≤
        Matrix.fromBlocks (posSemidefGeometricMean A (V₁ᴴ * B * V₁)) 0 0
          (posSemidefGeometricMean B (V₂ᴴ * A * V₂)) := by
    rw [Matrix.le_iff] at hle₁ hle₂ ⊢
    have hsub :
        Matrix.fromBlocks (posSemidefGeometricMean A (V₁ᴴ * B * V₁)) 0 0
            (posSemidefGeometricMean B (V₂ᴴ * A * V₂)) -
          Matrix.fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) =
          Matrix.fromBlocks (posSemidefGeometricMean A (V₁ᴴ * B * V₁) - CFC.abs Xᴴ) 0 0
            (posSemidefGeometricMean B (V₂ᴴ * A * V₂) - CFC.abs X) := by
      ext (i | i) (j | j) <;> simp
    rw [hsub]
    exact posSemidef_fromBlocks_zero_local hle₁ hle₂
  rw [← hA.posSemidefGeometricMean_fromBlocks_zero hB hV₁BV₁ hV₂AV₂] at hblk_le
  let U : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks 0 V₁ᴴ V₂ᴴ 0
  have hV₁_eq : V₁ᴴ * V₁ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV₁
  have hV₂_eq : V₂ᴴ * V₂ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV₂
  have hU : U ∈ unitaryGroup (n ⊕ n) 𝕜 := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    simp only [U, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hV₁_eq, hV₂_eq,
      fromBlocks_one]
  have hU_conj :
      U * Matrix.fromBlocks A 0 0 B * Uᴴ =
        Matrix.fromBlocks (V₁ᴴ * B * V₁) 0 0 (V₂ᴴ * A * V₂) := by
    simp only [U, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  exact ⟨U, hU, hU_conj ▸ hblk_le⟩

/-- **Unitary-congruence LHS form of the block-modulus geometric-mean inequality**: if
`[[A, X], [Xᴴ, B]]` is positive semidefinite, then there exist unitaries
`W, U ∈ unitaryGroup (n ⊕ n) 𝕜` such that `W * fromBlocks (CFC.abs X) 0 0 (CFC.abs X) * Wᴴ ≤
posSemidefGeometricMean (fromBlocks A 0 0 B) (U * fromBlocks A 0 0 B * Uᴴ)`. -/
theorem PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean
    {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    ∃ W U : Matrix (n ⊕ n) (n ⊕ n) 𝕜,
      W ∈ unitaryGroup (n ⊕ n) 𝕜 ∧ U ∈ unitaryGroup (n ⊕ n) 𝕜 ∧
        W * Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) * Wᴴ ≤
          posSemidefGeometricMean (Matrix.fromBlocks A 0 0 B)
            (U * Matrix.fromBlocks A 0 0 B * Uᴴ) := by
  obtain ⟨Q, -, -, hconj, -⟩ := exists_unitary_polar_package X
  obtain ⟨U, hU, hle⟩ :=
    PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean hM
  let W : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks (Q : Matrix n n 𝕜) 0 0 1
  have hW : W ∈ unitaryGroup (n ⊕ n) 𝕜 :=
    fromBlocks_zero_zero_mem_unitaryGroup_iff.mpr ⟨Q.2, one_mem _⟩
  have hW_conj :
      W * Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) * Wᴴ =
        Matrix.fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) := by
    simp only [W, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
      fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
      Matrix.mul_one, hconj]
  exact ⟨W, U, hW, hU, hW_conj ▸ hle⟩

/-- **Extended Audeh–Kittaneh block singular-value inequality**: if `[[A, X], [Xᴴ, B]]` is
positive semidefinite and `2 * j = k + l`, then `eigenvalues₀Ext (CFC.abs X) j ≤
Real.sqrt (eigenvalues₀Ext (fromBlocks A 0 0 B) k * eigenvalues₀Ext (fromBlocks A 0 0 B) l)`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag
    {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    {j k l : ℕ} (hkl : 2 * j = k + l) :
    eigenvalues₀Ext (CFC.abs X) j ≤
      Real.sqrt (eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) k *
        eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) l) := by
  obtain ⟨W, U, hW, hU, hle⟩ :=
    PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean hM
  let D : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks A 0 0 B
  have hD : D.PosSemidef :=
    posSemidef_fromBlocks_zero_local (posSemidef_fromBlocks_inl hM) (posSemidef_fromBlocks_inr hM)
  let L : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X)
  have hL : L.PosSemidef := posSemidef_fromBlocks_zero_local (posSemidef_abs X) (posSemidef_abs X)
  have hWLW : (W * L * Wᴴ).PosSemidef := hL.mul_mul_conjTranspose_same W
  have hsq := eigenvalues₀Ext_sq_le_of_le_posSemidefGeometricMean_unitary_conj
    hWLW hD hU hle k l
  rw [eigenvalues₀Ext_unitary_conj L hW (k + l), ← hkl,
    eigenvalues₀Ext_fromBlocks_self (CFC.abs X) (2 * j),
    show 2 * j / 2 = j by omega] at hsq
  have h_le := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (eigenvalues₀Ext_nonneg_of_posSemidef (posSemidef_abs X) j)] at h_le

/-- **Audeh–Kittaneh block singular-value inequality (zero-extended form)**: if `[[A, X], [Xᴴ, B]]`
is positive semidefinite, then `eigenvalues₀Ext (CFC.abs X) j ≤
eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) j` for every `j : ℕ`. -/
theorem PosSemidef.eigenvalues₀Ext_abs_le_fromBlocks_diag
    {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs X) j ≤ eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) j := by
  have h := PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag hM (two_mul j)
  have hD : (Matrix.fromBlocks A 0 0 B).PosSemidef :=
    posSemidef_fromBlocks_zero_local (posSemidef_fromBlocks_inl hM) (posSemidef_fromBlocks_inr hM)
  rwa [← sq, Real.sqrt_sq (eigenvalues₀Ext_nonneg_of_posSemidef hD j)] at h

/-- **Audeh–Kittaneh block singular-value inequality (`Fin` index form)**: if `[[A, X], [Xᴴ, B]]`
is positive semidefinite, then `(isHermitian_abs X).eigenvalues₀ j ≤
hD.eigenvalues₀ (Fin.castLE ... j)` for every `j : Fin (Fintype.card n)`. -/
theorem PosSemidef.eigenvalues₀_abs_le_fromBlocks_diag
    {A B X : Matrix n n 𝕜} (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef)
    (hD : (Matrix.fromBlocks A 0 0 B).IsHermitian) (j : Fin (Fintype.card n)) :
    (isHermitian_abs X).eigenvalues₀ j ≤
      hD.eigenvalues₀ (Fin.castLE (by simp [Fintype.card_sum]) j) := by
  have hjD : j.val < Fintype.card (n ⊕ n) := by
    have := j.isLt
    rw [Fintype.card_sum]
    omega
  change (isHermitian_abs X).eigenvalues₀ j ≤ hD.eigenvalues₀ ⟨j.val, hjD⟩
  rw [← eigenvalues₀Ext_eq_eigenvalues₀ (isHermitian_abs X) j.isLt,
    ← eigenvalues₀Ext_eq_eigenvalues₀ hD hjD]
  exact (PosSemidef.eigenvalues₀Ext_abs_le_fromBlocks_diag hM) j.val

/-- **Extended Bhatia–Kittaneh additive singular-value inequality**: for arbitrary matrices
`A, B : Matrix n n 𝕜` and `2 * j = k + l`,
`eigenvalues₀Ext (CFC.abs (A + B)) j ≤ Real.sqrt (eigenvalues₀Ext D k * eigenvalues₀Ext D l)`
where `D = Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)`. -/
theorem eigenvalues₀Ext_abs_add_le_sqrt_mul_fromBlocks_abs (A B : Matrix n n 𝕜)
    {j k l : ℕ} (hkl : 2 * j = k + l) :
    eigenvalues₀Ext (CFC.abs (A + B)) j ≤
      Real.sqrt (eigenvalues₀Ext
          (Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)) k *
        eigenvalues₀Ext
          (Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)) l) := by
  have hM :
      (Matrix.fromBlocks (CFC.abs Aᴴ + CFC.abs Bᴴ) (A + B) (A + B)ᴴ
        (CFC.abs A + CFC.abs B)).PosSemidef := by
    have hadd :
        Matrix.fromBlocks (CFC.abs Aᴴ + CFC.abs Bᴴ) (A + B) (A + B)ᴴ (CFC.abs A + CFC.abs B) =
          Matrix.fromBlocks (CFC.abs Aᴴ) A Aᴴ (CFC.abs A) +
            Matrix.fromBlocks (CFC.abs Bᴴ) B Bᴴ (CFC.abs B) := by
      rw [fromBlocks_add, conjTranspose_add]
    rw [hadd]
    exact (posSemidef_fromBlocks_abs_conjTranspose_abs A).add
      (posSemidef_fromBlocks_abs_conjTranspose_abs B)
  have h := (PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag hM) hkl
  rwa [eigenvalues₀Ext_fromBlocks_comm (CFC.abs Aᴴ + CFC.abs Bᴴ) (CFC.abs A + CFC.abs B) k,
    eigenvalues₀Ext_fromBlocks_comm (CFC.abs Aᴴ + CFC.abs Bᴴ) (CFC.abs A + CFC.abs B) l] at h

/-- **Bhatia–Kittaneh additive singular-value inequality**: for arbitrary matrices
`A, B : Matrix n n 𝕜` and any `j : ℕ`,
`eigenvalues₀Ext (CFC.abs (A + B)) j ≤
eigenvalues₀Ext (Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)) j`. -/
theorem eigenvalues₀Ext_abs_add_le_fromBlocks_abs (A B : Matrix n n 𝕜) (j : ℕ) :
    eigenvalues₀Ext (CFC.abs (A + B)) j ≤
      eigenvalues₀Ext
        (Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)) j := by
  have h := eigenvalues₀Ext_abs_add_le_sqrt_mul_fromBlocks_abs A B (j := j) (k := j) (l := j)
    (two_mul j)
  have hD : (Matrix.fromBlocks (CFC.abs A + CFC.abs B) 0 0 (CFC.abs Aᴴ + CFC.abs Bᴴ)).PosSemidef :=
    posSemidef_fromBlocks_zero_local ((posSemidef_abs A).add (posSemidef_abs B))
      ((posSemidef_abs Aᴴ).add (posSemidef_abs Bᴴ))
  rwa [← sq, Real.sqrt_sq (eigenvalues₀Ext_nonneg_of_posSemidef hD j)] at h

end BlockModulusAndAudehKittaneh

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Joint intended-domain non-vacuity witness for Section 3**: explicit non-diagonal,
non-commuting `Fin 2` matrices `A, B, X` with `[[A, X], [Xᴴ, B]] ≥ 0`, `A 0 1 ≠ 0`, `B 0 1 ≠ 0`,
`A * B ≠ B * A`, `X ≠ Xᴴ`, `X * Xᴴ ≠ Xᴴ * X`, and `A ≠ B`, together with non-diagonal contractions
`C` (non-Hermitian) and `Ch` (Hermitian), jointly witnessing the hypotheses and conclusions of all
Section 3 geometric-mean corollaries. -/
theorem exists_nondiagonal_noncommuting_section3_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 5 else if i = 1 ∧ j = 1 then 1 else 2
    let X : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else if i = 1 ∧ j = 0 then 3 else 1
    let C : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 1 1
    let Ch : Matrix (Fin 2) (Fin 2) 𝕜 := (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ (1 : 𝕜)
    let N₁ := TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) 1
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      A.PosSemidef ∧ B.PosSemidef ∧
      A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A * B ≠ B * A ∧ X ≠ Xᴴ ∧ X * Xᴴ ≠ Xᴴ * X ∧ A ≠ B ∧
      C 0 1 ≠ 0 ∧ C ≠ Cᴴ ∧ ‖C‖ ≤ 1 ∧
      Ch 0 1 ≠ 0 ∧ Ch.IsHermitian ∧ ‖Ch‖ ≤ 1 ∧
      eigenvalues₀Ext (CFC.abs (X + Xᴴ)) (0 + 1) ^ 2 ≤
        eigenvalues₀Ext (A + B) 0 * eigenvalues₀Ext (A + B) 1 ∧
      eigenvalues₀Ext (CFC.abs (X ⊙ Xᴴ)) (0 + 1) ^ 2 ≤
        eigenvalues₀Ext (A ⊙ B) 0 * eigenvalues₀Ext (A ⊙ B) 1 ∧
      eigenvalues₀Ext (CFC.abs (X - Xᴴ)) (0 + 1) ^ 2 ≤
        eigenvalues₀Ext (A + B) 0 * eigenvalues₀Ext (A + B) 1 ∧
      eigenvalues₀Ext (CFC.abs ((A * B) ⊙ (B * A))) 2 ≤ eigenvalues₀Ext ((A ^ 2) ⊙ (B ^ 2)) 1 ∧
      N₁ (CFC.abs (X + Xᴴ) ^ (1 / 2 : ℝ)).toEuclideanLin ≤
        N₁ ((A + B) ^ (1 / 2 : ℝ)).toEuclideanLin ∧
      N₁ (CFC.abs ((Aᴴ * B) ⊙ (Bᴴ * A)) ^ (1 / 2 : ℝ)).toEuclideanLin ≤
        N₁ (CFC.abs ((Aᴴ * A) ⊙ (Bᴴ * B)) ^ (1 / 2 : ℝ)).toEuclideanLin ∧
      eigenvalues₀Ext (CFC.abs (X ⊙ Xᴴ)) 2 ≤ diagSorted₀ (Xᴴ * X) 1 ∧
      eigenvalues₀Ext (CFC.abs (A ⊙ C)) 2 ≤ diagSorted₀ A 1 ∧
      eigenvalues₀Ext (A ⊙ Ch) 2 ≤ diagSorted₀ A 1 ∧
      IsWeaklyLogMajorizedBy (CFC.abs (X + Xᴴ)) (CFC.abs X + CFC.abs Xᴴ) ∧
      IsWeaklyLogMajorizedBy (CFC.abs (X ⊙ Xᴴ)) (CFC.abs X ⊙ CFC.abs Xᴴ) ∧
      (∃ V : Matrix (Fin 2) (Fin 2) 𝕜, V.IsSymmetry ∧
        CFC.abs (X ⊙ Xᴴ) ≤
          posSemidefGeometricMean (CFC.abs X ⊙ CFC.abs Xᴴ) (V * (CFC.abs X ⊙ CFC.abs Xᴴ) * V)) ∧
      (∃ U ∈ unitaryGroup (Fin 2 ⊕ Fin 2) 𝕜,
        Matrix.fromBlocks (CFC.abs Xᴴ) 0 0 (CFC.abs X) ≤
          posSemidefGeometricMean (Matrix.fromBlocks A 0 0 B)
            (U * Matrix.fromBlocks A 0 0 B * Uᴴ)) ∧
      (∃ W U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) 𝕜,
        W ∈ unitaryGroup (Fin 2 ⊕ Fin 2) 𝕜 ∧ U ∈ unitaryGroup (Fin 2 ⊕ Fin 2) 𝕜 ∧
          W * Matrix.fromBlocks (CFC.abs X) 0 0 (CFC.abs X) * Wᴴ ≤
            posSemidefGeometricMean (Matrix.fromBlocks A 0 0 B)
              (U * Matrix.fromBlocks A 0 0 B * Uᴴ)) ∧
      eigenvalues₀Ext (CFC.abs X) 1 ≤
        Real.sqrt (eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) 0 *
          eigenvalues₀Ext (Matrix.fromBlocks A 0 0 B) 2) ∧
      eigenvalues₀Ext (CFC.abs (X + B)) 1 ≤
        Real.sqrt (eigenvalues₀Ext
            (Matrix.fromBlocks (CFC.abs X + CFC.abs B) 0 0 (CFC.abs Xᴴ + CFC.abs Bᴴ)) 0 *
          eigenvalues₀Ext
            (Matrix.fromBlocks (CFC.abs X + CFC.abs B) 0 0 (CFC.abs Xᴴ + CFC.abs Bᴴ)) 2) := by
  intro A B X C Ch N₁
  let C₁ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if j.val ≤ i.val then 1 else 0
  let C₂ : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 2 else if i = j then 1 else 0
  let F : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) 𝕜 := Matrix.fromRows C₁ C₂
  have hA_fac : C₁ * C₁ᴴ = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB_fac : C₂ * C₂ᴴ = B := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₂, B, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat (starRingEnd 𝕜) 2]; norm_num
  have hX_fac : C₁ * C₂ᴴ = X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C₁, C₂, X, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat (starRingEnd 𝕜) 2]; norm_num
  have hXh_fac : C₂ * C₁ᴴ = Xᴴ := by
    rw [← hX_fac, conjTranspose_mul, conjTranspose_conjTranspose]
  have hFF : F * Fᴴ = Matrix.fromBlocks A X Xᴴ B := by
    rw [show F = Matrix.fromRows C₁ C₂ from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, hA_fac, hX_fac, hXh_fac, hB_fac]
  have hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef := hFF ▸ posSemidef_self_mul_conjTranspose F
  have hA : A.PosSemidef := posSemidef_fromBlocks_inl hM
  have hB : B.PosSemidef := posSemidef_fromBlocks_inr hM
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hcomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hXne : X ≠ Xᴴ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [X, conjTranspose_apply] at h01
  have hXnonnorm : X * Xᴴ ≠ Xᴴ * X := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [X, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hABne : A ≠ B := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
  have hC01 : C 0 1 ≠ 0 := by simp [C, Matrix.single]
  have hCne : C ≠ Cᴴ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [C, Matrix.single] at h01
  have hCn : ‖C‖ ≤ 1 := by
    have hCC : 1 - Cᴴ * C = diagonal ![1, (0 : 𝕜)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Matrix.single]
    have hle : Cᴴ * C ≤ 1 := by
      rw [Matrix.le_iff, hCC]
      exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
    have hsq : ‖C‖ * ‖C‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self]
      exact (posSemidef_conjTranspose_mul_self C).l2_opNorm_le_one_iff.mpr hle
    nlinarith [norm_nonneg C]
  have hCh01 : Ch 0 1 ≠ 0 := by
    simp [Ch, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hCh_herm : Ch.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ch, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hCh_psd : Ch.PosSemidef := by
    let v : Matrix (Fin 2) Unit 𝕜 := Matrix.of fun _ _ ↦ 1
    have hv : (1 / 2 : ℝ) • (v * vᴴ) = Ch := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ch, v, Matrix.mul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [← hv]
    exact (posSemidef_self_mul_conjTranspose v).smul (by norm_num)
  have hCh_n : ‖Ch‖ ≤ 1 := by
    let w : Matrix (Fin 2) Unit 𝕜 := Matrix.of fun i _ ↦ ![1, -1] i
    have hsub : 1 - Ch = (1 / 2 : ℝ) • (w * wᴴ) := by
      ext i j
      simp only [Ch, w, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        conjTranspose_apply, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply,
        RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, one_div]
      fin_cases i <;> fin_cases j <;>
        (dsimp; simp only [map_one, map_neg, map_inv₀, map_ofNat]; norm_num)
    have hle : Ch ≤ 1 := by
      rw [Matrix.le_iff, hsub]
      exact (posSemidef_self_mul_conjTranspose w).smul (by norm_num)
    exact hCh_psd.l2_opNorm_le_one_iff.mpr hle
  have halpha : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨hM, hA, hB, hA01, hB01, hcomm, hXne, hXnonnorm, hABne, hC01, hCne, hCn,
    hCh01, hCh_herm, hCh_n,
    (PosSemidef.eigenvalues₀Ext_abs_add_conjTranspose_sq_le hM) 0 1,
    (PosSemidef.eigenvalues₀Ext_abs_hadamard_conjTranspose_sq_le hM) 0 1,
    (PosSemidef.eigenvalues₀Ext_abs_sub_conjTranspose_sq_le hM) 0 1,
    PosSemidef.eigenvalues₀Ext_two_abs_mul_hadamard_mul_rev_le_one hA hB,
    (PosSemidef.seminorm_rpow_abs_add_conjTranspose_le hM) halpha N₁,
    seminorm_rpow_abs_conjTranspose_mul_hadamard_le A B halpha N₁,
    eigenvalues₀Ext_two_abs_hadamard_conjTranspose_le_diagSorted₀_one X,
    (PosSemidef.eigenvalues₀Ext_two_mul_abs_hadamard_le_diagSorted₀ hA) hCn 1,
    (PosSemidef.eigenvalues₀Ext_two_hadamard_le_diagSorted₀_one hA) hCh_herm hCh_n,
    isWeaklyLogMajorizedBy_abs_add_conjTranspose X,
    isWeaklyLogMajorizedBy_abs_hadamard_conjTranspose X,
    exists_isSymmetry_abs_hadamard_conjTranspose_le_posSemidefGeometricMean X,
    (PosSemidef.fromBlocks_abs_conjTranspose_abs_le_posSemidefGeometricMean hM),
    (PosSemidef.exists_unitary_conj_fromBlocks_abs_le_posSemidefGeometricMean hM),
    (PosSemidef.eigenvalues₀Ext_abs_le_sqrt_mul_fromBlocks_diag hM) (by norm_num : 2 * 1 = 0 + 2),
    eigenvalues₀Ext_abs_add_le_sqrt_mul_fromBlocks_abs X B (by norm_num : 2 * 1 = 0 + 2)⟩

end JointWitness

end Papers.arxiv_2307_02034
