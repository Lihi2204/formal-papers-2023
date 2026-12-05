module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Andrzej Sitarz,
   "Spectral interactions between strings in the Higgs background", arXiv:2304.14758v1,
   https://arxiv.org/abs/2304.14758, DOI: https://doi.org/10.1140/epjs/s11734-023-00832-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Matrix Square-Root Invariants and Effective Higgs Interaction Potential

This module formalizes the two-dimensional matrix square-root identities, Levinger reduction,
orientation trichotomy, volume cancellation, and worldsheet exchange symmetry governing the
effective Higgs interaction potential between two constant zweibeins `K` and `L` under standard
Lean axioms.

## Main declarations

* `det_mul_inv_ne_zero`, `posDef_transpose_mul_self_of_det_ne_zero`,
  `inv_eq_transpose_of_mem_orthogonalGroup`, and `exists_orthogonal_diag_transpose_mul_self`:
  positive-definiteness and orthogonal diagonalization of `Xᵀ * X` to
  `(diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]` with `0 < Λ₁`, `0 < Λ₂` whenever `X.det ≠ 0`.
* `orthogonal_mul_diag_mul_transpose_eq_sqrt`, `trace_diag_eq_trace_sqrt`,
  `inv_diag_eq_orthogonal_conj_invSqrt`, `transpose_W_mul_W_mul_inv_diag`,
  `trace_transpose_W_mul_W_mul_inv_diag_four_terms`, `transpose_mul_invSqrt`,
  `trace_transpose_mul_invSqrt`, and `trace_transpose_W_mul_W_mul_inv_diag`: polar-factor and
  trace identities for `W = S - X * S` in terms of `CFC.sqrt (Xᵀ * X)` and `Matrix.PosDef.invSqrt`.
* `trace_inv_fin_two`, `det_sqrt_transpose_mul_self`, `trace_invSqrt_transpose_mul_self`, and
  `trace_ratio_eq_inv_abs_det_sub_polar`: two-by-two inverse-trace reduction of
  `(Wᵀ * W * Λ⁻¹).trace / Λ.trace`.
* `trace_add_two_mul_sqrt_det_pos`, `sqrt_posDef_fin_two`, `trace_sqrt_posDef_fin_two`,
  `invSqrt_eq_sqrt_inv`, `invSqrt_posDef_fin_two`, `trace_mul_invSqrt_fin_two`,
  `trace_mul_invSqrt_div_trace_sqrt_fin_two`, `mul_inv_transpose_mul_self`,
  `trace_mul_inv_transpose_mul_self`, `sqrt_det_transpose_mul_self`, and
  `polar_trace_ratio_eq_sign`: Levinger closed-form formulas for `√Y`, `Y^{-1/2}`, and
  `(X * Y^{-1/2}).trace / (√Y).trace`, specialized to `Y = Xᵀ * X` via `1 + Real.sign X.det`.
* `v1InvariantFactor`, `interactionPotential`, `trace_ratio_eq_v1InvariantFactor`,
  `mul_inv_det_neg_iff`, `mul_inv_det_pos_iff`, `trace_mul_invSqrt_eq_zero_of_det_neg`,
  `v1InvariantFactor_of_det_neg`, `interactionPotential_of_det_neg`,
  `v1InvariantFactor_of_det_pos`, `v1InvariantFactor_of_det_pos_of_det_K_pos`,
  `volume_term_eq_inv_abs_det_add`, `interactionPotential_of_det_pos`,
  `interactionPotential_of_det_pos_of_det_K_pos`, `det_eq_half_trace_sq_sub_trace_sq`,
  `trace_transpose_mul_self_add_two_det`, `zweibein_ratio_swap_eq_inv`, `v1InvariantFactor_comm`,
  `interactionPotential_comm`, `zweibein_interaction_kernel_comm`, and
  `exists_nondiagonal_zweibeins_interactionPotential_ne_zero_and_eq_zero`: invariant factor of
  `V₁`, effective Higgs interaction potential `V_int`, opposite-orientation vanishing,
  same-orientation volume cancellation, Cayley–Hamilton determinant formula, `K ↔ L` symmetry, and
  non-diagonal frame witnesses.

## Source correspondence

* Section 2 (`sn-article.tex:175–182`, `\label{eq:lambda}`): positive eigenvalues and orthogonal
  diagonalization of `(K⁻¹)ᵀ * Lᵀ * L * K⁻¹ = (L * K⁻¹)ᵀ * (L * K⁻¹)`.
* Section 2 (`sn-article.tex:242–312`, `\label{eq:final}`, `\label{eq:2by2trace}`): reduction of
  `Tr(Wᵀ W Λ⁻¹) / Tr(Λ)` via `(Xᵀ X)^{1/2}`, `(Xᵀ X)^{-1/2}`, and the `2 × 2` inverse-trace
  identity.
* Section 2 (`sn-article.tex:314–343`): Levinger `2 × 2` square-root reduction and sign formula
  for `Tr(X (Xᵀ X)^{-1/2}) / Tr((Xᵀ X)^{1/2})`.
* Section 2 (`sn-article.tex:345–366`, `\label{eq:V1F}`): vanishing for `det(X) < 0`, cosmological
  volume cancellation against `\label{eq9}` for `det(X) > 0` leaving `V_int`, Cayley–Hamilton
  determinant formula, and `K ↔ L` (`X ↔ X⁻¹`) symmetry.
-/

public section

namespace Papers.arxiv_2304_14758

open Matrix
open scoped MatrixOrder

/-! ### Positive-definiteness and orthogonal diagonalization of `Xᵀ * X` -/

private lemma posSemidef_transpose_mul_self (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (Xᵀ * X).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X

private lemma det_ne_zero_of_posDef_transpose_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hY : (Xᵀ * X).PosDef) : X.det ≠ 0 := fun hX ↦ by
  have hpos := hY.det_pos
  rw [det_mul, det_transpose, hX, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma mul_inv_det_eq_div (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    (L * K⁻¹).det = L.det / K.det := by
  rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_mul_inv]

private lemma orthogonal_mul_transpose {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : S * Sᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hS

private lemma orthogonal_transpose_mul {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : Sᵀ * S = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp hS

/-- If two `2 × 2` real matrices `K` and `L` are nonsingular, then `L * K⁻¹` is nonsingular. -/
theorem det_mul_inv_ne_zero {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) : (L * K⁻¹).det ≠ 0 := by
  rw [mul_inv_det_eq_div]; exact div_ne_zero hL hK

/-- For any nonsingular `2 × 2` real matrix `X`, the Gram matrix `Xᵀ * X` is positive definite. -/
theorem posDef_transpose_mul_self_of_det_ne_zero {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.det ≠ 0) : (Xᵀ * X).PosDef :=
  (posSemidef_transpose_mul_self X).posDef_iff_det_ne_zero.mpr <| by
    rw [det_mul, det_transpose]; exact mul_ne_zero hX hX

/-- For any `2 × 2` real orthogonal matrix `S`, its nonsingular inverse equals `Sᵀ`. -/
theorem inv_eq_transpose_of_mem_orthogonalGroup {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : S⁻¹ = Sᵀ :=
  Matrix.inv_eq_left_inv (orthogonal_transpose_mul hS)

/-- Every nonsingular `2 × 2` real matrix `X` admits an orthogonal matrix `S` and positive scalars
`Λ₁, Λ₂ > 0` diagonalizing `Xᵀ * X` via
`Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]`. -/
theorem exists_orthogonal_diag_transpose_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.det ≠ 0) :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (Λ₁ Λ₂ : ℝ),
      S ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ 0 < Λ₁ ∧ 0 < Λ₂ ∧
        Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂] := by
  let hY := posDef_transpose_mul_self_of_det_ne_zero hX
  let U := hY.1.eigenvectorUnitary
  refine ⟨(U : Matrix (Fin 2) (Fin 2) ℝ),
    Real.sqrt (hY.1.eigenvalues 0), Real.sqrt (hY.1.eigenvalues 1),
    U.2, Real.sqrt_pos.mpr (hY.eigenvalues_pos 0), Real.sqrt_pos.mpr (hY.eigenvalues_pos 1), ?_⟩
  have hspec := hY.1.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at hspec
  rw [hspec, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; ext i; fin_cases i <;> simp [Real.mul_self_sqrt (hY.eigenvalues_pos _).le]

/-! ### Matrix square root and polar-trace identities -/

private lemma trace_orthogonal_conj {S M : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : (Sᵀ * M * S).trace = M.trace := by
  rw [trace_mul_cycle, orthogonal_mul_transpose hS, one_mul]

/-- If an orthogonal matrix `S` diagonalizes `Xᵀ * X` to `Λᵀ * Λ` with positive diagonal entries
`Λ = diagonal ![Λ₁, Λ₂]`, then `S * Λ * Sᵀ` equals `CFC.sqrt (Xᵀ * X)`. -/
theorem orthogonal_mul_diag_mul_transpose_eq_sqrt {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    S * diagonal ![Λ₁, Λ₂] * Sᵀ = CFC.sqrt (Xᵀ * X) := by
  set Λ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![Λ₁, Λ₂]
  have hΛpos : Λ.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> assumption
  have hpsd : (S * Λ * Sᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hΛpos.posSemidef.mul_mul_conjTranspose_same S
  have hsq : (S * Λ * Sᵀ) * (S * Λ * Sᵀ) = Xᵀ * X := calc
    (S * Λ * Sᵀ) * (S * Λ * Sᵀ) = S * Λ * (Sᵀ * S) * Λ * Sᵀ := by simp only [Matrix.mul_assoc]
    _ = S * (Λᵀ * Λ) * Sᵀ := by
      rw [orthogonal_transpose_mul hS, mul_one, show Λᵀ = Λ from diagonal_transpose _]
      simp only [Matrix.mul_assoc]
    _ = (S * Sᵀ) * (Xᵀ * X) * (S * Sᵀ) := by rw [← hdiag]; simp only [Matrix.mul_assoc]
    _ = Xᵀ * X := by rw [orthogonal_mul_transpose hS, one_mul, mul_one]
  exact (CFC.sqrt_unique hsq (nonneg_iff_posSemidef.mpr hpsd)).symm

/-- Orthogonal similarity invariance identifies `(diagonal ![Λ₁, Λ₂]).trace` with
`(CFC.sqrt (Xᵀ * X)).trace`. -/
theorem trace_diag_eq_trace_sqrt {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    (diagonal ![Λ₁, Λ₂]).trace = (CFC.sqrt (Xᵀ * X)).trace := by
  rw [← orthogonal_mul_diag_mul_transpose_eq_sqrt hS hΛ₁ hΛ₂ hdiag, trace_mul_cycle,
    orthogonal_transpose_mul hS, one_mul]

/-- The inverse of `diagonal ![Λ₁, Λ₂]` equals the orthogonal conjugation `Sᵀ * hY.invSqrt * S` of
the inverse square root of `Xᵀ * X`. -/
theorem inv_diag_eq_orthogonal_conj_invSqrt {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hY : (Xᵀ * X).PosDef) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    (diagonal ![Λ₁, Λ₂])⁻¹ = Sᵀ * hY.invSqrt * S := by
  have hΛ : diagonal ![Λ₁, Λ₂] = Sᵀ * CFC.sqrt (Xᵀ * X) * S := by
    rw [← orthogonal_mul_diag_mul_transpose_eq_sqrt hS hΛ₁ hΛ₂ hdiag]
    calc
      diagonal ![Λ₁, Λ₂] = (Sᵀ * S) * diagonal ![Λ₁, Λ₂] * (Sᵀ * S) := by
        rw [orthogonal_transpose_mul hS, one_mul, mul_one]
      _ = Sᵀ * (S * diagonal ![Λ₁, Λ₂] * Sᵀ) * S := by simp only [Matrix.mul_assoc]
  refine Matrix.inv_eq_right_inv ?_
  calc
    diagonal ![Λ₁, Λ₂] * (Sᵀ * hY.invSqrt * S)
        = Sᵀ * CFC.sqrt (Xᵀ * X) * (S * Sᵀ) * hY.invSqrt * S := by
            rw [hΛ]; simp only [Matrix.mul_assoc]
    _ = Sᵀ * (CFC.sqrt (Xᵀ * X) * hY.invSqrt) * S := by
            rw [orthogonal_mul_transpose hS, mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hY.sqrt_mul_invSqrt, mul_one, orthogonal_transpose_mul hS]

/-- Four-term expansion of `Wᵀ * W * Λ⁻¹` for `W = S - X * S` and `Λ = diagonal ![Λ₁, Λ₂]` in
terms of orthogonal conjugates of `(Xᵀ * X)^{-1/2}` and `(Xᵀ * X)^{1/2}`. -/
theorem transpose_W_mul_W_mul_inv_diag {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hY : (Xᵀ * X).PosDef) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    (S - X * S)ᵀ * (S - X * S) * (diagonal ![Λ₁, Λ₂])⁻¹ =
      Sᵀ * hY.invSqrt * S - Sᵀ * X * hY.invSqrt * S -
        Sᵀ * Xᵀ * hY.invSqrt * S + Sᵀ * CFC.sqrt (Xᵀ * X) * S := by
  have hWW : (S - X * S)ᵀ * (S - X * S) =
      1 - Sᵀ * X * S - Sᵀ * Xᵀ * S + Sᵀ * (Xᵀ * X) * S := by
    rw [transpose_sub, transpose_mul, sub_mul, mul_sub, mul_sub, orthogonal_transpose_mul hS]
    simp only [Matrix.mul_assoc, sub_eq_add_neg, neg_add_rev, neg_neg]; abel
  have hconj (M : Matrix (Fin 2) (Fin 2) ℝ) :
      (Sᵀ * M * S) * (Sᵀ * hY.invSqrt * S) = Sᵀ * (M * hY.invSqrt) * S := calc
    (Sᵀ * M * S) * (Sᵀ * hY.invSqrt * S) = Sᵀ * M * (S * Sᵀ) * hY.invSqrt * S := by
      simp only [Matrix.mul_assoc]
    _ = Sᵀ * (M * hY.invSqrt) * S := by
      rw [orthogonal_mul_transpose hS, mul_one]; simp only [Matrix.mul_assoc]
  have hsqrt : (Xᵀ * X) * hY.invSqrt = CFC.sqrt (Xᵀ * X) := calc
    (Xᵀ * X) * hY.invSqrt = CFC.sqrt (Xᵀ * X) * (CFC.sqrt (Xᵀ * X) * hY.invSqrt) := by
      rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self (Xᵀ * X) hY.posSemidef.nonneg]
    _ = CFC.sqrt (Xᵀ * X) := by rw [hY.sqrt_mul_invSqrt, mul_one]
  rw [hWW, inv_diag_eq_orthogonal_conj_invSqrt hY hS hΛ₁ hΛ₂ hdiag,
    add_mul, sub_mul, sub_mul, one_mul, hconj X, hconj Xᵀ, hconj (Xᵀ * X), hsqrt]
  simp only [Matrix.mul_assoc]

/-- Four-term trace decomposition of `(Wᵀ * W * Λ⁻¹).trace` for `W = S - X * S` and
`Λ = diagonal ![Λ₁, Λ₂]` after cancelling the orthogonal conjugation `Sᵀ * (·) * S`. -/
theorem trace_transpose_W_mul_W_mul_inv_diag_four_terms
    {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hY : (Xᵀ * X).PosDef) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    ((S - X * S)ᵀ * (S - X * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace =
      hY.invSqrt.trace - (X * hY.invSqrt).trace -
        (Xᵀ * hY.invSqrt).trace + (CFC.sqrt (Xᵀ * X)).trace := by
  rw [transpose_W_mul_W_mul_inv_diag hY hS hΛ₁ hΛ₂ hdiag, trace_add, trace_sub, trace_sub,
    show Sᵀ * X * hY.invSqrt * S = Sᵀ * (X * hY.invSqrt) * S by simp only [Matrix.mul_assoc],
    show Sᵀ * Xᵀ * hY.invSqrt * S = Sᵀ * (Xᵀ * hY.invSqrt) * S by simp only [Matrix.mul_assoc],
    trace_orthogonal_conj hS, trace_orthogonal_conj hS, trace_orthogonal_conj hS,
    trace_orthogonal_conj hS]

/-- Symmetry of `(Xᵀ * X)^{-1/2}` identifies `(X * hY.invSqrt)ᵀ` with `hY.invSqrt * Xᵀ`. -/
theorem transpose_mul_invSqrt {X : Matrix (Fin 2) (Fin 2) ℝ} (hY : (Xᵀ * X).PosDef) :
    (X * hY.invSqrt)ᵀ = hY.invSqrt * Xᵀ := by
  rw [transpose_mul, hY.isSymm_invSqrt.eq]

/-- Trace equality `(Xᵀ * hY.invSqrt).trace = (X * hY.invSqrt).trace`. -/
theorem trace_transpose_mul_invSqrt {X : Matrix (Fin 2) (Fin 2) ℝ} (hY : (Xᵀ * X).PosDef) :
    (Xᵀ * hY.invSqrt).trace = (X * hY.invSqrt).trace := by
  rw [trace_mul_comm, ← transpose_mul_invSqrt hY, trace_transpose]

/-- Three-term trace identity `(Wᵀ * W * Λ⁻¹).trace = Tr((Xᵀ X)^{-1/2}) - 2 Tr(X (Xᵀ X)^{-1/2}) +
Tr((Xᵀ X)^{1/2})` for `W = S - X * S` and `Λ = diagonal ![Λ₁, Λ₂]`. -/
theorem trace_transpose_W_mul_W_mul_inv_diag {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hY : (Xᵀ * X).PosDef) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    ((S - X * S)ᵀ * (S - X * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace =
      hY.invSqrt.trace - 2 * (X * hY.invSqrt).trace + (CFC.sqrt (Xᵀ * X)).trace := by
  rw [trace_transpose_W_mul_W_mul_inv_diag_four_terms hY hS hΛ₁ hΛ₂ hdiag,
    trace_transpose_mul_invSqrt hY]; ring

/-! ### Two-by-two inverse-trace identity and polar trace ratio -/

/-- For any nonsingular `2 × 2` real matrix `M`, the trace of `M⁻¹` equals `M.trace / M.det`. -/
theorem trace_inv_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0) :
    M⁻¹.trace = M.trace / M.det := by
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hM, one_smul]
  rw [hinv, adjugate_fin_two_eq_trace_smul_one_sub, trace_smul, trace_sub, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- The determinant of the positive-semidefinite square root `CFC.sqrt (Xᵀ * X)` is `|X.det|`. -/
theorem det_sqrt_transpose_mul_self (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (CFC.sqrt (Xᵀ * X)).det = |X.det| := by
  have hpsd : (CFC.sqrt (Xᵀ * X)).PosSemidef :=
    nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᵀ * X))
  have hsq : (CFC.sqrt (Xᵀ * X)).det * (CFC.sqrt (Xᵀ * X)).det = |X.det| * |X.det| := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self (Xᵀ * X) (posSemidef_transpose_mul_self X).nonneg,
      det_mul, det_transpose, abs_mul_abs_self]
  exact (mul_self_inj hpsd.det_nonneg (abs_nonneg X.det)).mp hsq

/-- For `2 × 2` real `X` with `Xᵀ * X` positive definite, `hY.invSqrt.trace` equals
`(CFC.sqrt (Xᵀ * X)).trace / |X.det|`. -/
theorem trace_invSqrt_transpose_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ} (hY : (Xᵀ * X).PosDef) :
    hY.invSqrt.trace = (CFC.sqrt (Xᵀ * X)).trace / |X.det| := by
  have hdet : (CFC.sqrt (Xᵀ * X)).det ≠ 0 := by
    rw [det_sqrt_transpose_mul_self]
    exact abs_ne_zero.mpr (det_ne_zero_of_posDef_transpose_mul_self hY)
  rw [hY.invSqrt_def, trace_inv_fin_two hdet, det_sqrt_transpose_mul_self]

/-- Ratio `(Wᵀ * W * Λ⁻¹).trace / Λ.trace` expressed as
`1 + |X.det|⁻¹ - 2 * (X * (Xᵀ * X)^{-1/2}).trace / ((Xᵀ * X)^{1/2}).trace`. -/
theorem trace_ratio_eq_inv_abs_det_sub_polar {X S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hY : (Xᵀ * X).PosDef) (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * (Xᵀ * X) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    ((S - X * S)ᵀ * (S - X * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace / (diagonal ![Λ₁, Λ₂]).trace =
      1 + |X.det|⁻¹ - 2 * (X * hY.invSqrt).trace / (CFC.sqrt (Xᵀ * X)).trace := by
  have htr_pos : 0 < (diagonal ![Λ₁, Λ₂]).trace := by
    rw [trace_fin_two]
    simp only [diagonal_apply_eq, cons_val_zero, cons_val_one, cons_val_fin_one]; linarith
  have htr_sqrt : (CFC.sqrt (Xᵀ * X)).trace ≠ 0 := by
    rw [← trace_diag_eq_trace_sqrt hS hΛ₁ hΛ₂ hdiag]; exact htr_pos.ne'
  have habs : |X.det| ≠ 0 := abs_ne_zero.mpr (det_ne_zero_of_posDef_transpose_mul_self hY)
  rw [trace_transpose_W_mul_W_mul_inv_diag hY hS hΛ₁ hΛ₂ hdiag,
    trace_diag_eq_trace_sqrt hS hΛ₁ hΛ₂ hdiag, trace_invSqrt_transpose_mul_self hY]
  field_simp; ring

/-! ### Levinger `2 × 2` square-root reduction -/

/-- For any positive-definite `2 × 2` real matrix `Y`, `Y.trace + 2 * Real.sqrt Y.det` is strictly
positive. -/
theorem trace_add_two_mul_sqrt_det_pos {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    0 < Y.trace + 2 * Real.sqrt Y.det := by
  linarith [hY.trace_pos, Real.sqrt_pos.mpr hY.det_pos]

/-- Levinger closed-form expression for `CFC.sqrt Y` of a positive-definite `2 × 2` real matrix. -/
theorem sqrt_posDef_fin_two {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    CFC.sqrt Y = (Real.sqrt (Y.trace + 2 * Real.sqrt Y.det))⁻¹ •
      (Y + Real.sqrt Y.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  simpa using hY.posSemidef.sqrt_fin_two

/-- Trace `(CFC.sqrt Y).trace = Real.sqrt (Y.trace + 2 * Real.sqrt Y.det)` for positive-definite
`2 × 2` real `Y`. -/
theorem trace_sqrt_posDef_fin_two {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y).trace = Real.sqrt (Y.trace + 2 * Real.sqrt Y.det) := by
  have hs : 0 < Y.trace + 2 * Real.sqrt Y.det := trace_add_two_mul_sqrt_det_pos hY
  rw [sqrt_posDef_fin_two hY, trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul]
  push_cast
  rw [show Y.trace + Real.sqrt Y.det * 2 = Y.trace + 2 * Real.sqrt Y.det by ring]
  nth_rw 2 [← Real.mul_self_sqrt hs.le]
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hs).ne' _

/-- Identification of `hY.invSqrt` with `CFC.sqrt Y⁻¹` for positive-definite `2 × 2` real `Y`. -/
theorem invSqrt_eq_sqrt_inv {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    hY.invSqrt = CFC.sqrt Y⁻¹ := by
  rw [hY.invSqrt_def, hY.posSemidef.inv_sqrt, nonsing_inv_eq_ringInverse]

/-- Levinger closed-form expression for the inverse square root `hY.invSqrt` of a positive-definite
`2 × 2` real matrix `Y`. -/
theorem invSqrt_posDef_fin_two {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef) :
    hY.invSqrt = (Real.sqrt (Y.trace + 2 * Real.sqrt Y.det))⁻¹ •
      (Real.sqrt Y.det • Y⁻¹ + (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  set s : ℝ := Y.trace + 2 * Real.sqrt Y.det
  have hs : 0 < s := trace_add_two_mul_sqrt_det_pos hY
  have hδ : 0 < Y.det := hY.det_pos
  have hYYinv : Y * Y⁻¹ = 1 := mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hδ.ne')
  have hadj : Y.det • Y⁻¹ = Y.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Y := by
    have hinv : Y⁻¹ = Y.det⁻¹ • Y.adjugate := Matrix.inv_eq_right_inv <| by
      rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
    rw [hinv, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, adjugate_fin_two_eq_trace_smul_one_sub]
  have hprod : CFC.sqrt Y * ((Real.sqrt s)⁻¹ • (Real.sqrt Y.det • Y⁻¹ + 1)) = 1 := by
    rw [sqrt_posDef_fin_two hY]
    change ((Real.sqrt s)⁻¹ • (Y + Real.sqrt Y.det • 1)) *
      ((Real.sqrt s)⁻¹ • (Real.sqrt Y.det • Y⁻¹ + 1)) = 1
    have hinner : (Y + Real.sqrt Y.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (Real.sqrt Y.det • Y⁻¹ + (1 : Matrix (Fin 2) (Fin 2) ℝ)) = s • 1 := calc
      _ = Real.sqrt Y.det • (Y * Y⁻¹) + Y +
            (Real.sqrt Y.det * Real.sqrt Y.det) • Y⁻¹ + Real.sqrt Y.det • 1 := by
          simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one,
            smul_smul]; abel
      _ = Real.sqrt Y.det • 1 + Y + (Y.trace • 1 - Y) + Real.sqrt Y.det • 1 := by
          rw [hYYinv, Real.mul_self_sqrt hδ.le, hadj]
      _ = s • 1 := by dsimp [s]; module
    rw [smul_mul_smul, hinner, smul_smul, ← mul_inv, Real.mul_self_sqrt hs.le,
      inv_mul_cancel₀ hs.ne', one_smul]
  calc
    hY.invSqrt = hY.invSqrt * (CFC.sqrt Y * ((Real.sqrt s)⁻¹ • (Real.sqrt Y.det • Y⁻¹ + 1))) := by
      rw [hprod, mul_one]
    _ = (Real.sqrt s)⁻¹ • (Real.sqrt Y.det • Y⁻¹ + 1) := by
      rw [← Matrix.mul_assoc, hY.invSqrt_mul_sqrt, one_mul]

/-- Closed-form formula for `(X * hY.invSqrt).trace` for any `2 × 2` real matrix `X` and
positive-definite `Y`. -/
theorem trace_mul_invSqrt_fin_two {Y : Matrix (Fin 2) (Fin 2) ℝ} (hY : Y.PosDef)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X * hY.invSqrt).trace =
      (Real.sqrt Y.det * (X * Y⁻¹).trace + X.trace) /
        Real.sqrt (Y.trace + 2 * Real.sqrt Y.det) := by
  rw [invSqrt_posDef_fin_two hY, Matrix.mul_smul, mul_add, Matrix.mul_smul, mul_one,
    trace_smul, trace_add, trace_smul, smul_eq_mul, smul_eq_mul, div_eq_inv_mul]

/-- Closed-form ratio `(X * hY.invSqrt).trace / (CFC.sqrt Y).trace` for any `2 × 2` real matrix `X`
and positive-definite `Y`. -/
theorem trace_mul_invSqrt_div_trace_sqrt_fin_two {Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hY : Y.PosDef) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (X * hY.invSqrt).trace / (CFC.sqrt Y).trace =
      (Real.sqrt Y.det * (X * Y⁻¹).trace + X.trace) / (Y.trace + 2 * Real.sqrt Y.det) := by
  rw [trace_mul_invSqrt_fin_two hY X, trace_sqrt_posDef_fin_two hY, div_div,
    Real.mul_self_sqrt (trace_add_two_mul_sqrt_det_pos hY).le]

/-- For nonsingular `X`, `X * (Xᵀ * X)⁻¹` simplifies to `(Xᵀ)⁻¹`. -/
theorem mul_inv_transpose_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.det ≠ 0) :
    X * (Xᵀ * X)⁻¹ = (Xᵀ)⁻¹ := by
  have hunit : IsUnit (Xᵀ * X).det := by
    rw [det_mul, det_transpose]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hX hX)
  exact (Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, mul_nonsing_inv (Xᵀ * X) hunit])).symm

/-- For nonsingular `2 × 2` real `X`, `(X * (Xᵀ * X)⁻¹).trace = X.trace / X.det`. -/
theorem trace_mul_inv_transpose_mul_self {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.det ≠ 0) :
    (X * (Xᵀ * X)⁻¹).trace = X.trace / X.det := by
  rw [mul_inv_transpose_mul_self hX, ← transpose_nonsing_inv, trace_transpose, trace_inv_fin_two hX]

/-- For any `2 × 2` real matrix `X`, `Real.sqrt (Xᵀ * X).det = |X.det|`. -/
theorem sqrt_det_transpose_mul_self (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (Xᵀ * X).det = |X.det| := by
  rw [det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

private lemma abs_div_self_eq_sign {r : ℝ} (hr : r ≠ 0) : |r| / r = Real.sign r := by
  rcases hr.lt_or_gt with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, neg_div, div_self hr]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_self hr]

/-- Polar trace ratio identity expressing `(X * (Xᵀ * X)^{-1/2}).trace / ((Xᵀ * X)^{1/2}).trace`
as `(1 + Real.sign X.det) * X.trace / ((Xᵀ * X).trace + 2 * |X.det|)`. -/
theorem polar_trace_ratio_eq_sign {X : Matrix (Fin 2) (Fin 2) ℝ} (hY : (Xᵀ * X).PosDef) :
    (X * hY.invSqrt).trace / (CFC.sqrt (Xᵀ * X)).trace =
      (1 + Real.sign X.det) * X.trace / ((Xᵀ * X).trace + 2 * |X.det|) := by
  have hX : X.det ≠ 0 := det_ne_zero_of_posDef_transpose_mul_self hY
  rw [trace_mul_invSqrt_div_trace_sqrt_fin_two hY X, sqrt_det_transpose_mul_self,
    trace_mul_inv_transpose_mul_self hX]
  congr 1
  rw [show |X.det| * (X.trace / X.det) + X.trace = (1 + |X.det| / X.det) * X.trace by ring,
    abs_div_self_eq_sign hX]

/-! ### Orientation trichotomy, volume cancellation, `V_int`, and `K ↔ L` symmetry -/

/-- Algebraic invariant factor of the two-sheet integral contribution `V₁` associated with
zweibeins `K, L : Matrix (Fin 2) (Fin 2) ℝ` and relative transition matrix `X = L * K⁻¹`. -/
noncomputable def v1InvariantFactor (K L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (1 + |(L * K⁻¹).det|⁻¹ -
    2 * (1 + Real.sign (L * K⁻¹).det) * (L * K⁻¹).trace /
      (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * |(L * K⁻¹).det|)) / |K.det|

/-- Unfolding equation for `v1InvariantFactor`. -/
theorem v1InvariantFactor_def (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    v1InvariantFactor K L =
      (1 + |(L * K⁻¹).det|⁻¹ -
        2 * (1 + Real.sign (L * K⁻¹).det) * (L * K⁻¹).trace /
          (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * |(L * K⁻¹).det|)) / |K.det| := by
  rfl

/-- Effective Higgs interaction potential `V_int` arising as the total `𝔟₂` spectral-action
contribution of the volume-proportional `-𝔟₀ 𝔞₀ 𝔟₀` term and the `V₁` integral term. -/
noncomputable def interactionPotential (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ) : ℂ :=
  -2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * ((|K.det|⁻¹ + |L.det|⁻¹ : ℝ) : ℂ) +
    2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * (v1InvariantFactor K L : ℂ)

/-- Unfolding equation for `interactionPotential`. -/
theorem interactionPotential_def (K L : Matrix (Fin 2) (Fin 2) ℝ) (Φ κ : ℂ) :
    interactionPotential K L Φ κ =
      -2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * ((|K.det|⁻¹ + |L.det|⁻¹ : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) * (v1InvariantFactor K L : ℂ) := by
  rfl

/-- Reduction of `(Wᵀ * W * Λ⁻¹).trace / (Λ.trace * |K.det|)` for `W = S - (L * K⁻¹) * S` to
`v1InvariantFactor K L`. -/
theorem trace_ratio_eq_v1InvariantFactor {K L S : Matrix (Fin 2) (Fin 2) ℝ} {Λ₁ Λ₂ : ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0)
    (hS : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ) (hΛ₁ : 0 < Λ₁) (hΛ₂ : 0 < Λ₂)
    (hdiag : Sᵀ * ((L * K⁻¹)ᵀ * (L * K⁻¹)) * S = (diagonal ![Λ₁, Λ₂])ᵀ * diagonal ![Λ₁, Λ₂]) :
    ((S - L * K⁻¹ * S)ᵀ * (S - L * K⁻¹ * S) * (diagonal ![Λ₁, Λ₂])⁻¹).trace /
      ((diagonal ![Λ₁, Λ₂]).trace * |K.det|) = v1InvariantFactor K L := by
  let hY := posDef_transpose_mul_self_of_det_ne_zero (det_mul_inv_ne_zero hK hL)
  rw [← div_div, trace_ratio_eq_inv_abs_det_sub_polar hY hS hΛ₁ hΛ₂ hdiag, v1InvariantFactor_def,
    mul_div_assoc (2 : ℝ), polar_trace_ratio_eq_sign hY]; ring

/-- Opposite worldsheet orientations satisfy `(L * K⁻¹).det < 0 ↔ K.det * L.det < 0`. -/
theorem mul_inv_det_neg_iff (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    (L * K⁻¹).det < 0 ↔ K.det * L.det < 0 := by
  rw [mul_inv_det_eq_div]
  rcases eq_or_ne K.det 0 with h0 | hK
  · simp [h0]
  · rw [show K.det * L.det = K.det ^ 2 * (L.det / K.det) by field_simp]
    constructor <;> intro h <;> nlinarith [sq_pos_of_ne_zero hK]

/-- Matching worldsheet orientations satisfy `0 < (L * K⁻¹).det ↔ 0 < K.det * L.det`. -/
theorem mul_inv_det_pos_iff (K L : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < (L * K⁻¹).det ↔ 0 < K.det * L.det := by
  rw [mul_inv_det_eq_div]
  rcases eq_or_ne K.det 0 with h0 | hK
  · simp [h0]
  · rw [show K.det * L.det = K.det ^ 2 * (L.det / K.det) by field_simp,
      mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hK)]

private lemma det_ne_zero_of_mul_inv_det_ne_zero {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (h : (L * K⁻¹).det ≠ 0) : K.det ≠ 0 ∧ L.det ≠ 0 := by
  rw [mul_inv_det_eq_div] at h
  exact ⟨fun h0 ↦ h (by simp [h0]), fun h0 ↦ h (by simp [h0])⟩

/-- For any orientation-reversing `2 × 2` real matrix `X` (`X.det < 0`), the polar trace
`(X * (Xᵀ * X)^{-1/2}).trace` vanishes identically. -/
theorem trace_mul_invSqrt_eq_zero_of_det_neg {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.det < 0) (hY : (Xᵀ * X).PosDef) : (X * hY.invSqrt).trace = 0 := by
  have htr_pos : 0 < (CFC.sqrt (Xᵀ * X)).trace := by
    rw [trace_sqrt_posDef_fin_two hY]
    exact Real.sqrt_pos.mpr (trace_add_two_mul_sqrt_det_pos hY)
  have hratio := polar_trace_ratio_eq_sign hY
  rw [Real.sign_of_neg hX, add_neg_cancel, zero_mul, zero_div, div_eq_zero_iff] at hratio
  exact hratio.resolve_right htr_pos.ne'

/-- When `(L * K⁻¹).det < 0`, `v1InvariantFactor K L` reduces to `|K.det|⁻¹ + |L.det|⁻¹`. -/
theorem v1InvariantFactor_of_det_neg {K L : Matrix (Fin 2) (Fin 2) ℝ} (hneg : (L * K⁻¹).det < 0) :
    v1InvariantFactor K L = |K.det|⁻¹ + |L.det|⁻¹ := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_ne_zero hneg.ne
  have habsK : |K.det| ≠ 0 := abs_ne_zero.mpr hK
  have habsL : |L.det| ≠ 0 := abs_ne_zero.mpr hL
  rw [v1InvariantFactor_def, Real.sign_of_neg hneg, add_neg_cancel, mul_zero, zero_mul, zero_div,
    sub_zero, mul_inv_det_eq_div, abs_div]
  field_simp

/-- When `(L * K⁻¹).det < 0` (opposite worldsheet orientations), `interactionPotential K L Φ κ`
vanishes identically. -/
theorem interactionPotential_of_det_neg {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hneg : (L * K⁻¹).det < 0) (Φ κ : ℂ) : interactionPotential K L Φ κ = 0 := by
  rw [interactionPotential_def, v1InvariantFactor_of_det_neg hneg]; ring

/-- When `0 < (L * K⁻¹).det`, `v1InvariantFactor K L` simplifies by `Real.sign (L * K⁻¹).det = 1`
and `|(L * K⁻¹).det| = (L * K⁻¹).det`. -/
theorem v1InvariantFactor_of_det_pos {K L : Matrix (Fin 2) (Fin 2) ℝ} (hpos : 0 < (L * K⁻¹).det) :
    v1InvariantFactor K L =
      (1 + (L * K⁻¹).det⁻¹ -
        4 * (L * K⁻¹).trace / (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) / |K.det| := by
  rw [v1InvariantFactor_def, Real.sign_of_pos hpos, abs_of_pos hpos]; ring

/-- Specialization of `v1InvariantFactor_of_det_pos` to positively oriented frames `0 < K.det`. -/
theorem v1InvariantFactor_of_det_pos_of_det_K_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) (hKpos : 0 < K.det) :
    v1InvariantFactor K L =
      (1 + (L * K⁻¹).det⁻¹ -
        4 * (L * K⁻¹).trace / (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) / K.det := by
  rw [v1InvariantFactor_of_det_pos hpos, abs_of_pos hKpos]

/-- Two-dimensional cosmological volume identity: whenever `0 < (L * K⁻¹).det`,
`(1 + (L * K⁻¹).det⁻¹) / |K.det| = |K.det|⁻¹ + |L.det|⁻¹`. -/
theorem volume_term_eq_inv_abs_det_add {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) : (1 + (L * K⁻¹).det⁻¹) / |K.det| = |K.det|⁻¹ + |L.det|⁻¹ := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_ne_zero hpos.ne'
  have habsK : |K.det| ≠ 0 := abs_ne_zero.mpr hK
  have habsL : |L.det| ≠ 0 := abs_ne_zero.mpr hL
  rw [show (L * K⁻¹).det = |L.det| / |K.det| by rw [← abs_of_pos hpos, mul_inv_det_eq_div, abs_div]]
  field_simp

/-- When `0 < (L * K⁻¹).det`, the cosmological volume terms `|K.det|⁻¹ + |L.det|⁻¹` cancel in
`interactionPotential`, leaving `-8 π κ |Φ|² Tr(X) / (|K.det| (Tr(Xᵀ X) + 2 det X))`. -/
theorem interactionPotential_of_det_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) (Φ κ : ℂ) :
    interactionPotential K L Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        (((L * K⁻¹).trace /
          (|K.det| * (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) : ℝ) : ℂ) := by
  have hv1 : v1InvariantFactor K L = (|K.det|⁻¹ + |L.det|⁻¹) -
      4 * (L * K⁻¹).trace /
        (|K.det| * (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) := by
    rw [v1InvariantFactor_of_det_pos hpos, sub_div, volume_term_eq_inv_abs_det_add hpos,
      div_div, mul_comm _ |K.det|]
  rw [interactionPotential_def, hv1]; push_cast; ring

/-- Specialization of `interactionPotential_of_det_pos` when `0 < K.det`. -/
theorem interactionPotential_of_det_pos_of_det_K_pos {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) (hKpos : 0 < K.det) (Φ κ : ℂ) :
    interactionPotential K L Φ κ =
      -8 * (Real.pi : ℂ) * κ * (Complex.normSq Φ : ℂ) *
        (((L * K⁻¹).trace /
          (K.det * (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) : ℝ) : ℂ) := by
  rw [interactionPotential_of_det_pos hpos, abs_of_pos hKpos]

/-- Two-by-two Cayley–Hamilton determinant formula: `X.det = (X.trace ^ 2 - (X ^ 2).trace) / 2`. -/
theorem det_eq_half_trace_sq_sub_trace_sq (X : Matrix (Fin 2) (Fin 2) ℝ) :
    X.det = (X.trace ^ 2 - (X ^ 2).trace) / 2 := by
  have h := congrArg Matrix.trace (sq_eq_trace_smul_sub_det_smul_one_fin_two X)
  rw [trace_sub, trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    ← sq] at h
  push_cast at h; linarith

/-- Rewriting `(Xᵀ * X).trace + 2 * X.det` in pure trace form via the `2 × 2` Cayley–Hamilton
identity. -/
theorem trace_transpose_mul_self_add_two_det (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (Xᵀ * X).trace + 2 * X.det = (Xᵀ * X).trace + X.trace ^ 2 - (X ^ 2).trace := by
  rw [det_eq_half_trace_sq_sub_trace_sq X]; ring

/-! ### Worldsheet exchange symmetry `K ↔ L` (`X ↔ X⁻¹`) -/

/-- Interchanging `K` and `L` invertibly replaces `X = L * K⁻¹` by `K * L⁻¹ = X⁻¹`. -/
theorem zweibein_ratio_swap_eq_inv {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) : K * L⁻¹ = (L * K⁻¹)⁻¹ := by
  have hunitK : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc
    (L * K⁻¹) * (K * L⁻¹) = L * (K⁻¹ * K) * L⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul K hunitK, mul_one, mul_nonsing_inv L hunitL]

private lemma trace_transpose_inv_mul_inv_fin_two {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.det ≠ 0) : ((X⁻¹)ᵀ * X⁻¹).trace = (Xᵀ * X).trace / X.det ^ 2 := by
  have hunitX : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hdetXXT : (X * Xᵀ).det ≠ 0 := by rw [det_mul, det_transpose]; exact mul_ne_zero hX hX
  have hinv : (X⁻¹)ᵀ * X⁻¹ = (X * Xᵀ)⁻¹ := (Matrix.inv_eq_right_inv <| calc
    (X * Xᵀ) * ((X⁻¹)ᵀ * X⁻¹) = X * (X⁻¹ * X)ᵀ * X⁻¹ := by
      rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [nonsing_inv_mul X hunitX, transpose_one, mul_one, mul_nonsing_inv X hunitX]).symm
  rw [hinv, trace_inv_fin_two hdetXXT, trace_mul_comm X Xᵀ, det_mul, det_transpose, sq]

private lemma one_add_sign_mul_self (r : ℝ) :
    (1 + Real.sign r) * r = (1 + Real.sign r) * |r| := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]; ring
  · simp
  · rw [abs_of_pos hpos]

/-- Worldsheet exchange symmetry `v1InvariantFactor K L = v1InvariantFactor L K` for nonsingular
`2 × 2` frames `K` and `L`. -/
theorem v1InvariantFactor_comm {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) : v1InvariantFactor K L = v1InvariantFactor L K := by
  set X : Matrix (Fin 2) (Fin 2) ℝ := L * K⁻¹
  have hX : X.det ≠ 0 := det_mul_inv_ne_zero hK hL
  have habsK : |K.det| ≠ 0 := abs_ne_zero.mpr hK
  have habsL : |L.det| ≠ 0 := abs_ne_zero.mpr hL
  have habsX : |X.det| ≠ 0 := abs_ne_zero.mpr hX
  have habsX_eq : |X.det| = |L.det| / |K.det| := by rw [mul_inv_det_eq_div K L, abs_div]
  have hinv_det : (X⁻¹).det = X.det⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hden_ne : (Xᵀ * X).trace + 2 * |X.det| ≠ 0 := by
    have h := trace_add_two_mul_sqrt_det_pos (posDef_transpose_mul_self_of_det_ne_zero hX)
    rw [sqrt_det_transpose_mul_self] at h; exact h.ne'
  rw [v1InvariantFactor_def K L, v1InvariantFactor_def L K]
  change (1 + |X.det|⁻¹ -
      2 * (1 + Real.sign X.det) * X.trace / ((Xᵀ * X).trace + 2 * |X.det|)) / |K.det| =
    (1 + |(K * L⁻¹).det|⁻¹ -
      2 * (1 + Real.sign (K * L⁻¹).det) * (K * L⁻¹).trace /
        (((K * L⁻¹)ᵀ * (K * L⁻¹)).trace + 2 * |(K * L⁻¹).det|)) / |L.det|
  rw [zweibein_ratio_swap_eq_inv hK hL, hinv_det, Real.sign_inv, abs_inv, inv_inv,
    trace_inv_fin_two hX, trace_transpose_inv_mul_inv_fin_two hX]
  have hden_inv : (Xᵀ * X).trace / X.det ^ 2 + 2 * |X.det|⁻¹ =
      ((Xᵀ * X).trace + 2 * |X.det|) / X.det ^ 2 := by
    rw [show X.det ^ 2 = |X.det| * |X.det| by rw [sq, abs_mul_abs_self]]; field_simp
  have hvol : (1 + |X.det|⁻¹) / |K.det| = (1 + |X.det|) / |L.det| := by
    rw [habsX_eq]; field_simp; ring
  have hpolar : 2 * (1 + Real.sign X.det) * (X.trace / X.det) /
      (((Xᵀ * X).trace + 2 * |X.det|) / X.det ^ 2) / |L.det| =
        2 * (1 + Real.sign X.det) * X.trace / ((Xᵀ * X).trace + 2 * |X.det|) / |K.det| := by
    have hstep : 2 * (1 + Real.sign X.det) * (X.trace / X.det) /
        (((Xᵀ * X).trace + 2 * |X.det|) / X.det ^ 2) =
          2 * ((1 + Real.sign X.det) * X.det) * X.trace / ((Xᵀ * X).trace + 2 * |X.det|) := by
      field_simp
    rw [hstep, one_add_sign_mul_self X.det, habsX_eq]; field_simp
  rw [hden_inv, sub_div, sub_div, hvol, hpolar]

/-- Worldsheet exchange symmetry `interactionPotential K L Φ κ = interactionPotential L K Φ κ`
for nonsingular `2 × 2` frames `K` and `L`. -/
theorem interactionPotential_comm {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.det ≠ 0) (hL : L.det ≠ 0) (Φ κ : ℂ) :
    interactionPotential K L Φ κ = interactionPotential L K Φ κ := by
  rw [interactionPotential_def, interactionPotential_def, v1InvariantFactor_comm hK hL,
    add_comm |K.det|⁻¹ |L.det|⁻¹]

/-- Explicit exchange symmetry of the rational interaction kernel under `K ↔ L` (`X ↔ X⁻¹`) in the
matching-orientation regime `0 < (L * K⁻¹).det`. -/
theorem zweibein_interaction_kernel_comm {K L : Matrix (Fin 2) (Fin 2) ℝ}
    (hpos : 0 < (L * K⁻¹).det) :
    (L * K⁻¹).trace / (|K.det| * (((L * K⁻¹)ᵀ * (L * K⁻¹)).trace + 2 * (L * K⁻¹).det)) =
      (K * L⁻¹).trace / (|L.det| * (((K * L⁻¹)ᵀ * (K * L⁻¹)).trace + 2 * (K * L⁻¹).det)) := by
  obtain ⟨hK, hL⟩ := det_ne_zero_of_mul_inv_det_ne_zero hpos.ne'
  have hpos' : 0 < (K * L⁻¹).det := by
    rw [zweibein_ratio_swap_eq_inv hK hL, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr hpos
  have h1 := v1InvariantFactor_of_det_pos hpos
  have h2 := v1InvariantFactor_of_det_pos hpos'
  rw [v1InvariantFactor_comm hK hL, sub_div, volume_term_eq_inv_abs_det_add hpos, div_div,
    mul_comm _ |K.det|] at h1
  rw [sub_div, volume_term_eq_inv_abs_det_add hpos', div_div, mul_comm _ |L.det|] at h2
  have heq := h1.symm.trans h2
  linear_combination -heq / 4

/-! ### Non-vacuity sanity checks on non-diagonal `2 × 2` frames -/

/-- Non-vacuity witness: there exist non-diagonal `2 × 2` real zweibeins `K` and `L` with
`0 < K.det`, `0 < L.det`, and `0 < (L * K⁻¹).det` for which `interactionPotential K L 1 1 ≠ 0`,
while reversing one sheet orientation yields `interactionPotential K L' 1 1 = 0`. -/
theorem exists_nondiagonal_zweibeins_interactionPotential_ne_zero_and_eq_zero :
    ∃ K L L' : Matrix (Fin 2) (Fin 2) ℝ,
      K 0 1 ≠ 0 ∧ 0 < K.det ∧ 0 < L.det ∧ 0 < (L * K⁻¹).det ∧
        interactionPotential K L 1 1 ≠ 0 ∧
        (L' * K⁻¹).det < 0 ∧ interactionPotential K L' 1 1 = 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 1]]
  let L' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-2, 1], ![0, 1]]
  have hKdet : K.det = 1 := by simp [K, det_fin_two]
  have hLdet : L.det = 2 := by simp [L, det_fin_two]
  have hL'det : L'.det = -2 := by simp [L', det_fin_two]
  have hLKpos : 0 < (L * K⁻¹).det := by rw [mul_inv_det_eq_div, hLdet, hKdet]; norm_num
  have hL'Kneg : (L' * K⁻¹).det < 0 := by rw [mul_inv_det_eq_div, hL'det, hKdet]; norm_num
  have hKpos : 0 < K.det := by linarith
  refine ⟨K, L, L', by simp [K], hKpos, by linarith, hLKpos, ?_, hL'Kneg,
    interactionPotential_of_det_neg hL'Kneg 1 1⟩
  rw [interactionPotential_of_det_pos_of_det_K_pos hLKpos hKpos 1 1]
  have hKinv : K⁻¹ = Matrix.of ![![(1 : ℝ), -1], ![0, 1]] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [K])
  have hX : L * K⁻¹ = Matrix.of ![![(2 : ℝ), -1], ![0, 1]] := by
    rw [hKinv]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply, Fin.sum_univ_two]
  have htrX : (L * K⁻¹).trace = 3 := by rw [hX, trace_fin_two]; norm_num
  have hdetX : (L * K⁻¹).det = 2 := by rw [mul_inv_det_eq_div, hLdet, hKdet]; norm_num
  have htrXTX : ((L * K⁻¹)ᵀ * (L * K⁻¹)).trace = 6 := by
    rw [hX, trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hKdet, htrX, htrXTX, hdetX, Complex.normSq_one]
  norm_num [Real.pi_ne_zero]

end Papers.arxiv_2304_14758
