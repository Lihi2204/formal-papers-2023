module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   "Limited memory gradient methods for unconstrained optimization", arXiv:2308.15145v1,
   https://arxiv.org/abs/2308.15145v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15145.SecantPerturbation
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Secant Lyapunov Equations and Rank-Deficient Solvers

Formalization of Sections 3.2 and 3.3 (`\label{sec:symsec}`,
`lmsd2.tex:639-767`) of Ferrandi and Hochstenbach: symmetric-constrained Frobenius least-squares
secant approximations via continuous-time Lyapunov equations, spectral enclosure bounds, and
rank-deficient Cholesky, pivoted QR, and SVD Lyapunov decompositions.

## Main declarations & source correspondence

Read against `lmsd2.tex` (`arXiv:2308.15145v1`):
- **Proposition 6 (`\label{prop:ls-sym}`, `\eqref{eq:lya}`, `lmsd2.tex:646-670`)**:
  `prop_ls_sym_B`, `prop_ls_sym_H`, `symmFrobeniusLeastSquares_m_one`,
  `symmFrobeniusLeastSquares_H_m_one`, `symmFrobeniusLeastSquares_residual_ge`,
  `symmFrobeniusLeastSquares_H_residual_ge`, `symmFrobeniusLeastSquares_residual_gap_witness`.
- **Proposition 7 (`lmsd2.tex:677-695`)**: `prop_lyapunov_yasuda_hirai`,
  `prop_lyapunov_eigenvalues_subset_hessian`, `prop_lyapunov_H_yasuda_hirai`,
  `prop_lyapunov_H_eigenvalues_subset`.
- **Cholesky & pivoted QR Lyapunov Gramians (`\eqref{eq:lmsd-lya}`, `lmsd2.tex:718-727`)**:
  `lmsd_lya_cholesky_gramians`, `lmsd_lya_pivoted_qr_gramians`.
- **SVD Lyapunov projection & `κ(Sᵀ * S)` (`\eqref{eq:lya-svd}`, `lmsd2.tex:730-742`)**:
  `svd_lyapunov_projected`, `lmsd_lya_svd_projected`, `l2CondNumber_transpose_mul_self`,
  `l2CondNumber_transpose_mul_self_of_compactSVD`,
  `l2CondNumber_transpose_mul_self_of_orderedThinSVD`.
- **Harmonic Cholesky Gramian & diagonal SVD solve (`lmsd2.tex:748-766`)**:
  `lmsd_h_lya_gramian`, `svd_lyapunov_diag_solve`, `svd_lyapunov_diag_solve_square`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_15145

open Matrix
open scoped MatrixOrder

/-! ### Internal Helpers -/

private lemma spectrum_real_eq_range_eigenvaluesInc {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hBH : B.IsHermitian) : spectrum ℝ B = Set.range hBH.eigenvaluesInc := by
  rw [hBH.spectrum_real_eq_range_eigenvalues]
  ext x; constructor
  · rintro ⟨i, rfl⟩
    exact ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm i).rev,
      by rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]; rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) k.rev, ?_⟩
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]

private lemma exists_eigenvector_eigenvaluesInc {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hBH : B.IsHermitian) (k : Fin (Fintype.card (Fin m))) :
    ∃ u : Fin m → ℝ, u ≠ 0 ∧ B *ᵥ u = (hBH.eigenvaluesInc k) • u := by
  set j : Fin m := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))) k.rev
  have hev : hBH.eigenvaluesInc k = hBH.eigenvalues j := by
    dsimp only [j]
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues,
      Equiv.symm_apply_apply]
  refine ⟨⇑(hBH.eigenvectorBasis j), fun h0 ↦ hBH.eigenvectorBasis.orthonormal.ne_zero j
    (WithLp.ofLp_injective 2 (by simpa using h0)), hev ▸ hBH.mulVec_eigenvectorBasis j⟩

private lemma injective_mulVec_of_col_zero_ne_zero {n : ℕ} {S : Matrix (Fin n) (Fin 1) ℝ}
    (hs : (fun i ↦ S i 0) ≠ 0) : Function.Injective S.mulVec := by
  intro u v huv
  have hsub : S *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hsmul : (u 0 - v 0) • (fun i ↦ S i 0) = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_comm] using congr_fun hsub i
  rcases smul_eq_zero.mp hsmul with h0 | hs0
  · ext k; fin_cases k; exact sub_eq_zero.mp h0
  · exact (hs hs0).elim

private lemma gram_mul_symmFrobeniusLeastSquares_add {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hM : (Sᵀ * S).PosDef) :
    (Sᵀ * S) * Matrix.symmFrobeniusLeastSquares S Y +
        Matrix.symmFrobeniusLeastSquares S Y * (Sᵀ * S) =
      (2 : ℝ) • Matrix.symmPart (Sᵀ * Y) := by
  rw [Matrix.symmFrobeniusLeastSquares_def]; exact hM.mul_lyapunovSolve_add _

private lemma posDef_transpose_mul_mul_of_eq {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    {A_plus : Matrix (Fin n) (Fin n) ℝ} (hS : Function.Injective S.mulVec)
    (hA : A_plus.PosDef) (hY : Y = A_plus * S) :
    (Sᵀ * Y).IsSymm ∧ (Sᵀ * Y).PosDef := by
  have hpd : (Sᵀ * Y).PosDef := by
    rw [hY, ← Matrix.mul_assoc]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_mul_same hA hS
  exact ⟨Matrix.isHermitian_iff_isSymm.mp hpd.isHermitian, hpd⟩

private lemma isUnit_cfcSqrt_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) := by
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit fun h0 ↦ ?_)
  have hpos := hA.det_pos
  rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma compactSVD_transpose_mul_self {n m r : ℕ} {S : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.CompactSVD n m r} (hD : D.IsCompactSVD S) :
    Sᵀ * S = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
  have hU_orth : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  rw [hD.2.2.2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc D.V * (Matrix.diagonal D.s * D.Uᵀ) * (D.U * Matrix.diagonal D.s * D.Vᵀ)
      = D.V * Matrix.diagonal D.s * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.V * Matrix.diagonal (fun k ↦ D.s k ^ 2) * D.Vᵀ := by
        rw [hU_orth, Matrix.mul_one, Matrix.mul_assoc D.V, Matrix.diagonal_mul_diagonal]
        simp only [sq]

private lemma compactSVD_submatrix_transpose_mul_self {n m r s : ℕ}
    {S : Matrix (Fin n) (Fin m) ℝ} {D : Matrix.CompactSVD n m r}
    (hD : D.IsCompactSVD S) (hs : s ≤ r) :
    let Sigma_S := Matrix.diagonal (D.s ∘ Fin.castLE hs)
    let U_S := D.U.submatrix id (Fin.castLE hs)
    let V_S := D.V.submatrix id (Fin.castLE hs)
    U_Sᵀ * S = Sigma_S * V_Sᵀ ∧ S * V_S = U_S * Sigma_S ∧
      V_Sᵀ * (Sᵀ * S) = Sigma_S ^ 2 * V_Sᵀ ∧ (Sᵀ * S) * V_S = V_S * Sigma_S ^ 2 := by
  intro Sigma_S U_S V_S
  have hSV_eq : S * V_S = U_S * Sigma_S := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Sigma_S, U_S, V_S,
      Matrix.diagonal_apply, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (hD.mulVec_col_V (Fin.castLE hs j)) i
  have hUS_eq : U_Sᵀ * S = Sigma_S * V_Sᵀ := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Sigma_S,
      U_S, V_S, Matrix.diagonal_apply, Function.comp_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (hD.transpose_mulVec_col_U (Fin.castLE hs j)) k
  have hVStS : V_Sᵀ * (Sᵀ * S) = Sigma_S ^ 2 * V_Sᵀ := by
    have hT := congrArg Matrix.transpose hSV_eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at hT
    rw [← Matrix.mul_assoc V_Sᵀ, hT, Matrix.mul_assoc Sigma_S, hUS_eq, ← Matrix.mul_assoc, ← sq]
  have hStSV : (Sᵀ * S) * V_S = V_S * Sigma_S ^ 2 := by
    have hT := congrArg Matrix.transpose hVStS
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, sq, Matrix.transpose_mul,
      Matrix.diagonal_transpose, ← sq] at hT
  exact ⟨hUS_eq, hSV_eq, hVStS, hStSV⟩

/-! ### 1. Proposition 6 & Symmetric Secant Least Squares (`lmsd2.tex:646-670`) -/

section Prop6Frobenius

open scoped Matrix.Norms.Frobenius

/-- **Proposition 6(i) and `\eqref{eq:lya}` (`\label{prop:ls-sym}`, `lmsd2.tex:649, 654-664`)**:
when `S.mulVec` is injective, `B₀ = Matrix.symmFrobeniusLeastSquares S Y` is symmetric, uniquely
minimizes `‖Y - S * B‖` over symmetric matrices `B`, uniquely solves the continuous-time Lyapunov
equation `(Sᵀ * S) * B + B * (Sᵀ * S) = 2 • symmPart (Sᵀ * Y)`, satisfies the symmetrized normal
equation `symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0`, and has exclusively real eigenvalues. -/
theorem prop_ls_sym_B {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) :
    let B₀ := Matrix.symmFrobeniusLeastSquares S Y
    B₀.IsSymm ∧
      (∀ B : Matrix (Fin m) (Fin m) ℝ, B.IsSymm →
        ‖Y - S * B₀‖ ≤ ‖Y - S * B‖ ∧ (‖Y - S * B‖ = ‖Y - S * B₀‖ ↔ B = B₀)) ∧
      (Sᵀ * S) * B₀ + B₀ * (Sᵀ * S) = (2 : ℝ) • Matrix.symmPart (Sᵀ * Y) ∧
      (∃! B : Matrix (Fin m) (Fin m) ℝ,
        (Sᵀ * S) * B + B * (Sᵀ * S) = (2 : ℝ) • Matrix.symmPart (Sᵀ * Y)) ∧
      Matrix.symmPart ((Sᵀ * S) * B₀ - Sᵀ * Y) = 0 ∧
      (∀ B : Matrix (Fin m) (Fin m) ℝ, B.IsSymm →
        (Matrix.symmPart ((Sᵀ * S) * B - Sᵀ * Y) = 0 ↔
          (Sᵀ * S) * B + B * (Sᵀ * S) = (2 : ℝ) • Matrix.symmPart (Sᵀ * Y))) ∧
      (∃ hBH : B₀.IsHermitian, spectrum ℝ B₀ = Set.range hBH.eigenvaluesInc) := by
  intro B₀
  obtain ⟨hBsym, hstat, hmin⟩ := Matrix.isStrictMin_symmFrobeniusLeastSquares hS Y
  have hM : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hBH : B₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hBsym
  exact ⟨hBsym, hmin, gram_mul_symmFrobeniusLeastSquares_add hM,
    hM.existsUnique_lyapunov _, hstat,
    fun _ hB ↦ Matrix.symmPart_gram_mul_sub_eq_zero_iff S Y hB,
    ⟨hBH, spectrum_real_eq_range_eigenvaluesInc hBH⟩⟩

/-- **Proposition 6(ii) (`\label{prop:ls-sym}`, `lmsd2.tex:650, 664`)**: when `Y.mulVec` is
injective, `H₀ = Matrix.symmFrobeniusLeastSquares Y S` is symmetric, uniquely minimizes
`‖Y * H - S‖` over symmetric matrices `H`, uniquely solves the continuous-time Lyapunov equation
`(Yᵀ * Y) * H + H * (Yᵀ * Y) = 2 • symmPart (Yᵀ * S)`, satisfies
`symmPart ((Yᵀ * Y) * H₀ - Yᵀ * S) = 0`, and has exclusively real eigenvalues. -/
theorem prop_ls_sym_H {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hY : Function.Injective Y.mulVec) :
    let H₀ := Matrix.symmFrobeniusLeastSquares Y S
    H₀.IsSymm ∧
      (∀ H : Matrix (Fin m) (Fin m) ℝ, H.IsSymm →
        ‖Y * H₀ - S‖ ≤ ‖Y * H - S‖ ∧ (‖Y * H - S‖ = ‖Y * H₀ - S‖ ↔ H = H₀)) ∧
      (Yᵀ * Y) * H₀ + H₀ * (Yᵀ * Y) = (2 : ℝ) • Matrix.symmPart (Yᵀ * S) ∧
      (∃! H : Matrix (Fin m) (Fin m) ℝ,
        (Yᵀ * Y) * H + H * (Yᵀ * Y) = (2 : ℝ) • Matrix.symmPart (Yᵀ * S)) ∧
      Matrix.symmPart ((Yᵀ * Y) * H₀ - Yᵀ * S) = 0 ∧
      (∀ H : Matrix (Fin m) (Fin m) ℝ, H.IsSymm →
        (Matrix.symmPart ((Yᵀ * Y) * H - Yᵀ * S) = 0 ↔
          (Yᵀ * Y) * H + H * (Yᵀ * Y) = (2 : ℝ) • Matrix.symmPart (Yᵀ * S))) ∧
      (∃ hHH : H₀.IsHermitian, spectrum ℝ H₀ = Set.range hHH.eigenvaluesInc) := by
  intro H₀
  obtain ⟨hHsym, hstat, hmin⟩ := Matrix.isStrictMin_symmFrobeniusLeastSquares hY S
  have hM : (Yᵀ * Y).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Y hY
  have hlyap := gram_mul_symmFrobeniusLeastSquares_add (Y := S) hM
  have hHH : H₀.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hHsym
  refine ⟨hHsym, fun H hH ↦ ?_, hlyap, hM.existsUnique_lyapunov _, hstat,
    fun _ hH ↦ Matrix.symmPart_gram_mul_sub_eq_zero_iff Y S hH,
    ⟨hHH, spectrum_real_eq_range_eigenvaluesInc hHH⟩⟩
  simpa only [norm_sub_rev (Y * H₀) S, norm_sub_rev (Y * H) S] using hmin H hH

end Prop6Frobenius

/-- Memory-less reduction `m = 1` of Proposition 6(i) (`lmsd2.tex:667`): when column `0` of `S`
is nonzero, `Matrix.symmFrobeniusLeastSquares S Y 0 0` equals the BB1 inverse stepsize
`secantBB1Inv (fun i ↦ S i 0) (fun i ↦ Y i 0)`. -/
theorem symmFrobeniusLeastSquares_m_one {n : ℕ} {S Y : Matrix (Fin n) (Fin 1) ℝ}
    (hs : (fun i ↦ S i 0) ≠ 0) :
    Matrix.symmFrobeniusLeastSquares S Y 0 0 =
      secantBB1Inv (fun i ↦ S i 0) (fun i ↦ Y i 0) := by
  have hM : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S (injective_mulVec_of_col_zero_ne_zero hs)
  have h00 := congr_fun (congr_fun (gram_mul_symmFrobeniusLeastSquares_add (Y := Y) hM) 0) 0
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul, Matrix.symmPart_apply] at h00
  have hss : (fun i ↦ S i 0) ⬝ᵥ (fun i ↦ S i 0) ≠ 0 := fun h0 ↦ hs <| funext fun i ↦
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_self_nonneg (S j 0)).mp h0 i (Finset.mem_univ i))
  have hss_eq : (∑ x : Fin n, S x 0 * S x 0) = (fun i ↦ S i 0) ⬝ᵥ (fun i ↦ S i 0) := rfl
  have hsy_eq : (∑ x : Fin n, S x 0 * Y x 0) = (fun i ↦ S i 0) ⬝ᵥ (fun i ↦ Y i 0) := rfl
  rw [hss_eq, hsy_eq] at h00
  rw [secantBB1Inv_apply]
  exact eq_div_of_mul_eq hss (by linarith)

/-- Memory-less reduction `m = 1` of Proposition 6(ii) (`lmsd2.tex:667`): when column `0` of `Y`
is nonzero, `Matrix.symmFrobeniusLeastSquares Y S 0 0` equals the BB2 stepsize
`secantBB2Step (fun i ↦ S i 0) (fun i ↦ Y i 0)`. -/
theorem symmFrobeniusLeastSquares_H_m_one {n : ℕ} {S Y : Matrix (Fin n) (Fin 1) ℝ}
    (hy : (fun i ↦ Y i 0) ≠ 0) :
    Matrix.symmFrobeniusLeastSquares Y S 0 0 =
      secantBB2Step (fun i ↦ S i 0) (fun i ↦ Y i 0) := by
  rw [symmFrobeniusLeastSquares_m_one hy, secantBB1Inv_apply, secantBB2Step_apply]

section FrobeniusRes

open scoped Matrix.Norms.Frobenius

/-- Residual comparison (`lmsd2.tex:669`): the symmetric least-squares matrix
`Matrix.symmFrobeniusLeastSquares S Y` has Frobenius residual at least as large as the
unconstrained solution `S.pinv * Y`. -/
theorem symmFrobeniusLeastSquares_residual_ge {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ} :
    ‖Y - S * (S.pinv * Y)‖ ≤ ‖Y - S * Matrix.symmFrobeniusLeastSquares S Y‖ := by
  rw [norm_sub_rev Y (S * (S.pinv * Y)), norm_sub_rev Y (S * Matrix.symmFrobeniusLeastSquares S Y)]
  exact Matrix.isFrobeniusLeastSquares_pinv_mul S Y (Matrix.symmFrobeniusLeastSquares S Y)

/-- Dual residual comparison (`lmsd2.tex:669`): `Matrix.symmFrobeniusLeastSquares Y S` has
Frobenius residual at least as large as `Y.pinv * S`. -/
theorem symmFrobeniusLeastSquares_H_residual_ge {n m : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ} :
    ‖S - Y * (Y.pinv * S)‖ ≤ ‖S - Y * Matrix.symmFrobeniusLeastSquares Y S‖ := by
  rw [norm_sub_rev S (Y * (Y.pinv * S)), norm_sub_rev S (Y * Matrix.symmFrobeniusLeastSquares Y S)]
  exact Matrix.isFrobeniusLeastSquares_pinv_mul Y S (Matrix.symmFrobeniusLeastSquares Y S)

/-- Concrete `2 × 2` strict residual gap between unconstrained and symmetric Frobenius least
squares (`lmsd2.tex:669`), exposing `Matrix.fin_two_symmFrobeniusLeastSquares_gap_witness`. -/
theorem symmFrobeniusLeastSquares_residual_gap_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (3 : ℝ) else 0
    Function.Injective S.mulVec ∧ ¬ (Sᵀ * Y).IsSymm ∧
      S.pinv * Y = Y ∧
      ‖Y - S * (S.pinv * Y)‖ = 0 ∧
      Matrix.symmFrobeniusLeastSquares S Y =
        (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (3 / 5 : ℝ) else 0) ∧
      ‖Y - S * Matrix.symmFrobeniusLeastSquares S Y‖ ^ 2 = (36 / 5 : ℝ) ∧
      ‖Y - S * (S.pinv * Y)‖ <
        ‖Y - S * Matrix.symmFrobeniusLeastSquares S Y‖ := by
  intro S Y
  have hS : Function.Injective S.mulVec := by
    intro u v huv
    ext i
    have hi := congr_fun huv i
    fin_cases i <;>
      simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi ⊢ <;> linarith
  have hnsym : ¬ (Sᵀ * Y).IsSymm := by
    intro h
    have h01 := congr_fun (congr_fun h.eq 0) 1
    simp [S, Y, Matrix.mul_apply] at h01
  have hSY : S * Y = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Y, Matrix.mul_apply]
  have hpinvS : S.pinv * S = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hS, Matrix.mul_assoc]
    have hM : (Sᴴ * S).PosDef := Matrix.PosDef.conjTranspose_mul_self S hS
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)
  have hpinv : S.pinv * Y = Y := by
    calc
      S.pinv * Y = S.pinv * (S * Y) := by rw [hSY]
      _ = (S.pinv * S) * Y := (Matrix.mul_assoc _ _ _).symm
      _ = Y := by rw [hpinvS, Matrix.one_mul]
  have hres0 : ‖Y - S * (S.pinv * Y)‖ = 0 := by
    rw [hpinv, hSY, sub_self, norm_zero]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (3 / 5 : ℝ) else 0
  have hM : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hlyap : (Sᵀ * S) * B₀ + B₀ * (Sᵀ * S) = (2 : ℝ) • Matrix.symmPart (Sᵀ * Y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Y, B₀, Matrix.symmPart_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB0 : Matrix.symmFrobeniusLeastSquares S Y = B₀ := by
    rw [Matrix.symmFrobeniusLeastSquares_def]
    exact hM.lyapunovSolve_eq_of_eq hlyap
  have hres_sq : ‖Y - S * Matrix.symmFrobeniusLeastSquares S Y‖ ^ 2 = (36 / 5 : ℝ) := by
    rw [hB0, ← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Fin.sum_univ_two, S, Y, B₀, Matrix.diagonal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hgap : ‖Y - S * (S.pinv * Y)‖ < ‖Y - S * Matrix.symmFrobeniusLeastSquares S Y‖ := by
    rw [hres0]
    nlinarith [norm_nonneg (Y - S * Matrix.symmFrobeniusLeastSquares S Y)]
  exact ⟨hS, hnsym, hpinv, hres0, hB0, hres_sq, hgap⟩

end FrobeniusRes

/-! ### 2. Proposition 7 — Yasuda–Hirai Spectral Enclosure (`lmsd2.tex:677-695`) -/

/-- **Proposition 7, part 1 (`lmsd2.tex:677-682`)**: if `S.mulVec` is injective and
`symmPart (Sᵀ * Y)` is positive definite, then `B₀ = Matrix.symmFrobeniusLeastSquares S Y` is
positive definite and its extreme eigenvalue interval `[λ₁(B₀), λₘ(B₀)]` is contained in the
spectral interval `[sInf, sSup]` of `(Sᵀ * S)⁻¹ * symmPart (Sᵀ * Y)`. -/
theorem prop_lyapunov_yasuda_hirai {n m : ℕ} [NeZero m] {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hS : Function.Injective S.mulVec) (hW : (Matrix.symmPart (Sᵀ * Y)).PosDef) :
    let B₀ := Matrix.symmFrobeniusLeastSquares S Y
    B₀.PosDef ∧
      ∃ hBH : B₀.IsHermitian,
        IsLeast (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y)))
          (sInf (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y)))) ∧
        IsGreatest (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y)))
          (sSup (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y)))) ∧
        Set.Icc (hBH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
            (hBH.eigenvaluesInc ⟨Fintype.card (Fin m) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ⊆
          Set.Icc (sInf (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y))))
            (sSup (spectrum ℝ ((Sᵀ * S)⁻¹ * Matrix.symmPart (Sᵀ * Y)))) := by
  intro B₀
  have hM : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hlyap := gram_mul_symmFrobeniusLeastSquares_add (Y := Y) hM
  have hBpd : B₀.PosDef := Matrix.posDef_of_lyapunov_posDef hM hW hlyap
  have hBH : B₀.IsHermitian := hBpd.isHermitian
  obtain ⟨hleast, hgreat, -, hsub⟩ := Matrix.eigenvaluesInc_mem_Icc_sInf_sSup_spectrum_inv_mul hM
    (Matrix.isSymm_symmPart _) (Matrix.isHermitian_iff_isSymm.mp hBH) hBH hlyap
  exact ⟨hBpd, hBH, hleast, hgreat, hsub⟩

/-- **Proposition 7, part 2 (`lmsd2.tex:683, 692`)**: if `S.mulVec` is injective, `A_plus` is
symmetric positive definite, and `Y = A_plus * S`, then `B₀ = Matrix.symmFrobeniusLeastSquares S Y`
is positive definite and `[λ₁(B₀), λₘ(B₀)] ⊆ [λ₁(A_plus), λₙ(A_plus)]`. -/
theorem prop_lyapunov_eigenvalues_subset_hessian {n m : ℕ} [NeZero n] [NeZero m]
    {S Y : Matrix (Fin n) (Fin m) ℝ} {A_plus : Matrix (Fin n) (Fin n) ℝ}
    (hS : Function.Injective S.mulVec) (hA : A_plus.PosDef) (hY : Y = A_plus * S) :
    let B₀ := Matrix.symmFrobeniusLeastSquares S Y
    B₀.PosDef ∧
      ∃ hBH : B₀.IsHermitian,
        Set.Icc (hBH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
            (hBH.eigenvaluesInc ⟨Fintype.card (Fin m) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ⊆
          Set.Icc (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
            (hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  intro B₀
  obtain ⟨hSYsym, hSYpd⟩ := posDef_transpose_mul_mul_of_eq hS hA hY
  have hW : (Matrix.symmPart (Sᵀ * Y)).PosDef := by rwa [Matrix.symmPart_eq_self_of_isSymm hSYsym]
  have hM : (Sᵀ * S).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self S hS
  have hlyap := gram_mul_symmFrobeniusLeastSquares_add (Y := Y) hM
  have hBpd : B₀.PosDef := Matrix.posDef_of_lyapunov_posDef hM hW hlyap
  have hBH : B₀.IsHermitian := hBpd.isHermitian
  have heig : ∀ k : Fin (Fintype.card (Fin m)), hBH.eigenvaluesInc k ∈
      Set.Icc (hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
        (hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := fun k ↦ by
    obtain ⟨u, hu, heig⟩ := exists_eigenvector_eigenvaluesInc hBH k
    have hdiv := (Matrix.eigenpair_lyapunov_eq_div hM
      (Matrix.isHermitian_iff_isSymm.mp hBH) hlyap hu heig).2
    have hSu : S *ᵥ u ≠ 0 := fun h0 ↦ hu (hS (by rw [h0, Matrix.mulVec_zero]))
    have hnum : u ⬝ᵥ (Matrix.symmPart (Sᵀ * Y) *ᵥ u) = (S *ᵥ u) ⬝ᵥ (A_plus *ᵥ (S *ᵥ u)) := by
      rw [Matrix.symmPart_eq_self_of_isSymm hSYsym, hY, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    have hden : u ⬝ᵥ ((Sᵀ * S) *ᵥ u) = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [hdiv, hnum, hden, ← Matrix.rayleighQuotient_def]
    exact ⟨hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hSu,
      hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hSu⟩
  exact ⟨hBpd, hBH, fun _ hx ↦ ⟨(heig ⟨0, Fintype.card_pos⟩).1.trans hx.1,
    hx.2.trans (heig ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).2⟩⟩

/-- **Dual Proposition 7, part 1 (`lmsd2.tex:695`)**: if `Y.mulVec` is injective and
`symmPart (Yᵀ * S)` is positive definite, then `H₀ = Matrix.symmFrobeniusLeastSquares Y S` is
positive definite and `[λ₁(H₀), λₘ(H₀)]` is contained in `[sInf, sSup]` of
`spectrum ℝ ((Yᵀ * Y)⁻¹ * symmPart (Yᵀ * S))`. -/
theorem prop_lyapunov_H_yasuda_hirai {n m : ℕ} [NeZero m] {S Y : Matrix (Fin n) (Fin m) ℝ}
    (hY : Function.Injective Y.mulVec) (hW : (Matrix.symmPart (Yᵀ * S)).PosDef) :
    let H₀ := Matrix.symmFrobeniusLeastSquares Y S
    H₀.PosDef ∧
      ∃ hHH : H₀.IsHermitian,
        IsLeast (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S)))
          (sInf (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S)))) ∧
        IsGreatest (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S)))
          (sSup (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S)))) ∧
        Set.Icc (hHH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
            (hHH.eigenvaluesInc ⟨Fintype.card (Fin m) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ⊆
          Set.Icc (sInf (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S))))
            (sSup (spectrum ℝ ((Yᵀ * Y)⁻¹ * Matrix.symmPart (Yᵀ * S)))) :=
  prop_lyapunov_yasuda_hirai hY hW

/-- **Dual Proposition 7, part 2 (`lmsd2.tex:695`)**: if `S.mulVec` is injective, `A_plus` is
symmetric positive definite, and `Y = A_plus * S`, then `Y.mulVec` is injective,
`H₀ = Matrix.symmFrobeniusLeastSquares Y S` is positive definite, and
`[λ₁(H₀), λₘ(H₀)] ⊆ [(λₙ(A_plus))⁻¹, (λ₁(A_plus))⁻¹]`. -/
theorem prop_lyapunov_H_eigenvalues_subset {n m : ℕ} [NeZero n] [NeZero m]
    {S Y : Matrix (Fin n) (Fin m) ℝ} {A_plus : Matrix (Fin n) (Fin n) ℝ}
    (hS : Function.Injective S.mulVec) (hA : A_plus.PosDef) (hY : Y = A_plus * S) :
    let H₀ := Matrix.symmFrobeniusLeastSquares Y S
    Function.Injective Y.mulVec ∧ H₀.PosDef ∧
      ∃ hHH : H₀.IsHermitian,
        Set.Icc (hHH.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
            (hHH.eigenvaluesInc ⟨Fintype.card (Fin m) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ⊆
          Set.Icc
            ((hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
              Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
            ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := by
  intro H₀
  have hYinj : Function.Injective Y.mulVec := fun _ _ huv ↦
    hS (hA.mulVec_injective (by simpa only [hY, ← Matrix.mulVec_mulVec] using huv))
  obtain ⟨hSYsym, hSYpd⟩ := posDef_transpose_mul_mul_of_eq hS hA hY
  have hSY_eq : Yᵀ * S = Sᵀ * Y := by
    have hT := hSYsym.eq; rwa [Matrix.transpose_mul, Matrix.transpose_transpose] at hT
  have hYSsym : (Yᵀ * S).IsSymm := hSY_eq.symm ▸ hSYsym
  have hW : (Matrix.symmPart (Yᵀ * S)).PosDef := by
    rwa [Matrix.symmPart_eq_self_of_isSymm hYSsym, hSY_eq]
  have hM : (Yᵀ * Y).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self Y hYinj
  have hlyap := gram_mul_symmFrobeniusLeastSquares_add (Y := S) hM
  have hHpd : H₀.PosDef := Matrix.posDef_of_lyapunov_posDef hM hW hlyap
  have hHH : H₀.IsHermitian := hHpd.isHermitian
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A_plus
  have hR_sym : R.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A_plus)).isHermitian
  have hRR : R * R = A_plus := CFC.sqrt_mul_sqrt_self A_plus hA.posSemidef.nonneg
  have hlam0_pos : 0 < hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩ := by
    obtain ⟨w, hw, heigw⟩ := exists_eigenvector_eigenvaluesInc hA.isHermitian ⟨0, Fintype.card_pos⟩
    have hpos := hA.dotProduct_mulVec_pos hw
    rw [star_trivial, heigw, dotProduct_smul, smul_eq_mul] at hpos
    exact (mul_pos_iff_of_pos_right (dotProduct_self_star_pos_iff.mpr hw)).mp hpos
  have heig : ∀ k : Fin (Fintype.card (Fin m)), hHH.eigenvaluesInc k ∈ Set.Icc
      ((hA.isHermitian.eigenvaluesInc ⟨Fintype.card (Fin n) - 1,
        Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹)
      ((hA.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos⟩)⁻¹) := fun k ↦ by
    obtain ⟨u, hu, heig⟩ := exists_eigenvector_eigenvaluesInc hHH k
    have hdiv := (Matrix.eigenpair_lyapunov_eq_div hM
      (Matrix.isHermitian_iff_isSymm.mp hHH) hlyap hu heig).2
    let z : Fin n → ℝ := R *ᵥ (S *ᵥ u)
    have hv : S *ᵥ u ≠ 0 := fun h0 ↦ hu (hS (by rw [h0, Matrix.mulVec_zero]))
    have hz : z ≠ 0 := fun h0 ↦
      hv (Matrix.mulVec_injective_of_isUnit (isUnit_cfcSqrt_of_posDef hA) (by simpa [z] using h0))
    have hnum : u ⬝ᵥ (Matrix.symmPart (Yᵀ * S) *ᵥ u) = z ⬝ᵥ z := by
      rw [Matrix.symmPart_eq_self_of_isSymm hYSsym, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose, hY, ← Matrix.mulVec_mulVec, ← hRR,
        ← Matrix.mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hR_sym.eq]
    have hden : u ⬝ᵥ ((Yᵀ * Y) *ᵥ u) = z ⬝ᵥ (A_plus *ᵥ z) := by
      have hRRv : A_plus *ᵥ (S *ᵥ u) = R *ᵥ z := by rw [← hRR, ← Matrix.mulVec_mulVec]
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hY,
        ← Matrix.mulVec_mulVec, hRRv, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
        hR_sym.eq, dotProduct_comm, Matrix.mulVec_mulVec, hRR]
    rw [hdiv, hnum, hden, ← inv_div, ← Matrix.rayleighQuotient_def]
    have hlo_rq := hA.isHermitian.eigenvaluesInc_zero_le_rayleighQuotient hz
    exact ⟨inv_anti₀ (lt_of_lt_of_le hlam0_pos hlo_rq)
      (hA.isHermitian.rayleighQuotient_le_eigenvaluesInc_last hz), inv_anti₀ hlam0_pos hlo_rq⟩
  exact ⟨hYinj, hHpd, hHH, fun _ hx ↦ ⟨(heig ⟨0, Fintype.card_pos⟩).1.trans hx.1,
    hx.2.trans (heig ⟨Fintype.card (Fin m) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).2⟩⟩

/-! ### 3. Section 3.3 Rank-Deficient Lyapunov Decompositions (`lmsd2.tex:697-767`) -/

private lemma submatrix_upperTriangular_transpose_mul {m s k : ℕ} (hs : s ≤ m)
    {R_hat : Matrix (Fin m) (Fin m) ℝ} (hR : R_hat.IsUpperTriangular)
    (M : Matrix (Fin m) (Fin k) ℝ) :
    (R_hat.submatrix id (Fin.castLE hs))ᵀ * M =
      (R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs))ᵀ * M.submatrix (Fin.castLE hs) id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun r : Fin m ↦ (r : ℕ) < s)]
  have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ ¬ (r : ℕ) < s),
      R_hat r (Fin.castLE hs i) * M r j = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have h0e : R_hat r (Fin.castLE hs i) = 0 := hR (Fin.lt_def.mpr (by
      have := (Finset.mem_filter.mp hr).2; have := i.isLt
      simp only [id_eq, Fin.val_castLE]; omega))
    rw [h0e, zero_mul]
  rw [h0, add_zero]; symm
  exact Finset.sum_bij (fun r _ ↦ Fin.castLE hs r)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hs h)
    (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma transpose_mul_symmPart_mul {m s : ℕ} (V : Matrix (Fin m) (Fin s) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Vᵀ * Matrix.symmPart M * V = Matrix.symmPart (Vᵀ * M * V) := by
  symm; rw [Matrix.symmPart_def, Matrix.symmPart_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Cholesky Gramian identities `\eqref{eq:lmsd-lya}` (`lmsd2.tex:718-720`)**: given an
orthonormal-column factorization `gradMatrix g = Q * R` (`Qᵀ * Q = 1`), the Gramians `Sᵀ * S` and
`Sᵀ * Y` appearing in `\eqref{eq:lya}` factor purely in terms of `R`, `Qᵀ *ᵥ g_{m+1}`, `D`, and
`K`. -/
theorem lmsd_lya_cholesky_gramians {n m r : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {R : Matrix (Fin r) (Fin m) ℝ} (α : Fin m → ℝ)
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) :
    (stepMatrix g α)ᵀ * stepMatrix g α =
        (invStepDiag α)⁻¹ * Rᵀ * R * (invStepDiag α)⁻¹ ∧
      (stepMatrix g α)ᵀ * gradDiffMatrix g =
        -((invStepDiag α)⁻¹ * Rᵀ * appendCol R (Qᵀ *ᵥ g (Fin.last m)) * diffMatrixK m) := by
  refine ⟨?_, ?_⟩
  · rw [transpose_stepMatrix_mul_stepMatrix, hG, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
  · rw [transpose_stepMatrix_mul_gradDiffMatrix, extendedGradMatrix_eq_appendCol, hG,
      Matrix.transpose_mul, Matrix.mul_assoc (invStepDiag α)⁻¹ (Rᵀ * Qᵀ),
      Matrix.mul_assoc Rᵀ Qᵀ (appendCol (Q * R) (g (Fin.last m))),
      transpose_mul_appendCol, ← Matrix.mul_assoc Qᵀ Q, hQ, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

/-- **Pivoted QR Gramian identities (`lmsd2.tex:724-727`)**: under a column-pivoted QR
factorization `gradMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat` with `Q_hatᵀ * Q_hat = 1` and
upper-triangular `R_hat`, selecting the first `s ≤ m` pivoted columns gives explicit reduced
Gramian expressions for `Π_Gᵀ * Sᵀ * S * Π_G` and `Π_Gᵀ * Sᵀ * Y * Π_G`. -/
theorem lmsd_lya_pivoted_qr_gramians {n m s : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q_hat : Matrix (Fin n) (Fin m) ℝ} {R_hat : Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {π : Equiv.Perm (Fin m)} (hs : s ≤ m)
    (hG : gradMatrix g * (π⁻¹).permMatrix ℝ = Q_hat * R_hat)
    (hQ : Q_hatᵀ * Q_hat = 1) (hR : R_hat.IsUpperTriangular) (hα : ∀ j, α j ≠ 0) :
    let PiPerm := (π⁻¹).permMatrix ℝ
    let Pi_G := PiPerm.submatrix id (Fin.castLE hs)
    let R_G := R_hat.submatrix (Fin.castLE hs) (Fin.castLE hs)
    let R_top := R_hat.submatrix (Fin.castLE hs) id
    let D_G := invStepDiag (fun j : Fin s ↦ α (π (Fin.castLE hs j)))
    Pi_Gᵀ * (stepMatrix g α)ᵀ * stepMatrix g α * Pi_G = D_G⁻¹ * R_Gᵀ * R_G * D_G⁻¹ ∧
      Pi_Gᵀ * (stepMatrix g α)ᵀ * gradDiffMatrix g * Pi_G =
        -(D_G⁻¹ * appendCol (R_Gᵀ * R_top * π.permMatrix ℝ)
            ((Pi_Gᵀ * (gradMatrix g)ᵀ) *ᵥ g (Fin.last m)) * diffMatrixK m * Pi_G) := by
  intro PiPerm Pi_G R_G R_top D_G
  have hαG : ∀ j : Fin s, α (π (Fin.castLE hs j)) ≠ 0 := fun j ↦ hα (π (Fin.castLE hs j))
  have hD_comm : (invStepDiag α)⁻¹ * Pi_G = Pi_G * D_G⁻¹ := by
    rw [invStepDiag_inv_eq_diagonal hα, invStepDiag_inv_eq_diagonal hαG]
    have hPi : ∀ i j, Pi_G i j = if i = π (Fin.castLE hs j) then (1 : ℝ) else 0 := fun i j ↦ by
      simp [Pi_G, PiPerm, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.symm_apply_eq]
    ext i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal, hPi i j]
    split_ifs with h1 <;> simp [h1]
  have hD_commT : Pi_Gᵀ * (invStepDiag α)⁻¹ = D_G⁻¹ * Pi_Gᵀ := by
    have hT := congrArg Matrix.transpose hD_comm
    have hsym {k : ℕ} (γ : Fin k → ℝ) : ((invStepDiag γ)⁻¹)ᵀ = (invStepDiag γ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, invStepDiag_def, Matrix.diagonal_transpose]
    rwa [Matrix.transpose_mul, Matrix.transpose_mul, hsym α, hsym _] at hT
  have hGPi_G : gradMatrix g * Pi_G = Q_hat * R_hat.submatrix id (Fin.castLE hs) := by
    ext i j; exact congrFun (congrFun hG i) (Fin.castLE hs j)
  have hG_eq : gradMatrix g = Q_hat * R_hat * π.permMatrix ℝ := by
    have hPi : PiPerm * π.permMatrix ℝ = 1 := by
      rw [show PiPerm = (π⁻¹).permMatrix ℝ from rfl, ← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one]
    rw [← Matrix.mul_one (gradMatrix g), ← hPi, ← Matrix.mul_assoc, hG]
  have hRR_G : (R_hat.submatrix id (Fin.castLE hs))ᵀ * R_hat.submatrix id (Fin.castLE hs) =
      R_Gᵀ * R_G :=
    (submatrix_upperTriangular_transpose_mul hs hR _).trans
      (by rw [Matrix.submatrix_submatrix]; rfl)
  refine ⟨?_, ?_⟩
  · calc Pi_Gᵀ * (stepMatrix g α)ᵀ * stepMatrix g α * Pi_G
        = (Pi_Gᵀ * (invStepDiag α)⁻¹) * ((gradMatrix g)ᵀ * gradMatrix g) *
            ((invStepDiag α)⁻¹ * Pi_G) := by
          rw [Matrix.mul_assoc Pi_Gᵀ, transpose_stepMatrix_mul_stepMatrix]
          simp only [Matrix.mul_assoc]
      _ = D_G⁻¹ * ((gradMatrix g * Pi_G)ᵀ * (gradMatrix g * Pi_G)) * D_G⁻¹ := by
          rw [hD_commT, hD_comm, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = D_G⁻¹ * R_Gᵀ * R_G * D_G⁻¹ := by
          rw [hGPi_G, Matrix.transpose_mul, Matrix.mul_assoc _ Q_hatᵀ, ← Matrix.mul_assoc Q_hatᵀ,
            hQ, Matrix.one_mul, hRR_G]
          simp only [Matrix.mul_assoc]
  · have hleft : (gradMatrix g * Pi_G)ᵀ * gradMatrix g = R_Gᵀ * R_top * π.permMatrix ℝ := by
      rw [hGPi_G, hG_eq, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q_hatᵀ, hQ, Matrix.one_mul, ← Matrix.mul_assoc _ R_hat,
        submatrix_upperTriangular_transpose_mul hs hR]
      dsimp only [R_G, R_top]; simp only [Matrix.mul_assoc]
    calc Pi_Gᵀ * (stepMatrix g α)ᵀ * gradDiffMatrix g * Pi_G
        = -(Pi_Gᵀ * (invStepDiag α)⁻¹ * (gradMatrix g)ᵀ * extendedGradMatrix g *
            diffMatrixK m * Pi_G) := by
          rw [Matrix.mul_assoc Pi_Gᵀ, transpose_stepMatrix_mul_gradDiffMatrix]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(D_G⁻¹ * ((Pi_Gᵀ * (gradMatrix g)ᵀ) * appendCol (gradMatrix g) (g (Fin.last m))) *
            diffMatrixK m * Pi_G) := by
          rw [extendedGradMatrix_eq_appendCol, hD_commT]; simp only [Matrix.mul_assoc]
      _ = -(D_G⁻¹ * appendCol (R_Gᵀ * R_top * π.permMatrix ℝ)
            ((Pi_Gᵀ * (gradMatrix g)ᵀ) *ᵥ g (Fin.last m)) * diffMatrixK m * Pi_G) := by
          rw [mul_appendCol, ← Matrix.transpose_mul (gradMatrix g) Pi_G, hleft]

/-- **Truncated SVD Lyapunov projection `\eqref{eq:lya-svd}` (`lmsd2.tex:730-738`)**: given any
compact SVD `D` of `S` and truncation rank `s ≤ r`, projecting `(Sᵀ * S) * B + B * (Sᵀ * S) =
2 • symmPart (Sᵀ * Y)` onto the leading `s` right singular vectors `V_S` yields
`Σ_S ^ 2 * B_S + B_S * Σ_S ^ 2 = 2 • symmPart (Σ_S * U_Sᵀ * Y * V_S)`. -/
theorem svd_lyapunov_projected {n m r s : ℕ} {S Y : Matrix (Fin n) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} {D : Matrix.CompactSVD n m r} (hs : s ≤ r)
    (hD : D.IsCompactSVD S)
    (hlyap : (Sᵀ * S) * B + B * (Sᵀ * S) = (2 : ℝ) • Matrix.symmPart (Sᵀ * Y)) :
    let Sigma_S := Matrix.diagonal (D.s ∘ Fin.castLE hs)
    let U_S := D.U.submatrix id (Fin.castLE hs)
    let V_S := D.V.submatrix id (Fin.castLE hs)
    let B_S := V_Sᵀ * B * V_S
    Sigma_S ^ 2 * B_S + B_S * Sigma_S ^ 2 = (2 : ℝ) • Matrix.symmPart (Sigma_S * U_Sᵀ * Y * V_S) :=
  by
  intro Sigma_S U_S V_S B_S
  obtain ⟨-, hSV_eq, hVStS, hStSV⟩ := compactSVD_submatrix_transpose_mul_self hD hs
  have hLHS : V_Sᵀ * ((Sᵀ * S) * B + B * (Sᵀ * S)) * V_S =
      Sigma_S ^ 2 * B_S + B_S * Sigma_S ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc V_Sᵀ, hVStS, ← Matrix.mul_assoc V_Sᵀ B,
      Matrix.mul_assoc (V_Sᵀ * B), hStSV]
    simp only [B_S, V_S, Sigma_S, Matrix.mul_assoc]
  have hRHS : V_Sᵀ * ((2 : ℝ) • Matrix.symmPart (Sᵀ * Y)) * V_S =
      (2 : ℝ) • Matrix.symmPart (Sigma_S * U_Sᵀ * Y * V_S) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul_symmPart_mul, ← Matrix.mul_assoc V_Sᵀ,
      ← Matrix.transpose_mul, hSV_eq, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [← hLHS, ← hRHS, hlyap]

/-- **LMSD SVD Lyapunov projection and `U_Sᵀ * Y` factorization (`lmsd2.tex:730-740`)**:
specializing `\eqref{eq:lya-svd}` to `S = stepMatrix g α` with nonzero inverse stepsizes `α`
and pairing it with `U_Sᵀ * Y = [-(Σ_S * V_Sᵀ * D)  U_Sᵀ * g_{m+1}] * K`. -/
theorem lmsd_lya_svd_projected {n m r s : ℕ} {g : Fin (m + 1) → Fin n → ℝ} {α : Fin m → ℝ}
    {Y : Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin m) (Fin m) ℝ}
    {D : Matrix.CompactSVD n m r} (hs : s ≤ r) (hD : D.IsCompactSVD (stepMatrix g α))
    (hα : ∀ j, α j ≠ 0)
    (hlyap : ((stepMatrix g α)ᵀ * stepMatrix g α) * B +
        B * ((stepMatrix g α)ᵀ * stepMatrix g α) =
      (2 : ℝ) • Matrix.symmPart ((stepMatrix g α)ᵀ * Y)) :
    let Sigma_S := Matrix.diagonal (D.s ∘ Fin.castLE hs)
    let U_S := D.U.submatrix id (Fin.castLE hs)
    let V_S := D.V.submatrix id (Fin.castLE hs)
    let B_S := V_Sᵀ * B * V_S
    Sigma_S ^ 2 * B_S + B_S * Sigma_S ^ 2 =
        (2 : ℝ) • Matrix.symmPart (Sigma_S * U_Sᵀ * Y * V_S) ∧
      U_Sᵀ * gradDiffMatrix g =
        appendCol (-(Sigma_S * V_Sᵀ * invStepDiag α)) (U_Sᵀ *ᵥ g (Fin.last m)) *
          diffMatrixK m := by
  intro Sigma_S U_S V_S B_S
  refine ⟨svd_lyapunov_projected hs hD hlyap, ?_⟩
  obtain ⟨hUS_eq, -, -, -⟩ := compactSVD_submatrix_transpose_mul_self hD hs
  have hG_eq : gradMatrix g = -(stepMatrix g α * invStepDiag α) := by
    rw [stepMatrix_def, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, inv_mul_invStepDiag hα,
      Matrix.mul_one]
  rw [gradDiffMatrix_eq_extendedGradMatrix_mul_K, extendedGradMatrix_eq_appendCol,
    ← Matrix.mul_assoc, transpose_mul_appendCol, hG_eq, Matrix.mul_neg, ← Matrix.mul_assoc U_Sᵀ,
    hUS_eq, Matrix.mul_assoc Sigma_S]

section L2Cond

open scoped Matrix.Norms.L2Operator

/-- **Spectral condition number of the Gramian (`lmsd2.tex:742`)**: for any square matrix
`S : Matrix (Fin m) (Fin m) ℝ` (in particular any nonsingular `S`), `κ(Sᵀ * S) = κ(S)^2`. -/
theorem l2CondNumber_transpose_mul_self {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    (Sᵀ * S).l2CondNumber = S.l2CondNumber ^ 2 := by
  have h1 : ‖Sᵀ * S‖ = ‖S‖ * ‖S‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose_mul_self S
  have h2 : ‖(Sᵀ * S)⁻¹‖ = ‖S⁻¹‖ * ‖S⁻¹‖ := by
    have hnormT : ‖(S⁻¹)ᵀ‖ = ‖S⁻¹‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose S⁻¹
    rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      hnormT] using Matrix.l2_opNorm_conjTranspose_mul_self (S⁻¹)ᵀ
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, h1, h2]; ring

/-- **Gramian condition number from a square compact SVD (`lmsd2.tex:742`)**: if `D` is an
`m`-component compact SVD of `S : Matrix (Fin n) (Fin m) ℝ` with antitone positive singular values,
then `κ(Sᵀ * S) = (σ₁ / σₘ)^2`. -/
theorem l2CondNumber_transpose_mul_self_of_compactSVD {n m : ℕ} [NeZero m]
    {S : Matrix (Fin n) (Fin m) ℝ} {D : Matrix.CompactSVD n m m}
    (hD : D.IsCompactSVD S) (hanti : Antitone D.s) (hpos : ∀ i, 0 < D.s i) :
    (Sᵀ * S).l2CondNumber =
      (D.s ⟨0, NeZero.pos m⟩ / D.s ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) ^ 2 := by
  have hV_orth : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hV_unit : D.V ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]; exact mul_eq_one_comm.mp hV_orth
  have hVT_unit : D.Vᵀ ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]; exact hV_orth
  rw [compactSVD_transpose_mul_self hD, Matrix.l2CondNumber_unitary_mul_mul _ hV_unit hVT_unit,
    Matrix.l2CondNumber_def]
  set d : Fin m → ℝ := fun k ↦ D.s k ^ 2
  let im : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  have hd_pos : ∀ k, 0 < d k := fun k ↦ sq_pos_of_pos (hpos k)
  have hd_anti : Antitone d := fun a b hab ↦ pow_le_pow_left₀ (hpos b).le (hanti hab) 2
  have hpi {f : Fin m → ℝ} {i : Fin m} (hf0 : ∀ k, 0 ≤ f k) (hmax : ∀ k, f k ≤ f i) :
      ‖Matrix.diagonal f‖ = f i := by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (hf0 i)).mpr fun k ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (hf0 k)]; exact hmax k
    · simpa only [Real.norm_of_nonneg (hf0 i)] using norm_le_pi_norm f i
  have hinv_d : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun k ↦ (d k)⁻¹) := by
    rw [← invStepDiag_def]; exact invStepDiag_inv_eq_diagonal fun k ↦ (hd_pos k).ne'
  rw [hpi (fun k ↦ (hd_pos k).le) fun k ↦ hd_anti (Fin.zero_le k), hinv_d,
    hpi (fun k ↦ inv_nonneg.mpr (hd_pos k).le) fun k ↦
      inv_anti₀ (hd_pos im) (hd_anti (Nat.le_sub_one_of_lt k.isLt)), div_pow, ← div_eq_mul_inv]
  rfl

/-- **Gramian condition number from an ordered thin SVD (`lmsd2.tex:742`)**: for `m ≤ n` with
`[NeZero m]` and an ordered thin SVD `D : Matrix.CompactSVD n m (min n m)` of `S` having positive
singular values, `κ(Sᵀ * S) = (σ₁ / σₘ)^2`. -/
theorem l2CondNumber_transpose_mul_self_of_orderedThinSVD {n m : ℕ} [NeZero m]
    (hmn : m ≤ n) {S : Matrix (Fin n) (Fin m) ℝ} {D : Matrix.CompactSVD n m (min n m)}
    (hD : D.IsOrderedThinSVD S) (hpos : ∀ i, 0 < D.s i) :
    (Sᵀ * S).l2CondNumber =
      (D.s ⟨0, Nat.lt_min.mpr ⟨lt_of_lt_of_le (NeZero.pos m) hmn, NeZero.pos m⟩⟩ /
        D.s ⟨m - 1, Nat.lt_min.mpr
          ⟨lt_of_lt_of_le (Nat.sub_lt (NeZero.pos m) Nat.one_pos) hmn,
            Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩⟩) ^ 2 := by
  simpa only [Matrix.CompactSVD.castRank_s, Function.comp_apply, Fin.cast_mk] using
    l2CondNumber_transpose_mul_self_of_compactSVD (hD.1.castRank (min_eq_right hmn))
      (fun _ _ hab ↦ hD.2 hab) (fun _ ↦ hpos _)

end L2Cond

/-- **Harmonic Cholesky Gramian `Yᵀ * Y` (`lmsd2.tex:748-755`)**: given an orthonormal-column
factorization `gradMatrix g = Q * R` (`Qᵀ * Q = 1`), `r = Qᵀ *ᵥ g_{m+1}`, and residual scalar `ρ`
satisfying `‖r‖₂² + ρ² = ‖g_{m+1}‖₂²`, the Gramian `Yᵀ * Y` equals
`Kᵀ * (M_chᵀ * M_ch) * K` where `M_ch = curtisGuoMChol R r ρ`. -/
theorem lmsd_h_lya_gramian {n m : ℕ} {g : Fin (m + 1) → Fin n → ℝ}
    {Q : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {r : Fin m → ℝ} {ρ : ℝ}
    (hG : gradMatrix g = Q * R) (hQ : Qᵀ * Q = 1) (hr : r = Qᵀ *ᵥ g (Fin.last m))
    (hρ : r ⬝ᵥ r + ρ ^ 2 = g (Fin.last m) ⬝ᵥ g (Fin.last m)) :
    (gradDiffMatrix g)ᵀ * gradDiffMatrix g =
      (diffMatrixK m)ᵀ * ((curtisGuoMChol R r ρ)ᵀ * curtisGuoMChol R r ρ) * diffMatrixK m := by
  have hgram : (extendedGradMatrix g)ᵀ * extendedGradMatrix g =
      (curtisGuoMChol R r ρ)ᵀ * curtisGuoMChol R r ρ := by
    have hGtG : (gradMatrix g)ᵀ * gradMatrix g = Rᵀ * R := by
      rw [hG, Matrix.transpose_mul, Matrix.mul_assoc Rᵀ, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]
    have hGr : (gradMatrix g)ᵀ *ᵥ g (Fin.last m) = Rᵀ *ᵥ r := by
      rw [hG, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hr]
    ext i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, extendedGradMatrix_apply,
        Fin.sum_univ_castSucc, curtisGuoMChol_castSucc_last, curtisGuoMChol_last_last,
        curtisGuoMChol_castSucc_castSucc, curtisGuoMChol_last_castSucc, mul_zero, zero_mul,
        add_zero]
    · change g (Fin.last m) ⬝ᵥ g (Fin.last m) = r ⬝ᵥ r + ρ * ρ; rw [← hρ, sq]
    · simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun hGr j₀
    · simpa [Matrix.mulVec, dotProduct] using congr_fun hGr i₀
    · simpa [Matrix.mul_apply] using congr_fun (congr_fun hGtG i₀) j₀
  rw [gradDiffMatrix_eq_extendedGradMatrix_mul_K, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((extendedGradMatrix g)ᵀ), hgram]
  simp only [Matrix.mul_assoc]

/-- **Elementwise SVD Lyapunov solve (`lmsd2.tex:757-766`)**: given a compact SVD `D` of
`E : Matrix (Fin p) (Fin m) ℝ` with strictly positive singular values `D.s`, projecting
`(Eᵀ * E) * B + B * (Eᵀ * E) = F` onto `D.V` yields the diagonal Lyapunov equation
`Σ_E ^ 2 * B_E + B_E * Σ_E ^ 2 = D.Vᵀ * F * D.V` and the explicit entrywise formula
`B_E i j = (D.Vᵀ * F * D.V) i j / (D.s i ^ 2 + D.s j ^ 2)`. -/
theorem svd_lyapunov_diag_solve {p m s : ℕ} {E : Matrix (Fin p) (Fin m) ℝ}
    {B F : Matrix (Fin m) (Fin m) ℝ} {D : Matrix.CompactSVD p m s}
    (hD : D.IsCompactSVD E) (hs : ∀ i : Fin s, 0 < D.s i)
    (hlyap : (Eᵀ * E) * B + B * (Eᵀ * E) = F) :
    let Sigma_E := Matrix.diagonal D.s
    let B_E := D.Vᵀ * B * D.V
    Sigma_E ^ 2 * B_E + B_E * Sigma_E ^ 2 = D.Vᵀ * F * D.V ∧
      ∀ i j : Fin s, B_E i j = (D.Vᵀ * F * D.V) i j / (D.s i ^ 2 + D.s j ^ 2) := by
  intro Sigma_E B_E
  obtain ⟨-, -, hVStS, hStSV⟩ := compactSVD_submatrix_transpose_mul_self hD le_rfl
  change D.Vᵀ * (Eᵀ * E) = Sigma_E ^ 2 * D.Vᵀ at hVStS
  change (Eᵀ * E) * D.V = D.V * Sigma_E ^ 2 at hStSV
  have hdiag_lyap : Sigma_E ^ 2 * B_E + B_E * Sigma_E ^ 2 = D.Vᵀ * F * D.V := by
    calc Sigma_E ^ 2 * B_E + B_E * Sigma_E ^ 2
        = (Sigma_E ^ 2 * D.Vᵀ) * B * D.V + D.Vᵀ * B * (D.V * Sigma_E ^ 2) := by
          simp only [B_E, Matrix.mul_assoc]
      _ = D.Vᵀ * ((Eᵀ * E) * B + B * (Eᵀ * E)) * D.V := by
          rw [← hVStS, ← hStSV, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = D.Vᵀ * F * D.V := by rw [hlyap]
  have hsq : Sigma_E ^ 2 = Matrix.diagonal (fun i ↦ D.s i ^ 2) := by
    rw [sq]; dsimp only [Sigma_E]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact (sq (D.s i)).symm
  exact ⟨hdiag_lyap, (Matrix.diagonal_lyapunov_iff (fun i ↦ sq_pos_of_pos (hs i)) B_E
    (D.Vᵀ * F * D.V)).mp (hsq ▸ hdiag_lyap)⟩

/-- **Exact full-rank SVD Lyapunov reconstruction (`lmsd2.tex:757-766`)**: when `s = m` and `D` is
an `m`-component compact SVD of `E` with positive singular values, `D.V` is orthogonal
(`D.V * D.Vᵀ = 1`) and `B_exact = D.V * lyapunovSolve (diagonal (D.s ^ 2)) (D.Vᵀ * F * D.V) * D.Vᵀ`
solves `(Eᵀ * E) * B_exact + B_exact * (Eᵀ * E) = F`. -/
theorem svd_lyapunov_diag_solve_square {p m : ℕ} {E : Matrix (Fin p) (Fin m) ℝ}
    {F : Matrix (Fin m) (Fin m) ℝ} {D : Matrix.CompactSVD p m m}
    (hD : D.IsCompactSVD E) (hs : ∀ i : Fin m, 0 < D.s i) :
    let B_exact := D.V * Matrix.lyapunovSolve (Matrix.diagonal fun i ↦ D.s i ^ 2)
      (D.Vᵀ * F * D.V) * D.Vᵀ
    D.V * D.Vᵀ = 1 ∧ (Eᵀ * E) * B_exact + B_exact * (Eᵀ * E) = F := by
  intro B_exact
  have hV_orth : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp hD.2.1
  have hVVt : D.V * D.Vᵀ = 1 := mul_eq_one_comm.mp hV_orth
  have hsol :=
    (Matrix.PosDef.diagonal fun i ↦ sq_pos_of_pos (hs i)).mul_lyapunovSolve_add (D.Vᵀ * F * D.V)
  refine ⟨hVVt, ?_⟩
  set M_d := Matrix.diagonal (fun i ↦ D.s i ^ 2)
  set B_E := Matrix.lyapunovSolve M_d (D.Vᵀ * F * D.V)
  calc (Eᵀ * E) * B_exact + B_exact * (Eᵀ * E)
      = D.V * M_d * (D.Vᵀ * D.V) * B_E * D.Vᵀ + D.V * B_E * (D.Vᵀ * D.V) * M_d * D.Vᵀ := by
        rw [compactSVD_transpose_mul_self hD]; simp only [B_exact, B_E, M_d, Matrix.mul_assoc]
    _ = D.V * (M_d * B_E + B_E * M_d) * D.Vᵀ := by
        rw [hV_orth, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.mul_assoc]
    _ = (D.V * D.Vᵀ) * F * (D.V * D.Vᵀ) := by rw [hsol]; simp only [Matrix.mul_assoc]
    _ = F := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2308_15145
